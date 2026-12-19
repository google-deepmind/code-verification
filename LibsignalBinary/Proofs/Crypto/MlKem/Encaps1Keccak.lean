/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.AutoKeccakEngine -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.AutoKeccakEngine -- proof-setup: allow-public-import
meta import Lean
meta import ProofLib
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves
meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1DotProdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper
meta import LibsignalBinary.Proofs.Crypto.MlKem.AutoKyberKeccakEngine
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves
import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1DotProdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step
import LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak0a
import LibsignalBinary.Proofs.Crypto.MlKem.AutoKyberKeccakEngine

/-!
# 24-Round Dual-Lane `Keccak-f[1600]` Loops `E1#0..7` (`Encaps1Keccak`)

Proves all 8 inlined 24-round `SHAKE-128` permutation loops `E1#0..7` for
Incremental ML-KEM-768 via `AutoKeccakEngine` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Keccak

open Arm64 (leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp Entails MachineRegs Reaches SimdRegs subPState regsOwn ptsTo)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (
  KeccakState keccakRoundConstants keccakF1600Round keccakF1600
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccakRcAtom dualLane)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopDefs (bv64_eight_mul_succ bne_0xc0_true_of_lt)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase (
  scratchSlot ptsTo_to_scratchSlot keccak_branch_back keccak_branch_exit step_with_keccakRc
)
open LibsignalBinary.Proofs.Crypto.MlKem.AutoKeccakEngine (
  step_keccak24_inlined_loop bv64_8_mul_23_add_8
)

abbrev encapsulate1SerializedAtom : CodeAtom :=
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom

private inductive VerifyBsEK where
  | err
  | ok (bs : List (BitVec 8))

private noncomputable def fastVerifyNoRelEK :
    AtomSep.ObjLink.CodeWordTree → Nat → List (BitVec 8) → VerifyBsEK :=
  @AtomSep.ObjLink.CodeWordTree.rec (fun _ => Nat → List (BitVec 8) → VerifyBsEK)
    (fun span bs => @Bool.rec (fun _ => VerifyBsEK) .err (.ok bs) (Nat.beq span 0))
    (fun w? span bs =>
      @Bool.rec (fun _ => VerifyBsEK) .err
        (@List.rec (BitVec 8) (fun _ => VerifyBsEK) .err
          (fun b0 bs1 _ => @List.rec (BitVec 8) (fun _ => VerifyBsEK) .err
            (fun b1 bs2 _ => @List.rec (BitVec 8) (fun _ => VerifyBsEK) .err
              (fun b2 bs3 _ => @List.rec (BitVec 8) (fun _ => VerifyBsEK) .err
                (fun b3 bs' _ =>
                  @Option.rec (BitVec 32) (fun _ => VerifyBsEK) .err
                    (fun w =>
                      @Bool.rec (fun _ => VerifyBsEK) .err (.ok bs')
                        (Nat.beq
                          (Nat.add b0.toFin.val
                            (Nat.mul 256 (Nat.add b1.toFin.val
                              (Nat.mul 256 (Nat.add b2.toFin.val (Nat.mul 256 b3.toFin.val))))))
                          w.toFin.val))
                    w?) bs3) bs2) bs1) bs)
        (Nat.beq span 1))
    (fun w span bs =>
      @Bool.rec (fun _ => VerifyBsEK) .err
        (@List.rec (BitVec 8) (fun _ => VerifyBsEK) .err
          (fun b0 bs1 _ => @List.rec (BitVec 8) (fun _ => VerifyBsEK) .err
            (fun b1 bs2 _ => @List.rec (BitVec 8) (fun _ => VerifyBsEK) .err
              (fun b2 bs3 _ => @List.rec (BitVec 8) (fun _ => VerifyBsEK) .err
                (fun b3 bs' _ =>
                  @Bool.rec (fun _ => VerifyBsEK) .err (.ok bs')
                    (Nat.beq
                      (Nat.add b0.toFin.val
                        (Nat.mul 256 (Nat.add b1.toFin.val
                          (Nat.mul 256 (Nat.add b2.toFin.val (Nat.mul 256 b3.toFin.val))))))
                      w.toFin.val)) bs3) bs2) bs1) bs)
        (Nat.beq span 1))
    (fun half _ _ ihl ihr span bs =>
      @Bool.rec (fun _ => VerifyBsEK) .err
        (@VerifyBsEK.rec (fun _ => VerifyBsEK) .err (fun bs1 => ihr (Nat.sub span half) bs1) (ihl half bs))
        (Nat.ble half span))

private theorem shift8_or_eq_add_ek (a b : Nat) (hb : b < 256) :
    a <<< 8 ||| b = a * 256 + b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, show a * 256 + b = 2 ^ 8 * a + b by omega,
      Nat.testBit_two_pow_mul_add a (show b < 2 ^ 8 by omega) i]
  by_cases hi : i < 8
  · have hge : ¬(i ≥ 8) := by omega
    simp [hi, hge]
  · have hge : i ≥ 8 := by omega
    have hb0 : b.testBit i = false := Nat.testBit_lt_two_pow (by
      have hpow : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hge; omega)
    simp [hi, hge, hb0]

private theorem fastWordEq_ek (b0 b1 b2 b3 : BitVec 8) (w : BitVec 32) :
    Nat.beq (Nat.add b0.toFin.val (Nat.mul 256 (Nat.add b1.toFin.val
      (Nat.mul 256 (Nat.add b2.toFin.val (Nat.mul 256 b3.toFin.val)))))) w.toFin.val =
    ((b3 ++ b2 ++ b1 ++ b0) == w) := by
  have hval : (b3 ++ b2 ++ b1 ++ b0).toNat =
      b0.toFin.val + 256 * (b1.toFin.val + 256 * (b2.toFin.val + 256 * b3.toFin.val)) := by
    simp only [BitVec.toNat_append]
    rw [shift8_or_eq_add_ek _ _ b2.isLt, shift8_or_eq_add_ek _ _ b1.isLt, shift8_or_eq_add_ek _ _ b0.isLt]
    change _ = b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)); omega
  change Nat.beq _ w.toNat = ((b3 ++ b2 ++ b1 ++ b0) == w)
  have hbeq : ((b3 ++ b2 ++ b1 ++ b0) == w) = Nat.beq (b3 ++ b2 ++ b1 ++ b0).toNat w.toNat := by
    cases h : ((b3 ++ b2 ++ b1 ++ b0) == w)
    · symm; cases hb : Nat.beq (b3 ++ b2 ++ b1 ++ b0).toNat w.toNat
      · rfl
      · have heq := BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true hb); subst heq; simp at h
    · symm; rw [beq_iff_eq] at h; subst h; exact Nat.beq_refl _
  rw [hbeq, hval]; rfl

private theorem fastVerifyNoRelEK_sound :
    ∀ (t : AtomSep.ObjLink.CodeWordTree) (span off : Nat) (bs bs' : List (BitVec 8)),
      fastVerifyNoRelEK t span bs = .ok bs' →
      AtomSep.ObjLink.verifyCodeWordTreeFor AtomSep.ObjLink.arm64RelocArch t span off bs [] = some (bs', [])
  | .empty, 0, _, bs, bs', h => by cases h; rfl
  | .empty, _ + 1, _, _, _, h => by cases h
  | .leaf _, 0, _, _, _, h => by cases h
  | .leaf _, _ + 2, _, _, _, h => by cases h
  | .leaf none, 1, _, bs, _, h => by
    rcases bs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> cases h
  | .leaf (some w), 1, _, bs, bs', h => by
    rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩ <;> try (cases h)
    change @Bool.rec (fun _ => VerifyBsEK) .err (.ok rest) (Nat.beq _ w.toFin.val) = .ok bs' at h
    rw [fastWordEq_ek] at h
    cases hq : ((b3 ++ b2 ++ b1 ++ b0) == w) <;> simp [hq] at h
    subst h
    unfold AtomSep.ObjLink.verifyCodeWordTreeFor AtomSep.ObjLink.dropRelocsLtFor AtomSep.ObjLink.noRelocAtHeadFor
    simp [hq]
  | .relocLeaf _, 0, _, _, _, h => by cases h
  | .relocLeaf _, _ + 2, _, _, _, h => by cases h
  | .relocLeaf w, 1, _, bs, bs', h => by
    rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩ <;> try (cases h)
    change @Bool.rec (fun _ => VerifyBsEK) .err (.ok rest) (Nat.beq _ w.toFin.val) = .ok bs' at h
    rw [fastWordEq_ek] at h
    cases hq : ((b3 ++ b2 ++ b1 ++ b0) == w) <;> simp [hq] at h
    subst h
    unfold AtomSep.ObjLink.verifyCodeWordTreeFor
    simp [hq]
  | .branch half l r, span, off, bs, bs', h => by
    change @Bool.rec (fun _ => VerifyBsEK) .err
      (@VerifyBsEK.rec (fun _ => VerifyBsEK) .err (fun bs1 => fastVerifyNoRelEK r (Nat.sub span half) bs1)
        (fastVerifyNoRelEK l half bs)) (Nat.ble half span) = .ok bs' at h
    cases hle : Nat.ble half span
    · rw [hle] at h; cases h
    · rw [hle] at h
      have hle' : half ≤ span := Nat.ble_eq.mp hle
      cases hl : fastVerifyNoRelEK l half bs with
      | err => rw [hl] at h; cases h
      | ok bs1 =>
        rw [hl] at h
        unfold AtomSep.ObjLink.verifyCodeWordTreeFor
        simp only [hle', ↓reduceIte, fastVerifyNoRelEK_sound l half off bs bs1 hl]
        exact fastVerifyNoRelEK_sound r (span - half) (off + 4 * half) bs1 bs' h

private theorem fastVerifyNoRelEKValid_sound
    (tree : AtomSep.ObjLink.CodeWordTree) (atom : AtomSep.ObjLink.CodeAtom) (nWords : Nat)
    (halign : (Nat.max atom.align 4 % 4 == 0) = true)
    (hnorel : atom.relocs = [])
    (h : (@VerifyBsEK.rec (fun _ => Bool) false (fun _ => true)
           (fastVerifyNoRelEK tree nWords atom.bytes)) = true) :
    tree.Valid atom nWords = true := by
  unfold AtomSep.ObjLink.CodeWordTree.Valid AtomSep.ObjLink.CodeWordTree.ValidFor
  change ((Nat.max atom.align 4 % 4 == 0 &&
      AtomSep.ObjLink.relocsSortedFromFor AtomSep.ObjLink.arm64RelocArch 0 atom.relocs &&
      (AtomSep.ObjLink.verifyCodeWordTreeFor AtomSep.ObjLink.arm64RelocArch tree nWords 0
        atom.bytes atom.relocs).isSome) = true)
  cases hv : fastVerifyNoRelEK tree nWords atom.bytes with
  | err => rw [hv] at h; cases h
  | ok bs' =>
    rw [hnorel, fastVerifyNoRelEK_sound tree nWords 0 atom.bytes bs' hv]
    simp_all [AtomSep.ObjLink.relocsSortedFromFor]

local elab "#derive_wtree_norel_ek" id:ident : command => do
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
  let okPrf := Lean.mkAppN (Lean.mkConst ``fastVerifyNoRelEKValid_sound)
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

private theorem fast_len_eq_ek {xs : List (BitVec 8)} {n : Nat}
    (h : AtomSep.Process.fastLenBytes xs = n) : xs.length = n := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]; exact h

private inductive FastBytePhaseEK where
  | s0 | s1 (b0 : Nat) | s2 (b0 b1 : Nat) | s3 (b0 b1 b2 : Nat)

private noncomputable def fastNttLookupEK :
    LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree → Nat → Nat :=
  @LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree.rec (fun _ => Nat → Nat)
    (fun w _ => w.toFin.val)
    (fun _ _ ihE ihO idx =>
      @Bool.rec (fun _ => Nat) (ihO (Nat.div idx 2)) (ihE (Nat.div idx 2)) (Nat.beq (Nat.mod idx 2) 0))

private theorem fastNttLookupEK_eq :
    ∀ (t : LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree) (idx : Nat),
      fastNttLookupEK t idx = (t.lookup idx).toFin.val
  | .leaf _, _ => rfl
  | .node even odd, idx => by
    change @Bool.rec (fun _ => Nat) (fastNttLookupEK odd (Nat.div idx 2)) (fastNttLookupEK even (Nat.div idx 2))
      (Nat.beq (Nat.mod idx 2) 0) = _
    dsimp only [LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree.lookup]
    cases h : Nat.beq (Nat.mod idx 2) 0
    · have h' : (idx % 2 == 0) = false := h; rw [h']; exact fastNttLookupEK_eq odd (idx / 2)
    · have h' : (idx % 2 == 0) = true := h; rw [h']; exact fastNttLookupEK_eq even (idx / 2)

private noncomputable def fastCheckNttWTreeEK
    (t : LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree) :
    List (BitVec 8) → FastBytePhaseEK → Nat → Bool :=
  @List.rec (BitVec 8) (fun _ => FastBytePhaseEK → Nat → Bool)
    (fun _ _ => true)
    (fun b _ ih phase base =>
      @FastBytePhaseEK.rec (fun _ => Bool)
        (ih (.s1 b.toFin.val) base)
        (fun b0 => ih (.s2 b0 b.toFin.val) base)
        (fun b0 b1 => ih (.s3 b0 b1 b.toFin.val) base)
        (fun b0 b1 b2 =>
          @Bool.rec (fun _ => Bool) false (ih .s0 (Nat.succ base))
            (Nat.beq (Nat.add b0 (Nat.mul 256 (Nat.add b1 (Nat.mul 256 (Nat.add b2 (Nat.mul 256 b.toFin.val))))))
              (fastNttLookupEK t base)))
        phase)

private theorem fastCheckNttWTreeEK_eq
    (t : LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree) :
    ∀ (bs : List (BitVec 8)) (base : Nat),
      fastCheckNttWTreeEK t bs .s0 base =
        LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.checkWordTree bs base t
  | b0 :: b1 :: b2 :: b3 :: rest, base => by
    change @Bool.rec (fun _ => Bool) false (fastCheckNttWTreeEK t rest .s0 (Nat.succ base))
      (Nat.beq (Nat.add b0.toFin.val (Nat.mul 256 (Nat.add b1.toFin.val
        (Nat.mul 256 (Nat.add b2.toFin.val (Nat.mul 256 b3.toFin.val)))))) (fastNttLookupEK t base)) = _
    dsimp only [LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.checkWordTree]
    rw [fastNttLookupEK_eq, fastWordEq_ek]
    cases ((b3 ++ b2 ++ b1 ++ b0) == t.lookup base)
    · rfl
    · simp only [Bool.true_and]; exact fastCheckNttWTreeEK_eq t rest (base + 1)
  | [], _ | [_], _ | [_, _], _ | [_, _, _], _ => rfl

private theorem fastCheckNttWTreeEK_sound
    {t : LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree} {bs : List (BitVec 8)}
    (h : fastCheckNttWTreeEK t bs .s0 0 = true) :
    LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.checkWordTree bs 0 t = true := by
  rw [← fastCheckNttWTreeEK_eq]; exact h

private meta partial def buildNttWTreeExprEK (words : Array Lean.Expr) : Lean.Expr :=
  if _ : words.size ≤ 1 then
    let w := if h0 : 0 < words.size then words[0] else
      Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit 32) (Lean.mkNatLit 0)
    Lean.mkApp (Lean.mkConst ``LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree.leaf) w
  else Id.run do
    let mut evens : Array Lean.Expr := #[]
    let mut odds : Array Lean.Expr := #[]
    for i in [0 : words.size] do
      if i % 2 == 0 then evens := evens.push words[i]! else odds := odds.push words[i]!
    return Lean.mkApp2 (Lean.mkConst ``LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree.node)
      (buildNttWTreeExprEK evens) (buildNttWTreeExprEK odds)

private meta partial def extractWordsFromNttTreeEK (t : Lean.Expr) : Array Lean.Expr :=
  let tc := t.cleanupAnnotations
  if tc.isAppOfArity ``LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree.leaf 1 then #[tc.getArg! 0]
  else if tc.isAppOfArity ``LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree.node 2 then
    let ev := extractWordsFromNttTreeEK (tc.getArg! 0)
    let od := extractWordsFromNttTreeEK (tc.getArg! 1)
    Id.run do
      let mut out : Array Lean.Expr := #[]
      for i in [0 : ev.size] do
        out := out.push ev[i]!
        if h : i < od.size then out := out.push od[i]
      return out
  else #[]

local elab "#derive_ntt_cached_ek" id:ident : command => do
  let atomDeclName ← Lean.Elab.Command.liftCoreM (Lean.Elab.realizeGlobalConstNoOverloadWithInfo id)
  let atomExpr := Lean.mkConst atomDeclName
  let bytesExpr := Lean.mkApp (Lean.mkConst ``AtomSep.ObjLink.CodeAtom.bytes) atomExpr
  let (n, treeE) ← Lean.Elab.Command.liftCoreM do
    Lean.withoutExporting do Lean.Meta.MetaM.run' do
      let mut cur ← Lean.Meta.whnf bytesExpr; let mut byteVals : Array Nat := #[]
      while cur.isAppOfArity ``List.cons 3 do
        let some b ← AtomSep.SymExecImpl.evalClosedBitVecNat? 8 (cur.getArg! 1) | throwError "derive_ntt_cached_ek: non-literal byte"
        byteVals := byteVals.push b.toNat; cur ← Lean.Meta.whnf (cur.getArg! 2)
      let n := byteVals.size; let nWords := n / 4
      let mut wLits : Array Lean.Expr := Array.mkEmpty nWords
      for k in [0 : nWords] do
        let wNat := byteVals[4 * k]! ||| (byteVals[4 * k + 1]! <<< 8) ||| (byteVals[4 * k + 2]! <<< 16) ||| (byteVals[4 * k + 3]! <<< 24)
        wLits := wLits.push (Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit 32) (Lean.mkNatLit wNat))
      return (n, buildNttWTreeExprEK wLits)
  let env ← Lean.getEnv; let curNs ← Lean.getCurrNamespace
  let userDeclName := (Lean.privateToUserName? atomDeclName).getD atomDeclName
  let baseFull := curNs ++ Lean.Name.mkSimple userDeclName.getString!
  let tNm := Lean.mkPrivateName env (baseFull.appendAfter "_fast_ntt_wtree")
  let cNm := Lean.mkPrivateName env (baseFull.appendAfter "_fast_ntt_wtree_ok")
  let lNm := Lean.mkPrivateName env (baseFull.appendAfter "_fast_ntt_len_symm")
  let aNm := Lean.mkPrivateName env (baseFull.appendAfter "_fast_ntt_align")
  Lean.Elab.Command.liftCoreM do
    Lean.withExporting (isExporting := false) do
      Lean.addDecl (.defnDecl (Lean.mkDefinitionValEx tNm [] (Lean.mkConst ``LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree) treeE (.regular 0) .safe [tNm]))
      Lean.enableRealizationsForConst tNm
      let tConst := Lean.mkConst tNm
      let chkTy := Lean.mkApp3 (Lean.mkConst ``Eq [Lean.Level.one]) (Lean.mkConst ``Bool)
        (Lean.mkApp3 (Lean.mkConst ``LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.checkWordTree) bytesExpr (Lean.mkNatLit 0) tConst) (Lean.mkConst ``Bool.true)
      let chkPrf := Lean.mkAppN (Lean.mkConst ``fastCheckNttWTreeEK_sound)
        #[tConst, bytesExpr, Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true)]
      Lean.addDecl (.thmDecl { name := cNm, levelParams := [], type := chkTy, value := chkPrf })
      Lean.enableRealizationsForConst cNm
      let lenExpr := Lean.mkApp2 (Lean.mkConst ``List.length [Lean.Level.zero]) (Lean.mkApp (Lean.mkConst ``BitVec) (Lean.mkNatLit 8)) bytesExpr
      let lenSymmTy := Lean.mkApp3 (Lean.mkConst ``Eq [Lean.Level.one]) (Lean.mkConst ``Nat) (Lean.mkNatLit n) lenExpr
      let hLenFwd := Lean.mkAppN (Lean.mkConst ``fast_len_eq_ek) #[bytesExpr, Lean.mkNatLit n, Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Nat) (Lean.mkNatLit n)]
      let lenSymmPrf := Lean.mkAppN (Lean.mkConst ``Eq.symm [Lean.Level.one]) #[Lean.mkConst ``Nat, lenExpr, Lean.mkNatLit n, hLenFwd]
      Lean.addDecl (.thmDecl { name := lNm, levelParams := [], type := lenSymmTy, value := lenSymmPrf })
      Lean.enableRealizationsForConst lNm
      let alignTy ← Lean.Meta.MetaM.run' do
        Lean.Meta.mkEq (← Lean.Meta.mkAppM ``HMod.hMod #[← Lean.Meta.mkAppM ``Nat.max #[Lean.mkApp (Lean.mkConst ``AtomSep.ObjLink.CodeAtom.align) atomExpr, Lean.mkNatLit 4], Lean.mkNatLit 4]) (Lean.mkNatLit 0)
      Lean.addDecl (.thmDecl { name := aNm, levelParams := [], type := alignTy, value := Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Nat) (Lean.mkNatLit 0) })
      Lean.enableRealizationsForConst aNm

private noncomputable def checkSlices (xs : List (BitVec 8)) (pos : Nat) :
    List (Nat × List (BitVec 8)) → Bool
  | [] => true
  | (start, target) :: rest =>
    if start < pos then false
    else
      let xs' := AtomSep.Process.fastDropBytes (start - pos) xs
      match AtomSep.Process.fastMatchBytes target xs' with
      | none => false
      | some rem => checkSlices rem (start + AtomSep.Process.fastLenBytes target) rest

private def SlicesMatch (orig : List (BitVec 8)) : List (Nat × List (BitVec 8)) → Prop
  | [] => True
  | (start, target) :: rest =>
    target = (orig.drop start).take target.length ∧ SlicesMatch orig rest

private theorem checkSlices_sound :
    ∀ (slices : List (Nat × List (BitVec 8))) (orig xs : List (BitVec 8)) (pos : Nat),
      xs = orig.drop pos →
      checkSlices xs pos slices = true →
      SlicesMatch orig slices
  | [], _, _, _, _, _ => trivial
  | (start, target) :: rest, orig, xs, pos, hxs, hchk => by
    unfold checkSlices at hchk
    by_cases hlt : start < pos
    · simp [hlt] at hchk
    · simp only [hlt, ↓reduceIte] at hchk
      cases hm : AtomSep.Process.fastMatchBytes target (AtomSep.Process.fastDropBytes (start - pos) xs) with
      | none => rw [hm] at hchk; cases hchk
      | some rem =>
        rw [hm] at hchk
        have hdrop : orig.drop start = target ++ rem := by
          have h1 := AtomSep.Process.fastMatchBytes_sound target hm
          rw [AtomSep.Process.fastDropBytes_eq_drop, hxs, List.drop_drop] at h1
          have hadd : pos + (start - pos) = start := by omega
          rw [hadd] at h1
          exact h1
        have hrem : rem = orig.drop (start + AtomSep.Process.fastLenBytes target) := by
          rw [AtomSep.Process.fastLenBytes_eq_length, ← List.drop_drop, hdrop, List.drop_left]
        exact ⟨by rw [hdrop, List.take_left],
          checkSlices_sound rest orig rem (start + AtomSep.Process.fastLenBytes target) hrem hchk⟩

private theorem slice_eq_of_len {orig target : List (BitVec 8)} {start len : Nat}
    (hm : target = (orig.drop start).take target.length)
    (hl : AtomSep.Process.fastLenBytes target = len := by rfl) :
    target = (orig.drop start).take len := by
  rw [AtomSep.Process.fastLenBytes_eq_length] at hl
  exact hl ▸ hm

private def e10SubAtom : CodeAtom := subAtom 208
  (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x5b4 0x314)
private def e11SubAtom : CodeAtom := subAtom 209
  (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x974 0x320)
private def e12SubAtom : CodeAtom := subAtom 210
  (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0xd4c 0x334)
private def e13SubAtom : CodeAtom := subAtom 211
  (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x10fc 0x32c)
private def e14SubAtom : CodeAtom := subAtom 212
  (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x14d4 0x338)
private def e15SubAtom : CodeAtom := subAtom 213
  (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x18a8 0x340)
private def e16SubAtom : CodeAtom := subAtom 214
  (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x25e0 0x324)
private def e17SubAtom : CodeAtom := subAtom 215
  (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x2a74 0x304)

#derive_wtree_norel_ek e10SubAtom
#derive_wtree_norel_ek e11SubAtom
#derive_wtree_norel_ek e12SubAtom
#derive_wtree_norel_ek e13SubAtom
#derive_wtree_norel_ek e14SubAtom
#derive_wtree_norel_ek e15SubAtom
#derive_wtree_norel_ek e16SubAtom
#derive_wtree_norel_ek e17SubAtom
#derive_ntt_cached_ek e10SubAtom
#derive_ntt_cached_ek e11SubAtom
#derive_ntt_cached_ek e12SubAtom
#derive_ntt_cached_ek e13SubAtom
#derive_ntt_cached_ek e14SubAtom
#derive_ntt_cached_ek e15SubAtom
#derive_ntt_cached_ek e16SubAtom
#derive_ntt_cached_ek e17SubAtom

set_option maxRecDepth 8000 in
private theorem e1_all_slices : SlicesMatch encapsulate1SerializedAtom.bytes
    [(0x5b4, e10SubAtom.bytes), (0x974, e11SubAtom.bytes), (0xd4c, e12SubAtom.bytes),
     (0x10fc, e13SubAtom.bytes), (0x14d4, e14SubAtom.bytes), (0x18a8, e15SubAtom.bytes),
     (0x25e0, e16SubAtom.bytes), (0x2a74, e17SubAtom.bytes)] :=
  checkSlices_sound _ encapsulate1SerializedAtom.bytes encapsulate1SerializedAtom.bytes 0 (List.drop_zero.symm) rfl

private theorem e1_norel_all :
    encapsulate1SerializedAtom.relocs.all (fun r =>
      decide ((r.offset < 0x5b4 ∨ 0x5b4 + 0x314 ≤ r.offset) ∧
              (r.offset < 0x974 ∨ 0x974 + 0x320 ≤ r.offset) ∧
              (r.offset < 0xd4c ∨ 0xd4c + 0x334 ≤ r.offset) ∧
              (r.offset < 0x10fc ∨ 0x10fc + 0x32c ≤ r.offset) ∧
              (r.offset < 0x14d4 ∨ 0x14d4 + 0x338 ≤ r.offset) ∧
              (r.offset < 0x18a8 ∨ 0x18a8 + 0x340 ≤ r.offset) ∧
              (r.offset < 0x25e0 ∨ 0x25e0 + 0x324 ≤ r.offset) ∧
              (r.offset < 0x2a74 ∨ 0x2a74 + 0x304 ≤ r.offset))) = true := by
  decide

private theorem e1_norel_of_all {start len : Nat}
    (himp : ∀ o : Nat,
      ((o < 0x5b4 ∨ 0x5b4 + 0x314 ≤ o) ∧ (o < 0x974 ∨ 0x974 + 0x320 ≤ o) ∧
       (o < 0xd4c ∨ 0xd4c + 0x334 ≤ o) ∧ (o < 0x10fc ∨ 0x10fc + 0x32c ≤ o) ∧
       (o < 0x14d4 ∨ 0x14d4 + 0x338 ≤ o) ∧ (o < 0x18a8 ∨ 0x18a8 + 0x340 ≤ o) ∧
       (o < 0x25e0 ∨ 0x25e0 + 0x324 ≤ o) ∧ (o < 0x2a74 ∨ 0x2a74 + 0x304 ≤ o)) →
      o < start ∨ start + len ≤ o) :
    encapsulate1SerializedAtom.relocs.all (fun r => decide (r.offset < start ∨ start + len ≤ r.offset)) = true := by
  have hall := List.all_eq_true.mp e1_norel_all
  rw [List.all_eq_true]
  intro r hr
  exact decide_eq_true (himp r.offset (of_decide_eq_true (hall r hr)))

private meta partial def findCodeAtomNamesEK (e : Lean.Expr) (acc : Array Lean.Name) : Array Lean.Name :=
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``AtomSep.sepConj 2 then findCodeAtomNamesEK (ec.getArg! 1) (findCodeAtomNamesEK (ec.getArg! 0) acc)
  else if ec.isAppOfArity ``AtomSep.ObjLink.CodeAtomLoaded 2 then
    match (ec.getArg! 0).cleanupAnnotations.constName? with | some nm => acc.push nm | none => acc
  else acc

private meta def findCachedNttFactsEK? (mvarId : Lean.MVarId) :
    Lean.MetaM (Option LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step.CachedAtomFacts) :=
  mvarId.withContext do
    let goalTy := (← Lean.instantiateMVars (← mvarId.getType)).cleanupAnnotations
    unless goalTy.isAppOfArity ``AtomSep.Reaches 4 do return none
    let env ← Lean.getEnv; let curNs ← Lean.getCurrNamespace
    for atomDeclName in findCodeAtomNamesEK (goalTy.getArg! 2) #[] do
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
          let wordLits := extractWordsFromNttTreeEK ti.value
          return some {
            atomExpr := atomExpr
            bytesExpr := bytesExpr
            atomLen := wordLits.size * 4
            hAtomLenSymm := Lean.mkConst lNm
            hAlignAtom := Lean.mkConst aNm
            wordTree? := some (Lean.mkConst tNm, Lean.mkConst cNm, wordLits)
          }
    return none

private meta def atStopOffEK (goal : Lean.MVarId) (stopOff : Nat) : Lean.MetaM Bool :=
  goal.withContext do
    let gTy := (← Lean.instantiateMVars (← goal.getType)).cleanupAnnotations
    if gTy.isAppOfArity ``AtomSep.Reaches 4 then
      if let some (_, _, curOff, _) ← AtomSep.SymExecImpl.parseAtomPc? (gTy.getArg! 1) then return curOff == stopOff
    return false

private meta def regToExprEK : Arm64.Reg → Lean.Expr
  | .gpr r => Lean.mkApp (Lean.mkConst ``Arm64.Reg.gpr) (Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit 5) (Lean.mkNatLit r.toNat))
  | .sp => Lean.mkConst ``Arm64.Reg.sp
  | .xzr => Lean.mkConst ``Arm64.Reg.xzr

private meta def instrToExprEK? (inst : Arm64.Instr) : Option Lean.Expr :=
  let bE := fun (b : Bool) => if b then Lean.mkConst ``Bool.true else Lean.mkConst ``Bool.false
  let bv := fun (w n : Nat) => Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit w) (Lean.mkNatLit n)
  let am := fun (base : Arm64.Reg) (imm : BitVec 64) => Lean.mkApp2 (Lean.mkConst ``Arm64.AddrMode.Offset) (regToExprEK base) (bv 64 imm.toNat)
  let qSz := Lean.mkConst ``Arm64.SimdMemSize.Q128
  match inst with
  | .simdThreeSame q u sz rm op rn rd => some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.simdThreeSame) #[bE q, bE u, bv 2 sz.toNat, bv 5 rm.toNat, bv 5 op.toNat, bv 5 rn.toNat, bv 5 rd.toNat])
  | .simdImmShift q u immh immb opc rn rd => some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.simdImmShift) #[bE q, bE u, bv 4 immh.toNat, bv 3 immb.toNat, bv 5 opc.toNat, bv 5 rn.toNat, bv 5 rd.toNat])
  | .simdInsDup q op imm5 imm4 rn rd => some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.simdInsDup) #[bE q, bE op, bv 5 imm5.toNat, bv 4 imm4.toNat, bv 5 rn.toNat, bv 5 rd.toNat])
  | .ldrSimd .Q128 vt (.Offset base imm) => some (Lean.mkApp3 (Lean.mkConst ``Arm64.Instr.ldrSimd) qSz (bv 5 vt.toNat) (am base imm))
  | .strSimd .Q128 vt (.Offset base imm) => some (Lean.mkApp3 (Lean.mkConst ``Arm64.Instr.strSimd) qSz (bv 5 vt.toNat) (am base imm))
  | .ldpSimd .Q128 vt1 vt2 (.Offset base imm) => some (Lean.mkApp4 (Lean.mkConst ``Arm64.Instr.ldpSimd) qSz (bv 5 vt1.toNat) (bv 5 vt2.toNat) (am base imm))
  | .stpSimd .Q128 vt1 vt2 (.Offset base imm) => some (Lean.mkApp4 (Lean.mkConst ``Arm64.Instr.stpSimd) qSz (bv 5 vt1.toNat) (bv 5 vt2.toNat) (am base imm))
  | .moveWide .W32 .MOVZ rd imm16 hw => some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.moveWide) #[Lean.mkConst ``Arm64.RegWidth.W32, Lean.mkConst ``Arm64.MoveWideOp.MOVZ, regToExprEK rd, bv 16 imm16.toNat, Lean.mkNatLit hw])
  | .logicalShift .W64 .ORR rd rn rm .LSL amt => some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.logicalShift) #[Lean.mkConst ``Arm64.RegWidth.W64, Lean.mkConst ``Arm64.LogicalOp.ORR, regToExprEK rd, regToExprEK rn, regToExprEK rm, Lean.mkConst ``Arm64.ShiftType.LSL, Lean.mkNatLit amt])
  | .addSubImm .W64 .ADD rd rn imm12 sh => some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.addSubImm) #[Lean.mkConst ``Arm64.RegWidth.W64, Lean.mkConst ``Arm64.AddSubOp.ADD, regToExprEK rd, regToExprEK rn, bv 12 imm12.toNat, bE sh])
  | .addSubImm .W64 .SUBS .xzr rn imm12 sh => some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.addSubImm) #[Lean.mkConst ``Arm64.RegWidth.W64, Lean.mkConst ``Arm64.AddSubOp.SUBS, Lean.mkConst ``Arm64.Reg.xzr, regToExprEK rn, bv 12 imm12.toNat, bE sh])
  | .addSubShift .W64 .ADD rd rn rm .LSL amt => some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.addSubShift) #[Lean.mkConst ``Arm64.RegWidth.W64, Lean.mkConst ``Arm64.AddSubOp.ADD, regToExprEK rd, regToExprEK rn, regToExprEK rm, Lean.mkConst ``Arm64.ShiftType.LSL, Lean.mkNatLit amt])
  | _ => none

private meta def buildCachedFastNttEK? (mvarId : Lean.MVarId) :
    Lean.MetaM (Option LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step.FastNttAtomFacts) :=
  mvarId.withContext do
    let some base ← findCachedNttFactsEK? mvarId | return none
    let some (treeE, hChk, wordLits) := base.wordTree? | return none
    let mut decoded : Array (Option (Arm64.Instr × Lean.Expr × Lean.Expr)) := Array.mkEmpty wordLits.size
    for wLit in wordLits do
      let some wBv ← AtomSep.SymExecImpl.evalClosedBitVecNat? 32 wLit | return none
      match Arm64.decode wBv >>= fun i => (instrToExprEK? i).map (i, ·) with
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

private meta def evalNatEK? (e : Lean.Expr) : Option Nat :=
  let ec := e.cleanupAnnotations
  match ec with
  | .lit (.natVal n) => some n
  | _ =>
    if ec.isAppOfArity ``OfNat.ofNat 3 then
      match (ec.getArg! 1).cleanupAnnotations with
      | .lit (.natVal n) => some n
      | _ => none
    else none

private meta def evalBv32EK? (e : Lean.Expr) : Option Nat :=
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``BitVec.ofNat 2 then
    if evalNatEK? (ec.getArg! 0) == some 32 then evalNatEK? (ec.getArg! 1) else none
  else if ec.isAppOfArity ``OfNat.ofNat 3 then evalNatEK? (ec.getArg! 1)
  else none

private meta def rewriteDecodeFastCoreEK? (e : Lean.Expr) : Lean.MetaM (Option Lean.Expr) := do
  let fn := e.getAppFn
  if let some nm := fn.constName? then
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
  if e.isAppOfArity ``id 2 then
    let ty := (e.getArg! 0).cleanupAnnotations
    if let some (_, lhs, rhs) := ty.eq? then
      let lhsC := lhs.cleanupAnnotations
      if lhsC.isAppOfArity ``Arm64.decode 1 then
        let wArg := lhsC.getArg! 0
        if let some wNat := evalBv32EK? wArg then
          let rhsC := rhs.cleanupAnnotations
          if rhsC.isAppOfArity ``Option.some 2 then
            let instExpr := rhsC.getArg! 1
            let nLit := Lean.mkRawNatLit wNat
            let optNat := Lean.mkApp (Lean.mkConst ``Option [Lean.Level.zero]) (Lean.mkConst ``Nat)
            let someN := Lean.mkApp2 (Lean.mkConst ``Option.some [Lean.Level.zero]) (Lean.mkConst ``Nat) nLit
            let encCall := Lean.mkApp (Lean.mkConst ``AtomSep.FastDecode.encodeFastNat) instExpr
            if ← Lean.Meta.isDefEq encCall someN then
              let hEnc ← Lean.Meta.mkExpectedTypeHint
                (Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) optNat someN)
                (← Lean.Meta.mkEq encCall someN)
              return some (Lean.mkApp3 (Lean.mkConst ``AtomSep.FastDecode.decode_of_encodeFastNat) instExpr nLit hEnc)
            if let some prf ← LibsignalBinary.Proofs.Crypto.MlKem.SimdStep.mkFastDecodeProofCore?
                wNat.toUInt32 wArg instExpr then
              return some prf
            let wU32 := wNat.toUInt32
            let mkBv32 (v : UInt32) : Lean.Expr :=
              Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkRawNatLit 32) (Lean.mkRawNatLit v.toNat)
            if (wU32 &&& 0x3f800000) == 0x3d800000 then
              return some (Lean.mkAppN (Lean.mkConst ``AutoKyberKeccakEngine.keccak_decode_simdLdstUnsigned_eq)
                #[wArg, instExpr, ← Lean.Meta.mkEqRefl (mkBv32 0x3d800000), ← Lean.Meta.mkEqRefl rhs])
            else if (wU32 &&& 0x9f800400) == 0x0f000400 then
              return some (Lean.mkAppN (Lean.mkConst ``AutoKyberKeccakEngine.keccak_decode_simdImmShift_eq)
                #[wArg, instExpr, ← Lean.Meta.mkEqRefl (mkBv32 0x0f000400), ← Lean.Meta.mkEqRefl rhs])
            else if (wU32 &&& 0x9f200400) == 0x0e200400 then
              return some (Lean.mkAppN (Lean.mkConst ``AutoKyberKeccakEngine.keccak_decode_simdThreeSame_eq)
                #[wArg, instExpr, ← Lean.Meta.mkEqRefl (mkBv32 0x0e200400), ← Lean.Meta.mkEqRefl rhs])
  return none

private meta partial def rewriteProofEK (e : Lean.Expr) :
    Lean.MonadCacheT Lean.ExprStructEq Lean.Expr Lean.MetaM Lean.Expr :=
  Lean.checkCache (⟨e⟩ : Lean.ExprStructEq) fun _ => do
    if let some prf ← rewriteDecodeFastCoreEK? e then return prf
    if e.isAppOfArity ``of_decide_eq_true 3 then
      let p := (e.getArg! 0).cleanupAnnotations
      if p.isAppOfArity ``LE.le 4 && (p.getArg! 0).cleanupAnnotations.isConstOf ``Nat then
        let a := p.getArg! 2; let b := p.getArg! 3
        if !a.hasLooseBVars && !b.hasLooseBVars then
          return Lean.mkApp3 (Lean.mkConst ``Nat.le_of_ble_eq_true) a b
            (Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true))
    match e with
    | .app f a => return e.updateApp! (← rewriteProofEK f) (← rewriteProofEK a)
    | .lam _ t b _ => return e.updateLambdaE! t (← rewriteProofEK b)
    | .letE _ t v b _ => return e.updateLetE! t (← rewriteProofEK v) (← rewriteProofEK b)
    | .mdata _ b => return e.updateMData! (← rewriteProofEK b)
    | _ => return e

private meta def isHwHelperEK (n : Lean.Name) : Bool :=
  n == ``KyberSampleKeccak0a.hwRot ||
  n == ``KyberSampleKeccak0a.hwRot1 ||
  n == ``KyberSampleKeccak0a.hwC0 ||
  n == ``KyberSampleKeccak0a.hwC1 ||
  n == ``KyberSampleKeccak0a.hwC2 ||
  n == ``KyberSampleKeccak0a.hwC3 ||
  n == ``KyberSampleKeccak0a.hwC4

private meta def extractDualRoundEK? (e : Lean.Expr) : Option (Lean.Expr × Lean.Expr × Lean.Expr × Nat) :=
  let eC := e.cleanupAnnotations
  if eC.isAppOfArity ``dualLane 3 then
    let r0 := (eC.getArg! 0).cleanupAnnotations
    let r1 := (eC.getArg! 1).cleanupAnnotations
    if r0.isAppOfArity ``keccakF1600Round 2 && r1.isAppOfArity ``keccakF1600Round 2 then
      match evalNatEK? (eC.getArg! 2) with
      | some k => some (r0.getArg! 0, r1.getArg! 0, r0.getArg! 1, k)
      | none => none
    else none
  else none

local elab "close_hw_keccak_lane_ek" : tactic => Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  let tgt ← Lean.instantiateMVars (← g.getType)
  let some (_, lhs, rhs) := tgt.cleanupAnnotations.eq?
    | Lean.Elab.Tactic.evalTactic (← `(tactic| close_keccak_lane_z)); return
  let (info?, flipped) :=
    match extractDualRoundEK? rhs with
    | some info => (some info, false)
    | none =>
      match extractDualRoundEK? lhs with
      | some info => (some info, true)
      | none => (none, false)
  if let some (s0, s1, rc, k) := info? then
    let hwNm := Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkStr
      `LibsignalBinary "Proofs") "Crypto") "MlKem") "KyberSampleKeccak0a") s!"hwRoundLane_{k}"
    let prf0 := Lean.mkApp3 (Lean.mkConst hwNm) s0 s1 rc
    let prfTy ← Lean.Meta.inferType prf0
    if let some (_, thmLhs, _) := prfTy.cleanupAnnotations.eq? then
      let hwSide := if flipped then rhs else lhs
      let hwSideZ ← Lean.Meta.zetaReduce hwSide
      let thmLhsE ← Lean.Meta.deltaExpand thmLhs isHwHelperEK
      if ← Lean.Meta.withTransparency .reducible (Lean.Meta.isDefEq hwSideZ thmLhsE) then
        let prf ← if flipped then Lean.Meta.mkEqSymm prf0 else pure prf0
        g.assign prf
        return
  Lean.Elab.Tactic.evalTactic (← `(tactic| close_keccak_lane_z))

local syntax (name := ekFastNttTac) "fast_ntt768_to_ek " num : tactic

@[local tactic ekFastNttTac]
private meta def elabEkFastNtt : Lean.Elab.Tactic.Tactic
  | `(tactic| fast_ntt768_to_ek $offStx:num) => Lean.Elab.Tactic.withMainContext do
    let g ← Lean.Elab.Tactic.getMainGoal
    let stopOff := offStx.getNat
    let gOut ← AtomSep.SymExecImpl.withStepperRecDepth <| AtomSep.SymExecImpl.withDeepSliceMode do
      let mut curGoal ← AtomSep.SymExecImpl.normGoalRegsInPlace g (etaBareFVar := false)
      let initBaseExpr ← curGoal.withContext do
        let goalTy := (← Lean.instantiateMVars (← curGoal.getType)).cleanupAnnotations
        let some (initPl, initAtomId, _, _) ← AtomSep.SymExecImpl.parseAtomPc? (goalTy.getArg! 1)
          | throwError "fast_ntt768_to_ek: bad PC"
        Pure.pure (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.LinkPlacement.atomAddr) initPl initAtomId)
      let dCache ← IO.mkRef ({} : Lean.ExprMap Lean.Expr)
      let some c ← buildCachedFastNttEK? curGoal
        | throwError "fast_ntt768_to_ek: no cached atom facts"
      let bv64Ty := AtomSep.SymExecImpl.bv64Type
      let (gPk0, pkInit) ← LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step.packBalGoalRest? curGoal
      curGoal := gPk0
      let mut isPacked := pkInit
      for _ in [0 : 64] do
        if (← atStopOffEK curGoal stopOff) then break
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
            if (← atStopOffEK subGoal stopOff) then hit := true; break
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
                else Lean.restoreState sv
              catch _ => Lean.restoreState sv
            if !steppedFast then
              if pk then
                subGoal ← LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step.unpackBalGoalRest? subGoal
                pk := false
              subGoal ← LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step.stepSingleNtt768Instr subGoal (some c.base)
            steps := steps + 1
          if (← atStopOffEK subGoal stopOff) then hit := true
          let (pcEnd, PEnd) ← subGoal.withContext do
            let endTy := (← Lean.instantiateMVars (← subGoal.getType)).cleanupAnnotations
            let (pcE, pE) := (endTy.getArg! 1, endTy.getArg! 2)
            unless (← Lean.Meta.isDefEq mPcNext pcE) && (← Lean.Meta.isDefEq mPNext pE) do
              throwError "fast_ntt768_to_ek: chunk unify failed"
            subGoal.assign (Lean.mkApp3 (Lean.mkConst ``AtomSep.Reaches.refl) onExit pcE pE)
            Pure.pure (← Lean.instantiateMVars pcE, ← Lean.instantiateMVars pE)
          let chunkPrf ← (rewriteProofEK (← Lean.instantiateMVars mChunk)).run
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

local elab "fast_keccak_inlined_loop" ppSpace subAtomId:ident ppSpace hSlice:term:max
    ppSpace regsId:ident ppSpace entryStackId:ident ppSpace exitStackId:ident
    ppSpace startNum:num ppSpace bodyEndNum:num ppSpace loopLenNum:num : tactic =>
  Lean.Elab.Tactic.withMainContext do
    let rb0Id := Lean.mkIdent `rb0
    let rbSId := Lean.mkIdent `rbS
    let spId := Lean.mkIdent `sp
    let pl0Id := Lean.mkIdent `pl0
    let s0Id := Lean.mkIdent `s0
    let s1Id := Lean.mkIdent `s1
    let hNextId := Lean.mkIdent `hNext
    Lean.Elab.Tactic.evalTactic (← `(tactic| (
      refine step_keccak24_inlined_loop $subAtomId (start := $startNum) (bodyEnd := $bodyEndNum) (loopLen := $loopLenNum)
        (fun rbI off a0 a1 => $regsId $rb0Id rbI $spId (($pl0Id).atomAddr keccakRcAtom.id) off a0 a1)
        (fun a0 a1 => $entryStackId $spId a0 a1)
        (fun a0 a1 => $exitStackId $spId a0 a1)
        (LibsignalBinary.Proofs.Crypto.MlKem.AutoMlKemEngine.codeAtomLoaded_subslice_any
          (sub := $subAtomId) (start := $startNum) (len := $loopLenNum)
          (slice_eq_of_len $hSlice) rfl rfl (by decide) (by decide) (by decide)
          (by have h : 31732 ≤ encapsulate1SerializedAtom.bytes.length :=
                LibsignalBinary.Proofs.Crypto.MlKem.Encaps1DotProdBase.ser_bytes_len_ge; omega) (e1_norel_of_all (fun _ h => by omega)))
        (by rw [BitVec.add_assoc]; rfl)
        (fun plSub r hr rbI a0 a1 R' hcont => ?_)
        (fun plSub r hr rbS' a0' a1' R' hRec => ?_)
        (fun plSub rbS' a0' a1' R' hDone => ?_)
        $rbSId $s0Id $s1Id $hNextId
      · refine step_with_keccakRc hr ?_
        unfold $entryStackId
        keccak_open_scratches
        unfold $regsId
        generalize hrc : keccakRoundConstants.getD r 0#64 = rc
        fast_ntt768_to_ek $bodyEndNum
        keccak_match_state $exitStackId (fun rbS' =>
          CodeAtomLoaded $subAtomId plSub ∗
            RODataAtomLoaded keccakRcAtom $pl0Id ∗
            regsOwn ({ $regsId $rb0Id rbS' $spId (($pl0Id).atomAddr keccakRcAtom.id)
              (BitVec.ofNat 64 (8 * r) + 8#64)
              (keccakF1600Round a0 rc) (keccakF1600Round a1 rc) with
              pstate := subPState (BitVec.ofNat 64 (8 * r) + 8#64) 0xc0#64 }) ∗
            $exitStackId $spId (keccakF1600Round a0 rc) (keccakF1600Round a1 rc) ∗ R')
        · dsimp only [$regsId:term]
          keccak_auto_close_regs
          all_goals close_hw_keccak_lane_ek
        rotate_right 1
        · subst hrc; exact hcont _
        all_goals close_hw_keccak_lane_ek
      · unfold $regsId
        sym_branch hbr
        · rw [BitVec.add_zero]
          refine Reaches.mono_pre ?_ hRec
          exact keccak_branch_back
            (by dsimp only [$regsId:term]; rw [bv64_eight_mul_succ])
            (by try unfold $exitStackId
                try unfold $entryStackId
                keccak_exit_to_entry)
        · rw [bne_0xc0_true_of_lt (by omega)] at hbr; cases hbr
      · unfold $regsId
        sym_branch hbr
        refine Reaches.mono_pre ?_ hDone
        exact keccak_branch_exit
          (by dsimp only [$regsId:term]; rw [bv64_8_mul_23_add_8]))))

/-! ### Loop `e10` (`0x5b4`, len `0x314`) -/

@[expose] def e10Regs (rb0 rbS : MachineRegs) (sp rcBase off : BitVec 64)
    (s0 s1 : KeccakState) : MachineRegs :=
  { rb0 with
    sp := sp, x19 := rcBase, x8 := off, x9 := rbS.x9, pstate := rbS.pstate
    simd := SimdRegs.mk
      (dualLane s0 s1 0) rbS.simd.v1 rbS.simd.v2 rbS.simd.v3
      rbS.simd.v4 (dualLane s0 s1 17) rbS.simd.v6 (dualLane s0 s1 19)
      (dualLane s0 s1 3) rbS.simd.v9 (dualLane s0 s1 18) (dualLane s0 s1 11)
      (dualLane s0 s1 13) (dualLane s0 s1 14) rbS.simd.v14 (dualLane s0 s1 10)
      rbS.simd.v16 (dualLane s0 s1 23) (dualLane s0 s1 24) (dualLane s0 s1 5)
      (dualLane s0 s1 22) rbS.simd.v21 rbS.simd.v22 (dualLane s0 s1 6)
      (dualLane s0 s1 21) (dualLane s0 s1 20) (dualLane s0 s1 12) (dualLane s0 s1 16)
      (dualLane s0 s1 1) (dualLane s0 s1 2) (dualLane s0 s1 15) rbS.simd.v31 }

@[expose] def e10EntryStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  scratchSlot (sp + 0x5e0#64) ∗ ptsTo (sp + 0x600#64) .full (leBytes128 (dualLane s0 s1 7)) ∗
  scratchSlot (sp + 0x610#64) ∗ ptsTo (sp + 0x6f0#64) .full (leBytes128 (dualLane s0 s1 8)) ∗
  ptsTo (sp + 0x710#64) .full (leBytes128 (dualLane s0 s1 9)) ∗
  ptsTo (sp + 0x750#64) .full (leBytes128 (dualLane s0 s1 4)) ∗ scratchSlot (sp + 0x770#64) ∗
  scratchSlot (sp + 0x870#64) ∗ scratchSlot (sp + 0x890#64) ∗ scratchSlot (sp + 0x8a0#64)

@[expose] def e10ExitStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  scratchSlot (sp + 0x5e0#64) ∗ ptsTo (sp + 0x600#64) .full (leBytes128 (dualLane s0 s1 7)) ∗
  scratchSlot (sp + 0x610#64) ∗ ptsTo (sp + 0x6f0#64) .full (leBytes128 (dualLane s0 s1 8)) ∗
  ptsTo (sp + 0x710#64) .full (leBytes128 (dualLane s0 s1 9)) ∗
  ptsTo (sp + 0x750#64) .full (leBytes128 (dualLane s0 s1 4)) ∗ scratchSlot (sp + 0x770#64) ∗
  scratchSlot (sp + 0x870#64) ∗ scratchSlot (sp + 0x890#64) ∗ scratchSlot (sp + 0x8a0#64)

set_option maxHeartbeats 400000 in
theorem step_e10_loop {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp : BitVec 64} (s0 s1 : KeccakState)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (pl0.atomAddr encapsulate1SerializedAtom.id + 0x8c8#64)
        (CodeAtomLoaded encapsulate1SerializedAtom pl0 ∗
          RODataAtomLoaded keccakRcAtom pl0 ∗
          regsOwn (e10Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
            0xc0#64 (keccakF1600 s0) (keccakF1600 s1)) ∗
          e10ExitStack sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (pl0.atomAddr encapsulate1SerializedAtom.id + 0x5b4#64)
      (CodeAtomLoaded encapsulate1SerializedAtom pl0 ∗
        RODataAtomLoaded keccakRcAtom pl0 ∗
        regsOwn (e10Regs rb0 rbS sp (pl0.atomAddr keccakRcAtom.id) 0#64 s0 s1) ∗
        e10EntryStack sp s0 s1 ∗ R) post := by
  fast_keccak_inlined_loop e10SubAtom e1_all_slices.1 e10Regs e10EntryStack e10ExitStack 0x5b4 0x310 0x314

/-! ### Loop `e11` (`0x974`, len `0x320`) -/

@[expose] def e11Regs (rb0 rbS : MachineRegs) (sp rcBase off : BitVec 64)
    (s0 s1 : KeccakState) : MachineRegs :=
  { rb0 with
    sp := sp, x19 := rcBase, x8 := off, x9 := rbS.x9, pstate := rbS.pstate
    simd := SimdRegs.mk
      rbS.simd.v0 (dualLane s0 s1 1) rbS.simd.v2 (dualLane s0 s1 2)
      (dualLane s0 s1 18) rbS.simd.v5 (dualLane s0 s1 19) (dualLane s0 s1 15)
      (dualLane s0 s1 3) rbS.simd.v9 (dualLane s0 s1 14) (dualLane s0 s1 12)
      (dualLane s0 s1 16) (dualLane s0 s1 7) (dualLane s0 s1 10) (dualLane s0 s1 9)
      (dualLane s0 s1 6) (dualLane s0 s1 0) (dualLane s0 s1 5) (dualLane s0 s1 23)
      (dualLane s0 s1 24) rbS.simd.v21 rbS.simd.v22 rbS.simd.v23
      (dualLane s0 s1 20) (dualLane s0 s1 17) (dualLane s0 s1 11) (dualLane s0 s1 21)
      (dualLane s0 s1 8) rbS.simd.v29 (dualLane s0 s1 13) (dualLane s0 s1 22) }

@[expose] def e11EntryStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  scratchSlot (sp + 0x510#64) ∗ scratchSlot (sp + 0x520#64) ∗ scratchSlot (sp + 0x590#64) ∗
  scratchSlot (sp + 0x5a0#64) ∗ scratchSlot (sp + 0x5b0#64) ∗ scratchSlot (sp + 0x5c0#64) ∗
  scratchSlot (sp + 0x5d0#64) ∗ ptsTo (sp + 0x6d0#64) .full (leBytes128 (dualLane s0 s1 4)) ∗
  scratchSlot (sp + 0x880#64) ∗ scratchSlot (sp + 0x8a0#64)

@[expose] def e11ExitStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x510#64) .full (leBytes128 (dualLane s0 s1 1)) ∗
  ptsTo (sp + 0x520#64) .full (leBytes128 (dualLane s0 s1 6)) ∗ scratchSlot (sp + 0x590#64) ∗
  scratchSlot (sp + 0x5a0#64) ∗ scratchSlot (sp + 0x5b0#64) ∗ scratchSlot (sp + 0x5c0#64) ∗
  scratchSlot (sp + 0x5d0#64) ∗ ptsTo (sp + 0x6d0#64) .full (leBytes128 (dualLane s0 s1 4)) ∗
  ptsTo (sp + 0x880#64) .full (leBytes128 (dualLane s0 s1 2)) ∗ scratchSlot (sp + 0x8a0#64)

set_option maxHeartbeats 400000 in
theorem step_e11_loop {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp : BitVec 64} (s0 s1 : KeccakState)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (pl0.atomAddr encapsulate1SerializedAtom.id + 0xc94#64)
        (CodeAtomLoaded encapsulate1SerializedAtom pl0 ∗
          RODataAtomLoaded keccakRcAtom pl0 ∗
          regsOwn (e11Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
            0xc0#64 (keccakF1600 s0) (keccakF1600 s1)) ∗
          e11ExitStack sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (pl0.atomAddr encapsulate1SerializedAtom.id + 0x974#64)
      (CodeAtomLoaded encapsulate1SerializedAtom pl0 ∗
        RODataAtomLoaded keccakRcAtom pl0 ∗
        regsOwn (e11Regs rb0 rbS sp (pl0.atomAddr keccakRcAtom.id) 0#64 s0 s1) ∗
        e11EntryStack sp s0 s1 ∗ R) post := by
  fast_keccak_inlined_loop e11SubAtom e1_all_slices.2.1 e11Regs e11EntryStack e11ExitStack 0x974 0x31c 0x320

/-! ### Loop `e12` (`0xd4c`, len `0x334`) -/

@[expose] def e12Regs (rb0 rbS : MachineRegs) (sp rcBase off : BitVec 64)
    (s0 s1 : KeccakState) : MachineRegs :=
  { rb0 with
    sp := sp, x19 := rcBase, x8 := off, x9 := rbS.x9, pstate := rbS.pstate
    simd := SimdRegs.mk
      rbS.simd.v0 rbS.simd.v1 (dualLane s0 s1 1) (dualLane s0 s1 2)
      rbS.simd.v4 rbS.simd.v5 (dualLane s0 s1 0) rbS.simd.v7
      (dualLane s0 s1 10) (dualLane s0 s1 18) (dualLane s0 s1 13) (dualLane s0 s1 6)
      (dualLane s0 s1 14) (dualLane s0 s1 11) rbS.simd.v14 (dualLane s0 s1 9)
      (dualLane s0 s1 23) (dualLane s0 s1 20) (dualLane s0 s1 5) rbS.simd.v19
      (dualLane s0 s1 22) (dualLane s0 s1 24) rbS.simd.v22 (dualLane s0 s1 21)
      rbS.simd.v24 (dualLane s0 s1 16) (dualLane s0 s1 19) rbS.simd.v27
      (dualLane s0 s1 7) (dualLane s0 s1 17) (dualLane s0 s1 12) (dualLane s0 s1 15) }

@[expose] def e12EntryStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  scratchSlot (sp + 0x4f0#64) ∗ scratchSlot (sp + 0x500#64) ∗ scratchSlot (sp + 0x540#64) ∗
  scratchSlot (sp + 0x550#64) ∗ scratchSlot (sp + 0x560#64) ∗ scratchSlot (sp + 0x570#64) ∗
  scratchSlot (sp + 0x580#64) ∗ ptsTo (sp + 0x5f0#64) .full (leBytes128 (dualLane s0 s1 3)) ∗
  ptsTo (sp + 0x730#64) .full (leBytes128 (dualLane s0 s1 8)) ∗
  ptsTo (sp + 0x740#64) .full (leBytes128 (dualLane s0 s1 4)) ∗ scratchSlot (sp + 0x770#64) ∗
  scratchSlot (sp + 0x890#64)

@[expose] def e12ExitStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x4f0#64) .full (leBytes128 (dualLane s0 s1 1)) ∗
  ptsTo (sp + 0x500#64) .full (leBytes128 (dualLane s0 s1 2)) ∗ scratchSlot (sp + 0x540#64) ∗
  scratchSlot (sp + 0x550#64) ∗ scratchSlot (sp + 0x560#64) ∗ scratchSlot (sp + 0x570#64) ∗
  scratchSlot (sp + 0x580#64) ∗ ptsTo (sp + 0x5f0#64) .full (leBytes128 (dualLane s0 s1 3)) ∗
  ptsTo (sp + 0x730#64) .full (leBytes128 (dualLane s0 s1 8)) ∗
  ptsTo (sp + 0x740#64) .full (leBytes128 (dualLane s0 s1 4)) ∗ scratchSlot (sp + 0x770#64) ∗
  scratchSlot (sp + 0x890#64)

set_option maxHeartbeats 400000 in
theorem step_e12_loop {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp : BitVec 64} (s0 s1 : KeccakState)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (pl0.atomAddr encapsulate1SerializedAtom.id + 0x1080#64)
        (CodeAtomLoaded encapsulate1SerializedAtom pl0 ∗
          RODataAtomLoaded keccakRcAtom pl0 ∗
          regsOwn (e12Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
            0xc0#64 (keccakF1600 s0) (keccakF1600 s1)) ∗
          e12ExitStack sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (pl0.atomAddr encapsulate1SerializedAtom.id + 0xd4c#64)
      (CodeAtomLoaded encapsulate1SerializedAtom pl0 ∗
        RODataAtomLoaded keccakRcAtom pl0 ∗
        regsOwn (e12Regs rb0 rbS sp (pl0.atomAddr keccakRcAtom.id) 0#64 s0 s1) ∗
        e12EntryStack sp s0 s1 ∗ R) post := by
  fast_keccak_inlined_loop e12SubAtom e1_all_slices.2.2.1 e12Regs e12EntryStack e12ExitStack 0xd4c 0x330 0x334

/-! ### Loop `e13` (`0x10fc`, len `0x32c`) -/

@[expose] def e13Regs (rb0 rbS : MachineRegs) (sp rcBase off : BitVec 64)
    (s0 s1 : KeccakState) : MachineRegs :=
  { rb0 with
    sp := sp, x19 := rcBase, x8 := off, x9 := rbS.x9, pstate := rbS.pstate
    simd := SimdRegs.mk
      rbS.simd.v0 rbS.simd.v1 rbS.simd.v2 rbS.simd.v3
      (dualLane s0 s1 3) rbS.simd.v5 (dualLane s0 s1 19) rbS.simd.v7
      rbS.simd.v8 (dualLane s0 s1 0) (dualLane s0 s1 8) rbS.simd.v11
      (dualLane s0 s1 2) (dualLane s0 s1 6) (dualLane s0 s1 11) (dualLane s0 s1 10)
      (dualLane s0 s1 23) rbS.simd.v17 rbS.simd.v18 (dualLane s0 s1 5)
      (dualLane s0 s1 22) (dualLane s0 s1 24) (dualLane s0 s1 9) (dualLane s0 s1 21)
      (dualLane s0 s1 4) (dualLane s0 s1 16) rbS.simd.v26 (dualLane s0 s1 18)
      (dualLane s0 s1 20) (dualLane s0 s1 17) (dualLane s0 s1 12) (dualLane s0 s1 13) }

@[expose] def e13EntryStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x690#64) .full (leBytes128 (dualLane s0 s1 1)) ∗ scratchSlot (sp + 0x6a0#64) ∗
  ptsTo (sp + 0x720#64) .full (leBytes128 (dualLane s0 s1 15)) ∗
  ptsTo (sp + 0x760#64) .full (leBytes128 (dualLane s0 s1 7)) ∗ scratchSlot (sp + 0x770#64) ∗
  scratchSlot (sp + 0x7e0#64) ∗ scratchSlot (sp + 0x830#64) ∗ scratchSlot (sp + 0x840#64) ∗
  scratchSlot (sp + 0x850#64) ∗ ptsTo (sp + 0x860#64) .full (leBytes128 (dualLane s0 s1 14)) ∗
  scratchSlot (sp + 0x870#64) ∗ scratchSlot (sp + 0x890#64)

@[expose] def e13ExitStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x690#64) .full (leBytes128 (dualLane s0 s1 1)) ∗ scratchSlot (sp + 0x6a0#64) ∗
  ptsTo (sp + 0x720#64) .full (leBytes128 (dualLane s0 s1 15)) ∗
  ptsTo (sp + 0x760#64) .full (leBytes128 (dualLane s0 s1 7)) ∗ scratchSlot (sp + 0x770#64) ∗
  scratchSlot (sp + 0x7e0#64) ∗ scratchSlot (sp + 0x830#64) ∗ scratchSlot (sp + 0x840#64) ∗
  scratchSlot (sp + 0x850#64) ∗ ptsTo (sp + 0x860#64) .full (leBytes128 (dualLane s0 s1 14)) ∗
  scratchSlot (sp + 0x870#64) ∗ scratchSlot (sp + 0x890#64)

set_option maxHeartbeats 400000 in
theorem step_e13_loop {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp : BitVec 64} (s0 s1 : KeccakState)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (pl0.atomAddr encapsulate1SerializedAtom.id + 0x1428#64)
        (CodeAtomLoaded encapsulate1SerializedAtom pl0 ∗
          RODataAtomLoaded keccakRcAtom pl0 ∗
          regsOwn (e13Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
            0xc0#64 (keccakF1600 s0) (keccakF1600 s1)) ∗
          e13ExitStack sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (pl0.atomAddr encapsulate1SerializedAtom.id + 0x10fc#64)
      (CodeAtomLoaded encapsulate1SerializedAtom pl0 ∗
        RODataAtomLoaded keccakRcAtom pl0 ∗
        regsOwn (e13Regs rb0 rbS sp (pl0.atomAddr keccakRcAtom.id) 0#64 s0 s1) ∗
        e13EntryStack sp s0 s1 ∗ R) post := by
  fast_keccak_inlined_loop e13SubAtom e1_all_slices.2.2.2.1 e13Regs e13EntryStack e13ExitStack 0x10fc 0x328 0x32c

/-! ### Loop `e14` (`0x14d4`, len `0x338`) -/

@[expose] def e14Regs (rb0 rbS : MachineRegs) (sp rcBase off : BitVec 64)
    (s0 s1 : KeccakState) : MachineRegs :=
  { rb0 with
    sp := sp, x19 := rcBase, x8 := off, x9 := rbS.x9, pstate := rbS.pstate
    simd := SimdRegs.mk
      rbS.simd.v0 rbS.simd.v1 rbS.simd.v2 rbS.simd.v3
      (dualLane s0 s1 18) rbS.simd.v5 rbS.simd.v6 rbS.simd.v7
      (dualLane s0 s1 6) (dualLane s0 s1 10) (dualLane s0 s1 24) (dualLane s0 s1 21)
      (dualLane s0 s1 1) (dualLane s0 s1 13) (dualLane s0 s1 4) (dualLane s0 s1 9)
      rbS.simd.v16 (dualLane s0 s1 20) (dualLane s0 s1 0) (dualLane s0 s1 5)
      (dualLane s0 s1 17) (dualLane s0 s1 12) rbS.simd.v22 rbS.simd.v23
      (dualLane s0 s1 19) (dualLane s0 s1 14) (dualLane s0 s1 16) (dualLane s0 s1 11)
      (dualLane s0 s1 2) (dualLane s0 s1 15) rbS.simd.v30 (dualLane s0 s1 22) }

@[expose] def e14EntryStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  scratchSlot (sp + 0x4b0#64) ∗ scratchSlot (sp + 0x4c0#64) ∗ scratchSlot (sp + 0x4d0#64) ∗
  scratchSlot (sp + 0x4e0#64) ∗ ptsTo (sp + 0x530#64) .full (leBytes128 (dualLane s0 s1 3)) ∗
  ptsTo (sp + 0x6b0#64) .full (leBytes128 (dualLane s0 s1 7)) ∗
  ptsTo (sp + 0x6c0#64) .full (leBytes128 (dualLane s0 s1 8)) ∗ scratchSlot (sp + 0x7f0#64) ∗
  scratchSlot (sp + 0x800#64) ∗ scratchSlot (sp + 0x810#64) ∗ scratchSlot (sp + 0x820#64) ∗
  ptsTo (sp + 0x8a0#64) .full (leBytes128 (dualLane s0 s1 23))

@[expose] def e14ExitStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  scratchSlot (sp + 0x4b0#64) ∗ scratchSlot (sp + 0x4c0#64) ∗ scratchSlot (sp + 0x4d0#64) ∗
  scratchSlot (sp + 0x4e0#64) ∗ ptsTo (sp + 0x530#64) .full (leBytes128 (dualLane s0 s1 3)) ∗
  ptsTo (sp + 0x6b0#64) .full (leBytes128 (dualLane s0 s1 7)) ∗
  ptsTo (sp + 0x6c0#64) .full (leBytes128 (dualLane s0 s1 8)) ∗ scratchSlot (sp + 0x7f0#64) ∗
  scratchSlot (sp + 0x800#64) ∗ scratchSlot (sp + 0x810#64) ∗ scratchSlot (sp + 0x820#64) ∗
  ptsTo (sp + 0x8a0#64) .full (leBytes128 (dualLane s0 s1 23))

set_option maxHeartbeats 400000 in
theorem step_e14_loop {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp : BitVec 64} (s0 s1 : KeccakState)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (pl0.atomAddr encapsulate1SerializedAtom.id + 0x180c#64)
        (CodeAtomLoaded encapsulate1SerializedAtom pl0 ∗
          RODataAtomLoaded keccakRcAtom pl0 ∗
          regsOwn (e14Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
            0xc0#64 (keccakF1600 s0) (keccakF1600 s1)) ∗
          e14ExitStack sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (pl0.atomAddr encapsulate1SerializedAtom.id + 0x14d4#64)
      (CodeAtomLoaded encapsulate1SerializedAtom pl0 ∗
        RODataAtomLoaded keccakRcAtom pl0 ∗
        regsOwn (e14Regs rb0 rbS sp (pl0.atomAddr keccakRcAtom.id) 0#64 s0 s1) ∗
        e14EntryStack sp s0 s1 ∗ R) post := by
  fast_keccak_inlined_loop e14SubAtom e1_all_slices.2.2.2.2.1 e14Regs e14EntryStack e14ExitStack 0x14d4 0x334 0x338

/-! ### Loop `e15` (`0x18a8`, len `0x340`) -/

@[expose] def e15Regs (rb0 rbS : MachineRegs) (sp rcBase off : BitVec 64)
    (s0 s1 : KeccakState) : MachineRegs :=
  { rb0 with
    sp := sp, x19 := rcBase, x8 := off, x9 := rbS.x9, pstate := rbS.pstate
    simd := SimdRegs.mk
      rbS.simd.v0 rbS.simd.v1 rbS.simd.v2 rbS.simd.v3
      rbS.simd.v4 rbS.simd.v5 (dualLane s0 s1 12) (dualLane s0 s1 20)
      (dualLane s0 s1 4) rbS.simd.v9 (dualLane s0 s1 24) (dualLane s0 s1 21)
      rbS.simd.v12 (dualLane s0 s1 17) (dualLane s0 s1 9) (dualLane s0 s1 15)
      (dualLane s0 s1 0) (dualLane s0 s1 16) rbS.simd.v18 (dualLane s0 s1 14)
      rbS.simd.v20 (dualLane s0 s1 2) rbS.simd.v22 (dualLane s0 s1 11)
      rbS.simd.v24 rbS.simd.v25 (dualLane s0 s1 18) rbS.simd.v27
      rbS.simd.v28 rbS.simd.v29 (dualLane s0 s1 19) (dualLane s0 s1 22) }

@[expose] def e15EntryStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  scratchSlot (sp + 0x4a0#64) ∗ ptsTo (sp + 0x620#64) .full (leBytes128 (dualLane s0 s1 10)) ∗
  ptsTo (sp + 0x630#64) .full (leBytes128 (dualLane s0 s1 5)) ∗
  ptsTo (sp + 0x640#64) .full (leBytes128 (dualLane s0 s1 6)) ∗
  ptsTo (sp + 0x650#64) .full (leBytes128 (dualLane s0 s1 7)) ∗ scratchSlot (sp + 0x660#64) ∗
  ptsTo (sp + 0x670#64) .full (leBytes128 (dualLane s0 s1 13)) ∗
  ptsTo (sp + 0x680#64) .full (leBytes128 (dualLane s0 s1 3)) ∗
  ptsTo (sp + 0x780#64) .full (leBytes128 (dualLane s0 s1 8)) ∗ scratchSlot (sp + 0x7c0#64) ∗
  ptsTo (sp + 0x7d0#64) .full (leBytes128 (dualLane s0 s1 1)) ∗ scratchSlot (sp + 0x7f0#64) ∗
  scratchSlot (sp + 0x800#64) ∗ scratchSlot (sp + 0x810#64) ∗ scratchSlot (sp + 0x820#64) ∗
  ptsTo (sp + 0x8a0#64) .full (leBytes128 (dualLane s0 s1 23))

@[expose] def e15ExitStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  scratchSlot (sp + 0x4a0#64) ∗ ptsTo (sp + 0x620#64) .full (leBytes128 (dualLane s0 s1 10)) ∗
  ptsTo (sp + 0x630#64) .full (leBytes128 (dualLane s0 s1 5)) ∗
  ptsTo (sp + 0x640#64) .full (leBytes128 (dualLane s0 s1 6)) ∗
  ptsTo (sp + 0x650#64) .full (leBytes128 (dualLane s0 s1 7)) ∗ scratchSlot (sp + 0x660#64) ∗
  ptsTo (sp + 0x670#64) .full (leBytes128 (dualLane s0 s1 13)) ∗
  ptsTo (sp + 0x680#64) .full (leBytes128 (dualLane s0 s1 3)) ∗
  ptsTo (sp + 0x780#64) .full (leBytes128 (dualLane s0 s1 8)) ∗ scratchSlot (sp + 0x7c0#64) ∗
  ptsTo (sp + 0x7d0#64) .full (leBytes128 (dualLane s0 s1 1)) ∗ scratchSlot (sp + 0x7f0#64) ∗
  scratchSlot (sp + 0x800#64) ∗ scratchSlot (sp + 0x810#64) ∗ scratchSlot (sp + 0x820#64) ∗
  ptsTo (sp + 0x8a0#64) .full (leBytes128 (dualLane s0 s1 23))

set_option maxHeartbeats 400000 in
theorem step_e15_loop {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp : BitVec 64} (s0 s1 : KeccakState)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (pl0.atomAddr encapsulate1SerializedAtom.id + 0x1be8#64)
        (CodeAtomLoaded encapsulate1SerializedAtom pl0 ∗
          RODataAtomLoaded keccakRcAtom pl0 ∗
          regsOwn (e15Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
            0xc0#64 (keccakF1600 s0) (keccakF1600 s1)) ∗
          e15ExitStack sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (pl0.atomAddr encapsulate1SerializedAtom.id + 0x18a8#64)
      (CodeAtomLoaded encapsulate1SerializedAtom pl0 ∗
        RODataAtomLoaded keccakRcAtom pl0 ∗
        regsOwn (e15Regs rb0 rbS sp (pl0.atomAddr keccakRcAtom.id) 0#64 s0 s1) ∗
        e15EntryStack sp s0 s1 ∗ R) post := by
  fast_keccak_inlined_loop e15SubAtom e1_all_slices.2.2.2.2.2.1 e15Regs e15EntryStack e15ExitStack 0x18a8 0x33c 0x340

/-! ### Loop `e16` (`0x25e0`, len `0x324`) -/

@[expose] def e16Regs (rb0 rbS : MachineRegs) (sp rcBase off : BitVec 64)
    (s0 s1 : KeccakState) : MachineRegs :=
  { rb0 with
    sp := sp, x19 := rcBase, x9 := off, x10 := rbS.x10, pstate := rbS.pstate
    simd := SimdRegs.mk
      rbS.simd.v0 rbS.simd.v1 rbS.simd.v2 rbS.simd.v3
      rbS.simd.v4 rbS.simd.v5 (dualLane s0 s1 21) (dualLane s0 s1 22)
      (dualLane s0 s1 10) (dualLane s0 s1 12) (dualLane s0 s1 17) (dualLane s0 s1 9)
      (dualLane s0 s1 20) (dualLane s0 s1 15) (dualLane s0 s1 8) (dualLane s0 s1 1)
      (dualLane s0 s1 6) rbS.simd.v17 (dualLane s0 s1 0) (dualLane s0 s1 23)
      rbS.simd.v20 (dualLane s0 s1 5) (dualLane s0 s1 14) (dualLane s0 s1 16)
      (dualLane s0 s1 13) (dualLane s0 s1 11) rbS.simd.v26 (dualLane s0 s1 19)
      (dualLane s0 s1 24) rbS.simd.v29 (dualLane s0 s1 7) (dualLane s0 s1 18) }

@[expose] def e16EntryStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  scratchSlot (sp + 0x790#64) ∗ scratchSlot (sp + 0x7a0#64) ∗ scratchSlot (sp + 0x7b0#64) ∗
  ptsTo (sp + 0x7e0#64) .full (leBytes128 (dualLane s0 s1 2)) ∗ scratchSlot (sp + 0x830#64) ∗
  scratchSlot (sp + 0x840#64) ∗ ptsTo (sp + 0x850#64) .full (leBytes128 (dualLane s0 s1 3)) ∗
  scratchSlot (sp + 0x860#64) ∗ scratchSlot (sp + 0x870#64) ∗ scratchSlot (sp + 0x880#64) ∗
  ptsTo (sp + 0x890#64) .full (leBytes128 (dualLane s0 s1 4))

@[expose] def e16ExitStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  scratchSlot (sp + 0x790#64) ∗ scratchSlot (sp + 0x7a0#64) ∗ scratchSlot (sp + 0x7b0#64) ∗
  ptsTo (sp + 0x7e0#64) .full (leBytes128 (dualLane s0 s1 2)) ∗ scratchSlot (sp + 0x830#64) ∗
  scratchSlot (sp + 0x840#64) ∗ ptsTo (sp + 0x850#64) .full (leBytes128 (dualLane s0 s1 3)) ∗
  scratchSlot (sp + 0x860#64) ∗ scratchSlot (sp + 0x870#64) ∗ scratchSlot (sp + 0x880#64) ∗
  ptsTo (sp + 0x890#64) .full (leBytes128 (dualLane s0 s1 4))

set_option maxHeartbeats 400000 in
theorem step_e16_loop {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp : BitVec 64} (s0 s1 : KeccakState)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (pl0.atomAddr encapsulate1SerializedAtom.id + 0x2904#64)
        (CodeAtomLoaded encapsulate1SerializedAtom pl0 ∗
          RODataAtomLoaded keccakRcAtom pl0 ∗
          regsOwn (e16Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
            0xc0#64 (keccakF1600 s0) (keccakF1600 s1)) ∗
          e16ExitStack sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (pl0.atomAddr encapsulate1SerializedAtom.id + 0x25e0#64)
      (CodeAtomLoaded encapsulate1SerializedAtom pl0 ∗
        RODataAtomLoaded keccakRcAtom pl0 ∗
        regsOwn (e16Regs rb0 rbS sp (pl0.atomAddr keccakRcAtom.id) 0#64 s0 s1) ∗
        e16EntryStack sp s0 s1 ∗ R) post := by
  fast_keccak_inlined_loop e16SubAtom e1_all_slices.2.2.2.2.2.2.1 e16Regs e16EntryStack e16ExitStack 0x25e0 0x320 0x324

/-! ### Loop `e17` (`0x2a74`, len `0x304`) -/

@[expose] def e17Regs (rb0 rbS : MachineRegs) (sp rcBase off : BitVec 64)
    (s0 s1 : KeccakState) : MachineRegs :=
  { rb0 with
    sp := sp, x19 := rcBase, x11 := off, x12 := rbS.x12, pstate := rbS.pstate
    simd := SimdRegs.mk
      rbS.simd.v0 rbS.simd.v1 rbS.simd.v2 rbS.simd.v3
      rbS.simd.v4 (dualLane s0 s1 19) (dualLane s0 s1 18) (dualLane s0 s1 21)
      (dualLane s0 s1 5) (dualLane s0 s1 3) (dualLane s0 s1 2) (dualLane s0 s1 10)
      (dualLane s0 s1 14) (dualLane s0 s1 4) (dualLane s0 s1 9) (dualLane s0 s1 8)
      rbS.simd.v16 rbS.simd.v17 (dualLane s0 s1 0) (dualLane s0 s1 24)
      (dualLane s0 s1 17) (dualLane s0 s1 12) (dualLane s0 s1 13) (dualLane s0 s1 11)
      (dualLane s0 s1 16) (dualLane s0 s1 6) (dualLane s0 s1 1) (dualLane s0 s1 20)
      (dualLane s0 s1 7) (dualLane s0 s1 22) (dualLane s0 s1 15) rbS.simd.v31 }

@[expose] def e17EntryStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  scratchSlot (sp + 0x780#64) ∗ scratchSlot (sp + 0x7c0#64) ∗ scratchSlot (sp + 0x7d0#64) ∗
  scratchSlot (sp + 0x7f0#64) ∗ scratchSlot (sp + 0x800#64) ∗ scratchSlot (sp + 0x810#64) ∗
  scratchSlot (sp + 0x820#64) ∗ scratchSlot (sp + 0x880#64) ∗
  ptsTo (sp + 0x8a0#64) .full (leBytes128 (dualLane s0 s1 23))

@[expose] def e17ExitStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  scratchSlot (sp + 0x780#64) ∗ scratchSlot (sp + 0x7c0#64) ∗
  ptsTo (sp + 0x7d0#64) .full (leBytes128 (dualLane s0 s1 1)) ∗ scratchSlot (sp + 0x7f0#64) ∗
  scratchSlot (sp + 0x800#64) ∗ scratchSlot (sp + 0x810#64) ∗ scratchSlot (sp + 0x820#64) ∗
  scratchSlot (sp + 0x880#64) ∗ ptsTo (sp + 0x8a0#64) .full (leBytes128 (dualLane s0 s1 23))

set_option maxHeartbeats 400000 in
theorem step_e17_loop {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp : BitVec 64} (s0 s1 : KeccakState)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (pl0.atomAddr encapsulate1SerializedAtom.id + 0x2d78#64)
        (CodeAtomLoaded encapsulate1SerializedAtom pl0 ∗
          RODataAtomLoaded keccakRcAtom pl0 ∗
          regsOwn (e17Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
            0xc0#64 (keccakF1600 s0) (keccakF1600 s1)) ∗
          e17ExitStack sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (pl0.atomAddr encapsulate1SerializedAtom.id + 0x2a74#64)
      (CodeAtomLoaded encapsulate1SerializedAtom pl0 ∗
        RODataAtomLoaded keccakRcAtom pl0 ∗
        regsOwn (e17Regs rb0 rbS sp (pl0.atomAddr keccakRcAtom.id) 0#64 s0 s1) ∗
        e17EntryStack sp s0 s1 ∗ R) post := by
  fast_keccak_inlined_loop e17SubAtom e1_all_slices.2.2.2.2.2.2.2.1 e17Regs e17EntryStack e17ExitStack 0x2a74 0x300 0x304

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Keccak
