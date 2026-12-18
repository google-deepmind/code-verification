/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.AutoCbdEngine -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step
import LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper
import LibsignalBinary.Proofs.Crypto.MlKem.AutoCbdMacros
meta import Lean
meta import ProofLib
meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper
meta import LibsignalBinary.Proofs.Crypto.MlKem.AutoCbdMacros

/-!
# ML-KEM-768 Decaps `e1` & `e2` AdvSIMD `cbd2` & Spill Proofs (`Decaps768ReencNoiseCbdE1`)

Proves the 3-iteration `e1[0..2]` `cbd2` loop `step_e1_cbd2_loop` (`+0x8c3c .. +0x92e4`) and
the `e2` `cbd2` + stack-spill contract `step_e2_cbd2_and_spill` (`+0x935c .. +0x9a8c`) in
`mlkem768::incremental::decapsulate_compressed_key` (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option Elab.async false

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdE1

private theorem re1_fast_word32_eq {xs : List (BitVec 8)} {off : Nat} {w : BitVec 32}
    (h : AtomSep.ObjLink.headWord4 (AtomSep.Process.fastDropBytes off xs) = w) :
    AsmCore.word32OfBytesLE xs off = w := by
  rw [← AtomSep.ObjLink.headWord4_drop, ← AtomSep.Process.fastDropBytes_eq_drop]; exact h

private theorem re1_fast_len_eq {xs : List (BitVec 8)} {n : Nat}
    (h : AtomSep.Process.fastLenBytes xs = n) :
    xs.length = n := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]; exact h

private theorem re1_shift8_or_eq_add (a b : Nat) (hb : b < 256) :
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

private theorem re1_fastWordEq (b0 b1 b2 b3 : BitVec 8) (w : BitVec 32) :
    Nat.beq
      (Nat.add b0.toFin.val
        (Nat.mul 256 (Nat.add b1.toFin.val
          (Nat.mul 256 (Nat.add b2.toFin.val (Nat.mul 256 b3.toFin.val))))))
      w.toFin.val = ((b3 ++ b2 ++ b1 ++ b0) == w) := by
  have hval : (b3 ++ b2 ++ b1 ++ b0).toNat =
      b0.toFin.val + 256 * (b1.toFin.val + 256 * (b2.toFin.val + 256 * b3.toFin.val)) := by
    simp only [BitVec.toNat_append]
    rw [re1_shift8_or_eq_add _ _ b2.isLt, re1_shift8_or_eq_add _ _ b1.isLt, re1_shift8_or_eq_add _ _ b0.isLt]
    change _ = b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)); omega
  change Nat.beq _ w.toNat = ((b3 ++ b2 ++ b1 ++ b0) == w)
  have hbeq : ((b3 ++ b2 ++ b1 ++ b0) == w) = Nat.beq (b3 ++ b2 ++ b1 ++ b0).toNat w.toNat := by
    cases h : ((b3 ++ b2 ++ b1 ++ b0) == w)
    · symm; cases hb : Nat.beq (b3 ++ b2 ++ b1 ++ b0).toNat w.toNat
      · rfl
      · have heq := BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true hb); subst heq; simp at h
    · symm; rw [beq_iff_eq] at h; subst h; exact Nat.beq_refl _
  rw [hbeq, hval]; rfl

private inductive VerifyBsRe1 where
  | err | ok (bs : List (BitVec 8))

private noncomputable def fastVerifyNoRelRe1 :
    AtomSep.ObjLink.CodeWordTree → Nat → List (BitVec 8) → VerifyBsRe1 :=
  @AtomSep.ObjLink.CodeWordTree.rec (fun _ => Nat → List (BitVec 8) → VerifyBsRe1)
    (fun span bs => @Bool.rec (fun _ => VerifyBsRe1) .err (.ok bs) (Nat.beq span 0))
    (fun w? span bs =>
      @Bool.rec (fun _ => VerifyBsRe1) .err
        (@List.rec (BitVec 8) (fun _ => VerifyBsRe1) .err
          (fun b0 bs1 _ => @List.rec (BitVec 8) (fun _ => VerifyBsRe1) .err
            (fun b1 bs2 _ => @List.rec (BitVec 8) (fun _ => VerifyBsRe1) .err
              (fun b2 bs3 _ => @List.rec (BitVec 8) (fun _ => VerifyBsRe1) .err
                (fun b3 bs' _ =>
                  @Option.rec (BitVec 32) (fun _ => VerifyBsRe1) .err
                    (fun w => @Bool.rec (fun _ => VerifyBsRe1) .err (.ok bs')
                      (Nat.beq (Nat.add b0.toFin.val (Nat.mul 256 (Nat.add b1.toFin.val
                        (Nat.mul 256 (Nat.add b2.toFin.val (Nat.mul 256 b3.toFin.val)))))) w.toFin.val))
                    w?) bs3) bs2) bs1) bs) (Nat.beq span 1))
    (fun w span bs =>
      @Bool.rec (fun _ => VerifyBsRe1) .err
        (@List.rec (BitVec 8) (fun _ => VerifyBsRe1) .err
          (fun b0 bs1 _ => @List.rec (BitVec 8) (fun _ => VerifyBsRe1) .err
            (fun b1 bs2 _ => @List.rec (BitVec 8) (fun _ => VerifyBsRe1) .err
              (fun b2 bs3 _ => @List.rec (BitVec 8) (fun _ => VerifyBsRe1) .err
                (fun b3 bs' _ => @Bool.rec (fun _ => VerifyBsRe1) .err (.ok bs')
                  (Nat.beq (Nat.add b0.toFin.val (Nat.mul 256 (Nat.add b1.toFin.val
                    (Nat.mul 256 (Nat.add b2.toFin.val (Nat.mul 256 b3.toFin.val)))))) w.toFin.val))
                bs3) bs2) bs1) bs) (Nat.beq span 1))
    (fun half _ _ ihl ihr span bs =>
      @Bool.rec (fun _ => VerifyBsRe1) .err
        (@VerifyBsRe1.rec (fun _ => VerifyBsRe1) .err (fun bs1 => ihr (Nat.sub span half) bs1) (ihl half bs))
        (Nat.ble half span))

private theorem fastVerifyNoRelRe1_sound :
    ∀ (t : AtomSep.ObjLink.CodeWordTree) (span off : Nat) (bs bs' : List (BitVec 8)),
      fastVerifyNoRelRe1 t span bs = .ok bs' →
      AtomSep.ObjLink.verifyCodeWordTreeFor AtomSep.ObjLink.arm64RelocArch t span off bs [] = some (bs', [])
  | .empty, 0, _, _, _, h => by cases h; rfl
  | .empty, _ + 1, _, _, _, h => by cases h
  | .leaf w?, span, off, bs, bs', h => by
    cases span with
    | zero => cases h
    | succ s => cases s with
      | succ _ => cases h
      | zero =>
        rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩ <;> try (cases h)
        cases w? with
        | none => cases h
        | some w =>
          change @Bool.rec (fun _ => VerifyBsRe1) .err (.ok rest) (Nat.beq _ w.toFin.val) = .ok bs' at h
          rw [re1_fastWordEq] at h
          cases hq : ((b3 ++ b2 ++ b1 ++ b0) == w) <;> simp [hq] at h
          subst h; unfold AtomSep.ObjLink.verifyCodeWordTreeFor; simp [hq, AtomSep.ObjLink.noRelocAtHeadFor, AtomSep.ObjLink.dropRelocsLtFor]
  | .relocLeaf _, 0, _, _, _, h => by cases h
  | .relocLeaf _, _ + 2, _, _, _, h => by cases h
  | .relocLeaf w, 1, _, bs, bs', h => by
    rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩ <;> try (cases h)
    change @Bool.rec (fun _ => VerifyBsRe1) .err (.ok rest) (Nat.beq _ w.toFin.val) = .ok bs' at h
    rw [re1_fastWordEq] at h
    cases hq : ((b3 ++ b2 ++ b1 ++ b0) == w) <;> simp [hq] at h
    subst h; unfold AtomSep.ObjLink.verifyCodeWordTreeFor; simp [hq]
  | .branch half l r, span, off, bs, bs', h => by
    change @Bool.rec (fun _ => VerifyBsRe1) .err
      (@VerifyBsRe1.rec (fun _ => VerifyBsRe1) .err (fun bs1 => fastVerifyNoRelRe1 r (Nat.sub span half) bs1)
        (fastVerifyNoRelRe1 l half bs)) (Nat.ble half span) = .ok bs' at h
    cases hle : Nat.ble half span
    · rw [hle] at h; cases h
    · rw [hle] at h
      have hle' : half ≤ span := Nat.ble_eq.mp hle
      cases hl : fastVerifyNoRelRe1 l half bs with
      | err => rw [hl] at h; cases h
      | ok bs1 =>
        rw [hl] at h; unfold AtomSep.ObjLink.verifyCodeWordTreeFor
        simp only [hle', ↓reduceIte, fastVerifyNoRelRe1_sound l half off bs bs1 hl]
        exact fastVerifyNoRelRe1_sound r (span - half) (off + 4 * half) bs1 bs' h

private theorem fastVerifyNoRelRe1Valid_sound
    (tree : AtomSep.ObjLink.CodeWordTree) (atom : AtomSep.ObjLink.CodeAtom) (nWords : Nat)
    (halign : (Nat.max atom.align 4 % 4 == 0) = true) (hnorel : atom.relocs = [])
    (h : (@VerifyBsRe1.rec (fun _ => Bool) false (fun _ => true)
           (fastVerifyNoRelRe1 tree nWords atom.bytes)) = true) :
    tree.Valid atom nWords = true := by
  unfold AtomSep.ObjLink.CodeWordTree.Valid AtomSep.ObjLink.CodeWordTree.ValidFor
  change ((Nat.max atom.align 4 % 4 == 0 &&
      AtomSep.ObjLink.relocsSortedFromFor AtomSep.ObjLink.arm64RelocArch 0 atom.relocs &&
      (AtomSep.ObjLink.verifyCodeWordTreeFor AtomSep.ObjLink.arm64RelocArch tree nWords 0
        atom.bytes atom.relocs).isSome) = true)
  cases hv : fastVerifyNoRelRe1 tree nWords atom.bytes with
  | err => rw [hv] at h; cases h
  | ok bs' => rw [hnorel, fastVerifyNoRelRe1_sound tree nWords 0 atom.bytes bs' hv]; simp_all [AtomSep.ObjLink.relocsSortedFromFor]

local elab "#derive_wtree_norel_re1" id:ident : command => do
  let atomDeclName ← Lean.Elab.Command.liftCoreM (Lean.Elab.realizeGlobalConstNoOverloadWithInfo id)
  let atomExpr := Lean.mkConst atomDeclName
  let (words, rawWords, tExpr, nWords) ← Lean.Elab.Command.liftCoreM do
    Lean.withoutExporting do
      Lean.Meta.MetaM.run' do
        let some res ← AtomSep.SymExecImpl.computeAtomWordTreeFromAtom? atomExpr (minWords := 1)
          | throwError "failed to compute CodeWordTree for `{atomDeclName}`"
        return res
  let env ← Lean.getEnv; let curNs ← Lean.getCurrNamespace
  let userDeclName := (Lean.privateToUserName? atomDeclName).getD atomDeclName
  let baseFull := curNs ++ Lean.Name.mkSimple userDeclName.getString!
  let defName := Lean.mkPrivateName env (baseFull.appendAfter "_wtree")
  let okName := Lean.mkPrivateName env (baseFull.appendAfter "_wtree_ok")
  let validCall := Lean.mkApp3 (Lean.mkConst ``AtomSep.ObjLink.CodeWordTree.Valid)
    (Lean.mkConst defName) atomExpr (Lean.mkNatLit nWords)
  let okTy := Lean.mkApp3 (Lean.mkConst ``Eq [Lean.Level.one]) (Lean.mkConst ``Bool) validCall (Lean.mkConst ``Bool.true)
  let okPrf := Lean.mkAppN (Lean.mkConst ``fastVerifyNoRelRe1Valid_sound)
    #[Lean.mkConst defName, atomExpr, Lean.mkNatLit nWords,
      Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true),
      Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one])
        (Lean.mkApp (Lean.mkConst ``List [Lean.Level.zero]) (Lean.mkConst ``AtomSep.ObjLink.RelocSite))
        (Lean.mkApp (Lean.mkConst ``List.nil [Lean.Level.zero]) (Lean.mkConst ``AtomSep.ObjLink.RelocSite)),
      Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true)]
  Lean.Elab.Command.liftCoreM do
    Lean.withExporting (isExporting := false) do
      Lean.addDecl (.defnDecl (Lean.mkDefinitionValEx defName [] (Lean.mkConst ``AtomSep.ObjLink.CodeWordTree) tExpr (.regular 0) .safe [defName]))
      Lean.enableRealizationsForConst defName
      Lean.Meta.MetaM.run' (Lean.Meta.check okTy)
      Lean.addDecl (.thmDecl { name := okName, levelParams := [], type := okTy, value := okPrf })
      Lean.enableRealizationsForConst okName
      AtomSep.registerCodeWordTreeDecl { atomName := atomDeclName, treeDef := defName, treeOk := okName, nWords := nWords, isPublic := false }
    AtomSep.atomWordTreeDataCache.modify fun m => m.insert atomDeclName (some (words, tExpr, nWords))
    AtomSep.SymExecImpl.atomRawWordsCache.modify fun m => m.insert atomDeclName (some rawWords)

private inductive FastBytePhaseRe1 where
  | s0 | s1 (b0 : Nat) | s2 (b0 b1 : Nat) | s3 (b0 b1 b2 : Nat)

private noncomputable def fastNttLookupRe1 : LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree → Nat → Nat :=
  @LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree.rec (fun _ => Nat → Nat)
    (fun w _ => w.toFin.val)
    (fun _ _ ihE ihO idx => @Bool.rec (fun _ => Nat) (ihO (Nat.div idx 2)) (ihE (Nat.div idx 2)) (Nat.beq (Nat.mod idx 2) 0))

private theorem fastNttLookupRe1_eq :
    ∀ (t : LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree) (idx : Nat),
      fastNttLookupRe1 t idx = (t.lookup idx).toFin.val
  | .leaf _, _ => rfl
  | .node even odd, idx => by
    change @Bool.rec (fun _ => Nat) (fastNttLookupRe1 odd (Nat.div idx 2)) (fastNttLookupRe1 even (Nat.div idx 2)) (Nat.beq (Nat.mod idx 2) 0) = _
    dsimp only [LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree.lookup]
    cases h : Nat.beq (Nat.mod idx 2) 0
    · have h' : (idx % 2 == 0) = false := h; rw [h']; exact fastNttLookupRe1_eq odd (idx / 2)
    · have h' : (idx % 2 == 0) = true := h; rw [h']; exact fastNttLookupRe1_eq even (idx / 2)

private noncomputable def fastCheckNttWTreeRe1
    (t : LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree) :
    List (BitVec 8) → FastBytePhaseRe1 → Nat → Bool :=
  @List.rec (BitVec 8) (fun _ => FastBytePhaseRe1 → Nat → Bool) (fun _ _ => true)
    (fun b _ ih phase base =>
      @FastBytePhaseRe1.rec (fun _ => Bool)
        (ih (.s1 b.toFin.val) base) (fun b0 => ih (.s2 b0 b.toFin.val) base)
        (fun b0 b1 => ih (.s3 b0 b1 b.toFin.val) base)
        (fun b0 b1 b2 => @Bool.rec (fun _ => Bool) false (ih .s0 (Nat.succ base))
          (Nat.beq (Nat.add b0 (Nat.mul 256 (Nat.add b1 (Nat.mul 256 (Nat.add b2 (Nat.mul 256 b.toFin.val))))))
            (fastNttLookupRe1 t base))) phase)

private theorem fastCheckNttWTreeRe1_eq
    (t : LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree) :
    ∀ (bs : List (BitVec 8)) (base : Nat),
      fastCheckNttWTreeRe1 t bs .s0 base = LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.checkWordTree bs base t
  | b0 :: b1 :: b2 :: b3 :: rest, base => by
    change @Bool.rec (fun _ => Bool) false (fastCheckNttWTreeRe1 t rest .s0 (Nat.succ base))
      (Nat.beq (Nat.add b0.toFin.val (Nat.mul 256 (Nat.add b1.toFin.val
        (Nat.mul 256 (Nat.add b2.toFin.val (Nat.mul 256 b3.toFin.val)))))) (fastNttLookupRe1 t base)) = _
    dsimp only [LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.checkWordTree]
    rw [fastNttLookupRe1_eq, re1_fastWordEq]
    cases ((b3 ++ b2 ++ b1 ++ b0) == t.lookup base)
    · rfl
    · simp only [Bool.true_and]; exact fastCheckNttWTreeRe1_eq t rest (base + 1)
  | [], _ | [_], _ | [_, _], _ | [_, _, _], _ => rfl

private theorem fastCheckNttWTreeRe1_sound
    {t : LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree} {bs : List (BitVec 8)}
    (h : fastCheckNttWTreeRe1 t bs .s0 0 = true) :
    LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.checkWordTree bs 0 t = true := by
  rw [← fastCheckNttWTreeRe1_eq]; exact h

private meta partial def buildNttWTreeExprRe1 (words : Array Lean.Expr) : Lean.Expr :=
  if _ : words.size ≤ 1 then
    let w := if h0 : 0 < words.size then words[0] else Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit 32) (Lean.mkNatLit 0)
    Lean.mkApp (Lean.mkConst ``LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree.leaf) w
  else Id.run do
    let mut ev : Array Lean.Expr := #[]; let mut od : Array Lean.Expr := #[]
    for i in [0 : words.size] do if i % 2 == 0 then ev := ev.push words[i]! else od := od.push words[i]!
    return Lean.mkApp2 (Lean.mkConst ``LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree.node)
      (buildNttWTreeExprRe1 ev) (buildNttWTreeExprRe1 od)

private meta partial def extractWordsFromNttTreeRe1 (t : Lean.Expr) : Array Lean.Expr :=
  let tc := t.cleanupAnnotations
  if tc.isAppOfArity ``LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree.leaf 1 then #[tc.getArg! 0]
  else if tc.isAppOfArity ``LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree.node 2 then
    let ev := extractWordsFromNttTreeRe1 (tc.getArg! 0); let od := extractWordsFromNttTreeRe1 (tc.getArg! 1)
    Id.run do
      let mut res : Array Lean.Expr := Array.mkEmpty (ev.size + od.size)
      for i in [0 : ev.size] do res := res.push ev[i]!; if i < od.size then res := res.push od[i]!
      return res
  else #[]

local elab "#derive_ntt_cached_re1" id:ident : command => do
  let atomDeclName ← Lean.Elab.Command.liftCoreM (Lean.Elab.realizeGlobalConstNoOverloadWithInfo id)
  let atomExpr := Lean.mkConst atomDeclName
  let bytesExpr := Lean.mkApp (Lean.mkConst ``AtomSep.ObjLink.CodeAtom.bytes) atomExpr
  let (n, treeE) ← Lean.Elab.Command.liftCoreM do
    Lean.withoutExporting do Lean.Meta.MetaM.run' do
      let mut cur ← Lean.Meta.whnf bytesExpr; let mut byteVals : Array Nat := #[]
      while cur.isAppOfArity ``List.cons 3 do
        let some b ← AtomSep.SymExecImpl.evalClosedBitVecNat? 8 (cur.getArg! 1) | throwError "derive_ntt_cached_re1: non-literal byte"
        byteVals := byteVals.push b.toNat; cur ← Lean.Meta.whnf (cur.getArg! 2)
      let n := byteVals.size; let nWords := n / 4
      let mut wLits : Array Lean.Expr := Array.mkEmpty nWords
      for k in [0 : nWords] do
        let wNat := byteVals[4 * k]! ||| (byteVals[4 * k + 1]! <<< 8) ||| (byteVals[4 * k + 2]! <<< 16) ||| (byteVals[4 * k + 3]! <<< 24)
        wLits := wLits.push (Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit 32) (Lean.mkNatLit wNat))
      return (n, buildNttWTreeExprRe1 wLits)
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
      let chkPrf := Lean.mkAppN (Lean.mkConst ``fastCheckNttWTreeRe1_sound)
        #[tConst, bytesExpr, Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true)]
      Lean.addDecl (.thmDecl { name := cNm, levelParams := [], type := chkTy, value := chkPrf })
      Lean.enableRealizationsForConst cNm
      let lenExpr := Lean.mkApp2 (Lean.mkConst ``List.length [Lean.Level.zero]) (Lean.mkApp (Lean.mkConst ``BitVec) (Lean.mkNatLit 8)) bytesExpr
      let lenSymmTy := Lean.mkApp3 (Lean.mkConst ``Eq [Lean.Level.one]) (Lean.mkConst ``Nat) (Lean.mkNatLit n) lenExpr
      let hLenFwd := Lean.mkAppN (Lean.mkConst ``re1_fast_len_eq) #[bytesExpr, Lean.mkNatLit n, Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Nat) (Lean.mkNatLit n)]
      let lenSymmPrf := Lean.mkAppN (Lean.mkConst ``Eq.symm [Lean.Level.one]) #[Lean.mkConst ``Nat, lenExpr, Lean.mkNatLit n, hLenFwd]
      Lean.addDecl (.thmDecl { name := lNm, levelParams := [], type := lenSymmTy, value := lenSymmPrf })
      Lean.enableRealizationsForConst lNm
      let alignTy ← Lean.Meta.MetaM.run' do
        Lean.Meta.mkEq (← Lean.Meta.mkAppM ``HMod.hMod #[← Lean.Meta.mkAppM ``Nat.max #[Lean.mkApp (Lean.mkConst ``AtomSep.ObjLink.CodeAtom.align) atomExpr, Lean.mkNatLit 4], Lean.mkNatLit 4]) (Lean.mkNatLit 0)
      Lean.addDecl (.thmDecl { name := aNm, levelParams := [], type := alignTy, value := Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Nat) (Lean.mkNatLit 0) })
      Lean.enableRealizationsForConst aNm

private meta partial def findCodeAtomNamesRe1 (e : Lean.Expr) (acc : Array Lean.Name) : Array Lean.Name :=
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``AtomSep.sepConj 2 then findCodeAtomNamesRe1 (ec.getArg! 1) (findCodeAtomNamesRe1 (ec.getArg! 0) acc)
  else if ec.isAppOfArity ``AtomSep.ObjLink.CodeAtomLoaded 2 then
    match (ec.getArg! 0).cleanupAnnotations.constName? with | some nm => acc.push nm | none => acc
  else acc

private meta def findCachedNttFactsRe1? (mvarId : Lean.MVarId) :
    Lean.MetaM (Option LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step.CachedAtomFacts) :=
  mvarId.withContext do
    let goalTy := (← Lean.instantiateMVars (← mvarId.getType)).cleanupAnnotations
    unless goalTy.isAppOfArity ``AtomSep.Reaches 4 do return none
    let env ← Lean.getEnv; let curNs ← Lean.getCurrNamespace
    for atomDeclName in findCodeAtomNamesRe1 (goalTy.getArg! 2) #[] do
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
          let wordLits := extractWordsFromNttTreeRe1 ti.value
          return some {
            atomExpr := atomExpr
            bytesExpr := bytesExpr
            atomLen := wordLits.size * 4
            hAtomLenSymm := Lean.mkConst lNm
            hAlignAtom := Lean.mkConst aNm
            wordTree? := some (Lean.mkConst tNm, Lean.mkConst cNm, wordLits)
          }
    return none

private meta def atStopOffRe1 (goal : Lean.MVarId) (stopOff : Nat) : Lean.MetaM Bool :=
  goal.withContext do
    let gTy := (← Lean.instantiateMVars (← goal.getType)).cleanupAnnotations
    if gTy.isAppOfArity ``AtomSep.Reaches 4 then
      if let some (_, _, curOff, _) ← AtomSep.SymExecImpl.parseAtomPc? (gTy.getArg! 1) then return curOff == stopOff
    return false

private meta def regToExprRe1 : Arm64.Reg → Lean.Expr
  | .gpr r => Lean.mkApp (Lean.mkConst ``Arm64.Reg.gpr) (Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit 5) (Lean.mkNatLit r.toNat))
  | .sp => Lean.mkConst ``Arm64.Reg.sp
  | .xzr => Lean.mkConst ``Arm64.Reg.xzr

private meta def instrToExprRe1? (inst : Arm64.Instr) : Option Lean.Expr :=
  let bE := fun (b : Bool) => if b then Lean.mkConst ``Bool.true else Lean.mkConst ``Bool.false
  let bv := fun (w n : Nat) => Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit w) (Lean.mkNatLit n)
  let am := fun (base : Arm64.Reg) (imm : BitVec 64) => Lean.mkApp2 (Lean.mkConst ``Arm64.AddrMode.Offset) (regToExprRe1 base) (bv 64 imm.toNat)
  let qSz := Lean.mkConst ``Arm64.SimdMemSize.Q128
  match inst with
  | .simdThreeSame q u sz rm op rn rd => some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.simdThreeSame) #[bE q, bE u, bv 2 sz.toNat, bv 5 rm.toNat, bv 5 op.toNat, bv 5 rn.toNat, bv 5 rd.toNat])
  | .simdImmShift q u immh immb opc rn rd => some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.simdImmShift) #[bE q, bE u, bv 4 immh.toNat, bv 3 immb.toNat, bv 5 opc.toNat, bv 5 rn.toNat, bv 5 rd.toNat])
  | .simdInsDup q op imm5 imm4 rn rd => some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.simdInsDup) #[bE q, bE op, bv 5 imm5.toNat, bv 4 imm4.toNat, bv 5 rn.toNat, bv 5 rd.toNat])
  | .ldrSimd .Q128 vt (.Offset base imm) => some (Lean.mkApp3 (Lean.mkConst ``Arm64.Instr.ldrSimd) qSz (bv 5 vt.toNat) (am base imm))
  | .strSimd .Q128 vt (.Offset base imm) => some (Lean.mkApp3 (Lean.mkConst ``Arm64.Instr.strSimd) qSz (bv 5 vt.toNat) (am base imm))
  | .ldpSimd .Q128 vt1 vt2 (.Offset base imm) => some (Lean.mkApp4 (Lean.mkConst ``Arm64.Instr.ldpSimd) qSz (bv 5 vt1.toNat) (bv 5 vt2.toNat) (am base imm))
  | .stpSimd .Q128 vt1 vt2 (.Offset base imm) => some (Lean.mkApp4 (Lean.mkConst ``Arm64.Instr.stpSimd) qSz (bv 5 vt1.toNat) (bv 5 vt2.toNat) (am base imm))
  | .moveWide .W32 .MOVZ rd imm16 hw => some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.moveWide) #[Lean.mkConst ``Arm64.RegWidth.W32, Lean.mkConst ``Arm64.MoveWideOp.MOVZ, regToExprRe1 rd, bv 16 imm16.toNat, Lean.mkNatLit hw])
  | .logicalShift .W64 .ORR rd rn rm .LSL amt => some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.logicalShift) #[Lean.mkConst ``Arm64.RegWidth.W64, Lean.mkConst ``Arm64.LogicalOp.ORR, regToExprRe1 rd, regToExprRe1 rn, regToExprRe1 rm, Lean.mkConst ``Arm64.ShiftType.LSL, Lean.mkNatLit amt])
  | .addSubImm .W64 .ADD rd rn imm12 sh => some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.addSubImm) #[Lean.mkConst ``Arm64.RegWidth.W64, Lean.mkConst ``Arm64.AddSubOp.ADD, regToExprRe1 rd, regToExprRe1 rn, bv 12 imm12.toNat, bE sh])
  | .addSubImm .W64 .SUBS .xzr rn imm12 sh => some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.addSubImm) #[Lean.mkConst ``Arm64.RegWidth.W64, Lean.mkConst ``Arm64.AddSubOp.SUBS, Lean.mkConst ``Arm64.Reg.xzr, regToExprRe1 rn, bv 12 imm12.toNat, bE sh])
  | .addSubShift .W64 .ADD rd rn rm .LSL amt => some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.addSubShift) #[Lean.mkConst ``Arm64.RegWidth.W64, Lean.mkConst ``Arm64.AddSubOp.ADD, regToExprRe1 rd, regToExprRe1 rn, regToExprRe1 rm, Lean.mkConst ``Arm64.ShiftType.LSL, Lean.mkNatLit amt])
  | _ => none

private meta def buildCachedFastNttRe1? (mvarId : Lean.MVarId) :
    Lean.MetaM (Option LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step.FastNttAtomFacts) :=
  mvarId.withContext do
    let some base ← findCachedNttFactsRe1? mvarId | return none
    let some (treeE, hChk, wordLits) := base.wordTree? | return none
    let mut decoded : Array (Option (Arm64.Instr × Lean.Expr × Lean.Expr)) := Array.mkEmpty wordLits.size
    for wLit in wordLits do
      let some wBv ← AtomSep.SymExecImpl.evalClosedBitVecNat? 32 wLit | return none
      match Arm64.decode wBv >>= fun i => (instrToExprRe1? i).map (i, ·) with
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

private meta def rewriteDecodeFastCoreRe1? (e : Lean.Expr) : Lean.MetaM (Option Lean.Expr) := do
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
    if let some prf ← rewriteDecodeFastCoreRe1? e then return prf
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
          if let some wNat := evalBv32Fast? wArg then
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
             (evalNatFast? offExpr).isSome then
            let bv32Ty := Lean.mkApp (Lean.mkConst ``BitVec) (Lean.mkNatLit 32)
            let hFast ← Lean.Meta.mkExpectedTypeHint
              (Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) bv32Ty rhs)
              (← Lean.Meta.mkEq (Lean.mkApp (Lean.mkConst ``AtomSep.ObjLink.headWord4)
                (Lean.mkApp2 (Lean.mkConst ``AtomSep.Process.fastDropBytes) offExpr bsExpr)) rhs)
            return Lean.mkAppN (Lean.mkConst ``re1_fast_word32_eq) #[bsExpr, offExpr, rhs, hFast]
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
                return Lean.mkAppN (Lean.mkConst ``re1_fast_len_eq) #[bsExpr, rhs, hFast]
    match e with
    | .app f a => return e.updateApp! (← rewriteFastStepProof f) (← rewriteFastStepProof a)
    | .lam _ t b _ => return e.updateLambdaE! t (← rewriteFastStepProof b)
    | .letE _ t v b _ => return e.updateLetE! t (← rewriteFastStepProof v) (← rewriteFastStepProof b)
    | .mdata _ b => return e.updateMData! (← rewriteFastStepProof b)
    | _ => return e

local syntax (name := re1FastNttTac) "fast_ntt768_to " num : tactic
local syntax (name := re1FastSymStepTac) "fast_sym_step" : tactic
local syntax (name := re1FastSymBranchTac) "fast_sym_branch " ident : tactic

@[local tactic re1FastNttTac]
private meta def elabRe1FastNtt : Lean.Elab.Tactic.Tactic
  | `(tactic| fast_ntt768_to $stopStx:num) => Lean.Elab.Tactic.withMainContext do
    let g ← Lean.Elab.Tactic.getMainGoal
    let stopOff := stopStx.getNat
    let gOut ← AtomSep.SymExecImpl.withStepperRecDepth <| AtomSep.SymExecImpl.withDeepSliceMode do
      let mut curGoal ← AtomSep.SymExecImpl.normGoalRegsInPlace g (etaBareFVar := false)
      let initBaseExpr ← curGoal.withContext do
        let goalTy := (← Lean.instantiateMVars (← curGoal.getType)).cleanupAnnotations
        let some (initPl, initAtomId, _, _) ← AtomSep.SymExecImpl.parseAtomPc? (goalTy.getArg! 1)
          | throwError "fast_ntt768_to: bad PC"
        Pure.pure (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.LinkPlacement.atomAddr) initPl initAtomId)
      let dCache ← IO.mkRef ({} : Lean.ExprMap Lean.Expr)
      let some c ← buildCachedFastNttRe1? curGoal
        | do
            let mSeg ← curGoal.withContext do Lean.Meta.mkFreshExprSyntheticOpaqueMVar (← curGoal.getType) (← curGoal.getTag)
            let gRem ← LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step.ntt768ChunkStepsCore
              mSeg.mvarId! (chunkSize := 64) (stopOff? := some stopOff) (latchMode := .auto)
            curGoal.withContext do curGoal.assign (← (rewriteFastStepProof (← Lean.instantiateMVars mSeg)).run)
            return gRem
      let bv64Ty := AtomSep.SymExecImpl.bv64Type
      let (gPk0, pkInit) ← LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step.packBalGoalRest? curGoal
      curGoal := gPk0
      let mut isPacked := pkInit
      for _ in [0 : 64] do
        if (← atStopOffRe1 curGoal stopOff) then break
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
            if (← atStopOffRe1 subGoal stopOff) then hit := true; break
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
          if (← atStopOffRe1 subGoal stopOff) then hit := true
          let (pcEnd, PEnd) ← subGoal.withContext do
            let endTy := (← Lean.instantiateMVars (← subGoal.getType)).cleanupAnnotations
            let (pcE, pE) := (endTy.getArg! 1, endTy.getArg! 2)
            unless (← Lean.Meta.isDefEq mPcNext pcE) && (← Lean.Meta.isDefEq mPNext pE) do
              throwError "fast_ntt768_to: chunk unify failed"
            subGoal.assign (Lean.mkApp3 (Lean.mkConst ``AtomSep.Reaches.refl) onExit pcE pE)
            Pure.pure (← Lean.instantiateMVars pcE, ← Lean.instantiateMVars pE)
          let chunkPrf ← (rewriteFastStepProof (← Lean.instantiateMVars mChunk)).run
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

@[local tactic re1FastSymStepTac]
private meta def elabRe1FastSymStep : Lean.Elab.Tactic.Tactic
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

@[local tactic re1FastSymBranchTac]
private meta def elabRe1FastSymBranch : Lean.Elab.Tactic.Tactic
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

open Arm64 (leBytes128 word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp Entails MachineRegs Reaches regsOwn ptsTo ptsToUninit subPState)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (samplePolyCbd2)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd (neonCbd2Poly16 neonCbd2Poly16_spec)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom shiftPl codeAtomLoaded_subslice_noRelocs)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs (decapsulateNeonAtom vec32ToBytes vec32SlotsFrom)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseBase (decaps_bytes_len cbd2CstSlots)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure (hwCbd2OutVec)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd (
  step_subAtom_lift_regs ptsTo_split128_64)
open LibsignalBinary.Proofs.Crypto.MlKem.AutoCbdEngine (
  fin2_cases fin3_cases pass_hNext uninit_split_off
  cbdE1PartARegs cbdE2PartARegs
  cbdUninit8 cbdUninit22 cbdUninit32 cbdUninit34
  ptsToUninit_eq_cbdUninit8 ptsToUninit_eq_cbdUninit22
  ptsToUninit_eq_cbdUninit32 ptsToUninit_eq_cbdUninit34
  cbdHalfSlots cbdPoly32Slots cbdSpill30Slots cbdPairsUninit cbdPairsPts
  cbdHalves_eq_poly32Slots cbdSpill30Slots_eq_vec32SlotsFrom
  cbdPairsUninit_eq_ptsToUninit cbdPairsPts_eq_ptsTo_vec32
  cbd2CstSlotsDec cbd2CstSlotsDec_to_uninit
  cbdEScratch26Uninit ptsToUninit_eq_cbdEScratch26)
open LibsignalBinary.Proofs.Crypto.MlKem.AutoCbdMacros (
  cbdBs64Slots cbdBs64Slots_eq_ptsTo cbd_e1_loop3_generic)

private theorem cbd2CstSlots_eq_dec (sp : BitVec 64) :
    cbd2CstSlots sp = cbd2CstSlotsDec sp 0x7f0 := rfl

/-! ## 1. Fast Slice, Uninit-Materialization & Pair-Slot Helpers -/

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

private noncomputable def checkSlicesRe1 (xs : List (BitVec 8)) (pos : Nat) :
    List (Nat × List (BitVec 8)) → Bool
  | [] => true
  | (start, target) :: rest =>
    let xs' := AtomSep.Process.fastDropBytes (start - pos) xs
    (AtomSep.Process.fastMatchBytes target xs').isSome && checkSlicesRe1 xs' start rest

private def SlicesMatchRe1 (orig : List (BitVec 8)) : List (Nat × List (BitVec 8)) → Prop
  | [] => True
  | (start, target) :: rest =>
    target = (orig.drop start).take target.length ∧ SlicesMatchRe1 orig rest

private def slicesSortedRe1 (pos : Nat) : List (Nat × List (BitVec 8)) → Bool
  | [] => true
  | (start, _) :: rest => decide (pos ≤ start) && slicesSortedRe1 start rest

private theorem checkSlicesRe1_sound :
    ∀ (orig : List (BitVec 8)) (pos : Nat) (slices : List (Nat × List (BitVec 8))),
      slicesSortedRe1 pos slices = true →
      checkSlicesRe1 (orig.drop pos) pos slices = true →
      SlicesMatchRe1 orig slices
  | _, _, [], _, _ => trivial
  | orig, pos, (start, target) :: rest, hsort, hchk => by
    simp only [slicesSortedRe1, Bool.and_eq_true, decide_eq_true_eq] at hsort
    simp only [checkSlicesRe1, Bool.and_eq_true] at hchk
    have hdrop : AtomSep.Process.fastDropBytes (start - pos) (orig.drop pos) = orig.drop start := by
      rw [AtomSep.Process.fastDropBytes_eq_drop, List.drop_drop, Nat.add_sub_cancel' hsort.1]
    refine ⟨?_, ?_⟩
    · have h1 := hchk.1; rw [hdrop] at h1
      cases hm : AtomSep.Process.fastMatchBytes target (orig.drop start) with
      | none => simp [hm] at h1
      | some rem => rw [AtomSep.Process.fastMatchBytes_sound target hm, List.take_left]
    · exact checkSlicesRe1_sound orig start rest hsort.2 (hdrop ▸ hchk.2)

private theorem slice_eq_of_len_re1 {orig target : List (BitVec 8)} {start len : Nat}
    (hm : target = (orig.drop start).take target.length)
    (hl : AtomSep.Process.fastLenBytes target = len := by rfl) :
    target = (orig.drop start).take len := by
  rw [AtomSep.Process.fastLenBytes_eq_length] at hl; exact hl ▸ hm

private def e1CbdBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x8c3c 0x06a8

private def e2CbdBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x935c 0x0614

private def e2SpillBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x9970 0x011c

set_option maxRecDepth 8000 in
private theorem re1_all_slices : SlicesMatchRe1 decapsulateNeonAtom.bytes
    [(0x8c3c, e1CbdBytes), (0x935c, e2CbdBytes), (0x9970, e2SpillBytes)] :=
  checkSlicesRe1_sound decapsulateNeonAtom.bytes 0 _ (by decide) rfl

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

private theorem cbdUninit8_eq_uninit16N (sp : BitVec 64) (off : Nat) : cbdUninit8 sp off = uninit16N sp off 8 := by
  dsimp only [cbdUninit8, uninit16N]; simp only [AtomSep.sepConj_emp, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd]
private theorem cbdUninit32_eq_uninit16N (sp : BitVec 64) (off : Nat) : cbdUninit32 sp off = uninit16N sp off 32 := by
  dsimp only [cbdUninit32, uninit16N]; simp only [AtomSep.sepConj_emp, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd]
private theorem reaches_cbdEScratch26_to_vecs {onExit : ProcessOutcome → Prop} {pc sp : BitVec 64}
    {off : Nat} {P : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ (f1 f2 : Nat → BitVec 128) (v15 : BitVec 128), Reaches onExit pc
      (vec16N sp off f1 17 ∗ ptsTo (sp + BitVec.ofNat 64 (off + 0x150)) .full (leBytes128 v15) ∗
        vec16N sp (off + 0x170) f2 3 ∗ ptsToUninit (sp + BitVec.ofNat 64 (off + 0x110)) 32 ∗
        ptsToUninit (sp + BitVec.ofNat 64 (off + 0x130)) 32 ∗ P) post) :
    Reaches onExit pc (cbdEScratch26Uninit sp off ∗ P) post := by
  have heq : cbdEScratch26Uninit sp off = (uninit16N sp off 17 ∗ ptsToUninit (sp + BitVec.ofNat 64 (off + 0x150)) 16 ∗
      uninit16N sp (off + 0x170) 3 ∗ ptsToUninit (sp + BitVec.ofNat 64 (off + 0x110)) 32 ∗
      ptsToUninit (sp + BitVec.ofNat 64 (off + 0x130)) 32) := by
    dsimp only [cbdEScratch26Uninit, uninit16N]
    simp only [AtomSep.sepConj_emp, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd, AtomSep.sepConj_assoc]
  rw [heq]
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninit16N_to_vec16N (off := off) (n := 17) fun f1 =>
    Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninit16_to_vec (addr := sp + BitVec.ofNat 64 (off + 0x150)) fun v15 =>
      Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninit16N_to_vec16N (off := off + 0x170) (n := 3) fun f2 =>
        Reaches.mono_pre (by sep_perm) (h f1 f2 v15))))
private def cbdHalfPairsUninit (dst : BitVec 64) : SepProp :=
  ptsToUninit dst 32 ∗ ptsToUninit (dst + 0x20#64) 32 ∗ ptsToUninit (dst + 0x40#64) 32 ∗ ptsToUninit (dst + 0x60#64) 32 ∗
  ptsToUninit (dst + 0x80#64) 32 ∗ ptsToUninit (dst + 0xa0#64) 32 ∗ ptsToUninit (dst + 0xc0#64) 32 ∗ ptsToUninit (dst + 0xe0#64) 32
private def cbdHalfPairsPts (dst : BitVec 64) (f : Fin 16 → BitVec 128) : SepProp :=
  ptsTo dst .full (leBytes128 (f ⟨0, by decide⟩) ++ leBytes128 (f ⟨1, by decide⟩)) ∗ ptsTo (dst + 0x20#64) .full (leBytes128 (f ⟨2, by decide⟩) ++ leBytes128 (f ⟨3, by decide⟩)) ∗
  ptsTo (dst + 0x40#64) .full (leBytes128 (f ⟨4, by decide⟩) ++ leBytes128 (f ⟨5, by decide⟩)) ∗ ptsTo (dst + 0x60#64) .full (leBytes128 (f ⟨6, by decide⟩) ++ leBytes128 (f ⟨7, by decide⟩)) ∗
  ptsTo (dst + 0x80#64) .full (leBytes128 (f ⟨8, by decide⟩) ++ leBytes128 (f ⟨9, by decide⟩)) ∗ ptsTo (dst + 0xa0#64) .full (leBytes128 (f ⟨10, by decide⟩) ++ leBytes128 (f ⟨11, by decide⟩)) ∗
  ptsTo (dst + 0xc0#64) .full (leBytes128 (f ⟨12, by decide⟩) ++ leBytes128 (f ⟨13, by decide⟩)) ∗ ptsTo (dst + 0xe0#64) .full (leBytes128 (f ⟨14, by decide⟩) ++ leBytes128 (f ⟨15, by decide⟩))
private theorem ptsTo_pair16_eq (base : BitVec 64) (u v : BitVec 128) :
    ptsTo base .full (leBytes128 u ++ leBytes128 v) = (ptsTo base .full (leBytes128 u) ∗ ptsTo (base + 0x10#64) .full (leBytes128 v)) := by
  rw [AtomSep.ptsTo_append (by simp), AtomSep.length_leBytes128]
private theorem cbdHalfPairsPts_eq_cbdHalfSlots (sp : BitVec 64) (off : Nat) (f : Fin 16 → BitVec 128) :
    cbdHalfPairsPts (sp + BitVec.ofNat 64 off) f = cbdHalfSlots sp off f := by
  dsimp only [cbdHalfPairsPts, cbdHalfSlots]; simp only [ptsTo_pair16_eq, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_zero, AtomSep.sepConj_assoc]
private theorem bupd_ptsTo32_cons {addr : BitVec 64} {u v : BitVec 128} {P Q : SepProp} (h : P ⊢ |==> Q) :
    (ptsTo addr .full (leBytes128 u ++ leBytes128 v) ∗ P) ⊢ |==> (ptsToUninit addr 32 ∗ Q) :=
  AtomSep.Entails.trans (AtomSep.sepConj_mono (by simpa [List.length_append, AtomSep.length_leBytes128] using AtomSep.ptsTo_uninit_of_full addr (leBytes128 u ++ leBytes128 v)) h) (AtomSep.bupd_sepConj _ _)
private theorem cbdHalfSlots_to_pairsUninit (sp : BitVec 64) (off : Nat) (f : Fin 16 → BitVec 128) :
    cbdHalfSlots sp off f ⊢ |==> cbdHalfPairsUninit (sp + BitVec.ofNat 64 off) := by
  rw [← cbdHalfPairsPts_eq_cbdHalfSlots sp off f]; dsimp only [cbdHalfPairsPts, cbdHalfPairsUninit]
  repeat refine bupd_ptsTo32_cons ?_
  simpa [List.length_append, AtomSep.length_leBytes128] using AtomSep.ptsTo_uninit_of_full ((sp + BitVec.ofNat 64 off) + 0xe0#64) (leBytes128 (f ⟨14, by decide⟩) ++ leBytes128 (f ⟨15, by decide⟩))
private def cbdPairsUninitAt (dst : BitVec 64) : SepProp :=
  ptsToUninit dst 32 ∗ ptsToUninit (dst + 0x20#64) 32 ∗ ptsToUninit (dst + 0x40#64) 32 ∗ ptsToUninit (dst + 0x60#64) 32 ∗
  ptsToUninit (dst + 0x80#64) 32 ∗ ptsToUninit (dst + 0xa0#64) 32 ∗ ptsToUninit (dst + 0xc0#64) 32 ∗ ptsToUninit (dst + 0xe0#64) 32 ∗
  ptsToUninit (dst + 0x100#64) 32 ∗ ptsToUninit (dst + 0x120#64) 32 ∗ ptsToUninit (dst + 0x140#64) 32 ∗ ptsToUninit (dst + 0x160#64) 32 ∗
  ptsToUninit (dst + 0x180#64) 32 ∗ ptsToUninit (dst + 0x1a0#64) 32 ∗ ptsToUninit (dst + 0x1c0#64) 32 ∗ ptsToUninit (dst + 0x1e0#64) 32
private def cbdPairsPtsAt (dst : BitVec 64) (vecs : Fin 32 → BitVec 128) : SepProp :=
  ptsTo dst .full (leBytes128 (vecs ⟨0, by decide⟩) ++ leBytes128 (vecs ⟨1, by decide⟩)) ∗ ptsTo (dst + 0x20#64) .full (leBytes128 (vecs ⟨2, by decide⟩) ++ leBytes128 (vecs ⟨3, by decide⟩)) ∗
  ptsTo (dst + 0x40#64) .full (leBytes128 (vecs ⟨4, by decide⟩) ++ leBytes128 (vecs ⟨5, by decide⟩)) ∗ ptsTo (dst + 0x60#64) .full (leBytes128 (vecs ⟨6, by decide⟩) ++ leBytes128 (vecs ⟨7, by decide⟩)) ∗
  ptsTo (dst + 0x80#64) .full (leBytes128 (vecs ⟨8, by decide⟩) ++ leBytes128 (vecs ⟨9, by decide⟩)) ∗ ptsTo (dst + 0xa0#64) .full (leBytes128 (vecs ⟨10, by decide⟩) ++ leBytes128 (vecs ⟨11, by decide⟩)) ∗
  ptsTo (dst + 0xc0#64) .full (leBytes128 (vecs ⟨12, by decide⟩) ++ leBytes128 (vecs ⟨13, by decide⟩)) ∗ ptsTo (dst + 0xe0#64) .full (leBytes128 (vecs ⟨14, by decide⟩) ++ leBytes128 (vecs ⟨15, by decide⟩)) ∗
  ptsTo (dst + 0x100#64) .full (leBytes128 (vecs ⟨16, by decide⟩) ++ leBytes128 (vecs ⟨17, by decide⟩)) ∗ ptsTo (dst + 0x120#64) .full (leBytes128 (vecs ⟨18, by decide⟩) ++ leBytes128 (vecs ⟨19, by decide⟩)) ∗
  ptsTo (dst + 0x140#64) .full (leBytes128 (vecs ⟨20, by decide⟩) ++ leBytes128 (vecs ⟨21, by decide⟩)) ∗ ptsTo (dst + 0x160#64) .full (leBytes128 (vecs ⟨22, by decide⟩) ++ leBytes128 (vecs ⟨23, by decide⟩)) ∗
  ptsTo (dst + 0x180#64) .full (leBytes128 (vecs ⟨24, by decide⟩) ++ leBytes128 (vecs ⟨25, by decide⟩)) ∗ ptsTo (dst + 0x1a0#64) .full (leBytes128 (vecs ⟨26, by decide⟩) ++ leBytes128 (vecs ⟨27, by decide⟩)) ∗
  ptsTo (dst + 0x1c0#64) .full (leBytes128 (vecs ⟨28, by decide⟩) ++ leBytes128 (vecs ⟨29, by decide⟩)) ∗ ptsTo (dst + 0x1e0#64) .full (leBytes128 (vecs ⟨30, by decide⟩) ++ leBytes128 (vecs ⟨31, by decide⟩))
private theorem cbdPairsUninitAt_eq (sp : BitVec 64) (off : Nat) : cbdPairsUninitAt (sp + BitVec.ofNat 64 off) = cbdPairsUninit sp off := by
  dsimp only [cbdPairsUninitAt, cbdPairsUninit]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_zero]
private theorem cbdPairsPtsAt_eq (sp : BitVec 64) (off : Nat) (vecs : Fin 32 → BitVec 128) : cbdPairsPtsAt (sp + BitVec.ofNat 64 off) vecs = cbdPairsPts sp off vecs := by
  dsimp only [cbdPairsPtsAt, cbdPairsPts]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_zero]

/-! ## 2. `e1[0..2]` 3-Iteration AdvSIMD `cbd2` Loop (`+0x8c3c .. +0x92e4`, Sub-Atom `311`) -/

private def e1CbdSubAtom : CodeAtom := subAtom 311 e1CbdBytes
set_option maxRecDepth 8192 in #derive_wtree_norel_re1 e1CbdSubAtom
set_option maxRecDepth 8192 in #derive_ntt_cached_re1 e1CbdSubAtom

private theorem e1CbdBytes_eq :
    e1CbdBytes = (decapsulateNeonAtom.bytes.drop 0x8c3c).take 0x06a8 :=
  slice_eq_of_len_re1 re1_all_slices.1

private theorem e1CbdSub_loaded (pl : LinkPlacement) :
    CodeAtomLoaded decapsulateNeonAtom pl ⊢
      CodeAtomLoaded e1CbdSubAtom
        (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x8c3c#64)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x06a8) e1CbdBytes_eq (by decide) (by decide) (by decide)
    (by rw [decaps_bytes_len]; omega) (by decide)

private def e1CopyBodyBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x9214 0x00cc

private def e1CopyBodySubAtom : CodeAtom := subAtom 314 e1CopyBodyBytes
#derive_ntt_cached_re1 e1CopyBodySubAtom

private theorem e1CopyBodySub_loaded (plSub : LinkPlacement) :
    CodeAtomLoaded e1CbdSubAtom plSub ⊢
      CodeAtomLoaded e1CopyBodySubAtom
        (shiftPl plSub (plSub.atomAddr e1CbdSubAtom.id + 0x05d8#64)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x00cc)
    (fast_slice_eq rfl rfl) (by decide) (by decide) (by decide)
    (by rw [show e1CbdSubAtom.bytes.length = 0x06a8 from by
        change e1CbdBytes.length = 0x06a8
        rw [← AtomSep.Process.fastLenBytes_eq_length]; rfl]; decide) (by decide)

set_option maxHeartbeats 400000 in
set_option maxRecDepth 500000 in
private theorem step_e1_partA {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp curPtr : BitVec 64} {bs64 : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr12 : rb0.x12 = curPtr) (hbs64 : bs64.length = 64)
    (hNext : ∀ rbS : MachineRegs,
      Reaches onExit (plSub.atomAddr e1CbdSubAtom.id + 0x01b4#64)
        (CodeAtomLoaded e1CbdSubAtom plSub ∗
          regsOwn (cbdE1PartARegs rb0 rbS (curPtr + 0x40#64)
            (sp + BitVec.ofNat 64 0x780) (sp + BitVec.ofNat 64 0x760) bs64) ∗
          cbd2CstSlotsDec sp 0x7f0 ∗ ptsTo curPtr .full bs64 ∗ R) post) :
    Reaches onExit (plSub.atomAddr e1CbdSubAtom.id + 0x0090#64)
      (CodeAtomLoaded e1CbdSubAtom plSub ∗
        regsOwn rb0 ∗ cbd2CstSlotsDec sp 0x7f0 ∗ ptsTo curPtr .full bs64 ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x12 := curPtr } := by cases rb0; simp_all
  rw [hrb]; dsimp only [cbd2CstSlotsDec, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  fast_ntt768_to 0x01b4
  bupd_match_state [cbd2CstSlotsDec] (fun rbS =>
    CodeAtomLoaded e1CbdSubAtom plSub ∗
      regsOwn (cbdE1PartARegs rb0 rbS (curPtr + 0x40#64)
        (sp + BitVec.ofNat 64 0x780) (sp + BitVec.ofNat 64 0x760) bs64) ∗
      cbd2CstSlotsDec sp 0x7f0 ∗ ptsTo curPtr .full bs64 ∗ R)
  rotate_right 1
  · exact hNext _
  · unfold cbdE1PartARegs; rw [hrsp]; rfl
  all_goals rfl

set_option maxHeartbeats 800000 in
set_option maxRecDepth 500000 in
private theorem step_e1_partB_core {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp stagPtr x11In nextPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 rbSA : MachineRegs) (bs64 : List (BitVec 8))
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr20 : rb0.x20 = stagPtr) (hr11 : rb0.x11 = x11In)
    (hNext : ∀ rbSB : MachineRegs,
      Reaches onExit (plSub.atomAddr e1CbdSubAtom.id + 0x05d0#64)
        (CodeAtomLoaded e1CbdSubAtom plSub ∗
          regsOwn { rb0 with
            x11 := x11In + 0x100#64, x12 := nextPtr,
            x13 := stagPtr + x11In, x14 := sp + BitVec.ofNat 64 0x780,
            pstate := subPState (x11In + 0x100#64) 0x200#64,
            fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
          cbd2CstSlotsDec sp 0x7f0 ∗ cbdEScratch26Uninit sp 0x650 ∗
          cbdHalfPairsPts (stagPtr + x11In) (hwCbd2OutVec bs64) ∗ R) post) :
    Reaches onExit (plSub.atomAddr e1CbdSubAtom.id + 0x01b4#64)
      (CodeAtomLoaded e1CbdSubAtom plSub ∗
        regsOwn (cbdE1PartARegs rb0 rbSA nextPtr
          (sp + BitVec.ofNat 64 0x780) (sp + BitVec.ofNat 64 0x760) bs64) ∗
        cbd2CstSlotsDec sp 0x7f0 ∗ cbdEScratch26Uninit sp 0x650 ∗
        cbdHalfPairsUninit (stagPtr + x11In) ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x20 := stagPtr, x11 := x11In } := by cases rb0; simp_all
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _)
    (reaches_cbdEScratch26_to_vecs (sp := sp) (off := 0x650) fun f1 f2 v15 => ?_)
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    CodeAtomLoaded e1CbdSubAtom plSub ∗
      regsOwn (cbdE1PartARegs rb0 rbSA nextPtr
        (sp + BitVec.ofNat 64 0x780) (sp + BitVec.ofNat 64 0x760) bs64) ∗
      cbd2CstSlotsDec sp 0x7f0 ∗ vec16N sp 0x650 f1 17 ∗
      ptsTo (sp + BitVec.ofNat 64 (0x650 + 0x150)) .full (leBytes128 v15) ∗
      vec16N sp (0x650 + 0x170) f2 3 ∗
      ptsToUninit (sp + BitVec.ofNat 64 (0x650 + 0x110)) 32 ∗
      ptsToUninit (sp + BitVec.ofNat 64 (0x650 + 0x130)) 32 ∗
      cbdHalfPairsUninit (stagPtr + x11In) ∗ R) ?_
  unfold cbdE1PartARegs; rw [hrb]
  dsimp only [cbd2CstSlotsDec, vec16N, cbdHalfPairsUninit, AtomSep.sepConj_emp,
    Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  fast_ntt768_to 0x05d0
  bupd_match_state [cbd2CstSlotsDec, cbdEScratch26Uninit, cbdHalfPairsPts] (fun rbSB =>
    CodeAtomLoaded e1CbdSubAtom plSub ∗
      regsOwn { rb0 with
        x11 := x11In + 0x100#64, x12 := nextPtr,
        x13 := stagPtr + x11In, x14 := sp + BitVec.ofNat 64 0x780,
        pstate := subPState (x11In + 0x100#64) 0x200#64,
        fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
      cbd2CstSlotsDec sp 0x7f0 ∗ cbdEScratch26Uninit sp 0x650 ∗
      cbdHalfPairsPts (stagPtr + x11In) (hwCbd2OutVec bs64) ∗ R)
  rotate_right 1
  · refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; exact Entails.refl _
  close_bupd_eqs

private theorem step_e1_partB {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (half : Fin 2) {sp nextPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 rbSA : MachineRegs) (bs64 : List (BitVec 8)) (initH : Fin 16 → BitVec 128)
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr20 : rb0.x20 = sp + BitVec.ofNat 64 0x2ed0)
    (hr11 : rb0.x11 = BitVec.ofNat 64 (0x100 * half.val))
    (hNext : ∀ rbSB : MachineRegs,
      Reaches onExit (plSub.atomAddr e1CbdSubAtom.id + if half.val = 0 then 0x0090#64 else 0x05d4#64)
        (CodeAtomLoaded e1CbdSubAtom plSub ∗
          regsOwn { rb0 with
            x11 := BitVec.ofNat 64 (0x100 * (half.val + 1)), x12 := nextPtr,
            x13 := sp + BitVec.ofNat 64 (0x2ed0 + 0x100 * half.val),
            x14 := sp + BitVec.ofNat 64 0x780,
            pstate := subPState (BitVec.ofNat 64 (0x100 * (half.val + 1))) 0x200#64,
            fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
          cbd2CstSlotsDec sp 0x7f0 ∗ cbdEScratch26Uninit sp 0x650 ∗
          cbdHalfSlots sp (0x2ed0 + 0x100 * half.val) (hwCbd2OutVec bs64) ∗ R) post) :
    Reaches onExit (plSub.atomAddr e1CbdSubAtom.id + 0x01b4#64)
      (CodeAtomLoaded e1CbdSubAtom plSub ∗
        regsOwn (cbdE1PartARegs rb0 rbSA nextPtr
          (sp + BitVec.ofNat 64 0x780) (sp + BitVec.ofNat 64 0x760) bs64) ∗
        cbd2CstSlotsDec sp 0x7f0 ∗ cbdEScratch26Uninit sp 0x650 ∗
        cbdHalfSlots sp (0x2ed0 + 0x100 * half.val) initH ∗ R) post := by
  have hdst : (sp + BitVec.ofNat 64 0x2ed0) + BitVec.ofNat 64 (0x100 * half.val) =
      sp + BitVec.ofNat 64 (0x2ed0 + 0x100 * half.val) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine AtomSep.Reaches.bupd_in_pre (by sep_frame; exact Entails.refl _)
    (cbdHalfSlots_to_pairsUninit sp (0x2ed0 + 0x100 * half.val) initH) ?_
  rw [← hdst]
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _)
    (step_e1_partB_core rb0 rbSA bs64 hsp hrsp hr20 hr11 fun rbSB => ?_)
  rw [hdst, cbdHalfPairsPts_eq_cbdHalfSlots sp (0x2ed0 + 0x100 * half.val) (hwCbd2OutVec bs64)]
  rcases fin2_cases half with hHalf | hHalf <;> subst hHalf
  all_goals
    dsimp only [Nat.mul_zero, Nat.add_zero, Nat.reduceMul, Nat.reduceAdd, BitVec.ofNat_eq_ofNat] at hNext ⊢
    fast_sym_branch hbr
    dsimp only [Nat.reduceEqDiff, ↓reduceIte, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd] at hNext ⊢
    refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; sep_perm

private theorem step_e1_half {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (half : Fin 2) {sp curPtr : BitVec 64} {bs64 : List (BitVec 8)} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (initH : Fin 16 → BitVec 128) (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr20 : rb0.x20 = sp + BitVec.ofNat 64 0x2ed0)
    (hr11 : rb0.x11 = BitVec.ofNat 64 (0x100 * half.val)) (hr12 : rb0.x12 = curPtr)
    (hbs64 : bs64.length = 64)
    (hNext : ∀ rbSB : MachineRegs,
      Reaches onExit (plSub.atomAddr e1CbdSubAtom.id + if half.val = 0 then 0x0090#64 else 0x05d4#64)
        (CodeAtomLoaded e1CbdSubAtom plSub ∗
          regsOwn { rb0 with
            x11 := BitVec.ofNat 64 (0x100 * (half.val + 1)), x12 := curPtr + 0x40#64,
            x13 := sp + BitVec.ofNat 64 (0x2ed0 + 0x100 * half.val),
            x14 := sp + BitVec.ofNat 64 0x780,
            pstate := subPState (BitVec.ofNat 64 (0x100 * (half.val + 1))) 0x200#64,
            fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
          cbd2CstSlotsDec sp 0x7f0 ∗ cbdEScratch26Uninit sp 0x650 ∗
          cbdHalfSlots sp (0x2ed0 + 0x100 * half.val) (hwCbd2OutVec bs64) ∗
          ptsTo curPtr .full bs64 ∗ R) post) :
    Reaches onExit (plSub.atomAddr e1CbdSubAtom.id + 0x0090#64)
      (CodeAtomLoaded e1CbdSubAtom plSub ∗
        regsOwn rb0 ∗ cbd2CstSlotsDec sp 0x7f0 ∗ cbdEScratch26Uninit sp 0x650 ∗
        cbdHalfSlots sp (0x2ed0 + 0x100 * half.val) initH ∗
        ptsTo curPtr .full bs64 ∗ R) post := by
  refine Reaches.mono_pre (by sep_frame; exact AtomSep.Entails.refl _)
    (step_e1_partA rb0 hsp hrsp hr12 hbs64 fun rbSA =>
      Reaches.mono_pre (by sep_frame; exact AtomSep.Entails.refl _)
        (step_e1_partB half rb0 rbSA bs64 initH hsp hrsp hr20 hr11 fun rbSB =>
          Reaches.mono_pre (by sep_perm) (hNext rbSB)))

set_option maxHeartbeats 600000 in
set_option maxRecDepth 500000 in
private theorem step_e1_copy_body {onExit : ProcessOutcome → Prop} {plBody : LinkPlacement}
    {sp dstPtr x9In x10In : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (vecs : Fin 32 → BitVec 128) (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr11 : rb0.x11 = dstPtr) (hr9 : rb0.x9 = x9In) (hr10 : rb0.x10 = x10In)
    (hNext : ∀ rbC : MachineRegs,
      Reaches onExit (plBody.atomAddr e1CopyBodySubAtom.id + 0x00cc#64)
        (CodeAtomLoaded e1CopyBodySubAtom plBody ∗
          regsOwn { rb0 with
            x8 := x10In, x9 := x9In + 0x80#64, x11 := dstPtr,
            pstate := subPState x10In 3#64, fpsr := rbC.fpsr, simd := rbC.simd } ∗
          cbdUninit32 sp 0x2ed0 ∗ cbdPairsPtsAt dstPtr vecs ∗ R) post) :
    Reaches onExit (plBody.atomAddr e1CopyBodySubAtom.id)
      (CodeAtomLoaded e1CopyBodySubAtom plBody ∗
        regsOwn rb0 ∗ cbdPoly32Slots sp 0x2ed0 vecs ∗ cbdPairsUninitAt dstPtr ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x11 := dstPtr, x9 := x9In, x10 := x10In } := by cases rb0; simp_all
  rw [hrb]
  dsimp only [cbdPoly32Slots, cbdPairsUninitAt, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  fast_ntt768_to 0x00cc
  bupd_match_state [cbdUninit32, cbdPairsPtsAt] (fun rbC =>
    CodeAtomLoaded e1CopyBodySubAtom plBody ∗
      regsOwn { rb0 with
        x8 := x10In, x9 := x9In + 0x80#64, x11 := dstPtr,
        pstate := subPState x10In 3#64, fpsr := rbC.fpsr, simd := rbC.simd } ∗
      cbdUninit32 sp 0x2ed0 ∗ cbdPairsPtsAt dstPtr vecs ∗ R)
  rotate_right 1
  · refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; exact Entails.refl _
  close_bupd_eqs

private theorem step_e1_copy {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (iter : Fin 3) {sp : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (vecs : Fin 32 → BitVec 128) (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr19 : rb0.x19 = sp + BitVec.ofNat 64 0x5160)
    (hr8 : rb0.x8 = BitVec.ofNat 64 iter.val)
    (hr9 : rb0.x9 = sp + BitVec.ofNat 64 (0x5800 + 0x80 * iter.val))
    (hr10 : rb0.x10 = BitVec.ofNat 64 (iter.val + 1))
    (hNext : ∀ rbC : MachineRegs,
      Reaches onExit (if iter.val < 2 then plSub.atomAddr e1CbdSubAtom.id
                      else plSub.atomAddr e1CbdSubAtom.id + 0x06a8#64)
        (CodeAtomLoaded e1CbdSubAtom plSub ∗
          regsOwn { rb0 with
            x8 := BitVec.ofNat 64 (iter.val + 1),
            x9 := sp + BitVec.ofNat 64 (0x5800 + 0x80 * (iter.val + 1)),
            x11 := sp + BitVec.ofNat 64 (0x5160 + 0x200 * iter.val),
            pstate := subPState (BitVec.ofNat 64 (iter.val + 1)) 3#64,
            fpsr := rbC.fpsr, simd := rbC.simd } ∗
          cbdUninit32 sp 0x2ed0 ∗ cbdPairsPts sp (0x5160 + 0x200 * iter.val) vecs ∗ R) post) :
    Reaches onExit (plSub.atomAddr e1CbdSubAtom.id + 0x05d4#64)
      (CodeAtomLoaded e1CbdSubAtom plSub ∗
        regsOwn rb0 ∗ cbdPoly32Slots sp 0x2ed0 vecs ∗
        cbdPairsUninit sp (0x5160 + 0x200 * iter.val) ∗ R) post := by
  have hsh : (sp + BitVec.ofNat 64 0x5160) + (BitVec.ofNat 64 iter.val <<< 9) =
      sp + BitVec.ofNat 64 (0x5160 + 0x200 * iter.val) := by
    rcases fin3_cases iter with h | h | h <;> subst h <;> rw [BitVec.add_assoc] <;> rfl
  have hrb1 : rb0 = { rb0 with x19 := sp + BitVec.ofNat 64 0x5160, x8 := BitVec.ofNat 64 iter.val } := by
    cases rb0; simp_all
  rw [hrb1]
  fast_sym_step
  have hrb1' :
      ({ rb0 with
        x19 := sp + BitVec.ofNat 64 0x5160, x8 := BitVec.ofNat 64 iter.val,
        x11 := (sp + BitVec.ofNat 64 0x5160) + (BitVec.ofNat 64 iter.val <<< 9) } : MachineRegs) =
      { rb0 with x11 := sp + BitVec.ofNat 64 (0x5160 + 0x200 * iter.val) } := by
    rw [hsh]; cases rb0; simp_all
  rw [hrb1']
  have h9add : (sp + BitVec.ofNat 64 (0x5800 + 0x80 * iter.val)) + 0x80#64 =
      sp + BitVec.ofNat 64 (0x5800 + 0x80 * (iter.val + 1)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add,
        show 0x5800 + 0x80 * iter.val + 0x80 = 0x5800 + 0x80 * (iter.val + 1) by omega]
  rw [← cbdPairsUninitAt_eq sp (0x5160 + 0x200 * iter.val)]
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    CodeAtomLoaded e1CbdSubAtom plSub ∗
      (regsOwn { rb0 with x11 := sp + BitVec.ofNat 64 (0x5160 + 0x200 * iter.val) } ∗
        cbdPoly32Slots sp 0x2ed0 vecs ∗
        cbdPairsUninitAt (sp + BitVec.ofNat 64 (0x5160 + 0x200 * iter.val))) ∗ R) ?_
  refine step_subAtom_lift_regs (len := 0x00cc)
    (ExitPre := fun rbC =>
      regsOwn { rb0 with
        x8 := BitVec.ofNat 64 (iter.val + 1),
        x9 := sp + BitVec.ofNat 64 (0x5800 + 0x80 * (iter.val + 1)),
        x11 := sp + BitVec.ofNat 64 (0x5160 + 0x200 * iter.val),
        pstate := subPState (BitVec.ofNat 64 (iter.val + 1)) 3#64,
        fpsr := rbC.fpsr, simd := rbC.simd } ∗
      cbdUninit32 sp 0x2ed0 ∗ cbdPairsPtsAt (sp + BitVec.ofNat 64 (0x5160 + 0x200 * iter.val)) vecs)
    (e1CopyBodySub_loaded plSub) (by rw [BitVec.add_assoc]; rfl) (fun R' hDone => ?_) fun rbC => ?_
  · refine Reaches.mono_pre (by sep_perm)
      (step_e1_copy_body { rb0 with x11 := sp + BitVec.ofNat 64 (0x5160 + 0x200 * iter.val) }
        vecs hsp hrsp rfl hr9 hr10 fun rbC => ?_)
    rw [h9add]; exact Reaches.mono_pre (by sep_perm) (hDone rbC)
  · rw [cbdPairsPtsAt_eq sp (0x5160 + 0x200 * iter.val) vecs]
    rcases fin3_cases iter with h | h | h <;> subst h
    all_goals
      dsimp only [Nat.mul_zero, Nat.add_zero, Nat.reduceMul, Nat.reduceAdd,
        BitVec.ofNat_eq_ofNat] at hNext ⊢
      fast_sym_branch hbr; try simp only [BitVec.add_zero]
      refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
      subst hr; sep_perm

set_option maxHeartbeats 400000 in
set_option maxRecDepth 500000 in
private theorem step_e1_zero {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (rb0 : MachineRegs) {sp inPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hrsp : rb0.sp = sp)
    (hr20 : rb0.x20 = sp + BitVec.ofNat 64 0x2ed0) (hr9 : rb0.x9 = inPtr)
    (hNext : ∀ rbH : MachineRegs,
      Reaches onExit (plSub.atomAddr e1CbdSubAtom.id + 0x0090#64)
        (CodeAtomLoaded e1CbdSubAtom plSub ∗
          regsOwn { rb0 with
            x10 := rb0.x8 + 1#64, x11 := 0#64, x12 := inPtr,
            pstate := rbH.pstate, fpsr := rbH.fpsr, simd := rbH.simd } ∗
          cbdHalfSlots sp 0x2ed0 (fun _ => 0#128) ∗
          cbdHalfSlots sp (0x2ed0 + 0x100) (fun _ => 0#128) ∗ R) post) :
    Reaches onExit (plSub.atomAddr e1CbdSubAtom.id)
      (CodeAtomLoaded e1CbdSubAtom plSub ∗ regsOwn rb0 ∗ cbdUninit32 sp 0x2ed0 ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x20 := sp + BitVec.ofNat 64 0x2ed0, x9 := inPtr } := by
    cases rb0; simp_all
  rw [cbdUninit32_eq_uninit16N]
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninit16N_to_vec16N fun f => ?_)
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    CodeAtomLoaded e1CbdSubAtom plSub ∗ regsOwn rb0 ∗ vec16N sp 0x2ed0 f 32 ∗ R) ?_
  rw [hrb]
  dsimp only [vec16N, AtomSep.sepConj_emp, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  fast_ntt768_to 0x0090
  bupd_match_state [cbdHalfSlots] (fun rbH =>
    CodeAtomLoaded e1CbdSubAtom plSub ∗
      regsOwn { rb0 with
        x10 := rb0.x8 + 1#64, x11 := 0#64, x12 := inPtr,
        pstate := rbH.pstate, fpsr := rbH.fpsr, simd := rbH.simd } ∗
      cbdHalfSlots sp 0x2ed0 (fun _ => 0#128) ∗
      cbdHalfSlots sp (0x2ed0 + 0x100) (fun _ => 0#128) ∗ R)
  rotate_right 1
  · refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; exact Entails.refl _
  close_bupd_eqs

section SubCombineE1
attribute [local irreducible]
  cbd2CstSlots cbd2CstSlotsDec cbdEScratch26Uninit cbdHalfSlots cbdPoly32Slots cbdUninit32
  cbdPairsUninit cbdPairsPts hwCbd2OutVec neonCbd2Poly16 PolyVec128

mk_cbd_e1_comb step_e1_body step_e1_iter
  step_e1_zero step_e1_half step_e1_copy
  e1CbdSubAtom cbd2CstSlotsDec 0x7f0 cbdEScratch26Uninit 0x650
  0x2ed0 0x5160 0x5800 0x780 x20 3 2

/-- Full 3-iteration `e1[0..2]` `cbd2` loop (`+0x8c3c` -> `+0x92e4`). -/
theorem step_e1_cbd2_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) {sp : BitVec 64} {prf3 prf4 prf5 : List (BitVec 8)} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr8 : rb0.x8 = 0#64) (hr9 : rb0.x9 = sp + 0x5800#64)
    (hr19 : rb0.x19 = sp + 0x5160#64) (hr20 : rb0.x20 = sp + 0x2ed0#64)
    (hp3 : prf3.length = 128) (hp4 : prf4.length = 128) (hp5 : prf5.length = 128)
    (hNext : ∀ rbS' : MachineRegs,
      PolyBounded16 2 (neonCbd2Poly16 prf3) →
      PolyRepresents (neonCbd2Poly16 prf3) (samplePolyCbd2 prf3) →
      PolyBounded16 2 (neonCbd2Poly16 prf4) →
      PolyRepresents (neonCbd2Poly16 prf4) (samplePolyCbd2 prf4) →
      PolyBounded16 2 (neonCbd2Poly16 prf5) →
      PolyRepresents (neonCbd2Poly16 prf5) (samplePolyCbd2 prf5) →
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x92e4#64)
        (CodeAtomLoaded decapsulateNeonAtom pl ∗
          regsOwn { rb0 with
            x8 := 3#64, x9 := sp + 0x5980#64, x10 := 3#64, x11 := sp + 0x5560#64,
            x12 := sp + 0x5980#64, x13 := sp + 0x2fd0#64, x14 := sp + 0x780#64,
            pstate := rbS'.pstate, fpsr := rbS'.fpsr, simd := rbS'.simd } ∗
          cbd2CstSlots sp ∗ ptsToUninit (sp + 0x650#64) 0x1a0 ∗
          ptsToUninit (sp + 0x2ed0#64) 0x200 ∗
          ptsTo (sp + 0x5160#64) .full (vec32ToBytes (PolyVec128 (neonCbd2Poly16 prf3))) ∗
          ptsTo (sp + 0x5360#64) .full (vec32ToBytes (PolyVec128 (neonCbd2Poly16 prf4))) ∗
          ptsTo (sp + 0x5560#64) .full (vec32ToBytes (PolyVec128 (neonCbd2Poly16 prf5))) ∗
          ptsTo (sp + 0x5800#64) .full prf3 ∗ ptsTo (sp + 0x5880#64) .full prf4 ∗
          ptsTo (sp + 0x5900#64) .full prf5 ∗ R) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x8c3c#64)
      (CodeAtomLoaded decapsulateNeonAtom pl ∗
        regsOwn rb0 ∗ cbd2CstSlots sp ∗ ptsToUninit (sp + 0x650#64) 0x1a0 ∗
        ptsToUninit (sp + 0x2ed0#64) 0x200 ∗
        ptsToUninit (sp + 0x5160#64) 0x200 ∗ ptsToUninit (sp + 0x5360#64) 0x200 ∗
        ptsToUninit (sp + 0x5560#64) 0x200 ∗
        ptsTo (sp + 0x5800#64) .full prf3 ∗ ptsTo (sp + 0x5880#64) .full prf4 ∗
        ptsTo (sp + 0x5900#64) .full prf5 ∗ R) post := by
  have ⟨hb3, hr3⟩ := neonCbd2Poly16_spec hp3
  have ⟨hb4, hr4⟩ := neonCbd2Poly16_spec hp4
  have ⟨hb5, hr5⟩ := neonCbd2Poly16_spec hp5
  rw [cbd2CstSlots_eq_dec sp, ptsToUninit_eq_cbdEScratch26 sp 0x650, ptsToUninit_eq_cbdUninit32 sp 0x2ed0,
      cbdPairsUninit_eq_ptsToUninit sp 0x5160, cbdPairsUninit_eq_ptsToUninit sp 0x5360,
      cbdPairsUninit_eq_ptsToUninit sp 0x5560]
  dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    CodeAtomLoaded decapsulateNeonAtom pl ∗
      (regsOwn rb0 ∗ cbd2CstSlotsDec sp 0x7f0 ∗ cbdEScratch26Uninit sp 0x650 ∗ cbdUninit32 sp 0x2ed0 ∗
        cbdPairsUninit sp 0x5160 ∗ cbdPairsUninit sp 0x5360 ∗ cbdPairsUninit sp 0x5560 ∗
        ptsTo (sp + 0x5800#64) .full prf3 ∗ ptsTo (sp + 0x5880#64) .full prf4 ∗
        ptsTo (sp + 0x5900#64) .full prf5) ∗
      (ptsToUninit (sp + 0x7b0#64) 16 ∗ R)) ?_
  refine step_subAtom_lift_regs (len := 0x06a8)
    (ExitPre := fun rbS' =>
      regsOwn { rb0 with
        x8 := 3#64, x9 := sp + 0x5980#64, x10 := 3#64, x11 := sp + 0x5560#64,
        x12 := sp + 0x5980#64, x13 := sp + 0x2fd0#64, x14 := sp + 0x780#64,
        pstate := rbS'.pstate, fpsr := rbS'.fpsr, simd := rbS'.simd } ∗
      cbd2CstSlotsDec sp 0x7f0 ∗ cbdEScratch26Uninit sp 0x650 ∗ cbdUninit32 sp 0x2ed0 ∗
      cbdPairsPts sp 0x5160 (PolyVec128 (neonCbd2Poly16 prf3)) ∗
      cbdPairsPts sp 0x5360 (PolyVec128 (neonCbd2Poly16 prf4)) ∗
      cbdPairsPts sp 0x5560 (PolyVec128 (neonCbd2Poly16 prf5)) ∗
      ptsTo (sp + 0x5800#64) .full prf3 ∗ ptsTo (sp + 0x5880#64) .full prf4 ∗
      ptsTo (sp + 0x5900#64) .full prf5)
    (e1CbdSub_loaded pl) (by rw [BitVec.add_assoc]; rfl) (fun R' hDone => ?_) fun rbS' => ?_
  · refine Reaches.mono_pre (by dsimp only [e1CbdSubAtom, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]; sep_perm)
      (cbd_e1_loop3_generic (code := e1CbdSubAtom) (stagOff := 0x2ed0) (dstBase := 0x5160)
        (prfBase := 0x5800) (x13A := 0x780) (Cst := cbd2CstSlotsDec sp 0x7f0)
        (Scratch := cbdEScratch26Uninit sp 0x650) rb0 hp3 hp4 hp5
        (fun iter rb bs Rf hsp' h19' h20' _ h8' h9' hbs' =>
          step_e1_iter iter rb hsp (hsp'.trans hrsp) (h19'.trans hr19) (h20'.trans hr20) h8' h9' hbs')
        hr8 hr9 fun rbS' => Reaches.mono_pre (by dsimp only [e1CbdSubAtom, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]; sep_perm) (hDone rbS'))
  · rw [cbdPairsPts_eq_ptsTo_vec32 sp 0x5160, cbdPairsPts_eq_ptsTo_vec32 sp 0x5360,
        cbdPairsPts_eq_ptsTo_vec32 sp 0x5560, ← ptsToUninit_eq_cbdUninit32 sp 0x2ed0,
        ← cbd2CstSlots_eq_dec sp]
    have h650 : (ptsToUninit (sp + 0x7b0#64) 16 ∗ cbdEScratch26Uninit sp 0x650) =
        ptsToUninit (sp + 0x650#64) 0x1a0 := by
      simpa only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat] using (ptsToUninit_eq_cbdEScratch26 sp 0x650).symm
    refine Reaches.mono_pre ?_ (hNext rbS' hb3 hr3 hb4 hr4 hb5 hr5)
    rw [← h650]; sep_perm

end SubCombineE1

/-! ## 3. `e2` AdvSIMD `cbd2` & Stack Spill (`+0x935c .. +0x9a8c`, Sub-Atoms `312` & `313`) -/

private def e2CbdSubAtom : CodeAtom := subAtom 312 e2CbdBytes
set_option maxRecDepth 8192 in #derive_wtree_norel_re1 e2CbdSubAtom
set_option maxRecDepth 8192 in #derive_ntt_cached_re1 e2CbdSubAtom

private theorem e2CbdBytes_eq :
    e2CbdBytes = (decapsulateNeonAtom.bytes.drop 0x935c).take 0x0614 :=
  slice_eq_of_len_re1 re1_all_slices.2.1

private theorem e2CbdSub_loaded (pl : LinkPlacement) :
    CodeAtomLoaded decapsulateNeonAtom pl ⊢
      CodeAtomLoaded e2CbdSubAtom
        (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x935c#64)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x0614) e2CbdBytes_eq (by decide) (by decide) (by decide)
    (by rw [decaps_bytes_len]; omega) (by decide)

private def e2SpillSubAtom : CodeAtom := subAtom 313 e2SpillBytes
#derive_wtree_norel_re1 e2SpillSubAtom
#derive_ntt_cached_re1 e2SpillSubAtom

private theorem e2SpillBytes_eq :
    e2SpillBytes = (decapsulateNeonAtom.bytes.drop 0x9970).take 0x011c :=
  slice_eq_of_len_re1 re1_all_slices.2.2.1

private theorem e2SpillSub_loaded (pl : LinkPlacement) :
    CodeAtomLoaded decapsulateNeonAtom pl ⊢
      CodeAtomLoaded e2SpillSubAtom
        (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x9970#64)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x011c) e2SpillBytes_eq (by decide) (by decide) (by decide)
    (by rw [decaps_bytes_len]; omega) (by decide)

set_option maxHeartbeats 400000 in
set_option maxRecDepth 500000 in
private theorem step_e2_partA {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp curPtr : BitVec 64} {bs64 : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr9 : rb0.x9 = curPtr) (hbs64 : bs64.length = 64)
    (hNext : ∀ rbS : MachineRegs,
      Reaches onExit (plSub.atomAddr e2CbdSubAtom.id + 0x01f4#64)
        (CodeAtomLoaded e2CbdSubAtom plSub ∗
          regsOwn (cbdE2PartARegs rb0 rbS (curPtr + 0x40#64)
            (sp + BitVec.ofNat 64 0x780) (sp + BitVec.ofNat 64 0x760) bs64) ∗
          cbd2CstSlotsDec sp 0x7f0 ∗ ptsTo curPtr .full bs64 ∗ R) post) :
    Reaches onExit (plSub.atomAddr e2CbdSubAtom.id + 0x00d0#64)
      (CodeAtomLoaded e2CbdSubAtom plSub ∗
        regsOwn rb0 ∗ cbd2CstSlotsDec sp 0x7f0 ∗ ptsTo curPtr .full bs64 ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x9 := curPtr } := by cases rb0; simp_all
  rw [hrb]; dsimp only [cbd2CstSlotsDec, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  fast_ntt768_to 0x01f4
  bupd_match_state [cbd2CstSlotsDec] (fun rbS =>
    CodeAtomLoaded e2CbdSubAtom plSub ∗
      regsOwn (cbdE2PartARegs rb0 rbS (curPtr + 0x40#64)
        (sp + BitVec.ofNat 64 0x780) (sp + BitVec.ofNat 64 0x760) bs64) ∗
      cbd2CstSlotsDec sp 0x7f0 ∗ ptsTo curPtr .full bs64 ∗ R)
  rotate_right 1
  · exact hNext _
  · unfold cbdE2PartARegs; rw [hrsp]; rfl
  all_goals rfl

set_option maxHeartbeats 800000 in
set_option maxRecDepth 500000 in
private theorem step_e2_partB_core {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp stagPtr x8In nextPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 rbSA : MachineRegs) (bs64 : List (BitVec 8))
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr19 : rb0.x19 = stagPtr) (hr8 : rb0.x8 = x8In)
    (hNext : ∀ rbSB : MachineRegs,
      Reaches onExit (plSub.atomAddr e2CbdSubAtom.id + 0x0610#64)
        (CodeAtomLoaded e2CbdSubAtom plSub ∗
          regsOwn { rb0 with
            x8 := x8In + 0x100#64, x9 := nextPtr,
            x10 := stagPtr + x8In, x11 := sp + BitVec.ofNat 64 0x780,
            pstate := subPState (x8In + 0x100#64) 0x200#64,
            fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
          cbd2CstSlotsDec sp 0x7f0 ∗ cbdEScratch26Uninit sp 0x650 ∗
          cbdHalfPairsPts (stagPtr + x8In) (hwCbd2OutVec bs64) ∗ R) post) :
    Reaches onExit (plSub.atomAddr e2CbdSubAtom.id + 0x01f4#64)
      (CodeAtomLoaded e2CbdSubAtom plSub ∗
        regsOwn (cbdE2PartARegs rb0 rbSA nextPtr
          (sp + BitVec.ofNat 64 0x780) (sp + BitVec.ofNat 64 0x760) bs64) ∗
        cbd2CstSlotsDec sp 0x7f0 ∗ cbdEScratch26Uninit sp 0x650 ∗
        cbdHalfPairsUninit (stagPtr + x8In) ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x19 := stagPtr, x8 := x8In } := by cases rb0; simp_all
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _)
    (reaches_cbdEScratch26_to_vecs (sp := sp) (off := 0x650) fun f1 f2 v15 => ?_)
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    CodeAtomLoaded e2CbdSubAtom plSub ∗
      regsOwn (cbdE2PartARegs rb0 rbSA nextPtr
        (sp + BitVec.ofNat 64 0x780) (sp + BitVec.ofNat 64 0x760) bs64) ∗
      cbd2CstSlotsDec sp 0x7f0 ∗ vec16N sp 0x650 f1 17 ∗
      ptsTo (sp + BitVec.ofNat 64 (0x650 + 0x150)) .full (leBytes128 v15) ∗
      vec16N sp (0x650 + 0x170) f2 3 ∗
      ptsToUninit (sp + BitVec.ofNat 64 (0x650 + 0x110)) 32 ∗
      ptsToUninit (sp + BitVec.ofNat 64 (0x650 + 0x130)) 32 ∗
      cbdHalfPairsUninit (stagPtr + x8In) ∗ R) ?_
  unfold cbdE2PartARegs; rw [hrb]
  dsimp only [cbd2CstSlotsDec, vec16N, cbdHalfPairsUninit, AtomSep.sepConj_emp,
    Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  fast_ntt768_to 0x0610
  bupd_match_state [cbd2CstSlotsDec, cbdEScratch26Uninit, cbdHalfPairsPts] (fun rbSB =>
    CodeAtomLoaded e2CbdSubAtom plSub ∗
      regsOwn { rb0 with
        x8 := x8In + 0x100#64, x9 := nextPtr,
        x10 := stagPtr + x8In, x11 := sp + BitVec.ofNat 64 0x780,
        pstate := subPState (x8In + 0x100#64) 0x200#64,
        fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
      cbd2CstSlotsDec sp 0x7f0 ∗ cbdEScratch26Uninit sp 0x650 ∗
      cbdHalfPairsPts (stagPtr + x8In) (hwCbd2OutVec bs64) ∗ R)
  rotate_right 1
  · refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; exact Entails.refl _
  close_bupd_eqs

private theorem step_e2_partB {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (half : Fin 2) {sp nextPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 rbSA : MachineRegs) (bs64 : List (BitVec 8)) (initH : Fin 16 → BitVec 128)
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr19 : rb0.x19 = sp + BitVec.ofNat 64 0x2ed0)
    (hr8 : rb0.x8 = BitVec.ofNat 64 (0x100 * half.val))
    (hNext : ∀ rbSB : MachineRegs,
      Reaches onExit (plSub.atomAddr e2CbdSubAtom.id + if half.val = 0 then 0x00d0#64 else 0x0614#64)
        (CodeAtomLoaded e2CbdSubAtom plSub ∗
          regsOwn { rb0 with
            x8 := BitVec.ofNat 64 (0x100 * (half.val + 1)), x9 := nextPtr,
            x10 := sp + BitVec.ofNat 64 (0x2ed0 + 0x100 * half.val),
            x11 := sp + BitVec.ofNat 64 0x780,
            pstate := subPState (BitVec.ofNat 64 (0x100 * (half.val + 1))) 0x200#64,
            fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
          cbd2CstSlotsDec sp 0x7f0 ∗ cbdEScratch26Uninit sp 0x650 ∗
          cbdHalfSlots sp (0x2ed0 + 0x100 * half.val) (hwCbd2OutVec bs64) ∗ R) post) :
    Reaches onExit (plSub.atomAddr e2CbdSubAtom.id + 0x01f4#64)
      (CodeAtomLoaded e2CbdSubAtom plSub ∗
        regsOwn (cbdE2PartARegs rb0 rbSA nextPtr
          (sp + BitVec.ofNat 64 0x780) (sp + BitVec.ofNat 64 0x760) bs64) ∗
        cbd2CstSlotsDec sp 0x7f0 ∗ cbdEScratch26Uninit sp 0x650 ∗
        cbdHalfSlots sp (0x2ed0 + 0x100 * half.val) initH ∗ R) post := by
  have hdst : (sp + BitVec.ofNat 64 0x2ed0) + BitVec.ofNat 64 (0x100 * half.val) =
      sp + BitVec.ofNat 64 (0x2ed0 + 0x100 * half.val) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine AtomSep.Reaches.bupd_in_pre (by sep_frame; exact Entails.refl _)
    (cbdHalfSlots_to_pairsUninit sp (0x2ed0 + 0x100 * half.val) initH) ?_
  rw [← hdst]
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _)
    (step_e2_partB_core rb0 rbSA bs64 hsp hrsp hr19 hr8 fun rbSB => ?_)
  rw [hdst, cbdHalfPairsPts_eq_cbdHalfSlots sp (0x2ed0 + 0x100 * half.val) (hwCbd2OutVec bs64)]
  rcases fin2_cases half with hHalf | hHalf <;> subst hHalf
  all_goals
    dsimp only [Nat.mul_zero, Nat.add_zero, Nat.reduceMul, Nat.reduceAdd, BitVec.ofNat_eq_ofNat] at hNext ⊢
    fast_sym_branch hbr
    dsimp only [Nat.reduceEqDiff, ↓reduceIte, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd] at hNext ⊢
    refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; sep_perm

private theorem step_e2_half {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (half : Fin 2) {sp curPtr : BitVec 64} {bs64 : List (BitVec 8)} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (initH : Fin 16 → BitVec 128) (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr19 : rb0.x19 = sp + BitVec.ofNat 64 0x2ed0)
    (hr8 : rb0.x8 = BitVec.ofNat 64 (0x100 * half.val)) (hr9 : rb0.x9 = curPtr)
    (hbs64 : bs64.length = 64)
    (hNext : ∀ rbSB : MachineRegs,
      Reaches onExit (plSub.atomAddr e2CbdSubAtom.id + if half.val = 0 then 0x00d0#64 else 0x0614#64)
        (CodeAtomLoaded e2CbdSubAtom plSub ∗
          regsOwn { rb0 with
            x8 := BitVec.ofNat 64 (0x100 * (half.val + 1)), x9 := curPtr + 0x40#64,
            x10 := sp + BitVec.ofNat 64 (0x2ed0 + 0x100 * half.val),
            x11 := sp + BitVec.ofNat 64 0x780,
            pstate := subPState (BitVec.ofNat 64 (0x100 * (half.val + 1))) 0x200#64,
            fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
          cbd2CstSlotsDec sp 0x7f0 ∗ cbdEScratch26Uninit sp 0x650 ∗
          cbdHalfSlots sp (0x2ed0 + 0x100 * half.val) (hwCbd2OutVec bs64) ∗
          ptsTo curPtr .full bs64 ∗ R) post) :
    Reaches onExit (plSub.atomAddr e2CbdSubAtom.id + 0x00d0#64)
      (CodeAtomLoaded e2CbdSubAtom plSub ∗
        regsOwn rb0 ∗ cbd2CstSlotsDec sp 0x7f0 ∗ cbdEScratch26Uninit sp 0x650 ∗
        cbdHalfSlots sp (0x2ed0 + 0x100 * half.val) initH ∗
        ptsTo curPtr .full bs64 ∗ R) post := by
  refine Reaches.mono_pre (by sep_frame; exact AtomSep.Entails.refl _)
    (step_e2_partA rb0 hsp hrsp hr9 hbs64 fun rbSA =>
      Reaches.mono_pre (by sep_frame; exact AtomSep.Entails.refl _)
        (step_e2_partB half rb0 rbSA bs64 initH hsp hrsp hr19 hr8 fun rbSB =>
          Reaches.mono_pre (by sep_perm) (hNext rbSB)))

set_option maxHeartbeats 400000 in
set_option maxRecDepth 500000 in
private theorem step_e2_zero {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (rb0 : MachineRegs) {sp : BitVec 64} {prfE2 : List (BitVec 8)} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hrsp : rb0.sp = sp)
    (hr19 : rb0.x19 = sp + BitVec.ofNat 64 0x2ed0) (hp : prfE2.length = 128)
    (hNext : ∀ rbH : MachineRegs,
      Reaches onExit (plSub.atomAddr e2CbdSubAtom.id + 0x00d0#64)
        (CodeAtomLoaded e2CbdSubAtom plSub ∗
          regsOwn { rb0 with
            x8 := 0#64, x9 := sp + BitVec.ofNat 64 0x5760,
            pstate := rbH.pstate, fpsr := rbH.fpsr, simd := rbH.simd } ∗
          cbdHalfSlots sp 0x2ed0 (fun _ => 0#128) ∗
          cbdHalfSlots sp (0x2ed0 + 0x100) (fun _ => 0#128) ∗
          ptsTo (sp + BitVec.ofNat 64 0x5760) .full (prfE2.take 64) ∗
          ptsTo (sp + BitVec.ofNat 64 (0x5760 + 0x40)) .full (prfE2.drop 64) ∗
          ptsTo (sp + BitVec.ofNat 64 0x5800) .full prfE2 ∗ R) post) :
    Reaches onExit (plSub.atomAddr e2CbdSubAtom.id)
      (CodeAtomLoaded e2CbdSubAtom plSub ∗ regsOwn rb0 ∗
        cbdUninit32 sp 0x2ed0 ∗ cbdUninit8 sp 0x5760 ∗
        ptsTo (sp + BitVec.ofNat 64 0x5800) .full prfE2 ∗ R) post := by
  have ht64 : (prfE2.take 64).length = 64 := by rw [List.length_take]; omega
  have hd64 : (prfE2.drop 64).length = 64 := by rw [List.length_drop]; omega
  have hrb : rb0 = { rb0 with sp := sp, x19 := sp + BitVec.ofNat 64 0x2ed0 } := by cases rb0; simp_all
  rw [cbdUninit32_eq_uninit16N, cbdUninit8_eq_uninit16N]
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _)
    (reaches_uninit16N_to_vec16N (off := 0x2ed0) (n := 32) fun f32 =>
      Reaches.mono_pre (by sep_frame; exact Entails.refl _)
        (reaches_uninit16N_to_vec16N (off := 0x5760) (n := 8) fun f8 => ?_))
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    CodeAtomLoaded e2CbdSubAtom plSub ∗ regsOwn rb0 ∗
      vec16N sp 0x2ed0 f32 32 ∗ vec16N sp 0x5760 f8 8 ∗
      ptsTo (sp + BitVec.ofNat 64 0x5800) .full prfE2 ∗ R) ?_
  rw [ptsTo_split128_64 (sp + BitVec.ofNat 64 0x5800) .full hp,
      show (sp + BitVec.ofNat 64 0x5800) + 0x40#64 = sp + BitVec.ofNat 64 (0x5800 + 0x40) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add],
      ← cbdBs64Slots_eq_ptsTo sp 0x5800 ht64, ← cbdBs64Slots_eq_ptsTo sp (0x5800 + 0x40) hd64, hrb]
  unfold cbdBs64Slots
  dsimp only [vec16N, AtomSep.sepConj_emp, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  fast_ntt768_to 0x00d0
  bupd_match_state [cbdHalfSlots, cbdBs64Slots] (fun rbH =>
    CodeAtomLoaded e2CbdSubAtom plSub ∗
      regsOwn { rb0 with
        x8 := 0#64, x9 := sp + BitVec.ofNat 64 0x5760,
        pstate := rbH.pstate, fpsr := rbH.fpsr, simd := rbH.simd } ∗
      cbdHalfSlots sp 0x2ed0 (fun _ => 0#128) ∗
      cbdHalfSlots sp (0x2ed0 + 0x100) (fun _ => 0#128) ∗
      cbdBs64Slots sp 0x5760 (prfE2.take 64) ∗
      cbdBs64Slots sp (0x5760 + 0x40) (prfE2.drop 64) ∗
      cbdBs64Slots sp 0x5800 (prfE2.take 64) ∗
      cbdBs64Slots sp (0x5800 + 0x40) (prfE2.drop 64) ∗ R)
  rotate_right 1
  · rw [cbdBs64Slots_eq_ptsTo sp 0x5760 ht64, cbdBs64Slots_eq_ptsTo sp (0x5760 + 0x40) hd64,
        cbdBs64Slots_eq_ptsTo sp 0x5800 ht64, cbdBs64Slots_eq_ptsTo sp (0x5800 + 0x40) hd64]
    refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr
    rw [ptsTo_split128_64 (sp + BitVec.ofNat 64 0x5800) .full hp,
        show (sp + BitVec.ofNat 64 0x5800) + 0x40#64 = sp + BitVec.ofNat 64 (0x5800 + 0x40) by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
    sep_perm
  close_bupd_eqs

set_option maxHeartbeats 400000 in
set_option maxRecDepth 500000 in
private theorem step_e2_spill_lo {onExit : ProcessOutcome → Prop} {plSp : LinkPlacement}
    {sp : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (vecs : Fin 32 → BitVec 128) (fDst : Nat → BitVec 128)
    (hsp : sp.toNat % 16 = 0) (hrsp : rb0.sp = sp)
    (hNext : ∀ rbSp : MachineRegs,
      Reaches onExit (plSp.atomAddr e2SpillSubAtom.id + 0x009c#64)
        (CodeAtomLoaded e2SpillSubAtom plSp ∗
          regsOwn { rb0 with
            x0 := sp + 0x5800#64, x1 := 0#64, x2 := 0x600#64,
            x19 := 0x600#64, x20 := sp + 0x5800#64,
            pstate := rbSp.pstate, fpsr := rbSp.fpsr, simd := rbSp.simd } ∗
          vec16N sp 0x590 (fun k => vecs ⟨k % 32, Nat.mod_lt _ (by decide)⟩) 16 ∗
          uninit16N sp 0x2ed0 16 ∗ R) post) :
    Reaches onExit (plSp.atomAddr e2SpillSubAtom.id)
      (CodeAtomLoaded e2SpillSubAtom plSp ∗
        regsOwn rb0 ∗ vec16N sp 0x590 fDst 16 ∗
        vec16N sp 0x2ed0 (fun k => vecs ⟨k % 32, Nat.mod_lt _ (by decide)⟩) 16 ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp } := by cases rb0; simp_all
  rw [hrb]
  dsimp only [vec16N, AtomSep.sepConj_emp, Nat.reduceAdd, Nat.reduceMod, BitVec.ofNat_eq_ofNat]
  fast_ntt768_to 0x009c
  bupd_match_state [vec16N, uninit16N] (fun rbSp =>
    CodeAtomLoaded e2SpillSubAtom plSp ∗
      regsOwn { rb0 with
        x0 := sp + 0x5800#64, x1 := 0#64, x2 := 0x600#64,
        x19 := 0x600#64, x20 := sp + 0x5800#64,
        pstate := rbSp.pstate, fpsr := rbSp.fpsr, simd := rbSp.simd } ∗
      vec16N sp 0x590 (fun k => vecs ⟨k % 32, Nat.mod_lt _ (by decide)⟩) 16 ∗
      uninit16N sp 0x2ed0 16 ∗ R)
  rotate_right 1
  · refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; exact Entails.refl _
  close_bupd_eqs

set_option maxHeartbeats 400000 in
set_option maxRecDepth 500000 in
private theorem step_e2_spill_hi {onExit : ProcessOutcome → Prop} {plSp : LinkPlacement}
    {sp : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (vecs : Fin 32 → BitVec 128) (fDst : Nat → BitVec 128) (v30 v31 : BitVec 128)
    (hsp : sp.toNat % 16 = 0) (hrsp : rb0.sp = sp)
    (hNext : ∀ rbSp : MachineRegs,
      Reaches onExit (plSp.atomAddr e2SpillSubAtom.id + 0x011c#64)
        (CodeAtomLoaded e2SpillSubAtom plSp ∗
          regsOwn { rb0 with pstate := rbSp.pstate, fpsr := rbSp.fpsr, simd := rbSp.simd } ∗
          vec16N sp 0x690 (fun k => vecs ⟨(16 + k) % 32, Nat.mod_lt _ (by decide)⟩) 14 ∗
          ptsTo (sp + 0x780#64) .full (leBytes128 (vecs ⟨30, by decide⟩)) ∗
          ptsTo (sp + 0x7a0#64) .full (leBytes128 (vecs ⟨31, by decide⟩)) ∗
          uninit16N sp 0x2fd0 16 ∗ R) post) :
    Reaches onExit (plSp.atomAddr e2SpillSubAtom.id + 0x009c#64)
      (CodeAtomLoaded e2SpillSubAtom plSp ∗
        regsOwn rb0 ∗ vec16N sp 0x690 fDst 14 ∗
        ptsTo (sp + 0x780#64) .full (leBytes128 v30) ∗
        ptsTo (sp + 0x7a0#64) .full (leBytes128 v31) ∗
        vec16N sp 0x2fd0 (fun k => vecs ⟨(16 + k) % 32, Nat.mod_lt _ (by decide)⟩) 16 ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp } := by cases rb0; simp_all
  rw [hrb]
  dsimp only [vec16N, AtomSep.sepConj_emp, Nat.reduceAdd, Nat.reduceMod, BitVec.ofNat_eq_ofNat]
  fast_ntt768_to 0x011c
  bupd_match_state [vec16N, uninit16N] (fun rbSp =>
    CodeAtomLoaded e2SpillSubAtom plSp ∗
      regsOwn { rb0 with pstate := rbSp.pstate, fpsr := rbSp.fpsr, simd := rbSp.simd } ∗
      vec16N sp 0x690 (fun k => vecs ⟨(16 + k) % 32, Nat.mod_lt _ (by decide)⟩) 14 ∗
      ptsTo (sp + 0x780#64) .full (leBytes128 (vecs ⟨30, by decide⟩)) ∗
      ptsTo (sp + 0x7a0#64) .full (leBytes128 (vecs ⟨31, by decide⟩)) ∗
      uninit16N sp 0x2fd0 16 ∗ R)
  rotate_right 1
  · refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; exact Entails.refl _
  close_bupd_eqs

private theorem step_e2_spill_sub {onExit : ProcessOutcome → Prop} {plSp : LinkPlacement}
    {sp : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (vecs : Fin 32 → BitVec 128)
    (hsp : sp.toNat % 16 = 0) (hrsp : rb0.sp = sp)
    (hNext : ∀ rbSp : MachineRegs,
      Reaches onExit (plSp.atomAddr e2SpillSubAtom.id + 0x011c#64)
        (CodeAtomLoaded e2SpillSubAtom plSp ∗
          regsOwn { rb0 with
            x0 := sp + 0x5800#64, x1 := 0#64, x2 := 0x600#64,
            x19 := 0x600#64, x20 := sp + 0x5800#64,
            pstate := rbSp.pstate, fpsr := rbSp.fpsr, simd := rbSp.simd } ∗
          cbdSpill30Slots sp 0x590 vecs ∗
          ptsToUninit (sp + 0x770#64) 16 ∗
          ptsTo (sp + 0x780#64) .full (leBytes128 (vecs ⟨30, by decide⟩)) ∗
          ptsToUninit (sp + 0x790#64) 16 ∗
          ptsTo (sp + 0x7a0#64) .full (leBytes128 (vecs ⟨31, by decide⟩)) ∗
          cbdUninit32 sp 0x2ed0 ∗ R) post) :
    Reaches onExit (plSp.atomAddr e2SpillSubAtom.id)
      (CodeAtomLoaded e2SpillSubAtom plSp ∗
        regsOwn rb0 ∗ cbdUninit34 sp 0x590 ∗
        cbdPoly32Slots sp 0x2ed0 vecs ∗ R) post := by
  have hu34 : cbdUninit34 sp 0x590 =
      (uninit16N sp 0x590 16 ∗ uninit16N sp 0x690 14 ∗
        ptsToUninit (sp + 0x770#64) 16 ∗ ptsToUninit (sp + 0x780#64) 16 ∗
        ptsToUninit (sp + 0x790#64) 16 ∗ ptsToUninit (sp + 0x7a0#64) 16) := by
    dsimp only [cbdUninit34, cbdUninit32, uninit16N]; simp only [AtomSep.sepConj_emp, Nat.add_zero, Nat.reduceAdd, AtomSep.sepConj_assoc]
  have hp32 : cbdPoly32Slots sp 0x2ed0 vecs =
      (vec16N sp 0x2ed0 (fun k => vecs ⟨k % 32, Nat.mod_lt _ (by decide)⟩) 16 ∗
        vec16N sp 0x2fd0 (fun k => vecs ⟨(16 + k) % 32, Nat.mod_lt _ (by decide)⟩) 16) := by
    dsimp only [cbdPoly32Slots, vec16N]; simp only [AtomSep.sepConj_emp, Nat.add_zero, Nat.reduceAdd, Nat.reduceMod, AtomSep.sepConj_assoc]
  have hs30 : (vec16N sp 0x590 (fun k => vecs ⟨k % 32, Nat.mod_lt _ (by decide)⟩) 16 ∗
        vec16N sp 0x690 (fun k => vecs ⟨(16 + k) % 32, Nat.mod_lt _ (by decide)⟩) 14) = cbdSpill30Slots sp 0x590 vecs := by
    dsimp only [cbdSpill30Slots, vec16N]; simp only [AtomSep.sepConj_emp, Nat.add_zero, Nat.reduceAdd, Nat.reduceMod, AtomSep.sepConj_assoc]
  have hu32 : (uninit16N sp 0x2ed0 16 ∗ uninit16N sp 0x2fd0 16) = cbdUninit32 sp 0x2ed0 := by
    dsimp only [cbdUninit32, uninit16N]; simp only [AtomSep.sepConj_emp, Nat.add_zero, Nat.reduceAdd, AtomSep.sepConj_assoc]
  rw [hu34, hp32]
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _)
    (reaches_uninit16N_to_vec16N (off := 0x590) (n := 16) fun fLo =>
      Reaches.mono_pre (by sep_frame; exact Entails.refl _)
        (reaches_uninit16N_to_vec16N (off := 0x690) (n := 14) fun fHi =>
          Reaches.mono_pre (by sep_frame; exact Entails.refl _)
            (reaches_uninit16_to_vec (addr := sp + 0x780#64) fun v30 =>
              Reaches.mono_pre (by sep_frame; exact Entails.refl _)
                (reaches_uninit16_to_vec (addr := sp + 0x7a0#64) fun v31 => ?_))))
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _)
    (step_e2_spill_lo rb0 vecs fLo hsp hrsp fun rbMid => ?_)
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _)
    (step_e2_spill_hi { rb0 with
        x0 := sp + 0x5800#64, x1 := 0#64, x2 := 0x600#64,
        x19 := 0x600#64, x20 := sp + 0x5800#64,
        pstate := rbMid.pstate, fpsr := rbMid.fpsr, simd := rbMid.simd }
      vecs fHi v30 v31 hsp hrsp fun rbSp => ?_)
  refine Reaches.mono_pre ?_ (hNext rbSp)
  rw [← hs30, ← hu32]; sep_perm

section SubCombineE2
attribute [local irreducible]
  cbd2CstSlots cbd2CstSlotsDec cbdEScratch26Uninit cbdHalfSlots cbdPoly32Slots cbdSpill30Slots
  cbdUninit8 cbdUninit22 cbdUninit32 cbdUninit34 hwCbd2OutVec neonCbd2Poly16 PolyVec128

private theorem step_e2_cbd2_sub {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (rb0 : MachineRegs) {sp : BitVec 64} {prfE2 : List (BitVec 8)} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hrsp : rb0.sp = sp)
    (hr19 : rb0.x19 = sp + BitVec.ofNat 64 0x2ed0) (hp : prfE2.length = 128)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (plSub.atomAddr e2CbdSubAtom.id + 0x0614#64)
        (CodeAtomLoaded e2CbdSubAtom plSub ∗
          regsOwn { rb0 with
            x8 := 0x200#64, x9 := sp + BitVec.ofNat 64 (0x5760 + 0x80),
            x10 := sp + BitVec.ofNat 64 (0x2ed0 + 0x100), x11 := sp + BitVec.ofNat 64 0x780,
            pstate := rbS'.pstate, fpsr := rbS'.fpsr, simd := rbS'.simd } ∗
          cbd2CstSlotsDec sp 0x7f0 ∗ cbdEScratch26Uninit sp 0x650 ∗
          cbdPoly32Slots sp 0x2ed0 (PolyVec128 (neonCbd2Poly16 prfE2)) ∗
          ptsTo (sp + BitVec.ofNat 64 0x5760) .full prfE2 ∗
          ptsTo (sp + BitVec.ofNat 64 0x5800) .full prfE2 ∗ R) post) :
    Reaches onExit (plSub.atomAddr e2CbdSubAtom.id)
      (CodeAtomLoaded e2CbdSubAtom plSub ∗
        regsOwn rb0 ∗ cbd2CstSlotsDec sp 0x7f0 ∗ cbdEScratch26Uninit sp 0x650 ∗
        cbdUninit32 sp 0x2ed0 ∗ cbdUninit8 sp 0x5760 ∗
        ptsTo (sp + BitVec.ofNat 64 0x5800) .full prfE2 ∗ R) post := by
  have ht64 : (prfE2.take 64).length = 64 := by rw [List.length_take]; omega
  have hd64 : (prfE2.drop 64).length = 64 := by rw [List.length_drop]; omega
  have ha0 : (sp + BitVec.ofNat 64 0x5760) + 0x40#64 = sp + BitVec.ofNat 64 (0x5760 + 0x40) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have ha1 : (sp + BitVec.ofNat 64 (0x5760 + 0x40)) + 0x40#64 = sp + BitVec.ofNat 64 (0x5760 + 0x80) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine Reaches.mono_pre (by sep_frame; exact AtomSep.Entails.refl _)
    (step_e2_zero rb0 hsp hrsp hr19 hp fun rbH => ?_)
  refine Reaches.mono_pre (by dsimp only [Nat.mul_zero, Nat.add_zero]; sep_frame; exact AtomSep.Entails.refl _)
    (step_e2_half ⟨0, by decide⟩
      ({ rb0 with x8 := 0#64, x9 := sp + BitVec.ofNat 64 0x5760,
                  pstate := rbH.pstate, fpsr := rbH.fpsr, simd := rbH.simd })
      (fun _ => 0#128) hsp hrsp hr19 rfl rfl ht64 fun rbSB0 => ?_)
  refine Reaches.mono_pre (by dsimp only [Nat.mul_zero, Nat.add_zero, Nat.reduceMul, Nat.reduceAdd]; rw [ha0]; sep_frame; exact AtomSep.Entails.refl _)
    (step_e2_half ⟨1, by decide⟩
      ({ rb0 with x8 := 0x100#64, x9 := sp + BitVec.ofNat 64 (0x5760 + 0x40),
                  x10 := sp + BitVec.ofNat 64 0x2ed0, x11 := sp + BitVec.ofNat 64 0x780,
                  pstate := subPState 0x100#64 0x200#64, fpsr := rbSB0.fpsr, simd := rbSB0.simd })
      (fun _ => 0#128) hsp hrsp hr19 rfl rfl hd64 fun rbSB1 => ?_)
  refine Reaches.mono_pre ?_ (hNext { rbSB1 with pstate := subPState 0x200#64 0x200#64 })
  dsimp only [Nat.reduceMul, Nat.reduceAdd]
  rw [ha1, ← cbdHalves_eq_poly32Slots sp 0x2ed0,
      ptsTo_split128_64 (sp + BitVec.ofNat 64 0x5760) .full hp, ha0]
  sep_perm

/-- Full `e2` `cbd2` + stack-spill contract (`+0x935c` -> `+0x9a8c`), producing the spilled `e2`
layout at `sp + 0x590 .. 0x7b0` and reclaiming `sp + 0x7b0 .. 0x950` and `sp + 0x2ed0 .. 0x30d0`. -/
theorem step_e2_cbd2_and_spill {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) {sp : BitVec 64} {prf6 : List (BitVec 8)} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr19 : rb0.x19 = sp + 0x2ed0#64)
    (hp6 : prf6.length = 128)
    (hNext : ∀ rbSp : MachineRegs,
      PolyBounded16 2 (neonCbd2Poly16 prf6) →
      PolyRepresents (neonCbd2Poly16 prf6) (samplePolyCbd2 prf6) →
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x9a8c#64)
        (CodeAtomLoaded decapsulateNeonAtom pl ∗
          regsOwn { rb0 with
            x0 := sp + 0x5800#64, x1 := 0#64, x2 := 0x600#64,
            x8 := 0x200#64, x9 := sp + 0x57e0#64, x10 := sp + 0x2fd0#64, x11 := sp + 0x780#64,
            x19 := 0x600#64, x20 := sp + 0x5800#64,
            pstate := rbSp.pstate, fpsr := rbSp.fpsr, simd := rbSp.simd } ∗
          vec32SlotsFrom (sp + 0x590#64) .full (PolyVec128 (neonCbd2Poly16 prf6)) 0 30 ∗
          ptsToUninit (sp + 0x770#64) 0x10 ∗
          ptsTo (sp + 0x780#64) .full
            (leBytes128 (PolyVec128 (neonCbd2Poly16 prf6) ⟨30, by decide⟩)) ∗
          ptsToUninit (sp + 0x790#64) 0x10 ∗
          ptsTo (sp + 0x7a0#64) .full
            (leBytes128 (PolyVec128 (neonCbd2Poly16 prf6) ⟨31, by decide⟩)) ∗
          ptsToUninit (sp + 0x7b0#64) 0x1a0 ∗
          ptsToUninit (sp + 0x2ed0#64) 0x200 ∗
          ptsToUninit (sp + 0x5760#64) 0x80 ∗
          ptsTo (sp + 0x5800#64) .full prf6 ∗ R) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x935c#64)
      (CodeAtomLoaded decapsulateNeonAtom pl ∗
        regsOwn rb0 ∗ ptsToUninit (sp + 0x590#64) 0xc0 ∗
        ptsToUninit (sp + 0x650#64) 0x1a0 ∗ cbd2CstSlots sp ∗
        ptsToUninit (sp + 0x2ed0#64) 0x200 ∗ ptsToUninit (sp + 0x5760#64) 0x80 ∗
        ptsTo (sp + 0x5800#64) .full prf6 ∗ R) post := by
  have ⟨hb6, hr6⟩ := neonCbd2Poly16_spec hp6
  have h590_mid : (ptsToUninit (sp + 0x590#64) 0xc0 ∗ ptsToUninit (sp + 0x7b0#64) 16 ∗ cbdEScratch26Uninit sp 0x650) =
      (cbdUninit34 sp 0x590 ∗ ptsToUninit (sp + 0x7b0#64) 0x40) := by
    have h650 : (ptsToUninit (sp + 0x7b0#64) 16 ∗ cbdEScratch26Uninit sp 0x650) =
        ptsToUninit (sp + 0x650#64) 0x1a0 := by
      simpa only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat] using (ptsToUninit_eq_cbdEScratch26 sp 0x650).symm
    rw [h650, show (0x650 : Nat) = 0x590 + 0xc0 from rfl,
        ← uninit_split_off sp 0x590 0xc0 0x1a0,
        show (0xc0 + 0x1a0 : Nat) = 0x220 + 0x40 from rfl,
        uninit_split_off sp 0x590 0x220 0x40, ptsToUninit_eq_cbdUninit34 sp 0x590]
  rw [cbd2CstSlots_eq_dec sp, ptsToUninit_eq_cbdEScratch26 sp 0x650, ptsToUninit_eq_cbdUninit32 sp 0x2ed0,
      ptsToUninit_eq_cbdUninit8 sp 0x5760]
  dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    CodeAtomLoaded decapsulateNeonAtom pl ∗
      (regsOwn rb0 ∗ cbd2CstSlotsDec sp 0x7f0 ∗ cbdEScratch26Uninit sp 0x650 ∗
        cbdUninit32 sp 0x2ed0 ∗ cbdUninit8 sp 0x5760 ∗ ptsTo (sp + 0x5800#64) .full prf6) ∗
      (ptsToUninit (sp + 0x590#64) 0xc0 ∗ ptsToUninit (sp + 0x7b0#64) 16 ∗ R)) ?_
  refine step_subAtom_lift_regs (len := 0x0614)
    (ExitPre := fun rbMid =>
      regsOwn { rb0 with
        x8 := 0x200#64, x9 := sp + 0x57e0#64, x10 := sp + 0x2fd0#64, x11 := sp + 0x780#64,
        pstate := rbMid.pstate, fpsr := rbMid.fpsr, simd := rbMid.simd } ∗
      cbd2CstSlotsDec sp 0x7f0 ∗ cbdEScratch26Uninit sp 0x650 ∗
      cbdPoly32Slots sp 0x2ed0 (PolyVec128 (neonCbd2Poly16 prf6)) ∗
      ptsTo (sp + 0x5760#64) .full prf6 ∗ ptsTo (sp + 0x5800#64) .full prf6)
    (e2CbdSub_loaded pl) (by rw [BitVec.add_assoc]; rfl) (fun R' hDone => ?_) fun rbMid => ?_
  · refine Reaches.mono_pre (by dsimp only [e2CbdSubAtom]; sep_perm)
      (@step_e2_cbd2_sub _ _ rb0 _ _ R' _ hsp hrsp hr19 hp6 fun rbMid =>
        Reaches.mono_pre (by dsimp only [e2CbdSubAtom, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]; sep_perm)
          (hDone rbMid))
  · let rbMid' : MachineRegs := { rb0 with
      x8 := 0x200#64, x9 := sp + 0x57e0#64, x10 := sp + 0x2fd0#64, x11 := sp + 0x780#64,
      pstate := rbMid.pstate, fpsr := rbMid.fpsr, simd := rbMid.simd }
    refine Reaches.mono_pre (by
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsToUninit (sp + 0x590#64) 0xc0 ∗ ptsToUninit (sp + 0x7b0#64) 16 ∗ cbdEScratch26Uninit sp 0x650) ∗ _) ?_
      rw [h590_mid]; sep_perm : _ ⊢
      CodeAtomLoaded decapsulateNeonAtom pl ∗
        (regsOwn rbMid' ∗ cbdUninit34 sp 0x590 ∗
          cbdPoly32Slots sp 0x2ed0 (PolyVec128 (neonCbd2Poly16 prf6))) ∗
        (cbd2CstSlotsDec sp 0x7f0 ∗ ptsToUninit (sp + 0x7b0#64) 0x40 ∗
          ptsTo (sp + 0x5760#64) .full prf6 ∗ ptsTo (sp + 0x5800#64) .full prf6 ∗ R)) ?_
    refine step_subAtom_lift_regs (len := 0x011c)
      (ExitPre := fun rbSp =>
        regsOwn { rbMid' with
          x0 := sp + 0x5800#64, x1 := 0#64, x2 := 0x600#64,
          x19 := 0x600#64, x20 := sp + 0x5800#64,
          pstate := rbSp.pstate, fpsr := rbSp.fpsr, simd := rbSp.simd } ∗
        cbdSpill30Slots sp 0x590 (PolyVec128 (neonCbd2Poly16 prf6)) ∗
        ptsToUninit (sp + 0x770#64) 16 ∗
        ptsTo (sp + 0x780#64) .full (leBytes128 (PolyVec128 (neonCbd2Poly16 prf6) ⟨30, by decide⟩)) ∗
        ptsToUninit (sp + 0x790#64) 16 ∗
        ptsTo (sp + 0x7a0#64) .full (leBytes128 (PolyVec128 (neonCbd2Poly16 prf6) ⟨31, by decide⟩)) ∗
        cbdUninit32 sp 0x2ed0)
      (e2SpillSub_loaded pl) (by rw [BitVec.add_assoc]; rfl) (fun R' hDone => ?_) fun rbSp => ?_
    · exact Reaches.mono_pre (by sep_perm)
        (step_e2_spill_sub rbMid' (PolyVec128 (neonCbd2Poly16 prf6)) hsp hrsp fun rbSp =>
          Reaches.mono_pre (by sep_perm) (hDone rbSp))
    · refine AtomSep.Reaches.bupd_in_pre (by sep_frame; exact Entails.refl _)
        (cbd2CstSlotsDec_to_uninit sp 0x7f0) ?_
      rw [cbdSpill30Slots_eq_vec32SlotsFrom sp 0x590, ← ptsToUninit_eq_cbdUninit32 sp 0x2ed0]
      have hm7b0 : (ptsToUninit (sp + 0x7b0#64) 0x40 ∗ ptsToUninit (sp + 0x7f0#64) 0x160) =
          ptsToUninit (sp + 0x7b0#64) 0x1a0 := by
        simpa only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat] using (uninit_split_off sp 0x7b0 0x40 0x160).symm
      refine Reaches.mono_pre (by rw [← hm7b0]; dsimp only [rbMid']; sep_perm : _ ⊢
        ptsTo (sp + 0x5760#64) .full prf6 ∗
          (CodeAtomLoaded decapsulateNeonAtom pl ∗
            regsOwn { rb0 with
              x0 := sp + 0x5800#64, x1 := 0#64, x2 := 0x600#64,
              x8 := 0x200#64, x9 := sp + 0x57e0#64, x10 := sp + 0x2fd0#64, x11 := sp + 0x780#64,
              x19 := 0x600#64, x20 := sp + 0x5800#64,
              pstate := rbSp.pstate, fpsr := rbSp.fpsr, simd := rbSp.simd } ∗
            vec32SlotsFrom (sp + 0x590#64) .full (PolyVec128 (neonCbd2Poly16 prf6)) 0 30 ∗
            ptsToUninit (sp + 0x770#64) 0x10 ∗
            ptsTo (sp + 0x780#64) .full
              (leBytes128 (PolyVec128 (neonCbd2Poly16 prf6) ⟨30, by decide⟩)) ∗
            ptsToUninit (sp + 0x790#64) 0x10 ∗
            ptsTo (sp + 0x7a0#64) .full
              (leBytes128 (PolyVec128 (neonCbd2Poly16 prf6) ⟨31, by decide⟩)) ∗
            ptsToUninit (sp + 0x7b0#64) 0x1a0 ∗
            ptsToUninit (sp + 0x2ed0#64) 0x200 ∗ ptsTo (sp + 0x5800#64) .full prf6 ∗ R)) ?_
      refine Reaches.bupd_left
        ((AtomSep.sepConj_mono_left _
          (by simpa [hp6] using AtomSep.ptsTo_uninit_of_full (sp + 0x5760#64) prf6)).trans
          (AtomSep.bupd_frame_r _ _)) ?_
      exact Reaches.mono_pre (by sep_perm) (hNext rbSp hb6 hr6)

end SubCombineE2

end

end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdE1
