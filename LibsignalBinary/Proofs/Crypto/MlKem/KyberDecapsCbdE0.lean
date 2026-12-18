/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.AutoCbdEngine -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step
import LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit0
import LibsignalBinary.Proofs.Crypto.MlKem.AutoCbdMacros
meta import Lean
meta import ProofLib
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd
meta import LibsignalBinary.Proofs.Crypto.MlKem.AutoCbdMacros

/-!
# Kyber-1024 Decaps `e1` & `e2` AdvSIMD `cbd2` & Spill Proofs (`KyberDecapsCbdE0`)

Exports `kyberCbd2CstSlots`, `kyberE2Spill30Slots`, `kyberE2SpillRegion`, the 4-iteration
`e1[0..3]` `cbd2` loop `step_kyber_e1_cbd2_loop` (`+0x92f8 .. +0x99a0`), and the `e2` `cbd2` +
stack-spill contract `step_kyber_e2_cbd2_and_spill` (`+0x9a2c .. +0xa158`) in
`neon::kyber_decapsulate` (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option Elab.async false

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsCbdE0

private theorem kd0_fast_word32_eq {xs : List (BitVec 8)} {off : Nat} {w : BitVec 32}
    (h : AtomSep.ObjLink.headWord4 (AtomSep.Process.fastDropBytes off xs) = w) :
    AsmCore.word32OfBytesLE xs off = w := by
  rw [← AtomSep.ObjLink.headWord4_drop, ← AtomSep.Process.fastDropBytes_eq_drop]; exact h

private theorem kd0_fast_len_eq {xs : List (BitVec 8)} {n : Nat}
    (h : AtomSep.Process.fastLenBytes xs = n) :
    xs.length = n := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]; exact h

private theorem kd0_shift8_or_eq_add (a b : Nat) (hb : b < 256) :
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

private theorem kd0_fastWordEq (b0 b1 b2 b3 : BitVec 8) (w : BitVec 32) :
    Nat.beq
      (Nat.add b0.toFin.val
        (Nat.mul 256 (Nat.add b1.toFin.val
          (Nat.mul 256 (Nat.add b2.toFin.val (Nat.mul 256 b3.toFin.val))))))
      w.toFin.val = ((b3 ++ b2 ++ b1 ++ b0) == w) := by
  have hval : (b3 ++ b2 ++ b1 ++ b0).toNat =
      b0.toFin.val + 256 * (b1.toFin.val + 256 * (b2.toFin.val + 256 * b3.toFin.val)) := by
    simp only [BitVec.toNat_append]
    rw [kd0_shift8_or_eq_add _ _ b2.isLt, kd0_shift8_or_eq_add _ _ b1.isLt, kd0_shift8_or_eq_add _ _ b0.isLt]
    change _ = b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)); omega
  change Nat.beq _ w.toNat = ((b3 ++ b2 ++ b1 ++ b0) == w)
  have hbeq : ((b3 ++ b2 ++ b1 ++ b0) == w) = Nat.beq (b3 ++ b2 ++ b1 ++ b0).toNat w.toNat := by
    cases h : ((b3 ++ b2 ++ b1 ++ b0) == w)
    · symm; cases hb : Nat.beq (b3 ++ b2 ++ b1 ++ b0).toNat w.toNat
      · rfl
      · have heq := BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true hb); subst heq; simp at h
    · symm; rw [beq_iff_eq] at h; subst h; exact Nat.beq_refl _
  rw [hbeq, hval]; rfl

private inductive VerifyBsKd0 where
  | err | ok (bs : List (BitVec 8))

private noncomputable def fastVerifyNoRelKd0 :
    AtomSep.ObjLink.CodeWordTree → Nat → List (BitVec 8) → VerifyBsKd0 :=
  @AtomSep.ObjLink.CodeWordTree.rec (fun _ => Nat → List (BitVec 8) → VerifyBsKd0)
    (fun span bs => @Bool.rec (fun _ => VerifyBsKd0) .err (.ok bs) (Nat.beq span 0))
    (fun w? span bs =>
      @Bool.rec (fun _ => VerifyBsKd0) .err
        (@List.rec (BitVec 8) (fun _ => VerifyBsKd0) .err
          (fun b0 bs1 _ => @List.rec (BitVec 8) (fun _ => VerifyBsKd0) .err
            (fun b1 bs2 _ => @List.rec (BitVec 8) (fun _ => VerifyBsKd0) .err
              (fun b2 bs3 _ => @List.rec (BitVec 8) (fun _ => VerifyBsKd0) .err
                (fun b3 bs' _ =>
                  @Option.rec (BitVec 32) (fun _ => VerifyBsKd0) .err
                    (fun w => @Bool.rec (fun _ => VerifyBsKd0) .err (.ok bs')
                      (Nat.beq (Nat.add b0.toFin.val (Nat.mul 256 (Nat.add b1.toFin.val
                        (Nat.mul 256 (Nat.add b2.toFin.val (Nat.mul 256 b3.toFin.val)))))) w.toFin.val))
                    w?) bs3) bs2) bs1) bs) (Nat.beq span 1))
    (fun w span bs =>
      @Bool.rec (fun _ => VerifyBsKd0) .err
        (@List.rec (BitVec 8) (fun _ => VerifyBsKd0) .err
          (fun b0 bs1 _ => @List.rec (BitVec 8) (fun _ => VerifyBsKd0) .err
            (fun b1 bs2 _ => @List.rec (BitVec 8) (fun _ => VerifyBsKd0) .err
              (fun b2 bs3 _ => @List.rec (BitVec 8) (fun _ => VerifyBsKd0) .err
                (fun b3 bs' _ => @Bool.rec (fun _ => VerifyBsKd0) .err (.ok bs')
                  (Nat.beq (Nat.add b0.toFin.val (Nat.mul 256 (Nat.add b1.toFin.val
                    (Nat.mul 256 (Nat.add b2.toFin.val (Nat.mul 256 b3.toFin.val)))))) w.toFin.val))
                bs3) bs2) bs1) bs) (Nat.beq span 1))
    (fun half _ _ ihl ihr span bs =>
      @Bool.rec (fun _ => VerifyBsKd0) .err
        (@VerifyBsKd0.rec (fun _ => VerifyBsKd0) .err (fun bs1 => ihr (Nat.sub span half) bs1) (ihl half bs))
        (Nat.ble half span))

private theorem fastVerifyNoRelKd0_sound :
    ∀ (t : AtomSep.ObjLink.CodeWordTree) (span off : Nat) (bs bs' : List (BitVec 8)),
      fastVerifyNoRelKd0 t span bs = .ok bs' →
      AtomSep.ObjLink.verifyCodeWordTreeFor AtomSep.ObjLink.arm64RelocArch t span off bs [] = some (bs', [])
  | .empty, 0, _, _, _, h => by cases h; rfl
  | .empty, _ + 1, _, _, _, h => by cases h
  | .leaf w?, span, off, bs, bs', h => by
    cases span with
    | zero => cases h
    | succ s => cases s with
      | succ _ => cases h
      | zero =>
        cases bs with | nil => cases h | cons b0 bs1 =>
        cases bs1 with | nil => cases h | cons b1 bs2 =>
        cases bs2 with | nil => cases h | cons b2 bs3 =>
        cases bs3 with | nil => cases h | cons b3 bs4 =>
        cases w? with
        | none => cases h
        | some w =>
          change @Bool.rec (fun _ => VerifyBsKd0) .err (.ok bs4) (Nat.beq _ w.toFin.val) = .ok bs' at h
          rw [kd0_fastWordEq] at h
          cases hw : ((b3 ++ b2 ++ b1 ++ b0) == w)
          · rw [hw] at h; cases h
          · rw [hw] at h; cases h; simp [AtomSep.ObjLink.verifyCodeWordTreeFor, AtomSep.ObjLink.dropRelocsLtFor, AtomSep.ObjLink.noRelocAtHeadFor, hw]
  | .relocLeaf w, span, off, bs, bs', h => by
    cases span with
    | zero => cases h
    | succ s => cases s with
      | succ _ => cases h
      | zero =>
        cases bs with | nil => cases h | cons b0 bs1 =>
        cases bs1 with | nil => cases h | cons b1 bs2 =>
        cases bs2 with | nil => cases h | cons b2 bs3 =>
        cases bs3 with | nil => cases h | cons b3 bs4 =>
        change @Bool.rec (fun _ => VerifyBsKd0) .err (.ok bs4) (Nat.beq _ w.toFin.val) = .ok bs' at h
        rw [kd0_fastWordEq] at h
        cases hw : ((b3 ++ b2 ++ b1 ++ b0) == w)
        · rw [hw] at h; cases h
        · rw [hw] at h; cases h; simp [AtomSep.ObjLink.verifyCodeWordTreeFor, hw]
  | .branch half l r, span, off, bs, bs', h => by
    change @Bool.rec (fun _ => VerifyBsKd0) .err
      (@VerifyBsKd0.rec (fun _ => VerifyBsKd0) .err (fun bs1 => fastVerifyNoRelKd0 r (Nat.sub span half) bs1)
        (fastVerifyNoRelKd0 l half bs)) (Nat.ble half span) = .ok bs' at h
    cases hle : Nat.ble half span
    · rw [hle] at h; cases h
    · rw [hle] at h; have hle' : half ≤ span := Nat.ble_eq.mp hle
      cases hl : fastVerifyNoRelKd0 l half bs with
      | err => rw [hl] at h; cases h
      | ok bs1 =>
        rw [hl] at h; unfold AtomSep.ObjLink.verifyCodeWordTreeFor
        simp only [hle', ↓reduceIte, fastVerifyNoRelKd0_sound l half off bs bs1 hl]
        exact fastVerifyNoRelKd0_sound r (span - half) (off + 4 * half) bs1 bs' h

private theorem fastVerifyNoRelKd0Valid_sound
    (tree : AtomSep.ObjLink.CodeWordTree) (atom : AtomSep.ObjLink.CodeAtom) (nWords : Nat)
    (halign : (Nat.max atom.align 4 % 4 == 0) = true) (hnorel : atom.relocs = [])
    (h : (@VerifyBsKd0.rec (fun _ => Bool) false (fun _ => true) (fastVerifyNoRelKd0 tree nWords atom.bytes)) = true) :
    tree.Valid atom nWords = true := by
  unfold AtomSep.ObjLink.CodeWordTree.Valid AtomSep.ObjLink.CodeWordTree.ValidFor
  change ((Nat.max atom.align 4 % 4 == 0 &&
      AtomSep.ObjLink.relocsSortedFromFor AtomSep.ObjLink.arm64RelocArch 0 atom.relocs &&
      (AtomSep.ObjLink.verifyCodeWordTreeFor AtomSep.ObjLink.arm64RelocArch tree nWords 0 atom.bytes atom.relocs).isSome) = true)
  cases hv : fastVerifyNoRelKd0 tree nWords atom.bytes with
  | err => rw [hv] at h; cases h
  | ok bs' => rw [hnorel, fastVerifyNoRelKd0_sound tree nWords 0 atom.bytes bs' hv]; simp_all [AtomSep.ObjLink.relocsSortedFromFor]

local elab "#derive_wtree_norel_kd0" id:ident : command => do
  let atomDeclName ← Lean.Elab.Command.liftCoreM (Lean.Elab.realizeGlobalConstNoOverloadWithInfo id)
  let atomExpr := Lean.mkConst atomDeclName
  let (words, rawWords, tExpr, nWords) ← Lean.Elab.Command.liftCoreM do
    Lean.withoutExporting do Lean.Meta.MetaM.run' do
      let some res ← AtomSep.SymExecImpl.computeAtomWordTreeFromAtom? atomExpr (minWords := 1)
        | throwError "failed to compute CodeWordTree for `{atomDeclName}`"
      return res
  let env ← Lean.getEnv; let curNs ← Lean.getCurrNamespace
  let userDeclName := (Lean.privateToUserName? atomDeclName).getD atomDeclName
  let baseFull := curNs ++ Lean.Name.mkSimple userDeclName.getString!
  let defName := Lean.mkPrivateName env (baseFull.appendAfter "_wtree")
  let okName := Lean.mkPrivateName env (baseFull.appendAfter "_wtree_ok")
  let validCall := Lean.mkApp3 (Lean.mkConst ``AtomSep.ObjLink.CodeWordTree.Valid) (Lean.mkConst defName) atomExpr (Lean.mkNatLit nWords)
  let okTy := Lean.mkApp3 (Lean.mkConst ``Eq [Lean.Level.one]) (Lean.mkConst ``Bool) validCall (Lean.mkConst ``Bool.true)
  let okPrf := Lean.mkAppN (Lean.mkConst ``fastVerifyNoRelKd0Valid_sound)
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

private inductive FastBytePhaseKd0 where
  | s0 | s1 (b0 : Nat) | s2 (b0 b1 : Nat) | s3 (b0 b1 b2 : Nat)

private noncomputable def fastNttLookupKd0 : LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree → Nat → Nat :=
  @LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree.rec (fun _ => Nat → Nat)
    (fun w _ => w.toFin.val)
    (fun _ _ ihE ihO idx => @Bool.rec (fun _ => Nat) (ihO (Nat.div idx 2)) (ihE (Nat.div idx 2)) (Nat.beq (Nat.mod idx 2) 0))

private theorem fastNttLookupKd0_eq :
    ∀ (t : LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree) (idx : Nat),
      fastNttLookupKd0 t idx = (t.lookup idx).toFin.val
  | .leaf _, _ => rfl
  | .node even odd, idx => by
    change @Bool.rec (fun _ => Nat) (fastNttLookupKd0 odd (Nat.div idx 2)) (fastNttLookupKd0 even (Nat.div idx 2)) (Nat.beq (Nat.mod idx 2) 0) = _
    dsimp only [LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree.lookup]
    cases h : Nat.beq (Nat.mod idx 2) 0
    · have h' : (idx % 2 == 0) = false := h; rw [h']; exact fastNttLookupKd0_eq odd (idx / 2)
    · have h' : (idx % 2 == 0) = true := h; rw [h']; exact fastNttLookupKd0_eq even (idx / 2)

private noncomputable def fastCheckNttWTreeKd0
    (t : LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree) :
    List (BitVec 8) → FastBytePhaseKd0 → Nat → Bool :=
  @List.rec (BitVec 8) (fun _ => FastBytePhaseKd0 → Nat → Bool) (fun _ _ => true)
    (fun b _ ih phase base =>
      @FastBytePhaseKd0.rec (fun _ => Bool)
        (ih (.s1 b.toFin.val) base) (fun b0 => ih (.s2 b0 b.toFin.val) base)
        (fun b0 b1 => ih (.s3 b0 b1 b.toFin.val) base)
        (fun b0 b1 b2 => @Bool.rec (fun _ => Bool) false (ih .s0 (Nat.succ base))
          (Nat.beq (Nat.add b0 (Nat.mul 256 (Nat.add b1 (Nat.mul 256 (Nat.add b2 (Nat.mul 256 b.toFin.val))))))
            (fastNttLookupKd0 t base))) phase)

private theorem fastCheckNttWTreeKd0_eq
    (t : LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree) :
    ∀ (bs : List (BitVec 8)) (base : Nat),
      fastCheckNttWTreeKd0 t bs .s0 base = LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.checkWordTree bs base t
  | b0 :: b1 :: b2 :: b3 :: rest, base => by
    change @Bool.rec (fun _ => Bool) false (fastCheckNttWTreeKd0 t rest .s0 (Nat.succ base))
      (Nat.beq (Nat.add b0.toFin.val (Nat.mul 256 (Nat.add b1.toFin.val
        (Nat.mul 256 (Nat.add b2.toFin.val (Nat.mul 256 b3.toFin.val)))))) (fastNttLookupKd0 t base)) = _
    dsimp only [LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.checkWordTree]
    rw [fastNttLookupKd0_eq, kd0_fastWordEq]
    cases ((b3 ++ b2 ++ b1 ++ b0) == t.lookup base)
    · rfl
    · simp only [Bool.true_and]; exact fastCheckNttWTreeKd0_eq t rest (base + 1)
  | [], _ | [_], _ | [_, _], _ | [_, _, _], _ => rfl

private theorem fastCheckNttWTreeKd0_sound
    {t : LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree} {bs : List (BitVec 8)}
    (h : fastCheckNttWTreeKd0 t bs .s0 0 = true) :
    LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.checkWordTree bs 0 t = true := by
  rw [← fastCheckNttWTreeKd0_eq]; exact h

private meta partial def buildNttWTreeExprKd0 (words : Array Lean.Expr) : Lean.Expr :=
  if _ : words.size ≤ 1 then
    let w := if h0 : 0 < words.size then words[0] else Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit 32) (Lean.mkNatLit 0)
    Lean.mkApp (Lean.mkConst ``LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree.leaf) w
  else Id.run do
    let mut ev : Array Lean.Expr := #[]; let mut od : Array Lean.Expr := #[]
    for i in [0 : words.size] do if i % 2 == 0 then ev := ev.push words[i]! else od := od.push words[i]!
    return Lean.mkApp2 (Lean.mkConst ``LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree.node)
      (buildNttWTreeExprKd0 ev) (buildNttWTreeExprKd0 od)

private meta partial def extractWordsFromNttTreeKd0 (t : Lean.Expr) : Array Lean.Expr :=
  let tc := t.cleanupAnnotations
  if tc.isAppOfArity ``LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree.leaf 1 then #[tc.getArg! 0]
  else if tc.isAppOfArity ``LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree.node 2 then
    let ev := extractWordsFromNttTreeKd0 (tc.getArg! 0); let od := extractWordsFromNttTreeKd0 (tc.getArg! 1)
    Id.run do
      let mut res : Array Lean.Expr := Array.mkEmpty (ev.size + od.size)
      for i in [0 : ev.size] do res := res.push ev[i]!; if i < od.size then res := res.push od[i]!
      return res
  else #[]

local elab "#derive_ntt_cached_kd0" id:ident : command => do
  let atomDeclName ← Lean.Elab.Command.liftCoreM (Lean.Elab.realizeGlobalConstNoOverloadWithInfo id)
  let atomExpr := Lean.mkConst atomDeclName
  let bytesExpr := Lean.mkApp (Lean.mkConst ``AtomSep.ObjLink.CodeAtom.bytes) atomExpr
  let (n, treeE) ← Lean.Elab.Command.liftCoreM do
    Lean.withoutExporting do Lean.Meta.MetaM.run' do
      let mut cur ← Lean.Meta.whnf bytesExpr; let mut byteVals : Array Nat := #[]
      while cur.isAppOfArity ``List.cons 3 do
        let some b ← AtomSep.SymExecImpl.evalClosedBitVecNat? 8 (cur.getArg! 1) | throwError "derive_ntt_cached_kd0: non-literal byte"
        byteVals := byteVals.push b.toNat; cur ← Lean.Meta.whnf (cur.getArg! 2)
      let n := byteVals.size; let nWords := n / 4
      let mut wLits : Array Lean.Expr := Array.mkEmpty nWords
      for k in [0 : nWords] do
        let wNat := byteVals[4 * k]! ||| (byteVals[4 * k + 1]! <<< 8) ||| (byteVals[4 * k + 2]! <<< 16) ||| (byteVals[4 * k + 3]! <<< 24)
        wLits := wLits.push (Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit 32) (Lean.mkNatLit wNat))
      return (n, buildNttWTreeExprKd0 wLits)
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
      let chkPrf := Lean.mkAppN (Lean.mkConst ``fastCheckNttWTreeKd0_sound)
        #[tConst, bytesExpr, Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true)]
      Lean.addDecl (.thmDecl { name := cNm, levelParams := [], type := chkTy, value := chkPrf })
      Lean.enableRealizationsForConst cNm
      let lenExpr := Lean.mkApp2 (Lean.mkConst ``List.length [Lean.Level.zero]) (Lean.mkApp (Lean.mkConst ``BitVec) (Lean.mkNatLit 8)) bytesExpr
      let lenSymmTy := Lean.mkApp3 (Lean.mkConst ``Eq [Lean.Level.one]) (Lean.mkConst ``Nat) (Lean.mkNatLit n) lenExpr
      let hLenFwd := Lean.mkAppN (Lean.mkConst ``kd0_fast_len_eq) #[bytesExpr, Lean.mkNatLit n, Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Nat) (Lean.mkNatLit n)]
      let lenSymmPrf := Lean.mkAppN (Lean.mkConst ``Eq.symm [Lean.Level.one]) #[Lean.mkConst ``Nat, lenExpr, Lean.mkNatLit n, hLenFwd]
      Lean.addDecl (.thmDecl { name := lNm, levelParams := [], type := lenSymmTy, value := lenSymmPrf })
      Lean.enableRealizationsForConst lNm
      let alignTy ← Lean.Meta.MetaM.run' do
        Lean.Meta.mkEq (← Lean.Meta.mkAppM ``HMod.hMod #[← Lean.Meta.mkAppM ``Nat.max #[Lean.mkApp (Lean.mkConst ``AtomSep.ObjLink.CodeAtom.align) atomExpr, Lean.mkNatLit 4], Lean.mkNatLit 4]) (Lean.mkNatLit 0)
      Lean.addDecl (.thmDecl { name := aNm, levelParams := [], type := alignTy, value := Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Nat) (Lean.mkNatLit 0) })
      Lean.enableRealizationsForConst aNm

private meta partial def findCodeAtomNamesKd0 (e : Lean.Expr) (acc : Array Lean.Name) : Array Lean.Name :=
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``AtomSep.sepConj 2 then findCodeAtomNamesKd0 (ec.getArg! 1) (findCodeAtomNamesKd0 (ec.getArg! 0) acc)
  else if ec.isAppOfArity ``AtomSep.ObjLink.CodeAtomLoaded 2 then
    match (ec.getArg! 0).cleanupAnnotations.constName? with | some nm => acc.push nm | none => acc
  else acc

private meta def findCachedNttFactsKd0? (mvarId : Lean.MVarId) :
    Lean.MetaM (Option LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step.CachedAtomFacts) :=
  mvarId.withContext do
    let goalTy := (← Lean.instantiateMVars (← mvarId.getType)).cleanupAnnotations
    unless goalTy.isAppOfArity ``AtomSep.Reaches 4 do return none
    let env ← Lean.getEnv; let curNs ← Lean.getCurrNamespace
    for atomDeclName in findCodeAtomNamesKd0 (goalTy.getArg! 2) #[] do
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
          let wordLits := extractWordsFromNttTreeKd0 ti.value
          return some {
            atomExpr := atomExpr
            bytesExpr := bytesExpr
            atomLen := wordLits.size * 4
            hAtomLenSymm := Lean.mkConst lNm
            hAlignAtom := Lean.mkConst aNm
            wordTree? := some (Lean.mkConst tNm, Lean.mkConst cNm, wordLits)
          }
    return none

private meta def atStopOffKd0 (goal : Lean.MVarId) (stopOff : Nat) : Lean.MetaM Bool :=
  goal.withContext do
    let gTy := (← Lean.instantiateMVars (← goal.getType)).cleanupAnnotations
    if gTy.isAppOfArity ``AtomSep.Reaches 4 then
      if let some (_, _, curOff, _) ← AtomSep.SymExecImpl.parseAtomPc? (gTy.getArg! 1) then return curOff == stopOff
    return false

private meta def regToExprKd0 : Arm64.Reg → Lean.Expr
  | .gpr r => Lean.mkApp (Lean.mkConst ``Arm64.Reg.gpr) (Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit 5) (Lean.mkNatLit r.toNat))
  | .sp => Lean.mkConst ``Arm64.Reg.sp
  | .xzr => Lean.mkConst ``Arm64.Reg.xzr

private meta def instrToExprKd0? (inst : Arm64.Instr) : Option Lean.Expr :=
  let bE := fun (b : Bool) => if b then Lean.mkConst ``Bool.true else Lean.mkConst ``Bool.false
  let bv := fun (w n : Nat) => Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit w) (Lean.mkNatLit n)
  let am := fun (base : Arm64.Reg) (imm : BitVec 64) => Lean.mkApp2 (Lean.mkConst ``Arm64.AddrMode.Offset) (regToExprKd0 base) (bv 64 imm.toNat)
  let qSz := Lean.mkConst ``Arm64.SimdMemSize.Q128
  match inst with
  | .simdThreeSame q u sz rm op rn rd => some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.simdThreeSame) #[bE q, bE u, bv 2 sz.toNat, bv 5 rm.toNat, bv 5 op.toNat, bv 5 rn.toNat, bv 5 rd.toNat])
  | .simdImmShift q u immh immb opc rn rd => some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.simdImmShift) #[bE q, bE u, bv 4 immh.toNat, bv 3 immb.toNat, bv 5 opc.toNat, bv 5 rn.toNat, bv 5 rd.toNat])
  | .simdInsDup q op imm5 imm4 rn rd => some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.simdInsDup) #[bE q, bE op, bv 5 imm5.toNat, bv 4 imm4.toNat, bv 5 rn.toNat, bv 5 rd.toNat])
  | .ldrSimd .Q128 vt (.Offset base imm) => some (Lean.mkApp3 (Lean.mkConst ``Arm64.Instr.ldrSimd) qSz (bv 5 vt.toNat) (am base imm))
  | .strSimd .Q128 vt (.Offset base imm) => some (Lean.mkApp3 (Lean.mkConst ``Arm64.Instr.strSimd) qSz (bv 5 vt.toNat) (am base imm))
  | .ldpSimd .Q128 vt1 vt2 (.Offset base imm) => some (Lean.mkApp4 (Lean.mkConst ``Arm64.Instr.ldpSimd) qSz (bv 5 vt1.toNat) (bv 5 vt2.toNat) (am base imm))
  | .stpSimd .Q128 vt1 vt2 (.Offset base imm) => some (Lean.mkApp4 (Lean.mkConst ``Arm64.Instr.stpSimd) qSz (bv 5 vt1.toNat) (bv 5 vt2.toNat) (am base imm))
  | .moveWide .W32 .MOVZ rd imm16 hw => some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.moveWide) #[Lean.mkConst ``Arm64.RegWidth.W32, Lean.mkConst ``Arm64.MoveWideOp.MOVZ, regToExprKd0 rd, bv 16 imm16.toNat, Lean.mkNatLit hw])
  | .logicalShift .W64 .ORR rd rn rm .LSL amt => some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.logicalShift) #[Lean.mkConst ``Arm64.RegWidth.W64, Lean.mkConst ``Arm64.LogicalOp.ORR, regToExprKd0 rd, regToExprKd0 rn, regToExprKd0 rm, Lean.mkConst ``Arm64.ShiftType.LSL, Lean.mkNatLit amt])
  | .addSubImm .W64 .ADD rd rn imm12 sh => some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.addSubImm) #[Lean.mkConst ``Arm64.RegWidth.W64, Lean.mkConst ``Arm64.AddSubOp.ADD, regToExprKd0 rd, regToExprKd0 rn, bv 12 imm12.toNat, bE sh])
  | .addSubImm .W64 .SUBS .xzr rn imm12 sh => some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.addSubImm) #[Lean.mkConst ``Arm64.RegWidth.W64, Lean.mkConst ``Arm64.AddSubOp.SUBS, Lean.mkConst ``Arm64.Reg.xzr, regToExprKd0 rn, bv 12 imm12.toNat, bE sh])
  | .addSubShift .W64 .ADD rd rn rm .LSL amt => some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.addSubShift) #[Lean.mkConst ``Arm64.RegWidth.W64, Lean.mkConst ``Arm64.AddSubOp.ADD, regToExprKd0 rd, regToExprKd0 rn, regToExprKd0 rm, Lean.mkConst ``Arm64.ShiftType.LSL, Lean.mkNatLit amt])
  | _ => none

private meta def buildCachedFastNttKd0? (mvarId : Lean.MVarId) :
    Lean.MetaM (Option LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step.FastNttAtomFacts) :=
  mvarId.withContext do
    let some base ← findCachedNttFactsKd0? mvarId | return none
    let some (treeE, hChk, wordLits) := base.wordTree? | return none
    let mut decoded : Array (Option (Arm64.Instr × Lean.Expr × Lean.Expr)) := Array.mkEmpty wordLits.size
    for wLit in wordLits do
      let some wBv ← AtomSep.SymExecImpl.evalClosedBitVecNat? 32 wLit | return none
      match Arm64.decode wBv >>= fun i => (instrToExprKd0? i).map (i, ·) with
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

private meta def rewriteDecodeFastCoreKd0? (e : Lean.Expr) : Lean.MetaM (Option Lean.Expr) := do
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

private meta partial def rewriteFastStepProof (e : Lean.Expr) :
    Lean.MonadCacheT Lean.ExprStructEq Lean.Expr Lean.MetaM Lean.Expr :=
  Lean.checkCache (⟨e⟩ : Lean.ExprStructEq) fun _ => do
    if let some prf ← rewriteDecodeFastCoreKd0? e then return prf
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
            return Lean.mkAppN (Lean.mkConst ``kd0_fast_word32_eq) #[bsExpr, offExpr, rhs, hFast]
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
                return Lean.mkAppN (Lean.mkConst ``kd0_fast_len_eq) #[bsExpr, rhs, hFast]
    match e with
    | .app f a => return e.updateApp! (← rewriteFastStepProof f) (← rewriteFastStepProof a)
    | .lam _ t b _ => return e.updateLambdaE! t (← rewriteFastStepProof b)
    | .letE _ t v b _ => return e.updateLetE! t (← rewriteFastStepProof v) (← rewriteFastStepProof b)
    | .mdata _ b => return e.updateMData! (← rewriteFastStepProof b)
    | _ => return e

local syntax (name := kd0FastNttTac) "fast_ntt768_to " num : tactic
local syntax (name := kd0FastSymStepTac) "fast_sym_step" : tactic
local syntax (name := kd0FastSymBranchTac) "fast_sym_branch " ident : tactic

@[local tactic kd0FastNttTac]
private meta def elabKd0FastNtt : Lean.Elab.Tactic.Tactic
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
      let some c ← buildCachedFastNttKd0? curGoal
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
        if (← atStopOffKd0 curGoal stopOff) then break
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
            if (← atStopOffKd0 subGoal stopOff) then hit := true; break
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
          if (← atStopOffKd0 subGoal stopOff) then hit := true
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

@[local tactic kd0FastSymStepTac]
private meta def elabKd0FastSymStep : Lean.Elab.Tactic.Tactic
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

@[local tactic kd0FastSymBranchTac]
private meta def elabKd0FastSymBranch : Lean.Elab.Tactic.Tactic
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
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (samplePolyCbd2)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd (neonCbd2Poly16 neonCbd2Poly16_spec)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom shiftPl codeAtomLoaded_subslice_noRelocs)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (kyberDecapsNeonAtom kyberDecapsNeonAtom_bytes_len)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs (vec32ToBytes vec32SlotsFrom)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure (hwCbd2OutVec)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd (
  step_subAtom_lift_regs ptsTo_split128_64)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit0 (reaches_demote_ptsTo)
open LibsignalBinary.Proofs.Crypto.MlKem.AutoCbdEngine (
  fin2_cases fin4_cases pass_hNext uninit_split_off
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
  cbdBs64Slots cbdBs64Slots_eq_ptsTo cbd_e1_loop4_generic)

/-! ## 1. Spilled `cbd2` `.rodata` Constants & `e2` Spill Region -/

@[expose] def fin32 (k l : Nat) (h : 32 - k = l + 1) : Fin 32 := ⟨k, Nat.lt_of_sub_eq_succ h⟩

/-- The 22 spilled `16`-byte `.rodata` `cbd2` constants at `[sp + 0x8a0 .. sp + 0xa00)`. -/
@[expose] def kyberCbd2CstSlots (sp : BitVec 64) : SepProp := cbd2CstSlotsDec sp 0x8a0

/-- The 30 contiguous spilled `e2` vectors at `[sp + 0x640 .. sp + 0x820)`. -/
@[expose] def kyberE2Spill30Slots (sp : BitVec 64) (vecs : Fin 32 → BitVec 128) : SepProp :=
  cbdSpill30Slots sp 0x640 vecs

theorem kyberE2Spill30Slots_eq_vec32SlotsFrom (sp : BitVec 64) (vecs : Fin 32 → BitVec 128) :
    kyberE2Spill30Slots sp vecs = vec32SlotsFrom (sp + 0x640#64) .full vecs 0 30 :=
  cbdSpill30Slots_eq_vec32SlotsFrom sp 0x640 vecs

/-- Complete 32-vector `e2` spill bundle across `[sp + 0x640 .. sp + 0x860)`. -/
@[expose] def kyberE2SpillRegion (sp : BitVec 64) (vecs : Fin 32 → BitVec 128) : SepProp :=
  kyberE2Spill30Slots sp vecs ∗
  ptsToUninit (sp + 0x820#64) 16 ∗
  ptsTo (sp + 0x830#64) .full (leBytes128 (vecs (fin32 30 1 rfl))) ∗
  ptsToUninit (sp + 0x840#64) 16 ∗
  ptsTo (sp + 0x850#64) .full (leBytes128 (vecs (fin32 31 0 rfl)))

/-! ## 2. Fast Slice, Uninit-Materialization & Pair-Slot Helpers -/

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

private noncomputable def checkSlicesCbdE (xs : List (BitVec 8)) (pos : Nat) :
    List (Nat × List (BitVec 8)) → Bool
  | [] => true
  | (start, target) :: rest =>
    let xs' := AtomSep.Process.fastDropBytes (start - pos) xs
    (AtomSep.Process.fastMatchBytes target xs').isSome && checkSlicesCbdE xs' start rest

private def SlicesMatchCbdE (orig : List (BitVec 8)) : List (Nat × List (BitVec 8)) → Prop
  | [] => True
  | (start, target) :: rest =>
    target = (orig.drop start).take target.length ∧ SlicesMatchCbdE orig rest

private def slicesSortedCbdE (pos : Nat) : List (Nat × List (BitVec 8)) → Bool
  | [] => true
  | (start, _) :: rest => decide (pos ≤ start) && slicesSortedCbdE start rest

private theorem checkSlicesCbdE_sound :
    ∀ (orig : List (BitVec 8)) (pos : Nat) (slices : List (Nat × List (BitVec 8))),
      slicesSortedCbdE pos slices = true →
      checkSlicesCbdE (orig.drop pos) pos slices = true →
      SlicesMatchCbdE orig slices
  | _, _, [], _, _ => trivial
  | orig, pos, (start, target) :: rest, hsort, hchk => by
    simp only [slicesSortedCbdE, Bool.and_eq_true, decide_eq_true_eq] at hsort
    simp only [checkSlicesCbdE, Bool.and_eq_true] at hchk
    have hdrop : AtomSep.Process.fastDropBytes (start - pos) (orig.drop pos) = orig.drop start := by
      rw [AtomSep.Process.fastDropBytes_eq_drop, List.drop_drop, Nat.add_sub_cancel' hsort.1]
    refine ⟨?_, ?_⟩
    · have h1 := hchk.1; rw [hdrop] at h1
      cases hm : AtomSep.Process.fastMatchBytes target (orig.drop start) with
      | none => simp [hm] at h1
      | some rem => rw [AtomSep.Process.fastMatchBytes_sound target hm, List.take_left]
    · exact checkSlicesCbdE_sound orig start rest hsort.2 (hdrop ▸ hchk.2)

private theorem slice_eq_of_len_cbde {orig target : List (BitVec 8)} {start len : Nat}
    (hm : target = (orig.drop start).take target.length)
    (hl : AtomSep.Process.fastLenBytes target = len := by rfl) :
    target = (orig.drop start).take len := by
  rw [AtomSep.Process.fastLenBytes_eq_length] at hl; exact hl ▸ hm

private def kyberE1CbdBytes : List (BitVec 8) :=
  slice_atom_bytes% kyberDecapsNeonAtom 0x92f8 0x06a8
private def kyberE2CbdBytes : List (BitVec 8) :=
  slice_atom_bytes% kyberDecapsNeonAtom 0x9a2c 0x0614
private def kyberE2SpillBytes : List (BitVec 8) :=
  slice_atom_bytes% kyberDecapsNeonAtom 0xa040 0x0118

set_option maxRecDepth 8000 in
private theorem cbde_all_slices : SlicesMatchCbdE kyberDecapsNeonAtom.bytes
    [(0x92f8, kyberE1CbdBytes), (0x9a2c, kyberE2CbdBytes), (0xa040, kyberE2SpillBytes)] :=
  checkSlicesCbdE_sound kyberDecapsNeonAtom.bytes 0 _ (by decide) rfl

private theorem cbde_norel_e2_win :
    kyberDecapsNeonAtom.relocs.all (fun r => decide (r.offset < 0x9a2c ∨ 0xa158 ≤ r.offset)) = true := by
  decide

private theorem cbde_norel_e2 {start len : Nat}
    (hge : 0x9a2c ≤ start := by decide) (hle : start + len ≤ 0xa158 := by decide) :
    kyberDecapsNeonAtom.relocs.all (fun r => decide (r.offset < start ∨ start + len ≤ r.offset)) = true := by
  have hwin := List.all_eq_true.mp cbde_norel_e2_win
  rw [List.all_eq_true]; intro r hr
  have h := of_decide_eq_true (hwin r hr); exact decide_eq_true (by omega)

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
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninit16N_to_vec16N fun f1 =>
    Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninit16_to_vec fun v15 =>
      Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninit16N_to_vec16N fun f2 =>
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

/-! ## 3. `e1[0..3]` 4-Iteration AdvSIMD `cbd2` Loop (`+0x92f8 .. +0x99a0`, Sub-Atom `5601`) -/

private def kyberE1CbdSubAtom : CodeAtom := subAtom 5601 kyberE1CbdBytes
#derive_wtree_norel_kd0 kyberE1CbdSubAtom
set_option maxRecDepth 8192 in #derive_ntt_cached_kd0 kyberE1CbdSubAtom

private theorem kyberE1CbdSub_loaded (pl : LinkPlacement) :
    CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded kyberE1CbdSubAtom
        (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x92f8#64)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x06a8) (slice_eq_of_len_cbde cbde_all_slices.1)
    (by decide) (by decide) (by decide)
    (by rw [kyberDecapsNeonAtom_bytes_len]; omega) (by decide)

private def kyberE1CopyBodyBytes : List (BitVec 8) :=
  slice_atom_bytes% kyberDecapsNeonAtom 0x98d0 0x00cc

private def kyberE1CopyBodySubAtom : CodeAtom := subAtom 5604 kyberE1CopyBodyBytes
#derive_wtree_norel_kd0 kyberE1CopyBodySubAtom
#derive_ntt_cached_kd0 kyberE1CopyBodySubAtom

private theorem kyberE1CopyBodySub_loaded (plSub : LinkPlacement) :
    CodeAtomLoaded kyberE1CbdSubAtom plSub ⊢
      CodeAtomLoaded kyberE1CopyBodySubAtom
        (shiftPl plSub (plSub.atomAddr kyberE1CbdSubAtom.id + 0x05d8#64)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x00cc)
    (fast_slice_eq rfl rfl) (by decide) (by decide) (by decide)
    (by rw [show kyberE1CbdSubAtom.bytes.length = 0x06a8 from by
        change kyberE1CbdBytes.length = 0x06a8
        rw [← AtomSep.Process.fastLenBytes_eq_length]; rfl]; decide) (by decide)

set_option maxHeartbeats 400000 in
set_option maxRecDepth 500000 in
private theorem step_kyber_e1_partA {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp curPtr : BitVec 64} {bs64 : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr12 : rb0.x12 = curPtr) (hbs64 : bs64.length = 64)
    (hNext : ∀ rbS : MachineRegs,
      Reaches onExit (plSub.atomAddr kyberE1CbdSubAtom.id + 0x01b4#64)
        (CodeAtomLoaded kyberE1CbdSubAtom plSub ∗
          regsOwn (cbdE1PartARegs rb0 rbS (curPtr + 0x40#64)
            (sp + BitVec.ofNat 64 0x830) (sp + BitVec.ofNat 64 0x810) bs64) ∗
          cbd2CstSlotsDec sp 0x8a0 ∗ ptsTo curPtr .full bs64 ∗ R) post) :
    Reaches onExit (plSub.atomAddr kyberE1CbdSubAtom.id + 0x0090#64)
      (CodeAtomLoaded kyberE1CbdSubAtom plSub ∗
        regsOwn rb0 ∗ cbd2CstSlotsDec sp 0x8a0 ∗ ptsTo curPtr .full bs64 ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x12 := curPtr } := by cases rb0; simp_all
  rw [hrb]; dsimp only [cbd2CstSlotsDec, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  fast_ntt768_to 0x01b4
  bupd_match_state [cbd2CstSlotsDec] (fun rbS =>
    CodeAtomLoaded kyberE1CbdSubAtom plSub ∗
      regsOwn (cbdE1PartARegs rb0 rbS (curPtr + 0x40#64)
        (sp + BitVec.ofNat 64 0x830) (sp + BitVec.ofNat 64 0x810) bs64) ∗
      cbd2CstSlotsDec sp 0x8a0 ∗ ptsTo curPtr .full bs64 ∗ R)
  rotate_right 1
  · exact hNext _
  · unfold cbdE1PartARegs; rw [hrsp]; rfl
  all_goals rfl

set_option maxHeartbeats 800000 in
set_option maxRecDepth 500000 in
private theorem step_kyber_e1_partB_core {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp stagPtr x11In nextPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 rbSA : MachineRegs) (bs64 : List (BitVec 8))
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr20 : rb0.x20 = stagPtr) (hr11 : rb0.x11 = x11In)
    (hNext : ∀ rbSB : MachineRegs,
      Reaches onExit (plSub.atomAddr kyberE1CbdSubAtom.id + 0x05d0#64)
        (CodeAtomLoaded kyberE1CbdSubAtom plSub ∗
          regsOwn { rb0 with
            x11 := x11In + 0x100#64, x12 := nextPtr,
            x13 := stagPtr + x11In, x14 := sp + BitVec.ofNat 64 0x830,
            pstate := subPState (x11In + 0x100#64) 0x200#64,
            fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
          cbd2CstSlotsDec sp 0x8a0 ∗ cbdEScratch26Uninit sp 0x700 ∗
          cbdHalfPairsPts (stagPtr + x11In) (hwCbd2OutVec bs64) ∗ R) post) :
    Reaches onExit (plSub.atomAddr kyberE1CbdSubAtom.id + 0x01b4#64)
      (CodeAtomLoaded kyberE1CbdSubAtom plSub ∗
        regsOwn (cbdE1PartARegs rb0 rbSA nextPtr
          (sp + BitVec.ofNat 64 0x830) (sp + BitVec.ofNat 64 0x810) bs64) ∗
        cbd2CstSlotsDec sp 0x8a0 ∗ cbdEScratch26Uninit sp 0x700 ∗
        cbdHalfPairsUninit (stagPtr + x11In) ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x20 := stagPtr, x11 := x11In } := by cases rb0; simp_all
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _)
    (reaches_cbdEScratch26_to_vecs (sp := sp) (off := 0x700) fun f1 f2 v15 => ?_)
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    CodeAtomLoaded kyberE1CbdSubAtom plSub ∗
      regsOwn (cbdE1PartARegs rb0 rbSA nextPtr
        (sp + BitVec.ofNat 64 0x830) (sp + BitVec.ofNat 64 0x810) bs64) ∗
      cbd2CstSlotsDec sp 0x8a0 ∗ vec16N sp 0x700 f1 17 ∗
      ptsTo (sp + BitVec.ofNat 64 (0x700 + 0x150)) .full (leBytes128 v15) ∗
      vec16N sp (0x700 + 0x170) f2 3 ∗
      ptsToUninit (sp + BitVec.ofNat 64 (0x700 + 0x110)) 32 ∗
      ptsToUninit (sp + BitVec.ofNat 64 (0x700 + 0x130)) 32 ∗
      cbdHalfPairsUninit (stagPtr + x11In) ∗ R) ?_
  unfold cbdE1PartARegs; rw [hrb]
  dsimp only [cbd2CstSlotsDec, vec16N, cbdHalfPairsUninit, AtomSep.sepConj_emp,
    Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  fast_ntt768_to 0x05d0
  bupd_match_state [cbd2CstSlotsDec, cbdEScratch26Uninit, cbdHalfPairsPts] (fun rbSB =>
    CodeAtomLoaded kyberE1CbdSubAtom plSub ∗
      regsOwn { rb0 with
        x11 := x11In + 0x100#64, x12 := nextPtr,
        x13 := stagPtr + x11In, x14 := sp + BitVec.ofNat 64 0x830,
        pstate := subPState (x11In + 0x100#64) 0x200#64,
        fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
      cbd2CstSlotsDec sp 0x8a0 ∗ cbdEScratch26Uninit sp 0x700 ∗
      cbdHalfPairsPts (stagPtr + x11In) (hwCbd2OutVec bs64) ∗ R)
  rotate_right 1
  · refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; exact Entails.refl _
  close_bupd_eqs

private theorem step_kyber_e1_partB {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (half : Fin 2) {sp nextPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 rbSA : MachineRegs) (bs64 : List (BitVec 8)) (initH : Fin 16 → BitVec 128)
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr20 : rb0.x20 = sp + BitVec.ofNat 64 0x38e0)
    (hr11 : rb0.x11 = BitVec.ofNat 64 (0x100 * half.val))
    (hNext : ∀ rbSB : MachineRegs,
      Reaches onExit (plSub.atomAddr kyberE1CbdSubAtom.id + if half.val = 0 then 0x0090#64 else 0x05d4#64)
        (CodeAtomLoaded kyberE1CbdSubAtom plSub ∗
          regsOwn { rb0 with
            x11 := BitVec.ofNat 64 (0x100 * (half.val + 1)), x12 := nextPtr,
            x13 := sp + BitVec.ofNat 64 (0x38e0 + 0x100 * half.val),
            x14 := sp + BitVec.ofNat 64 0x830,
            pstate := subPState (BitVec.ofNat 64 (0x100 * (half.val + 1))) 0x200#64,
            fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
          cbd2CstSlotsDec sp 0x8a0 ∗ cbdEScratch26Uninit sp 0x700 ∗
          cbdHalfSlots sp (0x38e0 + 0x100 * half.val) (hwCbd2OutVec bs64) ∗ R) post) :
    Reaches onExit (plSub.atomAddr kyberE1CbdSubAtom.id + 0x01b4#64)
      (CodeAtomLoaded kyberE1CbdSubAtom plSub ∗
        regsOwn (cbdE1PartARegs rb0 rbSA nextPtr
          (sp + BitVec.ofNat 64 0x830) (sp + BitVec.ofNat 64 0x810) bs64) ∗
        cbd2CstSlotsDec sp 0x8a0 ∗ cbdEScratch26Uninit sp 0x700 ∗
        cbdHalfSlots sp (0x38e0 + 0x100 * half.val) initH ∗ R) post := by
  have hdst : (sp + BitVec.ofNat 64 0x38e0) + BitVec.ofNat 64 (0x100 * half.val) =
      sp + BitVec.ofNat 64 (0x38e0 + 0x100 * half.val) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine AtomSep.Reaches.bupd_in_pre (by sep_frame; exact Entails.refl _)
    (cbdHalfSlots_to_pairsUninit sp (0x38e0 + 0x100 * half.val) initH) ?_
  rw [← hdst]
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _)
    (step_kyber_e1_partB_core rb0 rbSA bs64 hsp hrsp hr20 hr11 fun rbSB => ?_)
  rw [hdst, cbdHalfPairsPts_eq_cbdHalfSlots sp (0x38e0 + 0x100 * half.val) (hwCbd2OutVec bs64)]
  rcases fin2_cases half with hHalf | hHalf <;> subst hHalf
  all_goals
    dsimp only [Nat.mul_zero, Nat.add_zero, Nat.reduceMul, Nat.reduceAdd, BitVec.ofNat_eq_ofNat] at hNext ⊢
    sym_branch hbr
    dsimp only [Nat.reduceEqDiff, ↓reduceIte, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd] at hNext ⊢
    refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; sep_perm

private theorem step_kyber_e1_half {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (half : Fin 2) {sp curPtr : BitVec 64} {bs64 : List (BitVec 8)} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (initH : Fin 16 → BitVec 128) (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr20 : rb0.x20 = sp + BitVec.ofNat 64 0x38e0)
    (hr11 : rb0.x11 = BitVec.ofNat 64 (0x100 * half.val)) (hr12 : rb0.x12 = curPtr)
    (hbs64 : bs64.length = 64)
    (hNext : ∀ rbSB : MachineRegs,
      Reaches onExit (plSub.atomAddr kyberE1CbdSubAtom.id + if half.val = 0 then 0x0090#64 else 0x05d4#64)
        (CodeAtomLoaded kyberE1CbdSubAtom plSub ∗
          regsOwn { rb0 with
            x11 := BitVec.ofNat 64 (0x100 * (half.val + 1)), x12 := curPtr + 0x40#64,
            x13 := sp + BitVec.ofNat 64 (0x38e0 + 0x100 * half.val),
            x14 := sp + BitVec.ofNat 64 0x830,
            pstate := subPState (BitVec.ofNat 64 (0x100 * (half.val + 1))) 0x200#64,
            fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
          cbd2CstSlotsDec sp 0x8a0 ∗ cbdEScratch26Uninit sp 0x700 ∗
          cbdHalfSlots sp (0x38e0 + 0x100 * half.val) (hwCbd2OutVec bs64) ∗
          ptsTo curPtr .full bs64 ∗ R) post) :
    Reaches onExit (plSub.atomAddr kyberE1CbdSubAtom.id + 0x0090#64)
      (CodeAtomLoaded kyberE1CbdSubAtom plSub ∗
        regsOwn rb0 ∗ cbd2CstSlotsDec sp 0x8a0 ∗ cbdEScratch26Uninit sp 0x700 ∗
        cbdHalfSlots sp (0x38e0 + 0x100 * half.val) initH ∗
        ptsTo curPtr .full bs64 ∗ R) post := by
  refine Reaches.mono_pre (by sep_frame; exact AtomSep.Entails.refl _)
    (step_kyber_e1_partA rb0 hsp hrsp hr12 hbs64 fun rbSA =>
      Reaches.mono_pre (by sep_frame; exact AtomSep.Entails.refl _)
        (step_kyber_e1_partB half rb0 rbSA bs64 initH hsp hrsp hr20 hr11 fun rbSB =>
          Reaches.mono_pre (by sep_perm) (hNext rbSB)))

set_option maxHeartbeats 600000 in
set_option maxRecDepth 500000 in
private theorem step_kyber_e1_copy_body {onExit : ProcessOutcome → Prop} {plBody : LinkPlacement}
    {sp dstPtr x9In x10In : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (vecs : Fin 32 → BitVec 128) (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr11 : rb0.x11 = dstPtr) (hr9 : rb0.x9 = x9In) (hr10 : rb0.x10 = x10In)
    (hNext : ∀ rbC : MachineRegs,
      Reaches onExit (plBody.atomAddr kyberE1CopyBodySubAtom.id + 0x00cc#64)
        (CodeAtomLoaded kyberE1CopyBodySubAtom plBody ∗
          regsOwn { rb0 with
            x8 := x10In, x9 := x9In + 0x80#64, x11 := dstPtr,
            pstate := subPState x10In 4#64, fpsr := rbC.fpsr, simd := rbC.simd } ∗
          cbdUninit32 sp 0x38e0 ∗ cbdPairsPtsAt dstPtr vecs ∗ R) post) :
    Reaches onExit (plBody.atomAddr kyberE1CopyBodySubAtom.id)
      (CodeAtomLoaded kyberE1CopyBodySubAtom plBody ∗
        regsOwn rb0 ∗ cbdPoly32Slots sp 0x38e0 vecs ∗ cbdPairsUninitAt dstPtr ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x11 := dstPtr, x9 := x9In, x10 := x10In } := by
    cases rb0; simp_all
  rw [hrb]
  dsimp only [cbdPoly32Slots, cbdPairsUninitAt, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  fast_ntt768_to 0x00cc
  bupd_match_state [cbdUninit32, cbdPairsPtsAt] (fun rbC =>
    CodeAtomLoaded kyberE1CopyBodySubAtom plBody ∗
      regsOwn { rb0 with
        x8 := x10In, x9 := x9In + 0x80#64, x11 := dstPtr,
        pstate := subPState x10In 4#64, fpsr := rbC.fpsr, simd := rbC.simd } ∗
      cbdUninit32 sp 0x38e0 ∗ cbdPairsPtsAt dstPtr vecs ∗ R)
  rotate_right 1
  · refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; exact Entails.refl _
  close_bupd_eqs

private theorem step_kyber_e1_copy {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (iter : Fin 4) {sp : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (vecs : Fin 32 → BitVec 128) (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr19 : rb0.x19 = sp + BitVec.ofNat 64 0x6f50)
    (hr8 : rb0.x8 = BitVec.ofNat 64 iter.val)
    (hr9 : rb0.x9 = sp + BitVec.ofNat 64 (0x7770 + 0x80 * iter.val))
    (hr10 : rb0.x10 = BitVec.ofNat 64 (iter.val + 1))
    (hNext : ∀ rbC : MachineRegs,
      Reaches onExit (if iter.val < 3 then plSub.atomAddr kyberE1CbdSubAtom.id
                      else plSub.atomAddr kyberE1CbdSubAtom.id + 0x06a8#64)
        (CodeAtomLoaded kyberE1CbdSubAtom plSub ∗
          regsOwn { rb0 with
            x8 := BitVec.ofNat 64 (iter.val + 1),
            x9 := sp + BitVec.ofNat 64 (0x7770 + 0x80 * (iter.val + 1)),
            x11 := sp + BitVec.ofNat 64 (0x6f50 + 0x200 * iter.val),
            pstate := subPState (BitVec.ofNat 64 (iter.val + 1)) 4#64,
            fpsr := rbC.fpsr, simd := rbC.simd } ∗
          cbdUninit32 sp 0x38e0 ∗ cbdPairsPts sp (0x6f50 + 0x200 * iter.val) vecs ∗ R) post) :
    Reaches onExit (plSub.atomAddr kyberE1CbdSubAtom.id + 0x05d4#64)
      (CodeAtomLoaded kyberE1CbdSubAtom plSub ∗
        regsOwn rb0 ∗ cbdPoly32Slots sp 0x38e0 vecs ∗
        cbdPairsUninit sp (0x6f50 + 0x200 * iter.val) ∗ R) post := by
  have hsh : (sp + BitVec.ofNat 64 0x6f50) + (BitVec.ofNat 64 iter.val <<< 9) =
      sp + BitVec.ofNat 64 (0x6f50 + 0x200 * iter.val) := by
    rcases fin4_cases iter with h | h | h | h <;> subst h <;>
      rw [BitVec.add_assoc] <;> rfl
  have hrb1 : rb0 = { rb0 with x19 := sp + BitVec.ofNat 64 0x6f50, x8 := BitVec.ofNat 64 iter.val } := by
    cases rb0; simp_all
  rw [hrb1]
  sym_block to 0x05d8
  have hrb1' :
      ({ rb0 with
        x19 := sp + BitVec.ofNat 64 0x6f50, x8 := BitVec.ofNat 64 iter.val,
        x11 := (sp + BitVec.ofNat 64 0x6f50) + (BitVec.ofNat 64 iter.val <<< 9) } : MachineRegs) =
      { rb0 with x11 := sp + BitVec.ofNat 64 (0x6f50 + 0x200 * iter.val) } := by
    rw [hsh]; cases rb0; simp_all
  rw [hrb1']
  have h9add : (sp + BitVec.ofNat 64 (0x7770 + 0x80 * iter.val)) + 0x80#64 =
      sp + BitVec.ofNat 64 (0x7770 + 0x80 * (iter.val + 1)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add,
        show 0x7770 + 0x80 * iter.val + 0x80 = 0x7770 + 0x80 * (iter.val + 1) by omega]
  rw [← cbdPairsUninitAt_eq sp (0x6f50 + 0x200 * iter.val)]
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    CodeAtomLoaded kyberE1CbdSubAtom plSub ∗
      (regsOwn { rb0 with x11 := sp + BitVec.ofNat 64 (0x6f50 + 0x200 * iter.val) } ∗
        cbdPoly32Slots sp 0x38e0 vecs ∗
        cbdPairsUninitAt (sp + BitVec.ofNat 64 (0x6f50 + 0x200 * iter.val))) ∗ R) ?_
  refine step_subAtom_lift_regs (len := 0x00cc)
    (ExitPre := fun rbC =>
      regsOwn { rb0 with
        x8 := BitVec.ofNat 64 (iter.val + 1),
        x9 := sp + BitVec.ofNat 64 (0x7770 + 0x80 * (iter.val + 1)),
        x11 := sp + BitVec.ofNat 64 (0x6f50 + 0x200 * iter.val),
        pstate := subPState (BitVec.ofNat 64 (iter.val + 1)) 4#64,
        fpsr := rbC.fpsr, simd := rbC.simd } ∗
      cbdUninit32 sp 0x38e0 ∗ cbdPairsPtsAt (sp + BitVec.ofNat 64 (0x6f50 + 0x200 * iter.val)) vecs)
    (kyberE1CopyBodySub_loaded plSub) (by rw [BitVec.add_assoc]; rfl) (fun R' hDone => ?_) fun rbC => ?_
  · refine Reaches.mono_pre (by sep_perm)
      (step_kyber_e1_copy_body { rb0 with x11 := sp + BitVec.ofNat 64 (0x6f50 + 0x200 * iter.val) }
        vecs hsp hrsp rfl hr9 hr10 fun rbC => ?_)
    rw [h9add]
    exact Reaches.mono_pre (by sep_perm) (hDone rbC)
  · rw [cbdPairsPtsAt_eq sp (0x6f50 + 0x200 * iter.val) vecs]
    rcases fin4_cases iter with h | h | h | h <;> subst h
    all_goals
      dsimp only [Nat.mul_zero, Nat.add_zero, Nat.reduceMul, Nat.reduceAdd,
        BitVec.ofNat_eq_ofNat] at hNext ⊢
      sym_branch hbr; try simp only [BitVec.add_zero]
      refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
      subst hr; sep_perm

set_option maxHeartbeats 400000 in
set_option maxRecDepth 500000 in
private theorem step_kyber_e1_zero {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (rb0 : MachineRegs) {sp inPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hrsp : rb0.sp = sp)
    (hr20 : rb0.x20 = sp + BitVec.ofNat 64 0x38e0) (hr9 : rb0.x9 = inPtr)
    (hNext : ∀ rbH : MachineRegs,
      Reaches onExit (plSub.atomAddr kyberE1CbdSubAtom.id + 0x0090#64)
        (CodeAtomLoaded kyberE1CbdSubAtom plSub ∗
          regsOwn { rb0 with
            x10 := rb0.x8 + 1#64, x11 := 0#64, x12 := inPtr,
            pstate := rbH.pstate, fpsr := rbH.fpsr, simd := rbH.simd } ∗
          cbdHalfSlots sp 0x38e0 (fun _ => 0#128) ∗
          cbdHalfSlots sp (0x38e0 + 0x100) (fun _ => 0#128) ∗ R) post) :
    Reaches onExit (plSub.atomAddr kyberE1CbdSubAtom.id)
      (CodeAtomLoaded kyberE1CbdSubAtom plSub ∗ regsOwn rb0 ∗ cbdUninit32 sp 0x38e0 ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x20 := sp + BitVec.ofNat 64 0x38e0, x9 := inPtr } := by
    cases rb0; simp_all
  rw [cbdUninit32_eq_uninit16N]
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninit16N_to_vec16N fun f => ?_)
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    CodeAtomLoaded kyberE1CbdSubAtom plSub ∗ regsOwn rb0 ∗ vec16N sp 0x38e0 f 32 ∗ R) ?_
  rw [hrb]
  dsimp only [vec16N, AtomSep.sepConj_emp, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  fast_ntt768_to 0x0090
  bupd_match_state [cbdHalfSlots] (fun rbH =>
    CodeAtomLoaded kyberE1CbdSubAtom plSub ∗
      regsOwn { rb0 with
        x10 := rb0.x8 + 1#64, x11 := 0#64, x12 := inPtr,
        pstate := rbH.pstate, fpsr := rbH.fpsr, simd := rbH.simd } ∗
      cbdHalfSlots sp 0x38e0 (fun _ => 0#128) ∗
      cbdHalfSlots sp (0x38e0 + 0x100) (fun _ => 0#128) ∗ R)
  rotate_right 1
  · refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; exact Entails.refl _
  close_bupd_eqs

section SubCombineE1
attribute [local irreducible]
  cbd2CstSlotsDec cbdEScratch26Uninit cbdHalfSlots cbdPoly32Slots cbdUninit32
  cbdPairsUninit cbdPairsPts hwCbd2OutVec neonCbd2Poly16 PolyVec128

mk_cbd_e1_comb step_kyber_e1_body step_kyber_e1_iter
  step_kyber_e1_zero step_kyber_e1_half step_kyber_e1_copy
  kyberE1CbdSubAtom cbd2CstSlotsDec 0x8a0 cbdEScratch26Uninit 0x700
  0x38e0 0x6f50 0x7770 0x830 x20 4 3

/-- Full 4-iteration `e1[0..3]` `cbd2` loop (`+0x92f8` -> `+0x99a0`). -/
theorem step_kyber_e1_cbd2_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) {sp : BitVec 64} {prf4 prf5 prf6 prf7 : List (BitVec 8)} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr8 : rb0.x8 = 0#64) (hr9 : rb0.x9 = sp + 0x7770#64)
    (hr19 : rb0.x19 = sp + 0x6f50#64) (hr20 : rb0.x20 = sp + 0x38e0#64)
    (hp4 : prf4.length = 128) (hp5 : prf5.length = 128)
    (hp6 : prf6.length = 128) (hp7 : prf7.length = 128)
    (hNext : ∀ rbS' : MachineRegs,
      PolyBounded16 2 (neonCbd2Poly16 prf4) →
      PolyRepresents (neonCbd2Poly16 prf4) (samplePolyCbd2 prf4) →
      PolyBounded16 2 (neonCbd2Poly16 prf5) →
      PolyRepresents (neonCbd2Poly16 prf5) (samplePolyCbd2 prf5) →
      PolyBounded16 2 (neonCbd2Poly16 prf6) →
      PolyRepresents (neonCbd2Poly16 prf6) (samplePolyCbd2 prf6) →
      PolyBounded16 2 (neonCbd2Poly16 prf7) →
      PolyRepresents (neonCbd2Poly16 prf7) (samplePolyCbd2 prf7) →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x99a0#64)
        (CodeAtomLoaded kyberDecapsNeonAtom pl ∗
          regsOwn { rb0 with
            x8 := 4#64, x9 := sp + 0x7970#64, x10 := 4#64, x11 := sp + 0x7550#64,
            x12 := sp + 0x7970#64, x13 := sp + 0x39e0#64, x14 := sp + 0x830#64,
            pstate := rbS'.pstate, fpsr := rbS'.fpsr, simd := rbS'.simd } ∗
          kyberCbd2CstSlots sp ∗ ptsToUninit (sp + 0x700#64) 0x1a0 ∗
          ptsToUninit (sp + 0x38e0#64) 0x200 ∗
          ptsTo (sp + 0x6f50#64) .full (vec32ToBytes (PolyVec128 (neonCbd2Poly16 prf4))) ∗
          ptsTo (sp + 0x7150#64) .full (vec32ToBytes (PolyVec128 (neonCbd2Poly16 prf5))) ∗
          ptsTo (sp + 0x7350#64) .full (vec32ToBytes (PolyVec128 (neonCbd2Poly16 prf6))) ∗
          ptsTo (sp + 0x7550#64) .full (vec32ToBytes (PolyVec128 (neonCbd2Poly16 prf7))) ∗
          ptsTo (sp + 0x7770#64) .full prf4 ∗ ptsTo (sp + 0x77f0#64) .full prf5 ∗
          ptsTo (sp + 0x7870#64) .full prf6 ∗ ptsTo (sp + 0x78f0#64) .full prf7 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x92f8#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗
        regsOwn rb0 ∗ kyberCbd2CstSlots sp ∗ ptsToUninit (sp + 0x700#64) 0x1a0 ∗
        ptsToUninit (sp + 0x38e0#64) 0x200 ∗
        ptsToUninit (sp + 0x6f50#64) 0x200 ∗ ptsToUninit (sp + 0x7150#64) 0x200 ∗
        ptsToUninit (sp + 0x7350#64) 0x200 ∗ ptsToUninit (sp + 0x7550#64) 0x200 ∗
        ptsTo (sp + 0x7770#64) .full prf4 ∗ ptsTo (sp + 0x77f0#64) .full prf5 ∗
        ptsTo (sp + 0x7870#64) .full prf6 ∗ ptsTo (sp + 0x78f0#64) .full prf7 ∗ R) post := by
  have ⟨hb4, hr4⟩ := neonCbd2Poly16_spec hp4; have ⟨hb5, hr5⟩ := neonCbd2Poly16_spec hp5
  have ⟨hb6, hr6⟩ := neonCbd2Poly16_spec hp6; have ⟨hb7, hr7⟩ := neonCbd2Poly16_spec hp7
  rw [ptsToUninit_eq_cbdEScratch26 sp 0x700, ptsToUninit_eq_cbdUninit32 sp 0x38e0,
      cbdPairsUninit_eq_ptsToUninit sp 0x6f50, cbdPairsUninit_eq_ptsToUninit sp 0x7150,
      cbdPairsUninit_eq_ptsToUninit sp 0x7350, cbdPairsUninit_eq_ptsToUninit sp 0x7550]
  dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    CodeAtomLoaded kyberDecapsNeonAtom pl ∗
      (regsOwn rb0 ∗ kyberCbd2CstSlots sp ∗ cbdEScratch26Uninit sp 0x700 ∗ cbdUninit32 sp 0x38e0 ∗
        cbdPairsUninit sp 0x6f50 ∗ cbdPairsUninit sp 0x7150 ∗
        cbdPairsUninit sp 0x7350 ∗ cbdPairsUninit sp 0x7550 ∗
        ptsTo (sp + 0x7770#64) .full prf4 ∗ ptsTo (sp + 0x77f0#64) .full prf5 ∗
        ptsTo (sp + 0x7870#64) .full prf6 ∗ ptsTo (sp + 0x78f0#64) .full prf7) ∗
      (ptsToUninit (sp + 0x860#64) 16 ∗ R)) ?_
  refine step_subAtom_lift_regs (len := 0x06a8)
    (ExitPre := fun rbS' =>
      regsOwn { rb0 with
        x8 := 4#64, x9 := sp + 0x7970#64, x10 := 4#64, x11 := sp + 0x7550#64,
        x12 := sp + 0x7970#64, x13 := sp + 0x39e0#64, x14 := sp + 0x830#64,
        pstate := rbS'.pstate, fpsr := rbS'.fpsr, simd := rbS'.simd } ∗
      kyberCbd2CstSlots sp ∗ cbdEScratch26Uninit sp 0x700 ∗ cbdUninit32 sp 0x38e0 ∗
      cbdPairsPts sp 0x6f50 (PolyVec128 (neonCbd2Poly16 prf4)) ∗
      cbdPairsPts sp 0x7150 (PolyVec128 (neonCbd2Poly16 prf5)) ∗
      cbdPairsPts sp 0x7350 (PolyVec128 (neonCbd2Poly16 prf6)) ∗
      cbdPairsPts sp 0x7550 (PolyVec128 (neonCbd2Poly16 prf7)) ∗
      ptsTo (sp + 0x7770#64) .full prf4 ∗ ptsTo (sp + 0x77f0#64) .full prf5 ∗
      ptsTo (sp + 0x7870#64) .full prf6 ∗ ptsTo (sp + 0x78f0#64) .full prf7)
    (kyberE1CbdSub_loaded pl) (by rw [BitVec.add_assoc]; rfl) (fun R' hDone => ?_) fun rbS' => ?_
  · refine Reaches.mono_pre (by dsimp only [kyberE1CbdSubAtom, kyberCbd2CstSlots, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]; sep_perm)
      (cbd_e1_loop4_generic (code := kyberE1CbdSubAtom) (stagOff := 0x38e0) (dstBase := 0x6f50)
        (prfBase := 0x7770) (x13A := 0x830) (Cst := cbd2CstSlotsDec sp 0x8a0)
        (Scratch := cbdEScratch26Uninit sp 0x700) rb0 hp4 hp5 hp6 hp7
        (fun iter rb bs Rf hsp' h19' h20' _ h8' h9' hbs' =>
          step_kyber_e1_iter iter rb hsp (hsp'.trans hrsp) (h19'.trans hr19) (h20'.trans hr20) h8' h9' hbs')
        hr8 hr9 fun rbS' => Reaches.mono_pre (by dsimp only [kyberE1CbdSubAtom, kyberCbd2CstSlots, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]; sep_perm) (hDone rbS'))
  · rw [cbdPairsPts_eq_ptsTo_vec32 sp 0x6f50, cbdPairsPts_eq_ptsTo_vec32 sp 0x7150,
        cbdPairsPts_eq_ptsTo_vec32 sp 0x7350, cbdPairsPts_eq_ptsTo_vec32 sp 0x7550,
        ← ptsToUninit_eq_cbdUninit32 sp 0x38e0]
    have h700 : (ptsToUninit (sp + 0x860#64) 16 ∗ cbdEScratch26Uninit sp 0x700) =
        ptsToUninit (sp + 0x700#64) 0x1a0 := by
      simpa only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat] using (ptsToUninit_eq_cbdEScratch26 sp 0x700).symm
    refine Reaches.mono_pre ?_ (hNext rbS' hb4 hr4 hb5 hr5 hb6 hr6 hb7 hr7)
    rw [← h700]; sep_perm

end SubCombineE1

/-! ## 4. `e2` AdvSIMD `cbd2` & Stack Spill (`+0x9a2c .. +0xa158`, Sub-Atoms `5602` & `5603`) -/

private def kyberE2CbdSubAtom : CodeAtom := subAtom 5602 kyberE2CbdBytes
#derive_wtree_norel_kd0 kyberE2CbdSubAtom
set_option maxRecDepth 8192 in #derive_ntt_cached_kd0 kyberE2CbdSubAtom

private theorem kyberE2CbdSub_loaded (pl : LinkPlacement) :
    CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded kyberE2CbdSubAtom
        (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x9a2c#64)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x0614) (slice_eq_of_len_cbde cbde_all_slices.2.1)
    (by decide) (by decide) (by decide)
    (by rw [kyberDecapsNeonAtom_bytes_len]; omega) cbde_norel_e2

private def kyberE2SpillSubAtom : CodeAtom := subAtom 5603 kyberE2SpillBytes
#derive_wtree_norel_kd0 kyberE2SpillSubAtom
#derive_ntt_cached_kd0 kyberE2SpillSubAtom

private theorem kyberE2SpillSub_loaded (pl : LinkPlacement) :
    CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded kyberE2SpillSubAtom
        (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0xa040#64)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x0118) (slice_eq_of_len_cbde cbde_all_slices.2.2.1)
    (by decide) (by decide) (by decide)
    (by rw [kyberDecapsNeonAtom_bytes_len]; omega) cbde_norel_e2

set_option maxHeartbeats 400000 in
set_option maxRecDepth 500000 in
private theorem step_kyber_e2_partA {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp curPtr : BitVec 64} {bs64 : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr9 : rb0.x9 = curPtr) (hbs64 : bs64.length = 64)
    (hNext : ∀ rbS : MachineRegs,
      Reaches onExit (plSub.atomAddr kyberE2CbdSubAtom.id + 0x01f4#64)
        (CodeAtomLoaded kyberE2CbdSubAtom plSub ∗
          regsOwn (cbdE2PartARegs rb0 rbS (curPtr + 0x40#64)
            (sp + BitVec.ofNat 64 0x830) (sp + BitVec.ofNat 64 0x810) bs64) ∗
          cbd2CstSlotsDec sp 0x8a0 ∗ ptsTo curPtr .full bs64 ∗ R) post) :
    Reaches onExit (plSub.atomAddr kyberE2CbdSubAtom.id + 0x00d0#64)
      (CodeAtomLoaded kyberE2CbdSubAtom plSub ∗
        regsOwn rb0 ∗ cbd2CstSlotsDec sp 0x8a0 ∗ ptsTo curPtr .full bs64 ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x9 := curPtr } := by cases rb0; simp_all
  rw [hrb]; dsimp only [cbd2CstSlotsDec, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  fast_ntt768_to 0x01f4
  bupd_match_state [cbd2CstSlotsDec] (fun rbS =>
    CodeAtomLoaded kyberE2CbdSubAtom plSub ∗
      regsOwn (cbdE2PartARegs rb0 rbS (curPtr + 0x40#64)
        (sp + BitVec.ofNat 64 0x830) (sp + BitVec.ofNat 64 0x810) bs64) ∗
      cbd2CstSlotsDec sp 0x8a0 ∗ ptsTo curPtr .full bs64 ∗ R)
  rotate_right 1
  · exact hNext _
  · unfold cbdE2PartARegs; rw [hrsp]; rfl
  all_goals rfl

set_option maxHeartbeats 800000 in
set_option maxRecDepth 500000 in
private theorem step_kyber_e2_partB_core {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp stagPtr x8In nextPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 rbSA : MachineRegs) (bs64 : List (BitVec 8))
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr19 : rb0.x19 = stagPtr) (hr8 : rb0.x8 = x8In)
    (hNext : ∀ rbSB : MachineRegs,
      Reaches onExit (plSub.atomAddr kyberE2CbdSubAtom.id + 0x0610#64)
        (CodeAtomLoaded kyberE2CbdSubAtom plSub ∗
          regsOwn { rb0 with
            x8 := x8In + 0x100#64, x9 := nextPtr,
            x10 := stagPtr + x8In, x11 := sp + BitVec.ofNat 64 0x830,
            pstate := subPState (x8In + 0x100#64) 0x200#64,
            fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
          cbd2CstSlotsDec sp 0x8a0 ∗ cbdEScratch26Uninit sp 0x700 ∗
          cbdHalfPairsPts (stagPtr + x8In) (hwCbd2OutVec bs64) ∗ R) post) :
    Reaches onExit (plSub.atomAddr kyberE2CbdSubAtom.id + 0x01f4#64)
      (CodeAtomLoaded kyberE2CbdSubAtom plSub ∗
        regsOwn (cbdE2PartARegs rb0 rbSA nextPtr
          (sp + BitVec.ofNat 64 0x830) (sp + BitVec.ofNat 64 0x810) bs64) ∗
        cbd2CstSlotsDec sp 0x8a0 ∗ cbdEScratch26Uninit sp 0x700 ∗
        cbdHalfPairsUninit (stagPtr + x8In) ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x19 := stagPtr, x8 := x8In } := by cases rb0; simp_all
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _)
    (reaches_cbdEScratch26_to_vecs (sp := sp) (off := 0x700) fun f1 f2 v15 => ?_)
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    CodeAtomLoaded kyberE2CbdSubAtom plSub ∗
      regsOwn (cbdE2PartARegs rb0 rbSA nextPtr
        (sp + BitVec.ofNat 64 0x830) (sp + BitVec.ofNat 64 0x810) bs64) ∗
      cbd2CstSlotsDec sp 0x8a0 ∗ vec16N sp 0x700 f1 17 ∗
      ptsTo (sp + BitVec.ofNat 64 (0x700 + 0x150)) .full (leBytes128 v15) ∗
      vec16N sp (0x700 + 0x170) f2 3 ∗
      ptsToUninit (sp + BitVec.ofNat 64 (0x700 + 0x110)) 32 ∗
      ptsToUninit (sp + BitVec.ofNat 64 (0x700 + 0x130)) 32 ∗
      cbdHalfPairsUninit (stagPtr + x8In) ∗ R) ?_
  unfold cbdE2PartARegs; rw [hrb]
  dsimp only [cbd2CstSlotsDec, vec16N, cbdHalfPairsUninit, AtomSep.sepConj_emp,
    Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  fast_ntt768_to 0x0610
  bupd_match_state [cbd2CstSlotsDec, cbdEScratch26Uninit, cbdHalfPairsPts] (fun rbSB =>
    CodeAtomLoaded kyberE2CbdSubAtom plSub ∗
      regsOwn { rb0 with
        x8 := x8In + 0x100#64, x9 := nextPtr,
        x10 := stagPtr + x8In, x11 := sp + BitVec.ofNat 64 0x830,
        pstate := subPState (x8In + 0x100#64) 0x200#64,
        fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
      cbd2CstSlotsDec sp 0x8a0 ∗ cbdEScratch26Uninit sp 0x700 ∗
      cbdHalfPairsPts (stagPtr + x8In) (hwCbd2OutVec bs64) ∗ R)
  rotate_right 1
  · refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; exact Entails.refl _
  close_bupd_eqs

private theorem step_kyber_e2_partB {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (half : Fin 2) {sp nextPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 rbSA : MachineRegs) (bs64 : List (BitVec 8)) (initH : Fin 16 → BitVec 128)
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr19 : rb0.x19 = sp + BitVec.ofNat 64 0x38e0)
    (hr8 : rb0.x8 = BitVec.ofNat 64 (0x100 * half.val))
    (hNext : ∀ rbSB : MachineRegs,
      Reaches onExit (plSub.atomAddr kyberE2CbdSubAtom.id +
          if half.val = 0 then 0x00d0#64 else 0x0614#64)
        (CodeAtomLoaded kyberE2CbdSubAtom plSub ∗
          regsOwn { rb0 with
            x8 := BitVec.ofNat 64 (0x100 * (half.val + 1)), x9 := nextPtr,
            x10 := sp + BitVec.ofNat 64 (0x38e0 + 0x100 * half.val),
            x11 := sp + BitVec.ofNat 64 0x830,
            pstate := subPState (BitVec.ofNat 64 (0x100 * (half.val + 1))) 0x200#64,
            fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
          cbd2CstSlotsDec sp 0x8a0 ∗ cbdEScratch26Uninit sp 0x700 ∗
          cbdHalfSlots sp (0x38e0 + 0x100 * half.val) (hwCbd2OutVec bs64) ∗ R) post) :
    Reaches onExit (plSub.atomAddr kyberE2CbdSubAtom.id + 0x01f4#64)
      (CodeAtomLoaded kyberE2CbdSubAtom plSub ∗
        regsOwn (cbdE2PartARegs rb0 rbSA nextPtr
          (sp + BitVec.ofNat 64 0x830) (sp + BitVec.ofNat 64 0x810) bs64) ∗
        cbd2CstSlotsDec sp 0x8a0 ∗ cbdEScratch26Uninit sp 0x700 ∗
        cbdHalfSlots sp (0x38e0 + 0x100 * half.val) initH ∗ R) post := by
  have hdst : (sp + BitVec.ofNat 64 0x38e0) + BitVec.ofNat 64 (0x100 * half.val) =
      sp + BitVec.ofNat 64 (0x38e0 + 0x100 * half.val) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine AtomSep.Reaches.bupd_in_pre (by sep_frame; exact Entails.refl _)
    (cbdHalfSlots_to_pairsUninit sp (0x38e0 + 0x100 * half.val) initH) ?_
  rw [← hdst]
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _)
    (step_kyber_e2_partB_core rb0 rbSA bs64 hsp hrsp hr19 hr8 fun rbSB => ?_)
  rw [hdst, cbdHalfPairsPts_eq_cbdHalfSlots sp (0x38e0 + 0x100 * half.val) (hwCbd2OutVec bs64)]
  rcases fin2_cases half with hHalf | hHalf <;> subst hHalf
  all_goals
    dsimp only [Nat.mul_zero, Nat.add_zero, Nat.reduceMul, Nat.reduceAdd, BitVec.ofNat_eq_ofNat] at hNext ⊢
    sym_branch hbr
    dsimp only [Nat.reduceEqDiff, ↓reduceIte, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd] at hNext ⊢
    refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; sep_perm

private theorem step_kyber_e2_half {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (half : Fin 2) {sp curPtr : BitVec 64} {bs64 : List (BitVec 8)} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (initH : Fin 16 → BitVec 128) (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr19 : rb0.x19 = sp + BitVec.ofNat 64 0x38e0)
    (hr8 : rb0.x8 = BitVec.ofNat 64 (0x100 * half.val)) (hr9 : rb0.x9 = curPtr)
    (hbs64 : bs64.length = 64)
    (hNext : ∀ rbSB : MachineRegs,
      Reaches onExit (plSub.atomAddr kyberE2CbdSubAtom.id +
          if half.val = 0 then 0x00d0#64 else 0x0614#64)
        (CodeAtomLoaded kyberE2CbdSubAtom plSub ∗
          regsOwn { rb0 with
            x8 := BitVec.ofNat 64 (0x100 * (half.val + 1)), x9 := curPtr + 0x40#64,
            x10 := sp + BitVec.ofNat 64 (0x38e0 + 0x100 * half.val),
            x11 := sp + BitVec.ofNat 64 0x830,
            pstate := subPState (BitVec.ofNat 64 (0x100 * (half.val + 1))) 0x200#64,
            fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
          cbd2CstSlotsDec sp 0x8a0 ∗ cbdEScratch26Uninit sp 0x700 ∗
          cbdHalfSlots sp (0x38e0 + 0x100 * half.val) (hwCbd2OutVec bs64) ∗
          ptsTo curPtr .full bs64 ∗ R) post) :
    Reaches onExit (plSub.atomAddr kyberE2CbdSubAtom.id + 0x00d0#64)
      (CodeAtomLoaded kyberE2CbdSubAtom plSub ∗
        regsOwn rb0 ∗ cbd2CstSlotsDec sp 0x8a0 ∗ cbdEScratch26Uninit sp 0x700 ∗
        cbdHalfSlots sp (0x38e0 + 0x100 * half.val) initH ∗
        ptsTo curPtr .full bs64 ∗ R) post := by
  refine Reaches.mono_pre (by sep_frame; exact AtomSep.Entails.refl _)
    (step_kyber_e2_partA rb0 hsp hrsp hr9 hbs64 fun rbSA =>
      Reaches.mono_pre (by sep_frame; exact AtomSep.Entails.refl _)
        (step_kyber_e2_partB half rb0 rbSA bs64 initH hsp hrsp hr19 hr8 fun rbSB =>
          Reaches.mono_pre (by sep_perm) (hNext rbSB)))

set_option maxHeartbeats 400000 in
set_option maxRecDepth 500000 in
private theorem step_kyber_e2_zero {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (rb0 : MachineRegs) {sp : BitVec 64} {prfE2 : List (BitVec 8)} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hrsp : rb0.sp = sp)
    (hr19 : rb0.x19 = sp + BitVec.ofNat 64 0x38e0) (hp : prfE2.length = 128)
    (hNext : ∀ rbH : MachineRegs,
      Reaches onExit (plSub.atomAddr kyberE2CbdSubAtom.id + 0x00d0#64)
        (CodeAtomLoaded kyberE2CbdSubAtom plSub ∗
          regsOwn { rb0 with
            x8 := 0#64, x9 := sp + BitVec.ofNat 64 0x8720,
            pstate := rbH.pstate, fpsr := rbH.fpsr, simd := rbH.simd } ∗
          cbdHalfSlots sp 0x38e0 (fun _ => 0#128) ∗
          cbdHalfSlots sp (0x38e0 + 0x100) (fun _ => 0#128) ∗
          ptsTo (sp + BitVec.ofNat 64 0x8720) .full (prfE2.take 64) ∗
          ptsTo (sp + BitVec.ofNat 64 (0x8720 + 0x40)) .full (prfE2.drop 64) ∗
          ptsTo (sp + BitVec.ofNat 64 0x7770) .full prfE2 ∗ R) post) :
    Reaches onExit (plSub.atomAddr kyberE2CbdSubAtom.id)
      (CodeAtomLoaded kyberE2CbdSubAtom plSub ∗ regsOwn rb0 ∗
        cbdUninit32 sp 0x38e0 ∗ cbdUninit8 sp 0x8720 ∗
        ptsTo (sp + BitVec.ofNat 64 0x7770) .full prfE2 ∗ R) post := by
  have ht64 : (prfE2.take 64).length = 64 := by rw [List.length_take]; omega
  have hd64 : (prfE2.drop 64).length = 64 := by rw [List.length_drop]; omega
  have hrb : rb0 = { rb0 with sp := sp, x19 := sp + BitVec.ofNat 64 0x38e0 } := by cases rb0; simp_all
  rw [cbdUninit32_eq_uninit16N, cbdUninit8_eq_uninit16N]
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _)
    (reaches_uninit16N_to_vec16N (off := 0x38e0) (n := 32) fun f32 =>
      Reaches.mono_pre (by sep_frame; exact Entails.refl _)
        (reaches_uninit16N_to_vec16N (off := 0x8720) (n := 8) fun f8 => ?_))
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    CodeAtomLoaded kyberE2CbdSubAtom plSub ∗ regsOwn rb0 ∗
      vec16N sp 0x38e0 f32 32 ∗ vec16N sp 0x8720 f8 8 ∗
      ptsTo (sp + BitVec.ofNat 64 0x7770) .full prfE2 ∗ R) ?_
  rw [ptsTo_split128_64 (sp + BitVec.ofNat 64 0x7770) .full hp,
      show (sp + BitVec.ofNat 64 0x7770) + 0x40#64 = sp + BitVec.ofNat 64 (0x7770 + 0x40) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add],
      ← cbdBs64Slots_eq_ptsTo sp 0x7770 ht64, ← cbdBs64Slots_eq_ptsTo sp (0x7770 + 0x40) hd64, hrb]
  unfold cbdBs64Slots
  dsimp only [vec16N, AtomSep.sepConj_emp, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  fast_ntt768_to 0x00d0
  bupd_match_state [cbdHalfSlots, cbdBs64Slots] (fun rbH =>
    CodeAtomLoaded kyberE2CbdSubAtom plSub ∗
      regsOwn { rb0 with
        x8 := 0#64, x9 := sp + BitVec.ofNat 64 0x8720,
        pstate := rbH.pstate, fpsr := rbH.fpsr, simd := rbH.simd } ∗
      cbdHalfSlots sp 0x38e0 (fun _ => 0#128) ∗
      cbdHalfSlots sp (0x38e0 + 0x100) (fun _ => 0#128) ∗
      cbdBs64Slots sp 0x8720 (prfE2.take 64) ∗
      cbdBs64Slots sp (0x8720 + 0x40) (prfE2.drop 64) ∗
      cbdBs64Slots sp 0x7770 (prfE2.take 64) ∗
      cbdBs64Slots sp (0x7770 + 0x40) (prfE2.drop 64) ∗ R)
  rotate_right 1
  · rw [cbdBs64Slots_eq_ptsTo sp 0x8720 ht64, cbdBs64Slots_eq_ptsTo sp (0x8720 + 0x40) hd64,
        cbdBs64Slots_eq_ptsTo sp 0x7770 ht64, cbdBs64Slots_eq_ptsTo sp (0x7770 + 0x40) hd64]
    refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr
    rw [ptsTo_split128_64 (sp + BitVec.ofNat 64 0x7770) .full hp,
        show (sp + BitVec.ofNat 64 0x7770) + 0x40#64 = sp + BitVec.ofNat 64 (0x7770 + 0x40) by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
    sep_perm
  close_bupd_eqs

set_option maxHeartbeats 400000 in
set_option maxRecDepth 500000 in
private theorem step_kyber_e2_spill_lo {onExit : ProcessOutcome → Prop} {plSp : LinkPlacement}
    {sp : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (vecs : Fin 32 → BitVec 128) (fDst : Nat → BitVec 128)
    (hsp : sp.toNat % 16 = 0) (hrsp : rb0.sp = sp)
    (hNext : ∀ rbSp : MachineRegs,
      Reaches onExit (plSp.atomAddr kyberE2SpillSubAtom.id + 0x0098#64)
        (CodeAtomLoaded kyberE2SpillSubAtom plSp ∗
          regsOwn { rb0 with
            x0 := sp + 0x7770#64, x1 := 0#64, x2 := 0x800#64, x20 := sp + 0x7770#64,
            pstate := rbSp.pstate, fpsr := rbSp.fpsr, simd := rbSp.simd } ∗
          vec16N sp 0x640 (fun k => vecs ⟨k % 32, Nat.mod_lt _ (by decide)⟩) 16 ∗
          uninit16N sp 0x38e0 16 ∗ R) post) :
    Reaches onExit (plSp.atomAddr kyberE2SpillSubAtom.id)
      (CodeAtomLoaded kyberE2SpillSubAtom plSp ∗
        regsOwn rb0 ∗ vec16N sp 0x640 fDst 16 ∗
        vec16N sp 0x38e0 (fun k => vecs ⟨k % 32, Nat.mod_lt _ (by decide)⟩) 16 ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp } := by cases rb0; simp_all
  rw [hrb]
  dsimp only [vec16N, AtomSep.sepConj_emp, Nat.reduceAdd, Nat.reduceMod, BitVec.ofNat_eq_ofNat]
  fast_ntt768_to 0x0098
  bupd_match_state [vec16N, uninit16N] (fun rbSp =>
    CodeAtomLoaded kyberE2SpillSubAtom plSp ∗
      regsOwn { rb0 with
        x0 := sp + 0x7770#64, x1 := 0#64, x2 := 0x800#64, x20 := sp + 0x7770#64,
        pstate := rbSp.pstate, fpsr := rbSp.fpsr, simd := rbSp.simd } ∗
      vec16N sp 0x640 (fun k => vecs ⟨k % 32, Nat.mod_lt _ (by decide)⟩) 16 ∗
      uninit16N sp 0x38e0 16 ∗ R)
  rotate_right 1
  · refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; exact Entails.refl _
  close_bupd_eqs

set_option maxHeartbeats 400000 in
set_option maxRecDepth 500000 in
private theorem step_kyber_e2_spill_hi {onExit : ProcessOutcome → Prop} {plSp : LinkPlacement}
    {sp : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (vecs : Fin 32 → BitVec 128) (fDst : Nat → BitVec 128) (v30 v31 : BitVec 128)
    (hsp : sp.toNat % 16 = 0) (hrsp : rb0.sp = sp)
    (hNext : ∀ rbSp : MachineRegs,
      Reaches onExit (plSp.atomAddr kyberE2SpillSubAtom.id + 0x0118#64)
        (CodeAtomLoaded kyberE2SpillSubAtom plSp ∗
          regsOwn { rb0 with pstate := rbSp.pstate, fpsr := rbSp.fpsr, simd := rbSp.simd } ∗
          vec16N sp 0x740 (fun k => vecs ⟨(16 + k) % 32, Nat.mod_lt _ (by decide)⟩) 14 ∗
          ptsTo (sp + 0x830#64) .full (leBytes128 (vecs (fin32 30 1 rfl))) ∗
          ptsTo (sp + 0x850#64) .full (leBytes128 (vecs (fin32 31 0 rfl))) ∗
          uninit16N sp 0x39e0 16 ∗ R) post) :
    Reaches onExit (plSp.atomAddr kyberE2SpillSubAtom.id + 0x0098#64)
      (CodeAtomLoaded kyberE2SpillSubAtom plSp ∗
        regsOwn rb0 ∗ vec16N sp 0x740 fDst 14 ∗
        ptsTo (sp + 0x830#64) .full (leBytes128 v30) ∗
        ptsTo (sp + 0x850#64) .full (leBytes128 v31) ∗
        vec16N sp 0x39e0 (fun k => vecs ⟨(16 + k) % 32, Nat.mod_lt _ (by decide)⟩) 16 ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp } := by cases rb0; simp_all
  rw [hrb]
  dsimp only [vec16N, AtomSep.sepConj_emp, Nat.reduceAdd, Nat.reduceMod, BitVec.ofNat_eq_ofNat]
  fast_ntt768_to 0x0118
  bupd_match_state [vec16N, uninit16N] (fun rbSp =>
    CodeAtomLoaded kyberE2SpillSubAtom plSp ∗
      regsOwn { rb0 with pstate := rbSp.pstate, fpsr := rbSp.fpsr, simd := rbSp.simd } ∗
      vec16N sp 0x740 (fun k => vecs ⟨(16 + k) % 32, Nat.mod_lt _ (by decide)⟩) 14 ∗
      ptsTo (sp + 0x830#64) .full (leBytes128 (vecs (fin32 30 1 rfl))) ∗
      ptsTo (sp + 0x850#64) .full (leBytes128 (vecs (fin32 31 0 rfl))) ∗
      uninit16N sp 0x39e0 16 ∗ R)
  rotate_right 1
  · refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; exact Entails.refl _
  close_bupd_eqs

private theorem step_kyber_e2_spill_sub {onExit : ProcessOutcome → Prop} {plSp : LinkPlacement}
    {sp : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (vecs : Fin 32 → BitVec 128)
    (hsp : sp.toNat % 16 = 0) (hrsp : rb0.sp = sp)
    (hNext : ∀ rbSp : MachineRegs,
      Reaches onExit (plSp.atomAddr kyberE2SpillSubAtom.id + 0x0118#64)
        (CodeAtomLoaded kyberE2SpillSubAtom plSp ∗
          regsOwn { rb0 with
            x0 := sp + 0x7770#64, x1 := 0#64, x2 := 0x800#64, x20 := sp + 0x7770#64,
            pstate := rbSp.pstate, fpsr := rbSp.fpsr, simd := rbSp.simd } ∗
          cbdSpill30Slots sp 0x640 vecs ∗
          ptsToUninit (sp + 0x820#64) 16 ∗
          ptsTo (sp + 0x830#64) .full (leBytes128 (vecs (fin32 30 1 rfl))) ∗
          ptsToUninit (sp + 0x840#64) 16 ∗
          ptsTo (sp + 0x850#64) .full (leBytes128 (vecs (fin32 31 0 rfl))) ∗
          cbdUninit32 sp 0x38e0 ∗ R) post) :
    Reaches onExit (plSp.atomAddr kyberE2SpillSubAtom.id)
      (CodeAtomLoaded kyberE2SpillSubAtom plSp ∗
        regsOwn rb0 ∗ cbdUninit34 sp 0x640 ∗
        cbdPoly32Slots sp 0x38e0 vecs ∗ R) post := by
  have hu34 : cbdUninit34 sp 0x640 =
      (uninit16N sp 0x640 16 ∗ uninit16N sp 0x740 14 ∗
        ptsToUninit (sp + 0x820#64) 16 ∗ ptsToUninit (sp + 0x830#64) 16 ∗
        ptsToUninit (sp + 0x840#64) 16 ∗ ptsToUninit (sp + 0x850#64) 16) := by
    dsimp only [cbdUninit34, cbdUninit32, uninit16N]
    simp only [AtomSep.sepConj_emp, Nat.add_zero, Nat.reduceAdd, AtomSep.sepConj_assoc]
  have hp32 : cbdPoly32Slots sp 0x38e0 vecs =
      (vec16N sp 0x38e0 (fun k => vecs ⟨k % 32, Nat.mod_lt _ (by decide)⟩) 16 ∗
        vec16N sp 0x39e0 (fun k => vecs ⟨(16 + k) % 32, Nat.mod_lt _ (by decide)⟩) 16) := by
    dsimp only [cbdPoly32Slots, vec16N]
    simp only [AtomSep.sepConj_emp, Nat.add_zero, Nat.reduceAdd, Nat.reduceMod, AtomSep.sepConj_assoc]
  have hs30 : (vec16N sp 0x640 (fun k => vecs ⟨k % 32, Nat.mod_lt _ (by decide)⟩) 16 ∗
        vec16N sp 0x740 (fun k => vecs ⟨(16 + k) % 32, Nat.mod_lt _ (by decide)⟩) 14) = cbdSpill30Slots sp 0x640 vecs := by
    dsimp only [cbdSpill30Slots, vec16N]
    simp only [AtomSep.sepConj_emp, Nat.add_zero, Nat.reduceAdd, Nat.reduceMod, AtomSep.sepConj_assoc]
  have hu32 : (uninit16N sp 0x38e0 16 ∗ uninit16N sp 0x39e0 16) = cbdUninit32 sp 0x38e0 := by
    dsimp only [cbdUninit32, uninit16N]
    simp only [AtomSep.sepConj_emp, Nat.add_zero, Nat.reduceAdd, AtomSep.sepConj_assoc]
  rw [hu34, hp32]
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _)
    (reaches_uninit16N_to_vec16N (off := 0x640) (n := 16) fun fLo =>
      Reaches.mono_pre (by sep_frame; exact Entails.refl _)
        (reaches_uninit16N_to_vec16N (off := 0x740) (n := 14) fun fHi =>
          Reaches.mono_pre (by sep_frame; exact Entails.refl _)
            (reaches_uninit16_to_vec (addr := sp + 0x830#64) fun v30 =>
              Reaches.mono_pre (by sep_frame; exact Entails.refl _)
                (reaches_uninit16_to_vec (addr := sp + 0x850#64) fun v31 => ?_))))
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _)
    (step_kyber_e2_spill_lo rb0 vecs fLo hsp hrsp fun rbMid => ?_)
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _)
    (step_kyber_e2_spill_hi { rb0 with
        x0 := sp + 0x7770#64, x1 := 0#64, x2 := 0x800#64, x20 := sp + 0x7770#64,
        pstate := rbMid.pstate, fpsr := rbMid.fpsr, simd := rbMid.simd }
      vecs fHi v30 v31 hsp hrsp fun rbSp => ?_)
  refine Reaches.mono_pre ?_ (hNext rbSp)
  rw [← hs30, ← hu32]; sep_perm

section SubCombineE2
attribute [local irreducible]
  cbd2CstSlotsDec cbdEScratch26Uninit cbdHalfSlots cbdPoly32Slots cbdSpill30Slots
  cbdUninit8 cbdUninit22 cbdUninit32 cbdUninit34 hwCbd2OutVec neonCbd2Poly16 PolyVec128

private theorem step_kyber_e2_cbd2_sub {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (rb0 : MachineRegs) {sp : BitVec 64} {prfE2 : List (BitVec 8)} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hrsp : rb0.sp = sp)
    (hr19 : rb0.x19 = sp + BitVec.ofNat 64 0x38e0) (hp : prfE2.length = 128)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (plSub.atomAddr kyberE2CbdSubAtom.id + 0x0614#64)
        (CodeAtomLoaded kyberE2CbdSubAtom plSub ∗
          regsOwn { rb0 with
            x8 := 0x200#64, x9 := sp + BitVec.ofNat 64 (0x8720 + 0x80),
            x10 := sp + BitVec.ofNat 64 (0x38e0 + 0x100), x11 := sp + BitVec.ofNat 64 0x830,
            pstate := rbS'.pstate, fpsr := rbS'.fpsr, simd := rbS'.simd } ∗
          cbd2CstSlotsDec sp 0x8a0 ∗ cbdEScratch26Uninit sp 0x700 ∗
          cbdPoly32Slots sp 0x38e0 (PolyVec128 (neonCbd2Poly16 prfE2)) ∗
          ptsTo (sp + BitVec.ofNat 64 0x8720) .full prfE2 ∗
          ptsTo (sp + BitVec.ofNat 64 0x7770) .full prfE2 ∗ R) post) :
    Reaches onExit (plSub.atomAddr kyberE2CbdSubAtom.id)
      (CodeAtomLoaded kyberE2CbdSubAtom plSub ∗
        regsOwn rb0 ∗ cbd2CstSlotsDec sp 0x8a0 ∗ cbdEScratch26Uninit sp 0x700 ∗
        cbdUninit32 sp 0x38e0 ∗ cbdUninit8 sp 0x8720 ∗
        ptsTo (sp + BitVec.ofNat 64 0x7770) .full prfE2 ∗ R) post := by
  have ht64 : (prfE2.take 64).length = 64 := by rw [List.length_take]; omega
  have hd64 : (prfE2.drop 64).length = 64 := by rw [List.length_drop]; omega
  have ha0 : (sp + BitVec.ofNat 64 0x8720) + 0x40#64 = sp + BitVec.ofNat 64 (0x8720 + 0x40) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have ha1 : (sp + BitVec.ofNat 64 (0x8720 + 0x40)) + 0x40#64 = sp + BitVec.ofNat 64 (0x8720 + 0x80) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine Reaches.mono_pre (by sep_frame; exact AtomSep.Entails.refl _)
    (step_kyber_e2_zero rb0 hsp hrsp hr19 hp fun rbH => ?_)
  refine Reaches.mono_pre (by dsimp only [Nat.mul_zero, Nat.add_zero]; sep_frame; exact AtomSep.Entails.refl _)
    (step_kyber_e2_half ⟨0, by decide⟩
      ({ rb0 with x8 := 0#64, x9 := sp + BitVec.ofNat 64 0x8720,
                  pstate := rbH.pstate, fpsr := rbH.fpsr, simd := rbH.simd })
      (fun _ => 0#128) hsp hrsp hr19 rfl rfl ht64 fun rbSB0 => ?_)
  refine Reaches.mono_pre (by dsimp only [Nat.mul_zero, Nat.add_zero, Nat.reduceMul, Nat.reduceAdd]; rw [ha0]; sep_frame; exact AtomSep.Entails.refl _)
    (step_kyber_e2_half ⟨1, by decide⟩
      ({ rb0 with x8 := 0x100#64, x9 := sp + BitVec.ofNat 64 (0x8720 + 0x40),
                  x10 := sp + BitVec.ofNat 64 0x38e0, x11 := sp + BitVec.ofNat 64 0x830,
                  pstate := subPState 0x100#64 0x200#64, fpsr := rbSB0.fpsr, simd := rbSB0.simd })
      (fun _ => 0#128) hsp hrsp hr19 rfl rfl hd64 fun rbSB1 => ?_)
  refine Reaches.mono_pre ?_ (hNext { rbSB1 with pstate := subPState 0x200#64 0x200#64 })
  dsimp only [Nat.reduceMul, Nat.reduceAdd]
  rw [ha1, ← cbdHalves_eq_poly32Slots sp 0x38e0,
      ptsTo_split128_64 (sp + BitVec.ofNat 64 0x8720) .full hp, ha0]
  sep_perm

/-- Full `e2` `cbd2` + stack spill block (`+0x9a2c` -> `+0xa158`), demoting `prf8` scratch at
    `0x7770` and `0x8720` and reclaiming `[sp + 0x860 .. sp + 0xa00)` (`0x1a0` B). -/
theorem step_kyber_e2_cbd2_and_spill {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) {sp : BitVec 64} {prf8 : List (BitVec 8)} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr19 : rb0.x19 = sp + 0x38e0#64)
    (hp8 : prf8.length = 128)
    (hNext : ∀ rbSp : MachineRegs,
      PolyBounded16 2 (neonCbd2Poly16 prf8) →
      PolyRepresents (neonCbd2Poly16 prf8) (samplePolyCbd2 prf8) →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xa158#64)
        (CodeAtomLoaded kyberDecapsNeonAtom pl ∗
          regsOwn { rb0 with
            x0 := sp + 0x7770#64, x1 := 0#64, x2 := 0x800#64,
            x8 := 0x200#64, x9 := sp + 0x87a0#64, x10 := sp + 0x39e0#64, x11 := sp + 0x830#64,
            x20 := sp + 0x7770#64,
            pstate := rbSp.pstate, fpsr := rbSp.fpsr, simd := rbSp.simd } ∗
          kyberE2SpillRegion sp (PolyVec128 (neonCbd2Poly16 prf8)) ∗
          ptsToUninit (sp + 0x860#64) 0x1a0 ∗
          ptsToUninit (sp + 0x38e0#64) 0x200 ∗
          ptsToUninit (sp + 0x7770#64) 0x80 ∗
          ptsToUninit (sp + 0x8720#64) 0x80 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x9a2c#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗
        regsOwn rb0 ∗ kyberCbd2CstSlots sp ∗
        ptsToUninit (sp + 0x640#64) 0x260 ∗
        ptsToUninit (sp + 0x38e0#64) 0x200 ∗
        ptsTo (sp + 0x7770#64) .full prf8 ∗
        ptsToUninit (sp + 0x8720#64) 0x80 ∗ R) post := by
  have ⟨hb8, hr8⟩ := neonCbd2Poly16_spec hp8
  have h640_pre : ptsToUninit (sp + 0x640#64) 0x260 =
      (ptsToUninit (sp + 0x640#64) 0xc0 ∗ ptsToUninit (sp + 0x860#64) 16 ∗ cbdEScratch26Uninit sp 0x700) := by
    rw [show (0x260 : Nat) = 0xc0 + 0x1a0 from rfl, uninit_split_off sp 0x640 0xc0 0x1a0,
        show (0x640 + 0xc0 : Nat) = 0x700 from rfl, ptsToUninit_eq_cbdEScratch26 sp 0x700]
  have h640_mid : (ptsToUninit (sp + 0x640#64) 0xc0 ∗ ptsToUninit (sp + 0x860#64) 16 ∗ cbdEScratch26Uninit sp 0x700) =
      (cbdUninit34 sp 0x640 ∗ ptsToUninit (sp + 0x860#64) 0x40) := by
    rw [← h640_pre, show (0x260 : Nat) = 0x220 + 0x40 from rfl,
        uninit_split_off sp 0x640 0x220 0x40, ptsToUninit_eq_cbdUninit34 sp 0x640]
  rw [h640_pre, ptsToUninit_eq_cbdUninit32 sp 0x38e0, ptsToUninit_eq_cbdUninit8 sp 0x8720]
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    CodeAtomLoaded kyberDecapsNeonAtom pl ∗
      (regsOwn rb0 ∗ kyberCbd2CstSlots sp ∗ cbdEScratch26Uninit sp 0x700 ∗
        cbdUninit32 sp 0x38e0 ∗ cbdUninit8 sp 0x8720 ∗ ptsTo (sp + 0x7770#64) .full prf8) ∗
      (ptsToUninit (sp + 0x640#64) 0xc0 ∗ ptsToUninit (sp + 0x860#64) 16 ∗ R)) ?_
  refine step_subAtom_lift_regs (len := 0x0614)
    (ExitPre := fun rbMid =>
      regsOwn { rb0 with
        x8 := 0x200#64, x9 := sp + 0x87a0#64, x10 := sp + 0x39e0#64, x11 := sp + 0x830#64,
        pstate := rbMid.pstate, fpsr := rbMid.fpsr, simd := rbMid.simd } ∗
      kyberCbd2CstSlots sp ∗ cbdEScratch26Uninit sp 0x700 ∗
      cbdPoly32Slots sp 0x38e0 (PolyVec128 (neonCbd2Poly16 prf8)) ∗
      ptsTo (sp + 0x8720#64) .full prf8 ∗ ptsTo (sp + 0x7770#64) .full prf8)
    (kyberE2CbdSub_loaded pl) (by rw [BitVec.add_assoc]; rfl) (fun R' hDone => ?_) fun rbMid => ?_
  · refine Reaches.mono_pre (by dsimp only [kyberE2CbdSubAtom, kyberCbd2CstSlots]; sep_perm)
      (@step_kyber_e2_cbd2_sub _ _ rb0 _ _ R' _ hsp hrsp hr19 hp8 fun rbMid =>
        Reaches.mono_pre (by dsimp only [kyberE2CbdSubAtom, kyberCbd2CstSlots, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]; sep_perm)
          (hDone rbMid))
  · let rbMid' : MachineRegs := { rb0 with
      x8 := 0x200#64, x9 := sp + 0x87a0#64, x10 := sp + 0x39e0#64, x11 := sp + 0x830#64,
      pstate := rbMid.pstate, fpsr := rbMid.fpsr, simd := rbMid.simd }
    refine Reaches.mono_pre (by
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsToUninit (sp + 0x640#64) 0xc0 ∗ ptsToUninit (sp + 0x860#64) 16 ∗ cbdEScratch26Uninit sp 0x700) ∗ _) ?_
      rw [h640_mid]; sep_perm : _ ⊢
      CodeAtomLoaded kyberDecapsNeonAtom pl ∗
        (regsOwn rbMid' ∗ cbdUninit34 sp 0x640 ∗
          cbdPoly32Slots sp 0x38e0 (PolyVec128 (neonCbd2Poly16 prf8))) ∗
        (kyberCbd2CstSlots sp ∗ ptsToUninit (sp + 0x860#64) 0x40 ∗
          ptsTo (sp + 0x8720#64) .full prf8 ∗ ptsTo (sp + 0x7770#64) .full prf8 ∗ R)) ?_
    refine step_subAtom_lift_regs (len := 0x0118)
      (ExitPre := fun rbSp =>
        regsOwn { rbMid' with
          x0 := sp + 0x7770#64, x1 := 0#64, x2 := 0x800#64, x20 := sp + 0x7770#64,
          pstate := rbSp.pstate, fpsr := rbSp.fpsr, simd := rbSp.simd } ∗
        cbdSpill30Slots sp 0x640 (PolyVec128 (neonCbd2Poly16 prf8)) ∗
        ptsToUninit (sp + 0x820#64) 16 ∗
        ptsTo (sp + 0x830#64) .full (leBytes128 (PolyVec128 (neonCbd2Poly16 prf8) (fin32 30 1 rfl))) ∗
        ptsToUninit (sp + 0x840#64) 16 ∗
        ptsTo (sp + 0x850#64) .full (leBytes128 (PolyVec128 (neonCbd2Poly16 prf8) (fin32 31 0 rfl))) ∗
        cbdUninit32 sp 0x38e0)
      (kyberE2SpillSub_loaded pl) (by rw [BitVec.add_assoc]; rfl) (fun R' hDone => ?_) fun rbSp => ?_
    · exact Reaches.mono_pre (by sep_perm)
        (step_kyber_e2_spill_sub rbMid' (PolyVec128 (neonCbd2Poly16 prf8)) hsp hrsp fun rbSp =>
          Reaches.mono_pre (by sep_perm) (hDone rbSp))
    · refine AtomSep.Reaches.bupd_in_pre
        (by dsimp only [kyberCbd2CstSlots]; sep_frame; exact Entails.refl _)
        (cbd2CstSlotsDec_to_uninit sp 0x8a0) ?_
      rw [← ptsToUninit_eq_cbdUninit32 sp 0x38e0]
      refine reaches_demote_ptsTo (addr := sp + 0x8720#64) (bs := prf8) (n := 0x80) hp8
        (by sep_frame; exact .rfl) ?_
      refine reaches_demote_ptsTo (addr := sp + 0x7770#64) (bs := prf8) (n := 0x80) hp8
        (by sep_frame; exact .rfl) ?_
      have hm860 : (ptsToUninit (sp + 0x860#64) 0x40 ∗ ptsToUninit (sp + 0x8a0#64) 0x160) =
          ptsToUninit (sp + 0x860#64) 0x1a0 := by
        simpa only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat] using (uninit_split_off sp 0x860 0x40 0x160).symm
      refine Reaches.mono_pre ?_ (hNext rbSp hb8 hr8)
      dsimp only [kyberE2SpillRegion, kyberE2Spill30Slots, rbMid']
      sep_rw [hm860]; sep_perm

end SubCombineE2

end

end LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsCbdE0
