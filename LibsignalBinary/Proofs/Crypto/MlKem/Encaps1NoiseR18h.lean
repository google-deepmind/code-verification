/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR0Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedPolyBase -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttPure
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1DotProdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR1Base
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR18hStep
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta
import LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper
meta import Lean
meta import ProofLib
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR18hStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper

/-!
# `encapsulate1_serialized` Phase 2 Binomial NEON `NTT` Layers `128..8` (`Encaps1NoiseR18h`)

Steps the `795`-instruction unrolled Layer 7 + Stages `8h` (`vCnt ∈ {8, 4, 2, 1}`) block
(`+0x3c2c .. +0x4898`) across 4 relocation-free sub-atoms via `AutoFastNttStepper` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR18h

open Arm64 (leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (MachineRegs SepProp Reaches regsOwn ptsTo ptsToUninit)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Generated.Crypto (libcrux_ml_kem_cst16_off190Atom)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedPolyBase (
  vecBinomLayer7 vecStage8h vecBinomAfter8
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs (
  encapsulate1SerializedAtom Encaps1LoadedCtx ctx_ser polySlots128 vecSlotsFrom
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR0Base (p2OuterRegs)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR1Base (cst190_bytes_eq)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step (
  with_sub_front drop_sub_front bind_regs2
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR18hStep (bnAt)
open LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper (
  sub_pc_adv_gen sub_pc_enter_gen
)

private def bnSlotsFrom (base : BitVec 64) (u : Fin 32 → BitVec 128) (startOff k : Nat) : Nat → SepProp
  | 0 => AtomSep.emp
  | n + 1 =>
    ptsTo (base + BitVec.ofNat 64 startOff) .full (leBytes128 (bnAt u k)) ∗
    bnSlotsFrom base u (startOff + 16) (k + 1) n

private theorem polySlots128_in_eq_bnSlots (sp : BitVec 64) (v : Fin 32 → BitVec 128) :
    polySlots128 (sp + 0x10d0#64) .full v = bnSlotsFrom sp v 0x10d0 0 32 := by
  have haux : ∀ off k n, vecSlotsFrom (sp + 0x10d0#64) .full v off k n =
      bnSlotsFrom sp v (0x10d0 + off) k n := by
    intro off k n; induction n generalizing off k with
    | zero => rfl
    | succ m ih =>
      dsimp only [vecSlotsFrom, bnSlotsFrom]
      rw [ih (off + 16) (k + 1), BitVec.add_assoc, ← BitVec.ofNat_add,
          show 0x10d0 + off + 16 = 0x10d0 + (off + 16) by omega]
      rfl
  exact haux 0 0 32

private theorem bnSlots_out_eq_polySlots128 (outBase : BitVec 64) (u : Fin 32 → BitVec 128) :
    bnSlotsFrom outBase u 0 0 32 = polySlots128 outBase .full u := by
  have haux : ∀ off k n, bnSlotsFrom outBase u off k n = vecSlotsFrom outBase .full u off k n := by
    intro off k n; induction n generalizing off k with
    | zero => rfl
    | succ m ih => dsimp only [bnSlotsFrom, vecSlotsFrom]; rw [ih (off + 16) (k + 1)]; rfl
  exact haux 0 0 32

attribute [local irreducible] bnAt vecBinomLayer7 vecStage8h

set_option maxRecDepth 8192 in
private def r18hs0 : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x3c2c 0x2ac
set_option maxRecDepth 8192 in
private def r18hs1 : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x3ed8 0x2b4
set_option maxRecDepth 8192 in
private def r18hs2 : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x418c 0x388
set_option maxRecDepth 8192 in
private def r18hs3 : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x4514 0x384

private noncomputable def checkSlicesR18h (xs : List (BitVec 8)) (pos : Nat) :
    List (Nat × List (BitVec 8)) → Bool
  | [] => true
  | (start, target) :: rest =>
    let xs' := AtomSep.Process.fastDropBytes (start - pos) xs
    (AtomSep.Process.fastMatchBytes target xs').isSome && checkSlicesR18h xs' start rest

private def SlicesMatchR18h (orig : List (BitVec 8)) : List (Nat × List (BitVec 8)) → Prop
  | [] => True
  | (start, target) :: rest =>
    target = (orig.drop start).take target.length ∧ SlicesMatchR18h orig rest

private def slicesSortedR18h (pos : Nat) : List (Nat × List (BitVec 8)) → Bool
  | [] => true
  | (start, _) :: rest => decide (pos ≤ start) && slicesSortedR18h start rest

private theorem checkSlicesR18h_sound :
    ∀ (orig : List (BitVec 8)) (pos : Nat) (slices : List (Nat × List (BitVec 8))),
      slicesSortedR18h pos slices = true →
      checkSlicesR18h (orig.drop pos) pos slices = true →
      SlicesMatchR18h orig slices
  | _, _, [], _, _ => trivial
  | orig, pos, (start, target) :: rest, hsort, hchk => by
    simp only [slicesSortedR18h, Bool.and_eq_true, decide_eq_true_eq] at hsort
    simp only [checkSlicesR18h, Bool.and_eq_true] at hchk
    have hdrop : AtomSep.Process.fastDropBytes (start - pos) (orig.drop pos) = orig.drop start := by
      rw [AtomSep.Process.fastDropBytes_eq_drop, List.drop_drop, Nat.add_sub_cancel' hsort.1]
    refine ⟨?_, ?_⟩
    · have h1 := hchk.1; rw [hdrop] at h1
      cases hm : AtomSep.Process.fastMatchBytes target (orig.drop start) with
      | none => simp [hm] at h1
      | some rem => rw [AtomSep.Process.fastMatchBytes_sound target hm, List.take_left]
    · exact checkSlicesR18h_sound orig start rest hsort.2 (hdrop ▸ hchk.2)

private theorem slice_eq_of_len_r18h {orig target : List (BitVec 8)} {start len : Nat}
    (hm : target = (orig.drop start).take target.length)
    (hl : AtomSep.Process.fastLenBytes target = len := by rfl) :
    target = (orig.drop start).take len := by
  rw [AtomSep.Process.fastLenBytes_eq_length] at hl; exact hl ▸ hm

set_option maxRecDepth 8000 in
private theorem r18h_all_slices : SlicesMatchR18h encapsulate1SerializedAtom.bytes
    [(0x3c2c, r18hs0), (0x3ed8, r18hs1), (0x418c, r18hs2), (0x4514, r18hs3)] :=
  checkSlicesR18h_sound encapsulate1SerializedAtom.bytes 0 _ (by decide) rfl

private theorem r18h_norel_win :
    encapsulate1SerializedAtom.relocs.all (fun r => decide (r.offset < 0x3c2c ∨ 0x4898 ≤ r.offset)) = true := by
  decide

private theorem r18h_norel {start len : Nat}
    (hge : 0x3c2c ≤ start := by decide) (hle : start + len ≤ 0x4898 := by decide) :
    encapsulate1SerializedAtom.relocs.all (fun r => decide (r.offset < start ∨ start + len ≤ r.offset)) = true := by
  have hwin := List.all_eq_true.mp r18h_norel_win
  rw [List.all_eq_true]; intro r hr
  have h := of_decide_eq_true (hwin r hr); exact decide_eq_true (by omega)

private theorem fast_len_eq_r18h {xs : List (BitVec 8)} {n : Nat}
    (h : AtomSep.Process.fastLenBytes xs = n) : xs.length = n := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]; exact h

private theorem shift8_or_eq_add_r18h (a b : Nat) (hb : b < 256) :
    a <<< 8 ||| b = a * 256 + b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, show a * 256 + b = 2 ^ 8 * a + b by omega,
      Nat.testBit_two_pow_mul_add a (show b < 2 ^ 8 by omega) i]
  by_cases hi : i < 8
  · simp [hi, show ¬(i ≥ 8) by omega]
  · have hb0 : b.testBit i = false := Nat.testBit_lt_two_pow (by
      have hpow : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega); omega)
    simp [hi, show i ≥ 8 by omega, hb0]

private theorem fastWordEq_r18h (b0 b1 b2 b3 : BitVec 8) (w : BitVec 32) :
    Nat.beq
      (Nat.add b0.toFin.val (Nat.mul 256 (Nat.add b1.toFin.val
        (Nat.mul 256 (Nat.add b2.toFin.val (Nat.mul 256 b3.toFin.val))))))
      w.toFin.val = ((b3 ++ b2 ++ b1 ++ b0) == w) := by
  have hval : (b3 ++ b2 ++ b1 ++ b0).toNat =
      b0.toFin.val + 256 * (b1.toFin.val + 256 * (b2.toFin.val + 256 * b3.toFin.val)) := by
    simp only [BitVec.toNat_append]
    rw [shift8_or_eq_add_r18h _ _ b2.isLt, shift8_or_eq_add_r18h _ _ b1.isLt, shift8_or_eq_add_r18h _ _ b0.isLt]
    change _ = b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)); omega
  change Nat.beq _ w.toNat = ((b3 ++ b2 ++ b1 ++ b0) == w)
  have hbeq : ((b3 ++ b2 ++ b1 ++ b0) == w) = Nat.beq (b3 ++ b2 ++ b1 ++ b0).toNat w.toNat := by
    cases h : ((b3 ++ b2 ++ b1 ++ b0) == w)
    · symm; cases hb : Nat.beq (b3 ++ b2 ++ b1 ++ b0).toNat w.toNat
      · rfl
      · have heq := BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true hb); subst heq; simp at h
    · symm; rw [beq_iff_eq] at h; subst h; exact Nat.beq_refl _
  rw [hbeq, hval]; rfl

private inductive FastBytePhaseR18h where
  | s0 | s1 (b0 : Nat) | s2 (b0 b1 : Nat) | s3 (b0 b1 b2 : Nat)

private noncomputable def fastNttLookupR18h : Ntt768SimdMoves.WordTree → Nat → Nat :=
  @Ntt768SimdMoves.WordTree.rec (fun _ => Nat → Nat)
    (fun w _ => w.toFin.val)
    (fun _ _ ihE ihO idx =>
      @Bool.rec (fun _ => Nat) (ihO (Nat.div idx 2)) (ihE (Nat.div idx 2)) (Nat.beq (Nat.mod idx 2) 0))

private theorem fastNttLookupR18h_eq : ∀ (t : Ntt768SimdMoves.WordTree) (idx : Nat),
    fastNttLookupR18h t idx = (t.lookup idx).toFin.val
  | .leaf _, _ => rfl
  | .node even odd, idx => by
    change @Bool.rec (fun _ => Nat) (fastNttLookupR18h odd (Nat.div idx 2)) (fastNttLookupR18h even (Nat.div idx 2))
      (Nat.beq (Nat.mod idx 2) 0) = _
    dsimp only [Ntt768SimdMoves.WordTree.lookup]
    cases h : Nat.beq (Nat.mod idx 2) 0
    · have h' : (idx % 2 == 0) = false := h; rw [h']; exact fastNttLookupR18h_eq odd (idx / 2)
    · have h' : (idx % 2 == 0) = true := h; rw [h']; exact fastNttLookupR18h_eq even (idx / 2)

private noncomputable def fastCheckNttWTreeR18h (t : Ntt768SimdMoves.WordTree) :
    List (BitVec 8) → FastBytePhaseR18h → Nat → Bool :=
  @List.rec (BitVec 8) (fun _ => FastBytePhaseR18h → Nat → Bool)
    (fun _ _ => true)
    (fun b _ ih phase base =>
      @FastBytePhaseR18h.rec (fun _ => Bool)
        (ih (.s1 b.toFin.val) base)
        (fun b0 => ih (.s2 b0 b.toFin.val) base)
        (fun b0 b1 => ih (.s3 b0 b1 b.toFin.val) base)
        (fun b0 b1 b2 =>
          @Bool.rec (fun _ => Bool) false (ih .s0 (Nat.succ base))
            (Nat.beq (Nat.add b0 (Nat.mul 256 (Nat.add b1 (Nat.mul 256 (Nat.add b2 (Nat.mul 256 b.toFin.val))))))
              (fastNttLookupR18h t base)))
        phase)

private theorem fastCheckNttWTreeR18h_eq (t : Ntt768SimdMoves.WordTree) : ∀ (bs : List (BitVec 8)) (base : Nat),
    fastCheckNttWTreeR18h t bs .s0 base = Ntt768SimdMoves.checkWordTree bs base t
  | b0 :: b1 :: b2 :: b3 :: rest, base => by
    change @Bool.rec (fun _ => Bool) false (fastCheckNttWTreeR18h t rest .s0 (Nat.succ base))
      (Nat.beq (Nat.add b0.toFin.val (Nat.mul 256 (Nat.add b1.toFin.val
        (Nat.mul 256 (Nat.add b2.toFin.val (Nat.mul 256 b3.toFin.val)))))) (fastNttLookupR18h t base)) = _
    dsimp only [Ntt768SimdMoves.checkWordTree]
    rw [fastNttLookupR18h_eq, fastWordEq_r18h]
    cases ((b3 ++ b2 ++ b1 ++ b0) == t.lookup base)
    · rfl
    · simp only [Bool.true_and]; exact fastCheckNttWTreeR18h_eq t rest (base + 1)
  | [], _ | [_], _ | [_, _], _ | [_, _, _], _ => rfl

private theorem fastCheckNttWTreeR18h_sound {t : Ntt768SimdMoves.WordTree} {bs : List (BitVec 8)}
    (h : fastCheckNttWTreeR18h t bs .s0 0 = true) :
    Ntt768SimdMoves.checkWordTree bs 0 t = true := by
  rw [← fastCheckNttWTreeR18h_eq]; exact h

private meta partial def buildNttWTreeExprR18h (words : Array Lean.Expr) : Lean.Expr :=
  if _ : words.size ≤ 1 then
    let w := if h0 : 0 < words.size then words[0] else
      Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit 32) (Lean.mkNatLit 0)
    Lean.mkApp (Lean.mkConst ``Ntt768SimdMoves.WordTree.leaf) w
  else Id.run do
    let mut evens : Array Lean.Expr := #[]
    let mut odds : Array Lean.Expr := #[]
    for i in [0 : words.size] do
      if i % 2 == 0 then evens := evens.push words[i]! else odds := odds.push words[i]!
    return Lean.mkApp2 (Lean.mkConst ``Ntt768SimdMoves.WordTree.node)
      (buildNttWTreeExprR18h evens) (buildNttWTreeExprR18h odds)

private meta partial def extractWordsFromNttTreeR18h (t : Lean.Expr) : Array Lean.Expr :=
  let tc := t.cleanupAnnotations
  if tc.isAppOfArity ``Ntt768SimdMoves.WordTree.leaf 1 then #[tc.getArg! 0]
  else if tc.isAppOfArity ``Ntt768SimdMoves.WordTree.node 2 then
    let ev := extractWordsFromNttTreeR18h (tc.getArg! 0)
    let od := extractWordsFromNttTreeR18h (tc.getArg! 1)
    Id.run do
      let mut res : Array Lean.Expr := Array.mkEmpty (ev.size + od.size)
      for i in [0 : ev.size] do
        res := res.push ev[i]!
        if i < od.size then res := res.push od[i]!
      return res
  else #[]

local elab "#derive_ntt_cached_r18h" id:ident : command => do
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
            | throwError "derive_ntt_cached_r18h: non-literal byte"
          byteVals := byteVals.push b.toNat
          cur ← Lean.Meta.whnf (cur.getArg! 2)
        let n := byteVals.size; let nWords := n / 4
        let mut wLits : Array Lean.Expr := Array.mkEmpty nWords
        for k in [0 : nWords] do
          let wNat := byteVals[4 * k]! ||| (byteVals[4 * k + 1]! <<< 8) |||
            (byteVals[4 * k + 2]! <<< 16) ||| (byteVals[4 * k + 3]! <<< 24)
          wLits := wLits.push (Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit 32) (Lean.mkNatLit wNat))
        return (n, buildNttWTreeExprR18h wLits)
  let env ← Lean.getEnv; let curNs ← Lean.getCurrNamespace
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
      let chkPrf := Lean.mkAppN (Lean.mkConst ``fastCheckNttWTreeR18h_sound)
        #[tConst, bytesExpr, Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true)]
      Lean.addDecl (.thmDecl { name := cNm, levelParams := [], type := chkTy, value := chkPrf })
      Lean.enableRealizationsForConst cNm
      let lenExpr := Lean.mkApp2 (Lean.mkConst ``List.length [Lean.Level.zero])
        (Lean.mkApp (Lean.mkConst ``BitVec) (Lean.mkNatLit 8)) bytesExpr
      let lenSymmTy := Lean.mkApp3 (Lean.mkConst ``Eq [Lean.Level.one]) (Lean.mkConst ``Nat) (Lean.mkNatLit n) lenExpr
      let hLenFwd := Lean.mkAppN (Lean.mkConst ``fast_len_eq_r18h)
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

private meta def regToExprR18h : Arm64.Reg → Lean.Expr
  | .gpr r => Lean.mkApp (Lean.mkConst ``Arm64.Reg.gpr) (Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit 5) (Lean.mkNatLit r.toNat))
  | .sp => Lean.mkConst ``Arm64.Reg.sp
  | .xzr => Lean.mkConst ``Arm64.Reg.xzr

private meta def instrToExprR18h? (inst : Arm64.Instr) : Option Lean.Expr :=
  let bE := fun (b : Bool) => if b then Lean.mkConst ``Bool.true else Lean.mkConst ``Bool.false
  let bv := fun (w n : Nat) => Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit w) (Lean.mkNatLit n)
  let am := fun (base : Arm64.Reg) (imm : BitVec 64) => Lean.mkApp2 (Lean.mkConst ``Arm64.AddrMode.Offset) (regToExprR18h base) (bv 64 imm.toNat)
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
    some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.moveWide) #[Lean.mkConst ``Arm64.RegWidth.W32, Lean.mkConst ``Arm64.MoveWideOp.MOVZ, regToExprR18h rd, bv 16 imm16.toNat, Lean.mkNatLit hw])
  | .logicalShift .W64 .ORR rd rn rm .LSL amt =>
    some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.logicalShift) #[Lean.mkConst ``Arm64.RegWidth.W64, Lean.mkConst ``Arm64.LogicalOp.ORR, regToExprR18h rd, regToExprR18h rn, regToExprR18h rm, Lean.mkConst ``Arm64.ShiftType.LSL, Lean.mkNatLit amt])
  | .addSubImm .W64 .ADD rd rn imm12 sh =>
    some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.addSubImm) #[Lean.mkConst ``Arm64.RegWidth.W64, Lean.mkConst ``Arm64.AddSubOp.ADD, regToExprR18h rd, regToExprR18h rn, bv 12 imm12.toNat, bE sh])
  | .addSubImm .W64 .SUBS .xzr rn imm12 sh =>
    some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.addSubImm) #[Lean.mkConst ``Arm64.RegWidth.W64, Lean.mkConst ``Arm64.AddSubOp.SUBS, Lean.mkConst ``Arm64.Reg.xzr, regToExprR18h rn, bv 12 imm12.toNat, bE sh])
  | .addSubShift .W64 .ADD rd rn rm .LSL amt =>
    some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.addSubShift) #[Lean.mkConst ``Arm64.RegWidth.W64, Lean.mkConst ``Arm64.AddSubOp.ADD, regToExprR18h rd, regToExprR18h rn, regToExprR18h rm, Lean.mkConst ``Arm64.ShiftType.LSL, Lean.mkNatLit amt])
  | _ => none

private meta def buildCachedFastNttR18h? (mvarId : Lean.MVarId) :
    Lean.MetaM (Option Encaps1InvNtt37Step.FastNttAtomFacts) :=
  mvarId.withContext do
    let gTy := (← Lean.instantiateMVars (← mvarId.getType)).cleanupAnnotations
    unless gTy.isAppOfArity ``AtomSep.Reaches 4 do return none
    let pC := (gTy.getArg! 2).cleanupAnnotations
    unless pC.isAppOfArity ``AtomSep.sepConj 2 do return none
    let ctxC := (pC.getArg! 0).cleanupAnnotations
    unless ctxC.isAppOfArity ``CodeAtomLoaded 2 do return none
    let some atomDeclName := (ctxC.getArg! 0).cleanupAnnotations.constName? | return none
    let env ← Lean.getEnv; let curNs ← Lean.getCurrNamespace
    let userDeclName := (Lean.privateToUserName? atomDeclName).getD atomDeclName
    let baseFull := curNs ++ Lean.Name.mkSimple userDeclName.getString!
    let tNm := Lean.mkPrivateName env (baseFull.appendAfter "_fast_ntt_wtree")
    let cNm := Lean.mkPrivateName env (baseFull.appendAfter "_fast_ntt_wtree_ok")
    let lNm := Lean.mkPrivateName env (baseFull.appendAfter "_fast_ntt_len_symm")
    let aNm := Lean.mkPrivateName env (baseFull.appendAfter "_fast_ntt_align")
    let some (.defnInfo ti) := env.find? tNm | return none
    unless env.contains cNm && env.contains lNm && env.contains aNm do return none
    let atomExpr := Lean.mkConst atomDeclName
    let bytesExpr := Lean.mkApp (Lean.mkConst ``AtomSep.ObjLink.CodeAtom.bytes) atomExpr
    let wordLits := extractWordsFromNttTreeR18h ti.value
    let cb : Ntt768Step.CachedAtomFacts := {
      atomExpr := atomExpr, bytesExpr := bytesExpr, atomLen := wordLits.size * 4,
      hAtomLenSymm := Lean.mkConst lNm, hAlignAtom := Lean.mkConst aNm,
      wordTree? := some (Lean.mkConst tNm, Lean.mkConst cNm, wordLits)
    }
    let mut decoded : Array (Option (Arm64.Instr × Lean.Expr × Lean.Expr)) := Array.mkEmpty wordLits.size
    for wLit in wordLits do
      let some wBv ← AtomSep.SymExecImpl.evalClosedBitVecNat? 32 wLit | return none
      match Arm64.decode wBv >>= fun i => (instrToExprR18h? i).map (i, ·) with
      | some (inst, instExpr) =>
        let hDec ← match ← Ntt768Step.mkFastDecodeProof wBv.toNat.toUInt32 wLit instExpr with
          | some h => Pure.pure h
          | none =>
            let optInstr := Lean.mkApp (Lean.mkConst ``Option [Lean.Level.zero]) (Lean.mkConst ``Arm64.Instr)
            let someInst := Lean.mkApp2 (Lean.mkConst ``Option.some [Lean.Level.zero]) (Lean.mkConst ``Arm64.Instr) instExpr
            Lean.Meta.mkExpectedTypeHint (Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) optInstr someInst)
              (← Lean.Meta.mkEq (Lean.mkApp (Lean.mkConst ``Arm64.decode) wLit) someInst)
        decoded := decoded.push (some (inst, instExpr, hDec))
      | none => decoded := decoded.push none
    return some ⟨cb, Lean.mkConst tNm, Lean.mkConst cNm, wordLits, decoded⟩

private meta def rewriteDecodeFastCoreR18h? (e : Lean.Expr) : Lean.MetaM (Option Lean.Expr) := do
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

private meta partial def rewriteBinomProofR18h (e : Lean.Expr) :
    Lean.MonadCacheT Lean.ExprStructEq Lean.Expr Lean.MetaM Lean.Expr :=
  Lean.checkCache (⟨e⟩ : Lean.ExprStructEq) fun _ => do
    if let some prf ← rewriteDecodeFastCoreR18h? e then return prf
    if e.isAppOfArity ``of_decide_eq_true 3 then
      let p := (e.getArg! 0).cleanupAnnotations
      if p.isAppOfArity ``LE.le 4 && (p.getArg! 0).cleanupAnnotations.isConstOf ``Nat then
        let a := p.getArg! 2; let b := p.getArg! 3
        if !a.hasLooseBVars && !b.hasLooseBVars then
          return Lean.mkApp3 (Lean.mkConst ``Nat.le_of_ble_eq_true) a b
            (Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true))
    match e with
    | .app f a => return e.updateApp! (← rewriteBinomProofR18h f) (← rewriteBinomProofR18h a)
    | .lam _ t b _ => return e.updateLambdaE! t (← rewriteBinomProofR18h b)
    | .letE _ t v b _ => return e.updateLetE! t (← rewriteBinomProofR18h v) (← rewriteBinomProofR18h b)
    | .mdata _ b => return e.updateMData! (← rewriteBinomProofR18h b)
    | _ => return e

private meta def atStopOffR18h (goal : Lean.MVarId) (stopOff : Nat) : Lean.MetaM Bool :=
  goal.withContext do
    let gTy := (← Lean.instantiateMVars (← goal.getType)).cleanupAnnotations
    if gTy.isAppOfArity ``AtomSep.Reaches 4 then
      if let some (_, _, curOff, _) ← AtomSep.SymExecImpl.parseAtomPc? (gTy.getArg! 1) then
        return curOff == stopOff
    return false

private meta def latchFpsrR18h (mvarId0 : Lean.MVarId) : Lean.MetaM Lean.MVarId := do
  let fpsrCand? ← mvarId0.withContext do
    let gTy := (← Lean.instantiateMVars (← mvarId0.getType)).cleanupAnnotations
    unless gTy.isAppOfArity ``AtomSep.Reaches 4 do return none
    let some (_, rbExpr) := AtomSep.InvFrameImpl.replaceFirstRegsOwnInSep? (gTy.getArg! 2) (gTy.getArg! 2) | return none
    let (f34, _) := AtomSep.SymExecImpl.extractMachineRegsFields rbExpr
    let fp := f34[33]!
    if !fp.hasMVar && !fp.cleanupAnnotations.isFVar then return some fp
    return none
  let some fpVal := fpsrCand? | return mvarId0
  let (gIntro, fid) ← mvarId0.withContext do
    let freshNm ← AtomSep.InvFrameImpl.freshUserName `fpsr_c
    let gDef ← mvarId0.define freshNm (Lean.mkApp (Lean.mkConst ``BitVec) (Lean.mkNatLit 32)) fpVal
    let (fid, gIntro) ← gDef.intro1P
    Pure.pure (gIntro, fid)
  gIntro.withContext do
    let gTy := (← Lean.instantiateMVars (← gIntro.getType)).cleanupAnnotations
    let P := gTy.getArg! 2
    let some (_, oldRb) := AtomSep.InvFrameImpl.replaceFirstRegsOwnInSep? P P | return gIntro
    let (f34Init, sv32Init) := AtomSep.SymExecImpl.extractMachineRegsFields oldRb
    let rbNew := AtomSep.SymExecImpl.mkMachineRegsMk (f34Init.set! 33 (Lean.mkFVar fid))
      (AtomSep.SymExecImpl.mkSimdRegsMk sv32Init)
    let (PNew, _) := (AtomSep.InvFrameImpl.replaceFirstRegsOwnInSep? P rbNew).getD (P, oldRb)
    gIntro.replaceTargetDefEq (Lean.mkApp4 (Lean.mkConst ``AtomSep.Reaches) (gTy.getArg! 0) (gTy.getArg! 1) PNew (gTy.getArg! 3))

local syntax (name := fastBinomR18hSyn) "fast_binom_steps_r18h" " to " num : tactic

@[local tactic fastBinomR18hSyn]
private meta def elabFastBinomR18h : Lean.Elab.Tactic.Tactic
  | `(tactic| fast_binom_steps_r18h to $offStx:num) => Lean.Elab.Tactic.withMainContext do
    let stopOff := offStx.getNat
    let g0 ← Lean.Elab.Tactic.getMainGoal
    let gOut ← AtomSep.SymExecImpl.withStepperRecDepth <| AtomSep.SymExecImpl.withDeepSliceMode do
      let mut curGoal ← AtomSep.SymExecImpl.normGoalRegsInPlace g0 (etaBareFVar := false)
      let dCache ← IO.mkRef ({} : Lean.ExprMap Lean.Expr)
      let some c ← buildCachedFastNttR18h? curGoal
        | throwError "fast_binom_steps_r18h: missing cached FastNttAtomFacts"
      let (packedGoal, _) ← Ntt768Step.packBalGoalRest? curGoal
      curGoal := packedGoal
      let bv64Ty := AtomSep.SymExecImpl.bv64Type
      for _ in [0 : 32] do
        if (← atStopOffR18h curGoal stopOff) then break
        let (nextGoal, stepsDone, reachedStop) ← curGoal.withContext do
          let goalTy := (← Lean.instantiateMVars (← curGoal.getType)).cleanupAnnotations
          let (onExit, pc0, P0, post) := (goalTy.getArg! 0, goalTy.getArg! 1, goalTy.getArg! 2, goalTy.getArg! 3)
          let (mPcNext, mPNext) := (← Lean.Meta.mkFreshExprMVar bv64Ty, ← Lean.Meta.mkFreshExprMVar (Lean.mkConst ``AtomSep.SepProp))
          let midPost := Lean.Expr.lam `pc' bv64Ty (Lean.mkApp2 (Lean.mkConst ``AtomSep.sepConj)
            (Lean.mkApp (Lean.mkConst ``AtomSep.pure) (Lean.mkApp3 (Lean.mkConst ``Eq [Lean.Level.one]) bv64Ty (.bvar 0) mPcNext)) mPNext) .default
          let rawChunkTy := Lean.mkApp4 (Lean.mkConst ``AtomSep.Reaches) onExit pc0 P0 midPost
          let mChunk ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar rawChunkTy
          let mut subGoal := mChunk.mvarId!; let mut steps := 0; let mut hit := false
          while steps < 48 do
            if (← atStopOffR18h subGoal stopOff) then hit := true; break
            subGoal ← AutoFastNttStepper.stepDirectFast dCache subGoal c
            steps := steps + 1
            if steps % 8 == 0 then subGoal ← Encaps1NoiseR18hStep.foldGoalBinomNtt dCache subGoal
          subGoal ← Encaps1NoiseR18hStep.foldGoalBinomNtt dCache subGoal
          if (← atStopOffR18h subGoal stopOff) then hit := true
          let (pcEnd, PEnd) ← subGoal.withContext do
            let endTy := (← Lean.instantiateMVars (← subGoal.getType)).cleanupAnnotations
            let (pcE, pE) := (endTy.getArg! 1, endTy.getArg! 2)
            unless (← Lean.Meta.isDefEq mPcNext pcE) && (← Lean.Meta.isDefEq mPNext pE) do
              throwError "fast_binom_steps_r18h: chunk unify failed"
            subGoal.assign (Lean.mkApp3 (Lean.mkConst ``AtomSep.Reaches.refl) onExit pcE pE)
            Pure.pure (← Lean.instantiateMVars pcE, ← Lean.instantiateMVars pE)
          let chunkPrfRaw ← Lean.instantiateMVars mChunk
          let chunkPrf ← (rewriteBinomProofR18h chunkPrfRaw).run
          let chunkTy ← Lean.instantiateMVars rawChunkTy
          let mNext ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (Lean.mkApp4 (Lean.mkConst ``AtomSep.Reaches) onExit pcEnd PEnd post)
          let cutBody := Lean.mkAppN (Lean.mkConst ``AtomSep.Reaches.cut_at) #[onExit, pc0, pcEnd, P0, PEnd, post, .bvar 0, mNext]
          curGoal.assign (Lean.mkApp (Lean.Expr.lam `_hChunk chunkTy cutBody .default) chunkPrf)
          Pure.pure (← latchFpsrR18h mNext.mvarId!, steps, hit)
        curGoal ← Encaps1NoiseR18hStep.foldGoalBinomNtt dCache nextGoal
        if reachedStop || stepsDone < 48 then break
      curGoal ← Ntt768Step.unpackBalGoalRest? curGoal
      Pure.pure curGoal
    Lean.Elab.Tactic.replaceMainGoal [gOut]
  | _ => Lean.Elab.throwUnsupportedSyntax

private def r18hs0Atom : CodeAtom := subAtom 280 r18hs0
private def r18hs1Atom : CodeAtom := subAtom 281 r18hs1
private def r18hs2Atom : CodeAtom := subAtom 282 r18hs2
private def r18hs3Atom : CodeAtom := subAtom 283 r18hs3
set_option maxRecDepth 8192 in #derive_ntt_cached_r18h r18hs0Atom
set_option maxRecDepth 8192 in #derive_ntt_cached_r18h r18hs1Atom
set_option maxRecDepth 8192 in #derive_ntt_cached_r18h r18hs2Atom
set_option maxRecDepth 8192 in #derive_ntt_cached_r18h r18hs3Atom

private theorem sub_pc_enter_r18h (parent sub : CodeAtom) (pl : LinkPlacement) (off : BitVec 64) :
    pl.atomAddr parent.id + off = (shiftPl pl (pl.atomAddr parent.id + off)).atomAddr sub.id + 0#64 := by
  simp [shiftPl]

private theorem sub_pc_adv_r18h (parent sub : CodeAtom) (pl : LinkPlacement) (base delta res : BitVec 64)
    (h : base + delta = res) :
    (shiftPl pl (pl.atomAddr parent.id + base)).atomAddr sub.id + delta = pl.atomAddr parent.id + res := by
  rw [← h, ← BitVec.add_assoc]; rfl

private theorem cal_r18hs0 (pl : LinkPlacement) : Encaps1LoadedCtx pl ⊢ CodeAtomLoaded r18hs0Atom (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x3c2c#64)) :=
  (ctx_ser pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 280) (start := 0x3c2c) (len := 0x2ac) (slice_eq_of_len_r18h r18h_all_slices.1) (by decide) (by decide) (by decide) (by have h := Encaps1DotProdBase.ser_bytes_len_ge; omega) r18h_norel)
private theorem cal_r18hs1 (pl : LinkPlacement) : Encaps1LoadedCtx pl ⊢ CodeAtomLoaded r18hs1Atom (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x3ed8#64)) :=
  (ctx_ser pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 281) (start := 0x3ed8) (len := 0x2b4) (slice_eq_of_len_r18h r18h_all_slices.2.1) (by decide) (by decide) (by decide) (by have h := Encaps1DotProdBase.ser_bytes_len_ge; omega) r18h_norel)
private theorem cal_r18hs2 (pl : LinkPlacement) : Encaps1LoadedCtx pl ⊢ CodeAtomLoaded r18hs2Atom (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x418c#64)) :=
  (ctx_ser pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 282) (start := 0x418c) (len := 0x388) (slice_eq_of_len_r18h r18h_all_slices.2.2.1) (by decide) (by decide) (by decide) (by have h := Encaps1DotProdBase.ser_bytes_len_ge; omega) r18h_norel)
private theorem cal_r18hs3 (pl : LinkPlacement) : Encaps1LoadedCtx pl ⊢ CodeAtomLoaded r18hs3Atom (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x4514#64)) :=
  (ctx_ser pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 283) (start := 0x4514) (len := 0x384) (slice_eq_of_len_r18h r18h_all_slices.2.2.2.1) (by decide) (by decide) (by decide) (by have h := Encaps1DotProdBase.ser_bytes_len_ge; omega) r18h_norel)

/-- Preserved GPRs across `+0x3c2c .. +0x4898`. -/
@[expose] def R18hPreserved (rb rb' : MachineRegs) : Prop :=
  rb'.sp = rb.sp ∧ rb'.x1 = rb.x1 ∧ rb'.x2 = rb.x2 ∧ rb'.x3 = rb.x3 ∧ rb'.x4 = rb.x4 ∧
  rb'.x5 = rb.x5 ∧ rb'.x6 = rb.x6 ∧ rb'.x7 = rb.x7 ∧ rb'.x8 = rb.x8 ∧ rb'.x10 = rb.x10 ∧
  rb'.x11 = rb.x11 ∧ rb'.x12 = rb.x12 ∧ rb'.x13 = rb.x13 ∧ rb'.x14 = rb.x14 ∧ rb'.x15 = rb.x15 ∧
  rb'.x16 = rb.x16 ∧ rb'.x18 = rb.x18 ∧ rb'.x19 = rb.x19 ∧ rb'.x20 = rb.x20 ∧ rb'.x21 = rb.x21 ∧
  rb'.x22 = rb.x22 ∧ rb'.x23 = rb.x23 ∧ rb'.x24 = rb.x24 ∧ rb'.x25 = rb.x25 ∧ rb'.x26 = rb.x26 ∧
  rb'.x27 = rb.x27 ∧ rb'.x28 = rb.x28 ∧ rb'.x29 = rb.x29 ∧ rb'.x30 = rb.x30

set_option maxHeartbeats 400000 in
set_option maxRecDepth 262144 in
/-- Steps the unrolled Layer 7 + Stages `8h` block (`+0x3c2c .. +0x4898`, `795` insns), computing
`polySlots128 outBase .full (vecBinomAfter8 v)` and freeing `sp + 0x5c0..0x750` and
`sp + 0x10d0..0x12d0` back to `ptsToUninit`. -/
theorem step_p2_ntt8h {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {sp outBase : BitVec 64} {i : Nat} {rb : MachineRegs}
    {v : Fin 32 → BitVec 128} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : sp.toNat % 16 = 0)
    (hrb : rb = { p2OuterRegs rb pl sp i with x18 := BitVec.ofNat 64 (i + 1) })
    (hout : ((sp + 12288#64) + 192#64) + (BitVec.ofNat 64 i <<< 9) = outBase)
    (hcont : ∀ rb' : MachineRegs, R18hPreserved rb rb' →
      rb'.x0 = 0#64 → rb'.x9 = rb.x8 → rb'.x17 = outBase →
      rb'.simd.v15 = 0x03020302030203020100010001000100#128 →
      rb'.simd.v19 = dup8x16 0x0d01#16 →
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x4898#64)
        (Encaps1LoadedCtx pl ∗ regsOwn rb' ∗
          ptsTo (sp + 0x5b0#64) .full libcrux_ml_kem_cst16_off190Atom.bytes ∗
          ptsToUninit (sp + 0x5c0#64) 0x190 ∗
          ptsToUninit (sp + 0x10d0#64) 0x200 ∗
          polySlots128 outBase .full (vecBinomAfter8 v) ∗ R) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x3c2c#64)
      (Encaps1LoadedCtx pl ∗ regsOwn rb ∗
        ptsTo (sp + 0x5b0#64) .full libcrux_ml_kem_cst16_off190Atom.bytes ∗
        ptsToUninit (sp + 0x5c0#64) 0x190 ∗
        polySlots128 (sp + 0x10d0#64) .full v ∗
        ptsToUninit outBase 0x200 ∗ R) post := by
  have hp1 : ∀ {a b c d e f rest : SepProp},
      (a ∗ b ∗ c ∗ d ∗ e ∗ f ∗ rest) = (d ∗ f ∗ a ∗ b ∗ c ∗ e ∗ rest) := by
    intro a b c d e f rest; sep_perm
  rw [hp1,
      show sp + 0x5c0#64 = sp + BitVec.ofNat 64 (16 * 92) from rfl,
      show (0x190 : Nat) = 16 * 25 from rfl]
  refine Encaps1SampleBase.materialize_rawSlots16 sp 92 25 (by decide) fun fSc => ?_
  have hp2 : ∀ {sc out rest : SepProp}, (sc ∗ out ∗ rest) = (out ∗ sc ∗ rest) := by
    intro sc out rest; sep_perm
  rw [hp2,
      show ptsToUninit outBase 0x200 = ptsToUninit (outBase + BitVec.ofNat 64 (16 * 0)) (16 * 32) by
        rw [Nat.mul_zero, BitVec.add_zero]]
  refine Encaps1SampleBase.materialize_rawSlots16 outBase 0 32 (by decide) fun fOut => ?_
  have hp3 : ∀ {out sc a b rest : SepProp}, (out ∗ sc ∗ a ∗ b ∗ rest) = (a ∗ b ∗ sc ∗ out ∗ rest) := by
    intro out sc a b rest; sep_perm
  rw [hp3, cst190_bytes_eq, polySlots128_in_eq_bnSlots sp v]
  dsimp only [Encaps1SampleBase.rawSlots16, bnSlotsFrom, Nat.reduceMul, Nat.reduceAdd, Nat.add_zero]
  conv => arg 3; arg 2; arg 1; rw [hrb]
  dsimp only [p2OuterRegs]
  rcases hr_s : rb.simd with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
    v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩
  apply with_sub_front (cal_r18hs0 pl); conv => arg 2; rw [sub_pc_enter_r18h encapsulate1SerializedAtom r18hs0Atom pl 0x3c2c#64]
  fast_binom_steps_r18h to 0x2ac
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_r18h encapsulate1SerializedAtom r18hs0Atom pl 0x3c2c#64 0x2ac#64 0x3ed8#64 rfl]
  apply with_sub_front (cal_r18hs1 pl); conv => arg 2; rw [sub_pc_enter_r18h encapsulate1SerializedAtom r18hs1Atom pl 0x3ed8#64]
  fast_binom_steps_r18h to 0x2b4
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_r18h encapsulate1SerializedAtom r18hs1Atom pl 0x3ed8#64 0x2b4#64 0x418c#64 rfl]
  rw [hout]
  apply with_sub_front (cal_r18hs2 pl); conv => arg 2; rw [sub_pc_enter_r18h encapsulate1SerializedAtom r18hs2Atom pl 0x418c#64]
  fast_binom_steps_r18h to 0x388
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_r18h encapsulate1SerializedAtom r18hs2Atom pl 0x418c#64 0x388#64 0x4514#64 rfl]
  apply with_sub_front (cal_r18hs3 pl); conv => arg 2; rw [sub_pc_enter_r18h encapsulate1SerializedAtom r18hs3Atom pl 0x4514#64]
  fast_binom_steps_r18h to 0x384
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_r18h encapsulate1SerializedAtom r18hs3Atom pl 0x4514#64 0x384#64 0x4898#64 rfl]
  sponge_free_range sp 0x5c0 0x750
  sponge_free_range sp 0x10d0 0x12d0
  have hfold_out : bnSlotsFrom outBase (vecBinomAfter8 v) 0 0 32 =
      polySlots128 outBase .full (vecBinomAfter8 v) :=
    bnSlots_out_eq_polySlots128 outBase (vecBinomAfter8 v)
  dsimp only [vecBinomAfter8, bnSlotsFrom, Nat.reduceAdd, Nat.add_zero] at hfold_out
  simp only [AtomSep.sepConj_emp] at hfold_out
  have hp_free : ∀ {f1 f2 c r rest : SepProp}, (f1 ∗ f2 ∗ c ∗ r ∗ rest) = (c ∗ r ∗ f1 ∗ f2 ∗ rest) := by
    intro f1 f2 c r rest; sep_perm
  rw [hp_free, ← cst190_bytes_eq]
  apply bind_regs2; intro rb' hrb'
  have hpres : R18hPreserved rb rb' := by
    subst hrb'; conv => lhs; rw [hrb]
    dsimp only [R18hPreserved, p2OuterRegs]
    ((repeat refine ⟨rfl, ?_⟩); rfl)
  have hx9 : rb'.x9 = rb.x8 := by
    subst hrb'; conv => rhs; rw [hrb]
    rfl
  refine Reaches.mono_pre ?_
    (hcont rb' hpres (by subst hrb'; rfl) hx9 (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl))
  simp only [AtomSep.emp_sepConj]
  dsimp only [vecBinomAfter8]
  rw [← hfold_out]
  invntt_frame

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR18h
