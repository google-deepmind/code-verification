/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Prologue -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2P5Loop
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttA
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttPure
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step
import LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper
meta import Lean
meta import ProofLib
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper

/-!
# Phase `P8` Assembly (`+0x1078 .. +0x28c4`) & Combined `P0..P8` (`LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttB`)

Steps all 1,554 straight-line NEON butterfly instructions (`+0x1078..+0x28c0`) inline across 8
relocation-free sub-atoms via `AutoFastNttStepper` and steps `+0x28c0: bl memcpy`, establishing
`ptsTo (sp + 0xd70#64) .full (poly16ToBytes (neonInvNttMontgomery16 dot))` at `+0x28c4`
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttB

open Arm64 (leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk Dfrac SepProp SepPersistent Entails MachineRegs Reaches
  ptsTo ptsTo_uninit_of_full ptsToUninit ptsToUninit_add
  regsOwn StackBelow sepConj_mono_left)
open AtomSep.ObjLink (LinkPlacement CodeAtom CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.MuslRust (memcpyAtom
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30 memcpy_uninit_sym_ok)
open CryptoGames.MLKEM (
  Poly16 byteDecodeRaw bytesToPoly16 decodeAndDecompress
  neonPolyNttMul16 neonInvNttStage16 neonInvNttMontgomery16
)
open LibsignalBinary.Generated.Crypto (
  cst16_off3b70Atom cst16_off3b80Atom cst16_off3b90Atom cst16_off3ba0Atom
  lanon_20fd3809e27370e8d94213001821c248_0Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs (
  pairSlots pairSlots_congr pairSlots_eq_ptsTo poly16ToBytes poly16ToBytes_length
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Prologue (
  encaps2Atom encaps2_bytes_len bind_regs2 drop_pers calleeSaveFrame
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2P5Loop (polyPairFn)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttA (step_encaps2_p0_p7)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttPure (
  polyVec128_eq_st0 st0 stOut stOut_eq_inv_polyVec128
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step (
  with_sub_front drop_sub_front
)
open LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper (
  swap_raw_front sub_pc_adv_gen sub_pc_enter_gen
)

attribute [local simp] memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
attribute [local irreducible] CodeAtomLoaded RODataAtomLoaded StackBelow calleeSaveFrame
attribute [local irreducible] LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith.zetaTableAt

private theorem drop_code {a : CodeAtom} {pl : LinkPlacement} {Q : SepProp} :
    CodeAtomLoaded a pl ∗ Q ⊢ Q := drop_pers

private theorem bind_regs4 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {C1 C2 C3 : SepProp} {r : MachineRegs} {Rest : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ rb' : MachineRegs, rb' = r → Reaches onExit pc (C1 ∗ C2 ∗ C3 ∗ regsOwn rb' ∗ Rest) post) :
    Reaches onExit pc (C1 ∗ C2 ∗ C3 ∗ regsOwn r ∗ Rest) post :=
  h r rfl

private theorem with_codeAtom {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P : SepProp} [SepPersistent ctx] {pc : BitVec 64} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded encaps2Atom pl)
    (hhas_ctx : P ⊢ ctx ∗ P := by sep_cancel)
    (hk : Reaches onExit pc (CodeAtomLoaded encaps2Atom pl ∗ P) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre (Entails.trans hhas_ctx (sepConj_mono_left P hcode)) hk

/-! ## 1. Slot Helpers & 8 Sub-Atom Slices (`+0x1078 .. +0x28c0`) -/

private def natVecSlotsFrom (base : BitVec 64) (f : Nat → BitVec 128) (startOff k : Nat) : Nat → SepProp
  | 0 => AtomSep.emp
  | n + 1 =>
    ptsTo (base + BitVec.ofNat 64 startOff) .full (leBytes128 (f k)) ∗
    natVecSlotsFrom base f (startOff + 16) (k + 1) n

private theorem pairSlots16_to_st0 (sp : BitVec 64) (p : Poly16) :
    pairSlots 16 (sp + 0xb70#64) (polyPairFn p) =
      natVecSlotsFrom sp (st0 p) 0xb70 0 32 := by
  have hcongr : pairSlots 16 (sp + 0xb70#64) (polyPairFn p) =
      pairSlots 16 (sp + 0xb70#64) (fun c => (st0 p (2 * c), st0 p (2 * c + 1))) := by
    refine pairSlots_congr 16 _ fun c hc => Prod.ext ?_ ?_
    · dsimp only [polyPairFn]; rw [← polyVec128_eq_st0 p (2 * c) (by omega)]
      congr 1; ext; exact Nat.mod_eq_of_lt (by omega)
    · dsimp only [polyPairFn]; rw [← polyVec128_eq_st0 p (2 * c + 1) (by omega)]
      congr 1; ext; exact Nat.mod_eq_of_lt (by omega)
  rw [hcongr]
  dsimp only [pairSlots, natVecSlotsFrom]
  simp only [Nat.zero_add, Nat.reduceAdd, Nat.reduceMul, BitVec.add_assoc, AtomSep.sepConj_emp]
  rfl

private theorem stOut_slots_to_ptsTo (sp : BitVec 64) {dot : Poly16} (hdot : dot.size = 256)
    (hva : (sp + 0xb70#64).toNat + 512 ≤ 2 ^ 64) :
    let s1 := (neonInvNttStage16 2 127 true dot).1
    let s2 := (neonInvNttStage16 4 63 false s1).1
    natVecSlotsFrom sp (stOut s2) 0xb70 0 32 =
    ptsTo (sp + 0xb70#64) .full (poly16ToBytes (neonInvNttMontgomery16 dot)) := by
  intro s1 s2
  have hpoly : poly16ToBytes (neonInvNttMontgomery16 dot) =
      Encaps2Defs.pairSlotsBytes 16 (polyPairFn (neonInvNttMontgomery16 dot)) := rfl
  rw [hpoly, ← pairSlots_eq_ptsTo 16 (sp + 0xb70#64) (polyPairFn (neonInvNttMontgomery16 dot)) hva]
  have hcongr : pairSlots 16 (sp + 0xb70#64) (polyPairFn (neonInvNttMontgomery16 dot)) =
      pairSlots 16 (sp + 0xb70#64) (fun c => (stOut s2 (2 * c), stOut s2 (2 * c + 1))) := by
    refine pairSlots_congr 16 _ fun c hc => Prod.ext ?_ ?_
    · dsimp only [polyPairFn]; rw [stOut_eq_inv_polyVec128 hdot (2 * c) (by omega)]
      congr 1; ext; exact Nat.mod_eq_of_lt (by omega)
    · dsimp only [polyPairFn]; rw [stOut_eq_inv_polyVec128 hdot (2 * c + 1) (by omega)]
      congr 1; ext; exact Nat.mod_eq_of_lt (by omega)
  rw [hcongr]
  dsimp only [pairSlots, natVecSlotsFrom]
  simp only [Nat.zero_add, Nat.reduceAdd, Nat.reduceMul, BitVec.add_assoc, AtomSep.sepConj_emp]
  rfl

set_option maxRecDepth 8192 in
private def p8s0 : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental12encapsulate2Atom 0x1078 0x30c
set_option maxRecDepth 8192 in
private def p8s1 : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental12encapsulate2Atom 0x1384 0x30c
set_option maxRecDepth 8192 in
private def p8s2 : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental12encapsulate2Atom 0x1690 0x30c
set_option maxRecDepth 8192 in
private def p8s3 : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental12encapsulate2Atom 0x199c 0x30c
set_option maxRecDepth 8192 in
private def p8s4 : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental12encapsulate2Atom 0x1ca8 0x30c
set_option maxRecDepth 8192 in
private def p8s5 : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental12encapsulate2Atom 0x1fb4 0x30c
set_option maxRecDepth 8192 in
private def p8s6 : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental12encapsulate2Atom 0x22c0 0x30c
set_option maxRecDepth 8192 in
private def p8s7 : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental12encapsulate2Atom 0x25cc 0x2f4
private def p8BlBytes : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental12encapsulate2Atom 0x28c0 0x04
private def p8BlRelocs : List AtomSep.ObjLink.RelocSite :=
  slice_atom_relocs% LibsignalBinary.Generated.Crypto.rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental12encapsulate2Atom 0x28c0 0x04
private def p8BlSubAtom : CodeAtom := Decaps768SubReloc.subAtomRel 908 p8BlBytes p8BlRelocs

private theorem fast_len_eq_p8 {xs : List (BitVec 8)} {n : Nat}
    (h : AtomSep.Process.fastLenBytes xs = n) : xs.length = n := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]; exact h

private theorem shift8_or_eq_add_p8 (a b : Nat) (hb : b < 256) :
    a <<< 8 ||| b = a * 256 + b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, show a * 256 + b = 2 ^ 8 * a + b by omega,
      Nat.testBit_two_pow_mul_add a (show b < 2 ^ 8 by omega) i]
  by_cases hi : i < 8
  · simp [hi, show ¬(i ≥ 8) by omega]
  · have hb0 : b.testBit i = false := Nat.testBit_lt_two_pow (by
      have hpow : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega); omega)
    simp [hi, show i ≥ 8 by omega, hb0]

private theorem fastWordEq_p8 (b0 b1 b2 b3 : BitVec 8) (w : BitVec 32) :
    Nat.beq
      (Nat.add b0.toFin.val (Nat.mul 256 (Nat.add b1.toFin.val
        (Nat.mul 256 (Nat.add b2.toFin.val (Nat.mul 256 b3.toFin.val))))))
      w.toFin.val = ((b3 ++ b2 ++ b1 ++ b0) == w) := by
  have hval : (b3 ++ b2 ++ b1 ++ b0).toNat =
      b0.toFin.val + 256 * (b1.toFin.val + 256 * (b2.toFin.val + 256 * b3.toFin.val)) := by
    simp only [BitVec.toNat_append]
    rw [shift8_or_eq_add_p8 _ _ b2.isLt, shift8_or_eq_add_p8 _ _ b1.isLt, shift8_or_eq_add_p8 _ _ b0.isLt]
    change _ = b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)); omega
  change Nat.beq _ w.toNat = ((b3 ++ b2 ++ b1 ++ b0) == w)
  have hbeq : ((b3 ++ b2 ++ b1 ++ b0) == w) = Nat.beq (b3 ++ b2 ++ b1 ++ b0).toNat w.toNat := by
    cases h : ((b3 ++ b2 ++ b1 ++ b0) == w)
    · symm; cases hb : Nat.beq (b3 ++ b2 ++ b1 ++ b0).toNat w.toNat
      · rfl
      · have heq := BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true hb); subst heq; simp at h
    · symm; rw [beq_iff_eq] at h; subst h; exact Nat.beq_refl _
  rw [hbeq, hval]; rfl

private inductive FastBytePhaseP8 where
  | s0 | s1 (b0 : Nat) | s2 (b0 b1 : Nat) | s3 (b0 b1 b2 : Nat)

private noncomputable def fastNttLookupP8 : Ntt768SimdMoves.WordTree → Nat → Nat :=
  @Ntt768SimdMoves.WordTree.rec (fun _ => Nat → Nat)
    (fun w _ => w.toFin.val)
    (fun _ _ ihE ihO idx =>
      @Bool.rec (fun _ => Nat) (ihO (Nat.div idx 2)) (ihE (Nat.div idx 2)) (Nat.beq (Nat.mod idx 2) 0))

private theorem fastNttLookupP8_eq : ∀ (t : Ntt768SimdMoves.WordTree) (idx : Nat),
    fastNttLookupP8 t idx = (t.lookup idx).toFin.val
  | .leaf _, _ => rfl
  | .node even odd, idx => by
    change @Bool.rec (fun _ => Nat) (fastNttLookupP8 odd (Nat.div idx 2)) (fastNttLookupP8 even (Nat.div idx 2))
      (Nat.beq (Nat.mod idx 2) 0) = _
    dsimp only [Ntt768SimdMoves.WordTree.lookup]
    cases h : Nat.beq (Nat.mod idx 2) 0
    · have h' : (idx % 2 == 0) = false := h; rw [h']; exact fastNttLookupP8_eq odd (idx / 2)
    · have h' : (idx % 2 == 0) = true := h; rw [h']; exact fastNttLookupP8_eq even (idx / 2)

private noncomputable def fastCheckNttWTreeP8 (t : Ntt768SimdMoves.WordTree) :
    List (BitVec 8) → FastBytePhaseP8 → Nat → Bool :=
  @List.rec (BitVec 8) (fun _ => FastBytePhaseP8 → Nat → Bool)
    (fun _ _ => true)
    (fun b _ ih phase base =>
      @FastBytePhaseP8.rec (fun _ => Bool)
        (ih (.s1 b.toFin.val) base)
        (fun b0 => ih (.s2 b0 b.toFin.val) base)
        (fun b0 b1 => ih (.s3 b0 b1 b.toFin.val) base)
        (fun b0 b1 b2 =>
          @Bool.rec (fun _ => Bool) false (ih .s0 (Nat.succ base))
            (Nat.beq (Nat.add b0 (Nat.mul 256 (Nat.add b1 (Nat.mul 256 (Nat.add b2 (Nat.mul 256 b.toFin.val))))))
              (fastNttLookupP8 t base)))
        phase)

private theorem fastCheckNttWTreeP8_eq (t : Ntt768SimdMoves.WordTree) : ∀ (bs : List (BitVec 8)) (base : Nat),
    fastCheckNttWTreeP8 t bs .s0 base = Ntt768SimdMoves.checkWordTree bs base t
  | b0 :: b1 :: b2 :: b3 :: rest, base => by
    change @Bool.rec (fun _ => Bool) false (fastCheckNttWTreeP8 t rest .s0 (Nat.succ base))
      (Nat.beq (Nat.add b0.toFin.val (Nat.mul 256 (Nat.add b1.toFin.val
        (Nat.mul 256 (Nat.add b2.toFin.val (Nat.mul 256 b3.toFin.val)))))) (fastNttLookupP8 t base)) = _
    dsimp only [Ntt768SimdMoves.checkWordTree]
    rw [fastNttLookupP8_eq, fastWordEq_p8]
    cases ((b3 ++ b2 ++ b1 ++ b0) == t.lookup base)
    · rfl
    · simp only [Bool.true_and]; exact fastCheckNttWTreeP8_eq t rest (base + 1)
  | [], _ | [_], _ | [_, _], _ | [_, _, _], _ => rfl

private theorem fastCheckNttWTreeP8_sound {t : Ntt768SimdMoves.WordTree} {bs : List (BitVec 8)}
    (h : fastCheckNttWTreeP8 t bs .s0 0 = true) :
    Ntt768SimdMoves.checkWordTree bs 0 t = true := by
  rw [← fastCheckNttWTreeP8_eq]; exact h

private meta partial def buildNttWTreeExprP8 (words : Array Lean.Expr) : Lean.Expr :=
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
      (buildNttWTreeExprP8 evens) (buildNttWTreeExprP8 odds)

private meta partial def extractWordsFromNttTreeP8 (t : Lean.Expr) : Array Lean.Expr :=
  let tc := t.cleanupAnnotations
  if tc.isAppOfArity ``Ntt768SimdMoves.WordTree.leaf 1 then #[tc.getArg! 0]
  else if tc.isAppOfArity ``Ntt768SimdMoves.WordTree.node 2 then
    let ev := extractWordsFromNttTreeP8 (tc.getArg! 0)
    let od := extractWordsFromNttTreeP8 (tc.getArg! 1)
    Id.run do
      let mut res : Array Lean.Expr := Array.mkEmpty (ev.size + od.size)
      for i in [0 : ev.size] do
        res := res.push ev[i]!
        if i < od.size then res := res.push od[i]!
      return res
  else #[]

local elab "#derive_ntt_cached_p8" id:ident : command => do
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
            | throwError "derive_ntt_cached_p8: non-literal byte"
          byteVals := byteVals.push b.toNat
          cur ← Lean.Meta.whnf (cur.getArg! 2)
        let n := byteVals.size; let nWords := n / 4
        let mut wLits : Array Lean.Expr := Array.mkEmpty nWords
        for k in [0 : nWords] do
          let wNat := byteVals[4 * k]! ||| (byteVals[4 * k + 1]! <<< 8) |||
            (byteVals[4 * k + 2]! <<< 16) ||| (byteVals[4 * k + 3]! <<< 24)
          wLits := wLits.push (Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit 32) (Lean.mkNatLit wNat))
        return (n, buildNttWTreeExprP8 wLits)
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
      let chkPrf := Lean.mkAppN (Lean.mkConst ``fastCheckNttWTreeP8_sound)
        #[tConst, bytesExpr, Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true)]
      Lean.addDecl (.thmDecl { name := cNm, levelParams := [], type := chkTy, value := chkPrf })
      Lean.enableRealizationsForConst cNm
      let lenExpr := Lean.mkApp2 (Lean.mkConst ``List.length [Lean.Level.zero])
        (Lean.mkApp (Lean.mkConst ``BitVec) (Lean.mkNatLit 8)) bytesExpr
      let lenSymmTy := Lean.mkApp3 (Lean.mkConst ``Eq [Lean.Level.one]) (Lean.mkConst ``Nat) (Lean.mkNatLit n) lenExpr
      let hLenFwd := Lean.mkAppN (Lean.mkConst ``fast_len_eq_p8)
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

private meta def regToExprP8 : Arm64.Reg → Lean.Expr
  | .gpr r => Lean.mkApp (Lean.mkConst ``Arm64.Reg.gpr) (Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit 5) (Lean.mkNatLit r.toNat))
  | .sp => Lean.mkConst ``Arm64.Reg.sp
  | .xzr => Lean.mkConst ``Arm64.Reg.xzr

private meta def instrToExprP8? (inst : Arm64.Instr) : Option Lean.Expr :=
  let bE := fun (b : Bool) => if b then Lean.mkConst ``Bool.true else Lean.mkConst ``Bool.false
  let bv := fun (w n : Nat) => Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit w) (Lean.mkNatLit n)
  let am := fun (base : Arm64.Reg) (imm : BitVec 64) => Lean.mkApp2 (Lean.mkConst ``Arm64.AddrMode.Offset) (regToExprP8 base) (bv 64 imm.toNat)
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
    some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.moveWide) #[Lean.mkConst ``Arm64.RegWidth.W32, Lean.mkConst ``Arm64.MoveWideOp.MOVZ, regToExprP8 rd, bv 16 imm16.toNat, Lean.mkNatLit hw])
  | .logicalShift .W64 .ORR rd rn rm .LSL amt =>
    some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.logicalShift) #[Lean.mkConst ``Arm64.RegWidth.W64, Lean.mkConst ``Arm64.LogicalOp.ORR, regToExprP8 rd, regToExprP8 rn, regToExprP8 rm, Lean.mkConst ``Arm64.ShiftType.LSL, Lean.mkNatLit amt])
  | .addSubImm .W64 .ADD rd rn imm12 sh =>
    some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.addSubImm) #[Lean.mkConst ``Arm64.RegWidth.W64, Lean.mkConst ``Arm64.AddSubOp.ADD, regToExprP8 rd, regToExprP8 rn, bv 12 imm12.toNat, bE sh])
  | .addSubImm .W64 .SUBS .xzr rn imm12 sh =>
    some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.addSubImm) #[Lean.mkConst ``Arm64.RegWidth.W64, Lean.mkConst ``Arm64.AddSubOp.SUBS, Lean.mkConst ``Arm64.Reg.xzr, regToExprP8 rn, bv 12 imm12.toNat, bE sh])
  | .addSubShift .W64 .ADD rd rn rm .LSL amt =>
    some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.addSubShift) #[Lean.mkConst ``Arm64.RegWidth.W64, Lean.mkConst ``Arm64.AddSubOp.ADD, regToExprP8 rd, regToExprP8 rn, regToExprP8 rm, Lean.mkConst ``Arm64.ShiftType.LSL, Lean.mkNatLit amt])
  | _ => none

private meta def buildCachedFastNttP8? (mvarId : Lean.MVarId) :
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
    let wordLits := extractWordsFromNttTreeP8 ti.value
    let cb : Ntt768Step.CachedAtomFacts := {
      atomExpr := atomExpr, bytesExpr := bytesExpr, atomLen := wordLits.size * 4,
      hAtomLenSymm := Lean.mkConst lNm, hAlignAtom := Lean.mkConst aNm,
      wordTree? := some (Lean.mkConst tNm, Lean.mkConst cNm, wordLits)
    }
    let mut decoded : Array (Option (Arm64.Instr × Lean.Expr × Lean.Expr)) := Array.mkEmpty wordLits.size
    for wLit in wordLits do
      let some wBv ← AtomSep.SymExecImpl.evalClosedBitVecNat? 32 wLit | return none
      match Arm64.decode wBv >>= fun i => (instrToExprP8? i).map (i, ·) with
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

private meta def rewriteDecodeFastCoreP8? (e : Lean.Expr) : Lean.MetaM (Option Lean.Expr) := do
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

private meta partial def rewriteInvNttProofP8 (e : Lean.Expr) :
    Lean.MonadCacheT Lean.ExprStructEq Lean.Expr Lean.MetaM Lean.Expr :=
  Lean.checkCache (⟨e⟩ : Lean.ExprStructEq) fun _ => do
    if let some prf ← rewriteDecodeFastCoreP8? e then return prf
    if e.isAppOfArity ``of_decide_eq_true 3 then
      let p := (e.getArg! 0).cleanupAnnotations
      if p.isAppOfArity ``LE.le 4 && (p.getArg! 0).cleanupAnnotations.isConstOf ``Nat then
        let a := p.getArg! 2; let b := p.getArg! 3
        if !a.hasLooseBVars && !b.hasLooseBVars then
          return Lean.mkApp3 (Lean.mkConst ``Nat.le_of_ble_eq_true) a b
            (Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true))
    match e with
    | .app f a => return e.updateApp! (← rewriteInvNttProofP8 f) (← rewriteInvNttProofP8 a)
    | .lam _ t b _ => return e.updateLambdaE! t (← rewriteInvNttProofP8 b)
    | .letE _ t v b _ => return e.updateLetE! t (← rewriteInvNttProofP8 v) (← rewriteInvNttProofP8 b)
    | .mdata _ b => return e.updateMData! (← rewriteInvNttProofP8 b)
    | _ => return e

private meta def atStopOffP8 (goal : Lean.MVarId) (stopOff : Nat) : Lean.MetaM Bool :=
  goal.withContext do
    let gTy := (← Lean.instantiateMVars (← goal.getType)).cleanupAnnotations
    if gTy.isAppOfArity ``AtomSep.Reaches 4 then
      if let some (_, _, curOff, _) ← AtomSep.SymExecImpl.parseAtomPc? (gTy.getArg! 1) then
        return curOff == stopOff
    return false

private meta def latchFpsrP8 (mvarId0 : Lean.MVarId) : Lean.MetaM Lean.MVarId := do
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

local syntax (name := fastInvNttP8Syn) "fast_invntt_steps_p8" " to " num : tactic

@[local tactic fastInvNttP8Syn]
private meta def elabFastInvNttP8 : Lean.Elab.Tactic.Tactic
  | `(tactic| fast_invntt_steps_p8 to $offStx:num) => Lean.Elab.Tactic.withMainContext do
    let stopOff := offStx.getNat
    let g0 ← Lean.Elab.Tactic.getMainGoal
    let gOut ← AtomSep.SymExecImpl.withStepperRecDepth <| AtomSep.SymExecImpl.withDeepSliceMode do
      let mut curGoal ← AtomSep.SymExecImpl.normGoalRegsInPlace g0 (etaBareFVar := false)
      let dCache ← IO.mkRef ({} : Lean.ExprMap Lean.Expr)
      let some c ← buildCachedFastNttP8? curGoal
        | throwError "fast_invntt_steps_p8: missing cached FastNttAtomFacts"
      let (packedGoal, _) ← Ntt768Step.packBalGoalRest? curGoal
      curGoal := packedGoal
      let bv64Ty := AtomSep.SymExecImpl.bv64Type
      for _ in [0 : 64] do
        if (← atStopOffP8 curGoal stopOff) then break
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
            if (← atStopOffP8 subGoal stopOff) then hit := true; break
            subGoal ← AutoFastNttStepper.stepDirectFast dCache subGoal c
            steps := steps + 1
            if steps % 8 == 0 then subGoal ← Encaps1InvNtt37Step.foldGoalInvNtt subGoal
          subGoal ← Encaps1InvNtt37Step.foldGoalInvNtt subGoal
          if (← atStopOffP8 subGoal stopOff) then hit := true
          let (pcEnd, PEnd) ← subGoal.withContext do
            let endTy := (← Lean.instantiateMVars (← subGoal.getType)).cleanupAnnotations
            let (pcE, pE) := (endTy.getArg! 1, endTy.getArg! 2)
            unless (← Lean.Meta.isDefEq mPcNext pcE) && (← Lean.Meta.isDefEq mPNext pE) do
              throwError "fast_invntt_steps_p8: chunk unify failed"
            subGoal.assign (Lean.mkApp3 (Lean.mkConst ``AtomSep.Reaches.refl) onExit pcE pE)
            Pure.pure (← Lean.instantiateMVars pcE, ← Lean.instantiateMVars pE)
          let chunkPrfRaw ← Lean.instantiateMVars mChunk
          let chunkPrf ← (rewriteInvNttProofP8 chunkPrfRaw).run
          let chunkTy ← Lean.instantiateMVars rawChunkTy
          let mNext ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (Lean.mkApp4 (Lean.mkConst ``AtomSep.Reaches) onExit pcEnd PEnd post)
          let cutBody := Lean.mkAppN (Lean.mkConst ``AtomSep.Reaches.cut_at) #[onExit, pc0, pcEnd, P0, PEnd, post, .bvar 0, mNext]
          curGoal.assign (Lean.mkApp (Lean.Expr.lam `_hChunk chunkTy cutBody .default) chunkPrf)
          Pure.pure (← latchFpsrP8 mNext.mvarId!, steps, hit)
        curGoal ← Encaps1InvNtt37Step.foldGoalInvNtt nextGoal
        if reachedStop || stepsDone < 48 then break
      curGoal ← Ntt768Step.unpackBalGoalRest? curGoal
      Pure.pure curGoal
    Lean.Elab.Tactic.replaceMainGoal [gOut]
  | _ => Lean.Elab.throwUnsupportedSyntax

private def p8s0Atom : CodeAtom := subAtom 820 p8s0
private def p8s1Atom : CodeAtom := subAtom 821 p8s1
private def p8s2Atom : CodeAtom := subAtom 822 p8s2
private def p8s3Atom : CodeAtom := subAtom 823 p8s3
private def p8s4Atom : CodeAtom := subAtom 824 p8s4
private def p8s5Atom : CodeAtom := subAtom 825 p8s5
private def p8s6Atom : CodeAtom := subAtom 826 p8s6
private def p8s7Atom : CodeAtom := subAtom 827 p8s7
set_option maxRecDepth 8192 in #derive_ntt_cached_p8 p8s0Atom
set_option maxRecDepth 8192 in #derive_ntt_cached_p8 p8s1Atom
set_option maxRecDepth 8192 in #derive_ntt_cached_p8 p8s2Atom
set_option maxRecDepth 8192 in #derive_ntt_cached_p8 p8s3Atom
set_option maxRecDepth 8192 in #derive_ntt_cached_p8 p8s4Atom
set_option maxRecDepth 8192 in #derive_ntt_cached_p8 p8s5Atom
set_option maxRecDepth 8192 in #derive_ntt_cached_p8 p8s6Atom
set_option maxRecDepth 8192 in #derive_ntt_cached_p8 p8s7Atom

private noncomputable def fastMatchAll : List (List (BitVec 8)) → List (BitVec 8) → Bool
  | [], _ => true
  | s :: ss, rest =>
    match AtomSep.Process.fastMatchBytes s rest with
    | none => false
    | some rem => fastMatchAll ss rem

private theorem fastMatchAll_sound :
    ∀ (ss : List (List (BitVec 8))) (rest : List (BitVec 8)),
      fastMatchAll ss rest = true → ∃ tail, rest = ss.flatten ++ tail
  | [], rest, _ => ⟨rest, rfl⟩
  | s :: ss, rest, h => by
    unfold fastMatchAll at h
    cases hm : AtomSep.Process.fastMatchBytes s rest with
    | none => rw [hm] at h; cases h
    | some rem =>
      rw [hm] at h
      have hs := AtomSep.Process.fastMatchBytes_sound s hm
      rcases fastMatchAll_sound ss rem h with ⟨tail, ht⟩
      exact ⟨tail, by rw [hs, ht, List.flatten_cons, List.append_assoc]⟩

private theorem p8_all_slices :
    p8s0 = (encaps2Atom.bytes.drop 0x1078).take 0x30c ∧
    p8s1 = (encaps2Atom.bytes.drop 0x1384).take 0x30c ∧
    p8s2 = (encaps2Atom.bytes.drop 0x1690).take 0x30c ∧
    p8s3 = (encaps2Atom.bytes.drop 0x199c).take 0x30c ∧
    p8s4 = (encaps2Atom.bytes.drop 0x1ca8).take 0x30c ∧
    p8s5 = (encaps2Atom.bytes.drop 0x1fb4).take 0x30c ∧
    p8s6 = (encaps2Atom.bytes.drop 0x22c0).take 0x30c ∧
    p8s7 = (encaps2Atom.bytes.drop 0x25cc).take 0x2f4 ∧
    p8BlBytes = (encaps2Atom.bytes.drop 0x28c0).take 0x04 := by
  have hm : fastMatchAll [p8s0, p8s1, p8s2, p8s3, p8s4, p8s5, p8s6, p8s7, p8BlBytes]
      (AtomSep.Process.fastDropBytes 0x1078 encaps2Atom.bytes) = true := rfl
  rcases fastMatchAll_sound _ _ hm with ⟨tail, htail⟩
  rw [AtomSep.Process.fastDropBytes_eq_drop] at htail
  have step : ∀ {s rest : List (BitVec 8)} {off len : Nat},
      encaps2Atom.bytes.drop off = s ++ rest →
      AtomSep.Process.fastLenBytes s = len →
      s = (encaps2Atom.bytes.drop off).take len ∧
      encaps2Atom.bytes.drop (off + len) = rest := by
    intro s rest off len h hlen
    rw [AtomSep.Process.fastLenBytes_eq_length] at hlen
    refine ⟨by rw [h, ← hlen, List.take_left], ?_⟩
    rw [← List.drop_drop, h, ← hlen, List.drop_left]
  simp only [List.flatten_cons, List.flatten_nil, List.nil_append, List.append_assoc] at htail
  obtain ⟨h0, r0⟩ := step htail (len := 0x30c) rfl
  obtain ⟨h1, r1⟩ := step r0 (len := 0x30c) rfl
  obtain ⟨h2, r2⟩ := step r1 (len := 0x30c) rfl
  obtain ⟨h3, r3⟩ := step r2 (len := 0x30c) rfl
  obtain ⟨h4, r4⟩ := step r3 (len := 0x30c) rfl
  obtain ⟨h5, r5⟩ := step r4 (len := 0x30c) rfl
  obtain ⟨h6, r6⟩ := step r5 (len := 0x30c) rfl
  obtain ⟨h7, r7⟩ := step r6 (len := 0x2f4) rfl
  obtain ⟨h8, _⟩ := step r7 (len := 0x04) rfl
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩

private theorem p8_norel_win :
    encaps2Atom.relocs.all (fun r => decide (r.offset < 0x1078 ∨ 0x28c0 ≤ r.offset)) = true := by
  decide

private theorem p8_norel {start len : Nat}
    (hge : 0x1078 ≤ start := by decide) (hle : start + len ≤ 0x28c0 := by decide) :
    encaps2Atom.relocs.all (fun r => decide (r.offset < start ∨ start + len ≤ r.offset)) = true := by
  have hwin := List.all_eq_true.mp p8_norel_win
  rw [List.all_eq_true]
  intro r hr
  have h := of_decide_eq_true (hwin r hr)
  exact decide_eq_true (by omega)

private theorem sub_pc_adv_named (atom sub : CodeAtom) (pl : LinkPlacement) (s len e : BitVec 64)
    (h : s + len = e) :
    (shiftPl pl (pl.atomAddr atom.id + s)).atomAddr sub.id + len = pl.atomAddr atom.id + e := by
  change (pl.atomAddr atom.id + s) + len = _; rw [BitVec.add_assoc, h]

private theorem cal_p8s0 (pl : LinkPlacement) : CodeAtomLoaded encaps2Atom pl ⊢ CodeAtomLoaded p8s0Atom (shiftPl pl (pl.atomAddr encaps2Atom.id + 0x1078#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 820) (start := 0x1078) (len := 0x30c) p8_all_slices.1 (by decide) (by decide) (by decide) (by rw [encaps2_bytes_len]; omega) p8_norel
private theorem cal_p8s1 (pl : LinkPlacement) : CodeAtomLoaded encaps2Atom pl ⊢ CodeAtomLoaded p8s1Atom (shiftPl pl (pl.atomAddr encaps2Atom.id + 0x1384#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 821) (start := 0x1384) (len := 0x30c) p8_all_slices.2.1 (by decide) (by decide) (by decide) (by rw [encaps2_bytes_len]; omega) p8_norel
private theorem cal_p8s2 (pl : LinkPlacement) : CodeAtomLoaded encaps2Atom pl ⊢ CodeAtomLoaded p8s2Atom (shiftPl pl (pl.atomAddr encaps2Atom.id + 0x1690#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 822) (start := 0x1690) (len := 0x30c) p8_all_slices.2.2.1 (by decide) (by decide) (by decide) (by rw [encaps2_bytes_len]; omega) p8_norel
private theorem cal_p8s3 (pl : LinkPlacement) : CodeAtomLoaded encaps2Atom pl ⊢ CodeAtomLoaded p8s3Atom (shiftPl pl (pl.atomAddr encaps2Atom.id + 0x199c#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 823) (start := 0x199c) (len := 0x30c) p8_all_slices.2.2.2.1 (by decide) (by decide) (by decide) (by rw [encaps2_bytes_len]; omega) p8_norel
private theorem cal_p8s4 (pl : LinkPlacement) : CodeAtomLoaded encaps2Atom pl ⊢ CodeAtomLoaded p8s4Atom (shiftPl pl (pl.atomAddr encaps2Atom.id + 0x1ca8#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 824) (start := 0x1ca8) (len := 0x30c) p8_all_slices.2.2.2.2.1 (by decide) (by decide) (by decide) (by rw [encaps2_bytes_len]; omega) p8_norel
private theorem cal_p8s5 (pl : LinkPlacement) : CodeAtomLoaded encaps2Atom pl ⊢ CodeAtomLoaded p8s5Atom (shiftPl pl (pl.atomAddr encaps2Atom.id + 0x1fb4#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 825) (start := 0x1fb4) (len := 0x30c) p8_all_slices.2.2.2.2.2.1 (by decide) (by decide) (by decide) (by rw [encaps2_bytes_len]; omega) p8_norel
private theorem cal_p8s6 (pl : LinkPlacement) : CodeAtomLoaded encaps2Atom pl ⊢ CodeAtomLoaded p8s6Atom (shiftPl pl (pl.atomAddr encaps2Atom.id + 0x22c0#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 826) (start := 0x22c0) (len := 0x30c) p8_all_slices.2.2.2.2.2.2.1 (by decide) (by decide) (by decide) (by rw [encaps2_bytes_len]; omega) p8_norel
private theorem cal_p8s7 (pl : LinkPlacement) : CodeAtomLoaded encaps2Atom pl ⊢ CodeAtomLoaded p8s7Atom (shiftPl pl (pl.atomAddr encaps2Atom.id + 0x25cc#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 827) (start := 0x25cc) (len := 0x2f4) p8_all_slices.2.2.2.2.2.2.2.1 (by decide) (by decide) (by decide) (by rw [encaps2_bytes_len]; omega) p8_norel
private theorem cal_p8Bl (pl : LinkPlacement) :
    CodeAtomLoaded encaps2Atom pl ⊢
      CodeAtomLoaded p8BlSubAtom
        (Decaps768SubReloc.shiftPlSub pl (Decaps768SubReloc.subRelId 908) encaps2Atom.id 0x28c0) :=
  Decaps768SubReloc.codeAtomLoaded_subslice (idx := 908) (start := 0x28c0) (len := 0x04)
    p8_all_slices.2.2.2.2.2.2.2.2 rfl (by decide) (by decide) (by decide)
    (by rw [encaps2_bytes_len]; omega)
    (by decide) (by decide) (by decide) (by decide)

/-! ## 2. Isolated Phase `P8` (`+0x1078 .. +0x28c0`) with Opaque `s2` & Frame `R` -/

set_option maxHeartbeats 800000 in
set_option maxRecDepth 262144 in
private theorem step_encaps2_p8 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {sp : BitVec 64} {rb7 : MachineRegs} {s2 : Poly16}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp7 : rb7.sp = sp) (hsp_al : sp.toNat % 16 = 0)
    (hcont : ∀ rb8 : MachineRegs,
      rb8.sp = sp →
      rb8.x0 = sp + 0xd70#64 →
      rb8.x1 = sp + 0xb70#64 →
      rb8.x2 = 512#64 →
      rb8.x19 = rb7.x19 →
      rb8.x20 = sp + 0xd70#64 →
      rb8.x24 = rb7.x24 →
      rb8.x25 = rb7.x25 →
      rb8.x26 = rb7.x26 →
      rb8.x27 = rb7.x27 →
      Reaches onExit (pl.atomAddr encaps2Atom.id + 0x28c0#64)
        (CodeAtomLoaded encaps2Atom pl ∗
          regsOwn rb8 ∗
          ptsTo (sp + 0x60#64) .full (leBytes128 (dup8x16 20159#16)) ∗
          ptsToUninit (sp + 0x70#64) 0x40 ∗
          ptsTo (sp + 0xb0#64) .full (leBytes128 (dup8x16 3329#16)) ∗
          ptsToUninit (sp + 0xc0#64) 16 ∗
          natVecSlotsFrom sp (stOut s2) 0xb70 0 32 ∗ R) post) :
    Reaches onExit (pl.atomAddr encaps2Atom.id + 0x1078#64)
      (CodeAtomLoaded encaps2Atom pl ∗
        regsOwn rb7 ∗
        ptsToUninit (sp + BitVec.ofNat 64 (16 * 6)) (16 * 7) ∗
        natVecSlotsFrom sp (st0 s2) 0xb70 0 32 ∗ R) post := by
  refine Reaches.mono_pre (by invntt_frame : _ ⊢ ptsToUninit (sp + BitVec.ofNat 64 (16 * 6)) (16 * 7) ∗ _) ?_
  refine Encaps1SampleBase.materialize_rawSlots16 sp 6 7 (by decide) fun fSc => ?_
  refine Reaches.mono_pre (by invntt_frame : _ ⊢ CodeAtomLoaded encaps2Atom pl ∗ regsOwn rb7 ∗ _) ?_
  dsimp only [Encaps1SampleBase.rawSlots16, natVecSlotsFrom, Nat.reduceMul, Nat.reduceAdd, Nat.add_zero]
  rcases rb7 with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, spR, pst, fpsr,
    ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
     v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩⟩
  dsimp only at hsp7 hcont
  subst spR
  apply with_sub_front (cal_p8s0 pl); conv => arg 2; rw [sub_pc_enter_gen encaps2Atom pl 820 p8s0 0x1078#64]
  fast_invntt_steps_p8 to 0x30c
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_named encaps2Atom p8s0Atom pl 0x1078#64 0x30c#64 0x1384#64 rfl]
  apply with_sub_front (cal_p8s1 pl); conv => arg 2; rw [sub_pc_enter_gen encaps2Atom pl 821 p8s1 0x1384#64]
  fast_invntt_steps_p8 to 0x30c
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_named encaps2Atom p8s1Atom pl 0x1384#64 0x30c#64 0x1690#64 rfl]
  apply with_sub_front (cal_p8s2 pl); conv => arg 2; rw [sub_pc_enter_gen encaps2Atom pl 822 p8s2 0x1690#64]
  fast_invntt_steps_p8 to 0x30c
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_named encaps2Atom p8s2Atom pl 0x1690#64 0x30c#64 0x199c#64 rfl]
  apply with_sub_front (cal_p8s3 pl); conv => arg 2; rw [sub_pc_enter_gen encaps2Atom pl 823 p8s3 0x199c#64]
  fast_invntt_steps_p8 to 0x30c
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_named encaps2Atom p8s3Atom pl 0x199c#64 0x30c#64 0x1ca8#64 rfl]
  apply with_sub_front (cal_p8s4 pl); conv => arg 2; rw [sub_pc_enter_gen encaps2Atom pl 824 p8s4 0x1ca8#64]
  fast_invntt_steps_p8 to 0x30c
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_named encaps2Atom p8s4Atom pl 0x1ca8#64 0x30c#64 0x1fb4#64 rfl]
  apply with_sub_front (cal_p8s5 pl); conv => arg 2; rw [sub_pc_enter_gen encaps2Atom pl 825 p8s5 0x1fb4#64]
  fast_invntt_steps_p8 to 0x30c
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_named encaps2Atom p8s5Atom pl 0x1fb4#64 0x30c#64 0x22c0#64 rfl]
  apply with_sub_front (cal_p8s6 pl); conv => arg 2; rw [sub_pc_enter_gen encaps2Atom pl 826 p8s6 0x22c0#64]
  fast_invntt_steps_p8 to 0x30c
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_named encaps2Atom p8s6Atom pl 0x22c0#64 0x30c#64 0x25cc#64 rfl]
  apply with_sub_front (cal_p8s7 pl); conv => arg 2; rw [sub_pc_enter_gen encaps2Atom pl 827 p8s7 0x25cc#64]
  fast_invntt_steps_p8 to 0x2f4
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_named encaps2Atom p8s7Atom pl 0x25cc#64 0x2f4#64 0x28c0#64 rfl]
  sponge_free_range sp 0x70 0xb0
  sponge_free_range sp 0xc0 0xd0
  apply bind_regs4; intro rb8 hrb8
  refine Reaches.mono_pre ?_ (hcont rb8
    (by subst hrb8; rfl) (by subst hrb8; rfl) (by subst hrb8; rfl) (by subst hrb8; rfl)
    (by subst hrb8; rfl) (by subst hrb8; rfl) (by subst hrb8; rfl) (by subst hrb8; rfl)
    (by subst hrb8; rfl) (by subst hrb8; rfl))
  dsimp only [natVecSlotsFrom, Nat.reduceAdd]
  simp only [AtomSep.sepConj_emp, AtomSep.emp_sepConj]
  invntt_frame

private theorem step_encaps2_p8_tail {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx Q : SepProp} [SepPersistent ctx]
    {rb7 : MachineRegs} {sp : BitVec 64} {remCap : Nat} {dot : Poly16} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded encaps2Atom pl)
    (hmc_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hsym_mc : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hven3 : pl.veneerAt encaps2Atom.id 0x28c0 = none)
    (hsp_al : sp.toNat % 16 = 0) (hsp_va : sp.toNat + 6128 ≤ 2 ^ 64) (hsp7 : rb7.sp = sp)
    (hdot_sz : dot.size = 256)
    (hva_b70 : (sp + 0xb70#64).toNat + 512 ≤ 2 ^ 64)
    (hcont : ∀ rb9 : MachineRegs,
      rb9.sp = sp → rb9.x19 = rb7.x19 → rb9.x20 = sp + 0xd70#64 →
      rb9.x24 = rb7.x24 ∧ rb9.x25 = rb7.x25 ∧ rb9.x26 = rb7.x26 ∧ rb9.x27 = rb7.x27 →
      Reaches onExit (pl.atomAddr encaps2Atom.id + 0x28c4#64)
        (ctx ∗ regsOwn rb9 ∗ StackBelow sp remCap ∗
          ptsToUninit sp 0x60 ∗
          ptsTo (sp + 0x60#64) .full (leBytes128 (dup8x16 20159#16)) ∗
          ptsToUninit (sp + 0x70#64) 0x40 ∗
          ptsTo (sp + 0xb0#64) .full (leBytes128 (dup8x16 3329#16)) ∗
          ptsToUninit (sp + 0xc0#64) 16 ∗
          ptsToUninit (sp + 0xb70#64) 512 ∗
          ptsTo (sp + 0xd70#64) .full (poly16ToBytes (neonInvNttMontgomery16 dot)) ∗ Q) post) :
    Reaches onExit (pl.atomAddr encaps2Atom.id + 0x1078#64)
      (ctx ∗ regsOwn rb7 ∗ StackBelow sp remCap ∗
        ptsToUninit sp 0xd0 ∗
        pairSlots 16 (sp + 0xb70#64) (polyPairFn (neonInvNttStage16 4 63 false (neonInvNttStage16 2 127 true dot).1).1) ∗
        ptsToUninit (sp + 0xd70#64) 512 ∗ Q) post := by
  let s1 : Poly16 := (neonInvNttStage16 2 127 true dot).1
  let s2 : Poly16 := (neonInvNttStage16 4 63 false s1).1
  have hd0_split : ptsToUninit sp 0xd0 =
      (ptsToUninit sp 0x60 ∗ ptsToUninit (sp + BitVec.ofNat 64 (16 * 6)) (16 * 7)) := by
    rw [show (0xd0 : Nat) = 0x60 + 16 * 7 from rfl, ptsToUninit_add (by decide)]
  have hb70_in := pairSlots16_to_st0 sp s2
  refine with_codeAtom hcode (hk := ?_)
  sep_rw [hd0_split]
  sep_rw [hb70_in]
  refine Reaches.mono_pre
    (by invntt_frame :
      _ ⊢ CodeAtomLoaded encaps2Atom pl ∗ regsOwn rb7 ∗
        ptsToUninit (sp + BitVec.ofNat 64 (16 * 6)) (16 * 7) ∗
        natVecSlotsFrom sp (st0 s2) 0xb70 0 32 ∗
        (ctx ∗ StackBelow sp remCap ∗ ptsToUninit sp 0x60 ∗ ptsToUninit (sp + 0xd70#64) 512 ∗ Q)) ?_
  refine step_encaps2_p8 hsp7 hsp_al fun rb8 hsp8 hx0_8 hx1_8 hx2_8 hx19_8 hx20_8 hx24_8 hx25_8 hx26_8 hx27_8 => ?_
  have hb70_out := stOut_slots_to_ptsTo sp hdot_sz hva_b70
  dsimp only at hb70_out
  sep_rw [hb70_out]
  have hrb8_eq : { rb8 with sp := sp, x0 := sp + 0xd70#64, x1 := sp + 0xb70#64, x2 := 512#64 } = rb8 := by
    cases rb8; dsimp only at hsp8 hx0_8 hx1_8 hx2_8; cases hsp8.symm; subst hx0_8 hx1_8 hx2_8; rfl
  rw [← hrb8_eq]
  have hmc3 := AbiCallOk.mono_ctx hmc_code
    (memcpy_uninit_sym_ok (onExit := onExit) .full (poly16ToBytes (neonInvNttMontgomery16 dot)) hsym_mc)
  have hlen_inv : (poly16ToBytes (neonInvNttMontgomery16 dot)).length = 512 := poly16ToBytes_length _
  rw [AtomSep.sepConj_left_comm]
  apply with_sub_front (cal_p8Bl pl)
  have hpc_bl : pl.atomAddr encaps2Atom.id + 0x28c0#64 =
      (Decaps768SubReloc.shiftPlSub pl (Decaps768SubReloc.subRelId 908) encaps2Atom.id 0x28c0).atomAddr p8BlSubAtom.id + 0#64 := by
    simp only [p8BlSubAtom, Decaps768SubReloc.subAtomRel, Decaps768SubReloc.shiftPlSub, beq_self_eq_true, ↓reduceIte, BitVec.add_zero]
  have hven3_sub : (Decaps768SubReloc.shiftPlSub pl (Decaps768SubReloc.subRelId 908) encaps2Atom.id 0x28c0).veneerAt p8BlSubAtom.id 0 = none := by
    simpa only [p8BlSubAtom, Decaps768SubReloc.subAtomRel, Decaps768SubReloc.shiftPlSub, beq_self_eq_true, ↓reduceIte, Nat.add_zero] using hven3
  have hmc3_sub : AbiCallOk onExit
      ((Decaps768SubReloc.shiftPlSub pl (Decaps768SubReloc.subRelId 908) encaps2Atom.id 0x28c0).symAddr "memcpy") ctx
      (VerifiedLibraries.MuslRust.memcpyUninitSpec .full (poly16ToBytes (neonInvNttMontgomery16 dot))) := hmc3
  have hsp_off (off : Nat) (hoff : off < 6128) : (sp + BitVec.ofNat 64 off).toNat = sp.toNat + off := by
    have ho : (BitVec.ofNat 64 off).toNat = off := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toNat_add_of_lt (by rw [ho]; omega), ho]
  have hva_d70 : (sp + 0xd70#64).toNat + 512 ≤ 2 ^ 64 := by rw [hsp_off 0xd70 (by decide)]; omega
  rw [hpc_bl]
  sym_call hmc3_sub
  have hpc_after : (Decaps768SubReloc.shiftPlSub pl (Decaps768SubReloc.subRelId 908) encaps2Atom.id 0x28c0).atomAddr p8BlSubAtom.id + 4#64 =
      pl.atomAddr encaps2Atom.id + 0x28c4#64 := by
    simp only [p8BlSubAtom, Decaps768SubReloc.subAtomRel, Decaps768SubReloc.shiftPlSub, beq_self_eq_true, ↓reduceIte]
    rw [BitVec.add_assoc]; rfl
  rw [hpc_after]
  repeat refine Reaches.mono_pre drop_code ?_
  apply bind_regs2; intro rb9 hrb9
  have hb70_free : ptsTo (sp + 0xb70#64) .full (poly16ToBytes (neonInvNttMontgomery16 dot)) ⊢
      AtomSep.bupd (ptsToUninit (sp + 0xb70#64) 512) := by
    refine Entails.trans (ptsTo_uninit_of_full _ _) ?_; rw [hlen_inv]; exact Entails.rfl
  refine AtomSep.Reaches.bupd_left
    (Q := ptsToUninit (sp + 0xb70#64) 512 ∗
      (ctx ∗ regsOwn rb9 ∗ StackBelow sp remCap ∗
       ptsToUninit sp 0x60 ∗
       ptsTo (sp + 0x60#64) .full (leBytes128 (dup8x16 20159#16)) ∗
       ptsToUninit (sp + 0x70#64) 0x40 ∗
       ptsTo (sp + 0xb0#64) .full (leBytes128 (dup8x16 3329#16)) ∗
       ptsToUninit (sp + 0xc0#64) 16 ∗
       ptsTo (sp + 0xd70#64) .full (poly16ToBytes (neonInvNttMontgomery16 dot)) ∗ Q)) ?_ ?_
  · refine Entails.trans ?_
      (Entails.trans (sepConj_mono_left _ hb70_free) (AtomSep.bupd_frame_r _ _))
    sep_cancel
  refine Reaches.mono_pre (by sep_cancel)
    (hcont rb9 (by subst hrb9; rfl) (by subst hrb9; dsimp only; exact hx19_8)
      (by subst hrb9; dsimp only; exact hx20_8)
      (by subst hrb9; dsimp only; exact ⟨hx24_8, hx25_8, hx26_8, hx27_8⟩))

/-! ## 3. Combined `P0..P8` (`+0x0000 .. +0x28c4`) -/

set_option maxHeartbeats 800000 in
set_option maxRecDepth 262144 in
theorem step_encaps2_p0_p8 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx R : SepProp} [SepPersistent ctx]
    {dqEs dqEk : Dfrac} {es ek : List (BitVec 8)}
    {rb0 : MachineRegs} {cap : Nat} {sretPtr esPtr ekPtr : BitVec 64}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded encaps2Atom pl)
    (hmc_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hro_3b70 : ctx ⊢ RODataAtomLoaded cst16_off3b70Atom pl)
    (hro_3b80 : ctx ⊢ RODataAtomLoaded cst16_off3b80Atom pl)
    (hro_3b90 : ctx ⊢ RODataAtomLoaded cst16_off3b90Atom pl)
    (hro_3ba0 : ctx ⊢ RODataAtomLoaded cst16_off3ba0Atom pl)
    (hro_zetas : ctx ⊢ RODataAtomLoaded lanon_20fd3809e27370e8d94213001821c248_0Atom pl)
    (hsym_mc : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hven0 : pl.veneerAt encaps2Atom.id 0x051c = none)
    (hven1 : pl.veneerAt encaps2Atom.id 0x0610 = none)
    (hven2 : pl.veneerAt encaps2Atom.id 0x070c = none)
    (hven3 : pl.veneerAt encaps2Atom.id 0x28c0 = none)
    (hsp0_al : rb0.sp.toNat % 16 = 0)
    (hcap : 6128 ≤ cap)
    (hesLen : es.length = 2080) (hekLen : ek.length = 1152)
    (hx8 : rb0.x8 = sretPtr) (hx0 : rb0.x0 = esPtr) (hx1 : rb0.x1 = ekPtr)
    (hcont : ∀ rb : MachineRegs,
      let spCS := rb0.sp - 128#64
      let sp := (spCS - 4096#64) - 0x770#64
      let tHat : Array Poly16 := Array.ofFn (n := 3) fun ⟨i, _⟩ =>
        (byteDecodeRaw 12 ((ek.drop (384 * i)).take 384)).map fun c => BitVec.ofNat 16 c
      let rHat : Array Poly16 := Array.ofFn (n := 3) fun ⟨i, _⟩ =>
        bytesToPoly16 ((es.drop (512 * i)).take 512)
      let msgPoly : Poly16 := (decodeAndDecompress 1 ((es.drop 2048).take 32)).map (BitVec.ofNat 16 ·)
      let dot : Poly16 := (List.range 3).foldl
        (fun acc j =>
          let prod := neonPolyNttMul16 (tHat.getD j #[]) (rHat.getD j #[])
          Array.ofFn (n := 256) fun ⟨i, _⟩ => acc.getD i 0#16 + prod.getD i 0#16)
        (Array.replicate 256 0#16)
      let inv : Poly16 := neonInvNttMontgomery16 dot
      sp.toNat + 6128 ≤ 2 ^ 64 →
      sp.toNat % 16 = 0 →
      rb.sp = sp →
      rb.x19 = sretPtr →
      rb.x20 = sp + 0xd70#64 →
      rb.x24 = rb0.x24 ∧ rb.x25 = rb0.x25 ∧ rb.x26 = rb0.x26 ∧ rb.x27 = rb0.x27 →
      Reaches onExit (pl.atomAddr encaps2Atom.id + 0x28c4#64)
        (ctx ∗ regsOwn rb ∗ StackBelow sp (cap - 6128) ∗
          calleeSaveFrame spCS rb0 ∗
          ptsTo esPtr dqEs es ∗ ptsTo ekPtr dqEk ek ∗
          ptsToUninit sp 0x60 ∗
          ptsTo (sp + 0x60#64) .full (leBytes128 (dup8x16 20159#16)) ∗
          ptsToUninit (sp + 0x70#64) 0x40 ∗
          ptsTo (sp + 0xb0#64) .full (leBytes128 (dup8x16 3329#16)) ∗
          ptsToUninit (sp + 0xc0#64) 16 ∗
          ptsTo (sp + 0xd0#64) .full es ∗
          ptsTo (sp + 0x8f0#64) .full (List.replicate 128 0#8) ∗
          ptsTo (sp + 0x970#64) .full (poly16ToBytes msgPoly) ∗
          ptsToUninit (sp + 0xb70#64) 512 ∗
          ptsTo (sp + 0xd70#64) .full (poly16ToBytes inv) ∗
          ptsToUninit (sp + 0xf70#64) 2048 ∗ R) post) :
    Reaches onExit (pl.atomAddr encaps2Atom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap ∗
        ptsTo esPtr dqEs es ∗ ptsTo ekPtr dqEk ek ∗ R) post := by
  refine step_encaps2_p0_p7 hcode hmc_code hro_3b70 hro_3b80 hro_3b90 hro_3ba0 hro_zetas
    hsym_mc hven0 hven1 hven2 hsp0_al hcap hesLen hekLen hx8 hx0 hx1
    fun rb7 hsp_va hsp_al hsp7 hx19_7 hx24_7 => ?_
  set spCS := rb0.sp - 128#64
  set sp := (spCS - 4096#64) - 0x770#64
  have hsp_va' : sp.toNat + 6128 ≤ 2 ^ 64 := hsp_va
  have hsp_off (off : Nat) (hoff : off < 6128) : (sp + BitVec.ofNat 64 off).toNat = sp.toNat + off := by
    have ho : (BitVec.ofNat 64 off).toNat = off := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toNat_add_of_lt (by rw [ho]; omega), ho]
  let tHat : Array Poly16 := Array.ofFn (n := 3) fun ⟨i, _⟩ =>
    (byteDecodeRaw 12 ((ek.drop (384 * i)).take 384)).map fun c => BitVec.ofNat 16 c
  let rHat : Array Poly16 := Array.ofFn (n := 3) fun ⟨i, _⟩ =>
    bytesToPoly16 ((es.drop (512 * i)).take 512)
  let dot : Poly16 := (List.range 3).foldl
    (fun acc j =>
      let prod := neonPolyNttMul16 (tHat.getD j #[]) (rHat.getD j #[])
      Array.ofFn (n := 256) fun ⟨i, _⟩ => acc.getD i 0#16 + prod.getD i 0#16)
    (Array.replicate 256 0#16)
  have hdot_sz : dot.size = 256 := by
    have hr3 : List.range 3 = [0, 1, 2] := rfl
    dsimp only [dot]; rw [hr3]; simp
  have hva_b70 : (sp + 0xb70#64).toNat + 512 ≤ 2 ^ 64 := by rw [hsp_off 0xb70 (by decide)]; omega
  refine Reaches.mono_pre (by sep_perm)
    (step_encaps2_p8_tail (dot := dot) (remCap := cap - 6128)
      (Q := calleeSaveFrame spCS rb0 ∗
        ptsTo esPtr dqEs es ∗ ptsTo ekPtr dqEk ek ∗
        ptsTo (sp + 0xd0#64) .full es ∗
        ptsTo (sp + 0x8f0#64) .full (List.replicate 128 0#8) ∗
        ptsTo (sp + 0x970#64) .full (poly16ToBytes ((decodeAndDecompress 1 ((es.drop 2048).take 32)).map (BitVec.ofNat 16 ·))) ∗
        ptsToUninit (sp + 0xf70#64) 2048 ∗ R)
      hcode hmc_code hsym_mc hven3 hsp_al hsp_va hsp7 hdot_sz hva_b70
      fun rb9 hsp9 hx19_9 hx20_9 hx24_9 =>
        Reaches.mono_pre (by sep_perm)
          (hcont rb9 hsp_va hsp_al hsp9 (hx19_9.trans hx19_7) hx20_9
            ⟨hx24_9.1.trans hx24_7.1, hx24_9.2.1.trans hx24_7.2.1,
             hx24_9.2.2.1.trans hx24_7.2.2.1, hx24_9.2.2.2.trans hx24_7.2.2.2⟩))

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttB
