/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttB -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttLoops -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc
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
# Full `InvNTT(w)` Hardware Block `[0x1e54 .. 0x37e4]` (`Decaps768InvNttW`)

Assembles pre-Stage-1 setup (`+0x1e54..+0x1e84`), `step_stage1_w` (`+0x1e84..+0x1ef4`),
inter-Stage setup (`+0x1ef4..+0x1f28`), `step_stage2_w` (`+0x1f28..+0x1f80`), and an 8-slice
`AutoFastNttStepper` Stages 3–7 + Barrett sweep (`+0x1f80..+0x37e4`) into a clean `Poly16`-level
`neonInvNttMontgomery16` contract (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttW

open Arm64 (leBytes64 leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (Dfrac SepProp Entails MachineRegs Reaches regsOwn ptsTo ptsToUninit)
open AtomSep.ObjLink (AtomId CodeAtom LinkPlacement CodeAtomLoaded RODataAtomLoaded RelocSite)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc (
  subRelId subAtomRel shiftPlSub codeAtomLoaded_subslice
)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom
  libcrux_ml_kem_cst16_off3f0Atom libcrux_ml_kem_cst16_off400Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (
  Poly16 neonInvNttStage16 neonInvNttMontgomery16
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128 dup8x16)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase (scratchSlot)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs (
  decapsulateNeonAtom decapsulateNeonAtom_len zetasAtom decapsRodata16Ids
  Decaps768Placement Decaps768LoadedCtx Decaps768RodataCtx Decaps768RodataMisc16Ctx
  reaches_with_subCtx vec32ToBytes poly16ToBytes
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttB (
  hwStage2_eq_polyVec128 natVecSlots5160 ptsTo_poly16_eq_st0_5160 stOut_5160_eq_ptsTo_poly16
  unpack_scratchSlot with_subAtom_h align_regs resolve_atom_248 resolve_atom_124
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttLoops (
  hwStage1Vecs hwStage1Vecs_pair hwStage2Vecs hwStage2Vecs_pair
  stage1Mask16 stage1Regs step_stage1_w stage2Mask7 stage2Regs step_stage2_w
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttPure (st0 stOut)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step (
  with_sub_front drop_sub_front bind_regs2
)
open LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper (
  sub_pc_adv_gen sub_pc_enter_gen
)

private theorem rodata16_align_bound {pl : LinkPlacement} (hpl : Decaps768Placement pl)
    (id : AtomId) (hmem : id ∈ decapsRodata16Ids := by decide) :
    (pl.atomAddr id).toNat % 16 = 0 ∧ (pl.atomAddr id).toNat + 16 ≤ 2 ^ 64 :=
  of_decide_eq_true (List.all_eq_true.mp hpl.rodata16_ok id hmem)

private theorem drop_discarded {onExit : ProcessOutcome → Prop} {pc a : BitVec 64}
    {bs : List (BitVec 8)} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hpull : P ⊢ ptsTo a .discarded bs ∗ R)
    (hcont : Reaches onExit pc R post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre (Entails.trans hpull (AtomSep.sepConj_elim_right _ R)) hcont

private theorem roData_off3f0 (pl0 : LinkPlacement) :
    RODataAtomLoaded libcrux_ml_kem_cst16_off3f0Atom pl0 ⊢
      RODataAtomLoaded libcrux_ml_kem_cst16_off3f0Atom pl0 ∗
        ptsTo (pl0.atomAddr libcrux_ml_kem_cst16_off3f0Atom.id) .discarded (leBytes128 stage1Mask16) := by
  conv => lhs; rw [AtomSep.pers_dup (RODataAtomLoaded libcrux_ml_kem_cst16_off3f0Atom pl0)]
  have hex := AtomSep.ObjLink.roDataAtomLoaded_extract_slice
    (atom := libcrux_ml_kem_cst16_off3f0Atom) (pl := pl0) (off := 0) (len := 16) (by decide) rfl rfl
  rw [BitVec.add_zero] at hex
  exact AtomSep.sepConj_mono_right _ hex

private theorem roData_off400 (pl0 : LinkPlacement) :
    RODataAtomLoaded libcrux_ml_kem_cst16_off400Atom pl0 ⊢
      RODataAtomLoaded libcrux_ml_kem_cst16_off400Atom pl0 ∗
        ptsTo (pl0.atomAddr libcrux_ml_kem_cst16_off400Atom.id) .discarded (leBytes128 stage2Mask7) := by
  conv => lhs; rw [AtomSep.pers_dup (RODataAtomLoaded libcrux_ml_kem_cst16_off400Atom pl0)]
  have hex := AtomSep.ObjLink.roDataAtomLoaded_extract_slice
    (atom := libcrux_ml_kem_cst16_off400Atom) (pl := pl0) (off := 0) (len := 16) (by decide) rfl rfl
  rw [BitVec.add_zero] at hex
  exact AtomSep.sepConj_mono_right _ hex

@[expose] def invNttScratch7 (sp : BitVec 64) : SepProp :=
  scratchSlot (sp + 0x8e0#64) ∗
  scratchSlot (sp + 0x8f0#64) ∗
  scratchSlot (sp + 0x900#64) ∗
  scratchSlot (sp + 0x910#64) ∗
  scratchSlot (sp + 0x920#64) ∗
  scratchSlot (sp + 0x930#64) ∗
  scratchSlot (sp + 0x940#64)

@[expose] def invNttWExitRegs (rb0 rbS : MachineRegs) (sp x23Val : BitVec 64) : MachineRegs :=
  { rb0 with
    sp := sp
    x0 := sp + 0x2ed0#64
    x1 := sp + 0x5160#64
    x2 := 0x200#64
    x8 := 64778#64
    x9 := 573#64
    x10 := sp + 0x5160#64
    x11 := rbS.x11
    x12 := 62209#64
    x13 := 3329#64
    x14 := rbS.x14
    x19 := sp + 0x2ed0#64
    x23 := x23Val
    pstate := rbS.pstate
    fpsr := rbS.fpsr
    simd := rbS.simd }

private noncomputable def checkSlicesW (xs : List (BitVec 8)) (pos : Nat) :
    List (Nat × List (BitVec 8)) → Bool
  | [] => true
  | (start, target) :: rest =>
    if start < pos then false
    else
      let xs' := AtomSep.Process.fastDropBytes (start - pos) xs
      match AtomSep.Process.fastMatchBytes target xs' with
      | none => false
      | some rem => checkSlicesW rem (start + AtomSep.Process.fastLenBytes target) rest

private def SlicesMatchW (orig : List (BitVec 8)) : List (Nat × List (BitVec 8)) → Prop
  | [] => True
  | (start, target) :: rest =>
    target = (orig.drop start).take target.length ∧ SlicesMatchW orig rest

private theorem checkSlicesW_sound :
    ∀ (orig : List (BitVec 8)) (pos : Nat) (slices : List (Nat × List (BitVec 8))),
      checkSlicesW (orig.drop pos) pos slices = true →
      SlicesMatchW orig slices
  | _, _, [], _ => trivial
  | orig, pos, (start, target) :: rest, hchk => by
    unfold checkSlicesW at hchk
    by_cases hlt : start < pos
    · simp [hlt] at hchk
    · simp only [hlt, ↓reduceIte] at hchk
      have hdrop : AtomSep.Process.fastDropBytes (start - pos) (orig.drop pos) = orig.drop start := by
        rw [AtomSep.Process.fastDropBytes_eq_drop, List.drop_drop, Nat.add_sub_cancel' (by omega)]
      rw [hdrop] at hchk
      cases hm : AtomSep.Process.fastMatchBytes target (orig.drop start) with
      | none => rw [hm] at hchk; cases hchk
      | some rem =>
        rw [hm] at hchk
        have hs := AtomSep.Process.fastMatchBytes_sound target hm
        have hrem : rem = orig.drop (start + AtomSep.Process.fastLenBytes target) := by
          rw [AtomSep.Process.fastLenBytes_eq_length, ← List.drop_drop, hs, List.drop_left]
        exact ⟨by rw [hs, List.take_left], checkSlicesW_sound orig (start + AtomSep.Process.fastLenBytes target) rest (hrem ▸ hchk)⟩

private theorem slice_eq_of_len_w {orig target : List (BitVec 8)} {start len : Nat}
    (hm : target = (orig.drop start).take target.length)
    (hl : AtomSep.Process.fastLenBytes target = len := by rfl) :
    target = (orig.drop start).take len := by
  rw [AtomSep.Process.fastLenBytes_eq_length] at hl; exact hl ▸ hm

private theorem fast_len_eq_w {xs : List (BitVec 8)} {n : Nat}
    (h : AtomSep.Process.fastLenBytes xs = n) : xs.length = n := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]; exact h

private theorem shift8_or_eq_add_w (a b : Nat) (hb : b < 256) :
    a <<< 8 ||| b = a * 256 + b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, show a * 256 + b = 2 ^ 8 * a + b by omega,
      Nat.testBit_two_pow_mul_add a (show b < 2 ^ 8 by omega) i]
  by_cases hi : i < 8
  · simp [hi, show ¬(i ≥ 8) by omega]
  · have hb0 : b.testBit i = false := Nat.testBit_lt_two_pow (by
      have hpow : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega); omega)
    simp [hi, show i ≥ 8 by omega, hb0]

private theorem fastWordEq_w (b0 b1 b2 b3 : BitVec 8) (w : BitVec 32) :
    Nat.beq
      (Nat.add b0.toFin.val (Nat.mul 256 (Nat.add b1.toFin.val
        (Nat.mul 256 (Nat.add b2.toFin.val (Nat.mul 256 b3.toFin.val))))))
      w.toFin.val = ((b3 ++ b2 ++ b1 ++ b0) == w) := by
  have hval : (b3 ++ b2 ++ b1 ++ b0).toNat =
      b0.toFin.val + 256 * (b1.toFin.val + 256 * (b2.toFin.val + 256 * b3.toFin.val)) := by
    simp only [BitVec.toNat_append]
    rw [shift8_or_eq_add_w _ _ b2.isLt, shift8_or_eq_add_w _ _ b1.isLt, shift8_or_eq_add_w _ _ b0.isLt]
    change _ = b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)); omega
  change Nat.beq _ w.toNat = ((b3 ++ b2 ++ b1 ++ b0) == w)
  have hbeq : ((b3 ++ b2 ++ b1 ++ b0) == w) = Nat.beq (b3 ++ b2 ++ b1 ++ b0).toNat w.toNat := by
    cases h : ((b3 ++ b2 ++ b1 ++ b0) == w)
    · symm; cases hb : Nat.beq (b3 ++ b2 ++ b1 ++ b0).toNat w.toNat
      · rfl
      · have heq := BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true hb); subst heq; simp at h
    · symm; rw [beq_iff_eq] at h; subst h; exact Nat.beq_refl _
  rw [hbeq, hval]; rfl

private inductive FastBytePhaseW where
  | s0 | s1 (b0 : Nat) | s2 (b0 b1 : Nat) | s3 (b0 b1 b2 : Nat)

private noncomputable def fastNttLookupW : Ntt768SimdMoves.WordTree → Nat → Nat :=
  @Ntt768SimdMoves.WordTree.rec (fun _ => Nat → Nat)
    (fun w _ => w.toFin.val)
    (fun _ _ ihE ihO idx =>
      @Bool.rec (fun _ => Nat) (ihO (Nat.div idx 2)) (ihE (Nat.div idx 2)) (Nat.beq (Nat.mod idx 2) 0))

private theorem fastNttLookupW_eq : ∀ (t : Ntt768SimdMoves.WordTree) (idx : Nat),
    fastNttLookupW t idx = (t.lookup idx).toFin.val
  | .leaf _, _ => rfl
  | .node even odd, idx => by
    change @Bool.rec (fun _ => Nat) (fastNttLookupW odd (Nat.div idx 2)) (fastNttLookupW even (Nat.div idx 2))
      (Nat.beq (Nat.mod idx 2) 0) = _
    dsimp only [Ntt768SimdMoves.WordTree.lookup]
    cases h : Nat.beq (Nat.mod idx 2) 0
    · have h' : (idx % 2 == 0) = false := h; rw [h']; exact fastNttLookupW_eq odd (idx / 2)
    · have h' : (idx % 2 == 0) = true := h; rw [h']; exact fastNttLookupW_eq even (idx / 2)

private noncomputable def fastCheckNttWTreeW (t : Ntt768SimdMoves.WordTree) :
    List (BitVec 8) → FastBytePhaseW → Nat → Bool :=
  @List.rec (BitVec 8) (fun _ => FastBytePhaseW → Nat → Bool)
    (fun _ _ => true)
    (fun b _ ih phase base =>
      @FastBytePhaseW.rec (fun _ => Bool)
        (ih (.s1 b.toFin.val) base)
        (fun b0 => ih (.s2 b0 b.toFin.val) base)
        (fun b0 b1 => ih (.s3 b0 b1 b.toFin.val) base)
        (fun b0 b1 b2 =>
          @Bool.rec (fun _ => Bool) false (ih .s0 (Nat.succ base))
            (Nat.beq (Nat.add b0 (Nat.mul 256 (Nat.add b1 (Nat.mul 256 (Nat.add b2 (Nat.mul 256 b.toFin.val))))))
              (fastNttLookupW t base)))
        phase)

private theorem fastCheckNttWTreeW_eq (t : Ntt768SimdMoves.WordTree) : ∀ (bs : List (BitVec 8)) (base : Nat),
    fastCheckNttWTreeW t bs .s0 base = Ntt768SimdMoves.checkWordTree bs base t
  | b0 :: b1 :: b2 :: b3 :: rest, base => by
    change @Bool.rec (fun _ => Bool) false (fastCheckNttWTreeW t rest .s0 (Nat.succ base))
      (Nat.beq (Nat.add b0.toFin.val (Nat.mul 256 (Nat.add b1.toFin.val
        (Nat.mul 256 (Nat.add b2.toFin.val (Nat.mul 256 b3.toFin.val)))))) (fastNttLookupW t base)) = _
    dsimp only [Ntt768SimdMoves.checkWordTree]
    rw [fastNttLookupW_eq, fastWordEq_w]
    cases ((b3 ++ b2 ++ b1 ++ b0) == t.lookup base)
    · rfl
    · simp only [Bool.true_and]; exact fastCheckNttWTreeW_eq t rest (base + 1)
  | [], _ | [_], _ | [_, _], _ | [_, _, _], _ => rfl

private theorem fastCheckNttWTreeW_sound {t : Ntt768SimdMoves.WordTree} {bs : List (BitVec 8)}
    (h : fastCheckNttWTreeW t bs .s0 0 = true) :
    Ntt768SimdMoves.checkWordTree bs 0 t = true := by
  rw [← fastCheckNttWTreeW_eq]; exact h

private meta partial def buildNttWTreeExprW (words : Array Lean.Expr) : Lean.Expr :=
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
      (buildNttWTreeExprW evens) (buildNttWTreeExprW odds)

private meta partial def extractWordsFromNttTreeW (t : Lean.Expr) : Array Lean.Expr :=
  let tc := t.cleanupAnnotations
  if tc.isAppOfArity ``Ntt768SimdMoves.WordTree.leaf 1 then #[tc.getArg! 0]
  else if tc.isAppOfArity ``Ntt768SimdMoves.WordTree.node 2 then
    let ev := extractWordsFromNttTreeW (tc.getArg! 0)
    let od := extractWordsFromNttTreeW (tc.getArg! 1)
    Id.run do
      let mut res : Array Lean.Expr := Array.mkEmpty (ev.size + od.size)
      for i in [0 : ev.size] do
        res := res.push ev[i]!
        if i < od.size then res := res.push od[i]!
      return res
  else #[]

local elab "#derive_ntt_cached_w" id:ident : command => do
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
            | throwError "derive_ntt_cached_w: non-literal byte"
          byteVals := byteVals.push b.toNat
          cur ← Lean.Meta.whnf (cur.getArg! 2)
        let n := byteVals.size; let nWords := n / 4
        let mut wLits : Array Lean.Expr := Array.mkEmpty nWords
        for k in [0 : nWords] do
          let wNat := byteVals[4 * k]! ||| (byteVals[4 * k + 1]! <<< 8) |||
            (byteVals[4 * k + 2]! <<< 16) ||| (byteVals[4 * k + 3]! <<< 24)
          wLits := wLits.push (Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit 32) (Lean.mkNatLit wNat))
        return (n, buildNttWTreeExprW wLits)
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
      let chkPrf := Lean.mkAppN (Lean.mkConst ``fastCheckNttWTreeW_sound)
        #[tConst, bytesExpr, Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true)]
      Lean.addDecl (.thmDecl { name := cNm, levelParams := [], type := chkTy, value := chkPrf })
      Lean.enableRealizationsForConst cNm
      let lenExpr := Lean.mkApp2 (Lean.mkConst ``List.length [Lean.Level.zero])
        (Lean.mkApp (Lean.mkConst ``BitVec) (Lean.mkNatLit 8)) bytesExpr
      let lenSymmTy := Lean.mkApp3 (Lean.mkConst ``Eq [Lean.Level.one]) (Lean.mkConst ``Nat) (Lean.mkNatLit n) lenExpr
      let hLenFwd := Lean.mkAppN (Lean.mkConst ``fast_len_eq_w)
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

private meta def regToExprW : Arm64.Reg → Lean.Expr
  | .gpr r => Lean.mkApp (Lean.mkConst ``Arm64.Reg.gpr) (Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit 5) (Lean.mkNatLit r.toNat))
  | .sp => Lean.mkConst ``Arm64.Reg.sp
  | .xzr => Lean.mkConst ``Arm64.Reg.xzr

private meta def instrToExprW? (inst : Arm64.Instr) : Option Lean.Expr :=
  let bE := fun (b : Bool) => if b then Lean.mkConst ``Bool.true else Lean.mkConst ``Bool.false
  let bv := fun (w n : Nat) => Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit w) (Lean.mkNatLit n)
  let am := fun (base : Arm64.Reg) (imm : BitVec 64) => Lean.mkApp2 (Lean.mkConst ``Arm64.AddrMode.Offset) (regToExprW base) (bv 64 imm.toNat)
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
    some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.moveWide) #[Lean.mkConst ``Arm64.RegWidth.W32, Lean.mkConst ``Arm64.MoveWideOp.MOVZ, regToExprW rd, bv 16 imm16.toNat, Lean.mkNatLit hw])
  | .logicalShift .W64 .ORR rd rn rm .LSL amt =>
    some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.logicalShift) #[Lean.mkConst ``Arm64.RegWidth.W64, Lean.mkConst ``Arm64.LogicalOp.ORR, regToExprW rd, regToExprW rn, regToExprW rm, Lean.mkConst ``Arm64.ShiftType.LSL, Lean.mkNatLit amt])
  | .addSubImm .W64 .ADD rd rn imm12 sh =>
    some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.addSubImm) #[Lean.mkConst ``Arm64.RegWidth.W64, Lean.mkConst ``Arm64.AddSubOp.ADD, regToExprW rd, regToExprW rn, bv 12 imm12.toNat, bE sh])
  | .addSubImm .W64 .SUBS .xzr rn imm12 sh =>
    some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.addSubImm) #[Lean.mkConst ``Arm64.RegWidth.W64, Lean.mkConst ``Arm64.AddSubOp.SUBS, Lean.mkConst ``Arm64.Reg.xzr, regToExprW rn, bv 12 imm12.toNat, bE sh])
  | .addSubShift .W64 .ADD rd rn rm .LSL amt =>
    some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.addSubShift) #[Lean.mkConst ``Arm64.RegWidth.W64, Lean.mkConst ``Arm64.AddSubOp.ADD, regToExprW rd, regToExprW rn, regToExprW rm, Lean.mkConst ``Arm64.ShiftType.LSL, Lean.mkNatLit amt])
  | _ => none

private meta def buildCachedFastNttW? (mvarId : Lean.MVarId) :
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
    let wordLits := extractWordsFromNttTreeW ti.value
    let cb : Ntt768Step.CachedAtomFacts := {
      atomExpr := atomExpr, bytesExpr := bytesExpr, atomLen := wordLits.size * 4,
      hAtomLenSymm := Lean.mkConst lNm, hAlignAtom := Lean.mkConst aNm,
      wordTree? := some (Lean.mkConst tNm, Lean.mkConst cNm, wordLits)
    }
    let mut decoded : Array (Option (Arm64.Instr × Lean.Expr × Lean.Expr)) := Array.mkEmpty wordLits.size
    for wLit in wordLits do
      let some wBv ← AtomSep.SymExecImpl.evalClosedBitVecNat? 32 wLit | return none
      match Arm64.decode wBv >>= fun i => (instrToExprW? i).map (i, ·) with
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

private meta def rewriteDecodeFastCoreW? (e : Lean.Expr) : Lean.MetaM (Option Lean.Expr) := do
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

private meta partial def rewriteInvNttProofW (e : Lean.Expr) :
    Lean.MonadCacheT Lean.ExprStructEq Lean.Expr Lean.MetaM Lean.Expr :=
  Lean.checkCache (⟨e⟩ : Lean.ExprStructEq) fun _ => do
    if let some prf ← rewriteDecodeFastCoreW? e then return prf
    if e.isAppOfArity ``of_decide_eq_true 3 then
      let p := (e.getArg! 0).cleanupAnnotations
      if p.isAppOfArity ``LE.le 4 && (p.getArg! 0).cleanupAnnotations.isConstOf ``Nat then
        let a := p.getArg! 2; let b := p.getArg! 3
        if !a.hasLooseBVars && !b.hasLooseBVars then
          return Lean.mkApp3 (Lean.mkConst ``Nat.le_of_ble_eq_true) a b
            (Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true))
    match e with
    | .app f a => return e.updateApp! (← rewriteInvNttProofW f) (← rewriteInvNttProofW a)
    | .lam _ t b _ => return e.updateLambdaE! t (← rewriteInvNttProofW b)
    | .letE _ t v b _ => return e.updateLetE! t (← rewriteInvNttProofW v) (← rewriteInvNttProofW b)
    | .mdata _ b => return e.updateMData! (← rewriteInvNttProofW b)
    | _ => return e

private meta def atStopOffW (goal : Lean.MVarId) (stopOff : Nat) : Lean.MetaM Bool :=
  goal.withContext do
    let gTy := (← Lean.instantiateMVars (← goal.getType)).cleanupAnnotations
    if gTy.isAppOfArity ``AtomSep.Reaches 4 then
      if let some (_, _, curOff, _) ← AtomSep.SymExecImpl.parseAtomPc? (gTy.getArg! 1) then
        return curOff == stopOff
    return false

private meta def latchFpsrW (mvarId0 : Lean.MVarId) : Lean.MetaM Lean.MVarId := do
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

local syntax (name := fastInvNttWSyn) "fast_invntt_steps_w" " to " num : tactic

@[local tactic fastInvNttWSyn]
private meta def elabFastInvNttW : Lean.Elab.Tactic.Tactic
  | `(tactic| fast_invntt_steps_w to $offStx:num) => Lean.Elab.Tactic.withMainContext do
    let stopOff := offStx.getNat
    let g0 ← Lean.Elab.Tactic.getMainGoal
    let gOut ← AtomSep.SymExecImpl.withStepperRecDepth <| AtomSep.SymExecImpl.withDeepSliceMode do
      let mut curGoal ← AtomSep.SymExecImpl.normGoalRegsInPlace g0 (etaBareFVar := false)
      let dCache ← IO.mkRef ({} : Lean.ExprMap Lean.Expr)
      let some c ← buildCachedFastNttW? curGoal
        | throwError "fast_invntt_steps_w: missing cached FastNttAtomFacts"
      let (packedGoal, _) ← Ntt768Step.packBalGoalRest? curGoal
      curGoal := packedGoal
      let bv64Ty := AtomSep.SymExecImpl.bv64Type
      for _ in [0 : 64] do
        if (← atStopOffW curGoal stopOff) then break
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
            if (← atStopOffW subGoal stopOff) then hit := true; break
            subGoal ← AutoFastNttStepper.stepDirectFast dCache subGoal c
            steps := steps + 1
            if steps % 8 == 0 then subGoal ← Encaps1InvNtt37Step.foldGoalInvNtt subGoal
          subGoal ← Encaps1InvNtt37Step.foldGoalInvNtt subGoal
          if (← atStopOffW subGoal stopOff) then hit := true
          let (pcEnd, PEnd) ← subGoal.withContext do
            let endTy := (← Lean.instantiateMVars (← subGoal.getType)).cleanupAnnotations
            let (pcE, pE) := (endTy.getArg! 1, endTy.getArg! 2)
            unless (← Lean.Meta.isDefEq mPcNext pcE) && (← Lean.Meta.isDefEq mPNext pE) do
              throwError "fast_invntt_steps_w: chunk unify failed"
            subGoal.assign (Lean.mkApp3 (Lean.mkConst ``AtomSep.Reaches.refl) onExit pcE pE)
            Pure.pure (← Lean.instantiateMVars pcE, ← Lean.instantiateMVars pE)
          let chunkPrfRaw ← Lean.instantiateMVars mChunk
          let chunkPrf ← (rewriteInvNttProofW chunkPrfRaw).run
          let chunkTy ← Lean.instantiateMVars rawChunkTy
          let mNext ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (Lean.mkApp4 (Lean.mkConst ``AtomSep.Reaches) onExit pcEnd PEnd post)
          let cutBody := Lean.mkAppN (Lean.mkConst ``AtomSep.Reaches.cut_at) #[onExit, pc0, pcEnd, P0, PEnd, post, .bvar 0, mNext]
          curGoal.assign (Lean.mkApp (Lean.Expr.lam `_hChunk chunkTy cutBody .default) chunkPrf)
          Pure.pure (← latchFpsrW mNext.mvarId!, steps, hit)
        curGoal ← Encaps1InvNtt37Step.foldGoalInvNtt nextGoal
        if reachedStop || stepsDone < 48 then break
      curGoal ← Ntt768Step.unpackBalGoalRest? curGoal
      Pure.pure curGoal
    Lean.Elab.Tactic.replaceMainGoal [gOut]
  | _ => Lean.Elab.throwUnsupportedSyntax

private theorem w37_norel_win :
    decapsulateNeonAtom.relocs.all (fun r => decide (r.offset < 0x1f80 ∨ 0x37e4 ≤ r.offset)) = true := by
  decide

private theorem w37_norel {start len : Nat}
    (hge : 0x1f80 ≤ start := by decide) (hle : start + len ≤ 0x37e4 := by decide) :
    decapsulateNeonAtom.relocs.all (fun r => decide (r.offset < start ∨ start + len ≤ r.offset)) = true := by
  have hwin := List.all_eq_true.mp w37_norel_win
  rw [List.all_eq_true]
  intro r hr
  have h := of_decide_eq_true (hwin r hr)
  exact decide_eq_true (by omega)

private theorem with_subRel_h {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    {idx start len endOff : Nat} {bs : List (BitVec 8)} {rels : List RelocSite}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hSub : CodeAtomLoaded decapsulateNeonAtom pl0 ⊢
      CodeAtomLoaded (subAtomRel idx bs rels) (shiftPlSub pl0 (subRelId idx) decapsulateNeonAtom.id start))
    (hend : start + len = endOff)
    (hstep :
      let plSub := shiftPlSub pl0 (subRelId idx) decapsulateNeonAtom.id start
      (∀ (P Q : SepProp),
        (P ⊢ CodeAtomLoaded (subAtomRel idx bs rels) plSub ∗ CodeAtomLoaded decapsulateNeonAtom pl0 ∗ Q) →
        Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 endOff)
          (CodeAtomLoaded decapsulateNeonAtom pl0 ∗ Q) post →
        Reaches onExit (plSub.atomAddr (subAtomRel idx bs rels).id + BitVec.ofNat 64 len) P post) →
      Reaches onExit (plSub.atomAddr (subAtomRel idx bs rels).id + 0#64)
        (CodeAtomLoaded (subAtomRel idx bs rels) plSub ∗ CodeAtomLoaded decapsulateNeonAtom pl0 ∗ R) post) :
    Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 start)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗ R) post := by
  let plSub := shiftPlSub pl0 (subRelId idx) decapsulateNeonAtom.id start
  have hpc0 : pl0.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 start =
      plSub.atomAddr (subAtomRel idx bs rels).id + 0#64 := by
    simp only [plSub, subAtomRel, shiftPlSub, beq_self_eq_true, ↓reduceIte, BitVec.add_zero]
  have hpc1 : plSub.atomAddr (subAtomRel idx bs rels).id + BitVec.ofNat 64 len =
      pl0.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 endOff := by
    simp only [plSub, subAtomRel, shiftPlSub, beq_self_eq_true, ↓reduceIte]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hend]
  rw [hpc0]
  have hdup : CodeAtomLoaded decapsulateNeonAtom pl0 ⊢
      CodeAtomLoaded (subAtomRel idx bs rels) plSub ∗ CodeAtomLoaded decapsulateNeonAtom pl0 :=
    AtomSep.extract_pers hSub
  refine Reaches.mono_pre (AtomSep.sepConj_mono_left R hdup |>.trans (by sep_perm)) (hstep fun P Q hP hCont => ?_)
  rw [hpc1]
  exact Reaches.mono_pre (hP.trans (AtomSep.sepConj_elim_right _ _)) hCont

private def wReloc1e54Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x1e54 0x10
private def wReloc1e54Relocs : List RelocSite :=
  slice_atom_relocs% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x1e54 0x10
private def wReloc1e64Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x1e64 0x08
private def wReloc1e64Relocs : List RelocSite :=
  slice_atom_relocs% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x1e64 0x08
private def wPre1TailBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x1e6c 0x18
private def wInter1Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x1ef4 0x08
private def wReloc1efcBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x1efc 0x10
private def wReloc1efcRelocs : List RelocSite :=
  slice_atom_relocs% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x1efc 0x10
private def wInter3Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x1f0c 0x0c
private def wReloc1f18Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x1f18 0x08
private def wReloc1f18Relocs : List RelocSite :=
  slice_atom_relocs% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x1f18 0x08
private def wInter4Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x1f20 0x08
set_option maxRecDepth 8192 in
private def w37s0 : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x1f80 0x30c
set_option maxRecDepth 8192 in
private def w37s1 : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x228c 0x30c
set_option maxRecDepth 8192 in
private def w37s2 : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x2598 0x30c
set_option maxRecDepth 8192 in
private def w37s3 : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x28a4 0x30c
set_option maxRecDepth 8192 in
private def w37s4 : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x2bb0 0x30c
set_option maxRecDepth 8192 in
private def w37s5 : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x2ebc 0x30c
set_option maxRecDepth 8192 in
private def w37s6 : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x31c8 0x30c
set_option maxRecDepth 8192 in
private def w37s7 : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x34d4 0x310

private def w37s0Atom : CodeAtom := subAtom 8310 w37s0
private def w37s1Atom : CodeAtom := subAtom 8311 w37s1
private def w37s2Atom : CodeAtom := subAtom 8312 w37s2
private def w37s3Atom : CodeAtom := subAtom 8313 w37s3
private def w37s4Atom : CodeAtom := subAtom 8314 w37s4
private def w37s5Atom : CodeAtom := subAtom 8315 w37s5
private def w37s6Atom : CodeAtom := subAtom 8316 w37s6
private def w37s7Atom : CodeAtom := subAtom 8317 w37s7
set_option maxRecDepth 8192 in #derive_ntt_cached_w w37s0Atom
set_option maxRecDepth 8192 in #derive_ntt_cached_w w37s1Atom
set_option maxRecDepth 8192 in #derive_ntt_cached_w w37s2Atom
set_option maxRecDepth 8192 in #derive_ntt_cached_w w37s3Atom
set_option maxRecDepth 8192 in #derive_ntt_cached_w w37s4Atom
set_option maxRecDepth 8192 in #derive_ntt_cached_w w37s5Atom
set_option maxRecDepth 8192 in #derive_ntt_cached_w w37s6Atom
set_option maxRecDepth 8192 in #derive_ntt_cached_w w37s7Atom

set_option maxRecDepth 16384 in
private theorem w_all_slices : SlicesMatchW decapsulateNeonAtom.bytes
    [(0x1e54, wReloc1e54Bytes), (0x1e64, wReloc1e64Bytes), (0x1e6c, wPre1TailBytes),
     (0x1ef4, wInter1Bytes), (0x1efc, wReloc1efcBytes), (0x1f0c, wInter3Bytes),
     (0x1f18, wReloc1f18Bytes), (0x1f20, wInter4Bytes),
     (0x1f80, w37s0), (0x228c, w37s1), (0x2598, w37s2), (0x28a4, w37s3),
     (0x2bb0, w37s4), (0x2ebc, w37s5), (0x31c8, w37s6), (0x34d4, w37s7)] :=
  checkSlicesW_sound decapsulateNeonAtom.bytes 0 _ rfl

private theorem wPre1Tail_sub {pl0 : LinkPlacement} :
    CodeAtomLoaded decapsulateNeonAtom pl0 ⊢
      CodeAtomLoaded (subAtom 305 wPre1TailBytes) (shiftPl pl0 (pl0.atomAddr decapsulateNeonAtom.id + 0x1e6c#64)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x18) (slice_eq_of_len_w w_all_slices.2.2.1) (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide)
private theorem wInter1_sub {pl0 : LinkPlacement} :
    CodeAtomLoaded decapsulateNeonAtom pl0 ⊢
      CodeAtomLoaded (subAtom 309 wInter1Bytes) (shiftPl pl0 (pl0.atomAddr decapsulateNeonAtom.id + 0x1ef4#64)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x08) (slice_eq_of_len_w w_all_slices.2.2.2.1) (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide)
private theorem wInter3_sub {pl0 : LinkPlacement} :
    CodeAtomLoaded decapsulateNeonAtom pl0 ⊢
      CodeAtomLoaded (subAtom 319 wInter3Bytes) (shiftPl pl0 (pl0.atomAddr decapsulateNeonAtom.id + 0x1f0c#64)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x0c) (slice_eq_of_len_w w_all_slices.2.2.2.2.2.1) (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide)
private theorem wInter4_sub {pl0 : LinkPlacement} :
    CodeAtomLoaded decapsulateNeonAtom pl0 ⊢
      CodeAtomLoaded (subAtom 320 wInter4Bytes) (shiftPl pl0 (pl0.atomAddr decapsulateNeonAtom.id + 0x1f20#64)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x08) (slice_eq_of_len_w w_all_slices.2.2.2.2.2.2.2.1) (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide)

private theorem wReloc1e54_sub {pl0 : LinkPlacement} :
    CodeAtomLoaded decapsulateNeonAtom pl0 ⊢
      CodeAtomLoaded (subAtomRel 672 wReloc1e54Bytes wReloc1e54Relocs)
        (shiftPlSub pl0 (subRelId 672) decapsulateNeonAtom.id 0x1e54) :=
  codeAtomLoaded_subslice (idx := 672) (start := 0x1e54) (len := 0x10)
    (slice_eq_of_len_w w_all_slices.1) rfl (by decide) (by decide) (by decide)
    (by rw [decapsulateNeonAtom_len]; omega) (by decide) (by decide) (by decide) (by decide)

private theorem wReloc1e64_sub {pl0 : LinkPlacement} :
    CodeAtomLoaded decapsulateNeonAtom pl0 ⊢
      CodeAtomLoaded (subAtomRel 673 wReloc1e64Bytes wReloc1e64Relocs)
        (shiftPlSub pl0 (subRelId 673) decapsulateNeonAtom.id 0x1e64) :=
  codeAtomLoaded_subslice (idx := 673) (start := 0x1e64) (len := 0x08)
    (slice_eq_of_len_w w_all_slices.2.1) rfl (by decide) (by decide) (by decide)
    (by rw [decapsulateNeonAtom_len]; omega) (by decide) (by decide) (by decide) (by decide)

private theorem wReloc1efc_sub {pl0 : LinkPlacement} :
    CodeAtomLoaded decapsulateNeonAtom pl0 ⊢
      CodeAtomLoaded (subAtomRel 674 wReloc1efcBytes wReloc1efcRelocs)
        (shiftPlSub pl0 (subRelId 674) decapsulateNeonAtom.id 0x1efc) :=
  codeAtomLoaded_subslice (idx := 674) (start := 0x1efc) (len := 0x10)
    (slice_eq_of_len_w w_all_slices.2.2.2.2.1) rfl (by decide) (by decide) (by decide)
    (by rw [decapsulateNeonAtom_len]; omega) (by decide) (by decide) (by decide) (by decide)

private theorem wReloc1f18_sub {pl0 : LinkPlacement} :
    CodeAtomLoaded decapsulateNeonAtom pl0 ⊢
      CodeAtomLoaded (subAtomRel 675 wReloc1f18Bytes wReloc1f18Relocs)
        (shiftPlSub pl0 (subRelId 675) decapsulateNeonAtom.id 0x1f18) :=
  codeAtomLoaded_subslice (idx := 675) (start := 0x1f18) (len := 0x08)
    (slice_eq_of_len_w w_all_slices.2.2.2.2.2.2.1) rfl (by decide) (by decide) (by decide)
    (by rw [decapsulateNeonAtom_len]; omega) (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 400000 in
set_option maxRecDepth 262144 in
private theorem step_reloc_1e54 {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (hpl : Decaps768Placement pl0) (rb : MachineRegs) {R : SepProp} {post : BitVec 64 → SepProp}
    (hNext : ∀ x11' : BitVec 64,
      Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x1e64#64)
        (CodeAtomLoaded decapsulateNeonAtom pl0 ∗
          RODataAtomLoaded libcrux_ml_kem_cst16_off3f0Atom pl0 ∗
          regsOwn { rb with
            x8 := 0#64, x10 := rb.sp + 0x5000#64, x11 := x11',
            simd := { rb.simd with v16 := stage1Mask16 } } ∗ R) post) :
    Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x1e54#64)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗
        RODataAtomLoaded libcrux_ml_kem_cst16_off3f0Atom pl0 ∗ regsOwn rb ∗ R) post := by
  have ⟨hal3f0, hbnd3f0⟩ := rodata16_align_bound hpl libcrux_ml_kem_cst16_off3f0Atom.id
  refine Reaches.mono_pre
    (AtomSep.sepConj_mono (Entails.refl _) (AtomSep.sepConj_mono (roData_off3f0 pl0) (Entails.refl _))) ?_
  refine with_subRel_h (idx := 672) (start := 0x1e54) (len := 0x10) (endOff := 0x1e64)
    wReloc1e54_sub rfl fun exitSub => ?_
  have hc_eq : (shiftPlSub pl0 (subRelId 672) decapsulateNeonAtom.id 0x1e54).atomAddr libcrux_ml_kem_cst16_off3f0Atom.id =
      pl0.atomAddr libcrux_ml_kem_cst16_off3f0Atom.id := rfl
  rw [← hc_eq] at hal3f0 hbnd3f0 ⊢
  ntt768_chunk_steps (chunk := 4, latch := false) to 0x10
  rw [hc_eq]
  refine exitSub _ _ (by sep_perm) ?_
  refine drop_discarded (a := pl0.atomAddr libcrux_ml_kem_cst16_off3f0Atom.id)
    (by sep_cancel; exact Entails.refl _) ?_
  exact Reaches.mono_pre (by sep_perm)
    (hNext (Arm64.Obj.pageOf (pl0.atomAddr libcrux_ml_kem_cst16_off3f0Atom.id)))

set_option maxHeartbeats 400000 in
set_option maxRecDepth 262144 in
private theorem step_reloc_1e64 {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (hpl : Decaps768Placement pl0) (rb : MachineRegs) {R : SepProp} {post : BitVec 64 → SepProp}
    (hNext : Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x1e6c#64)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗
        regsOwn { rb with x9 := pl0.atomAddr zetasAtom.id + 248#64 } ∗ R) post) :
    Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x1e64#64)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗ regsOwn rb ∗ R) post := by
  refine with_subRel_h (idx := 673) (start := 0x1e64) (len := 0x08) (endOff := 0x1e6c)
    wReloc1e64_sub rfl fun exitSub => ?_
  have hz_eq : (shiftPlSub pl0 (subRelId 673) decapsulateNeonAtom.id 0x1e64).atomAddr zetasAtom.id =
      pl0.atomAddr zetasAtom.id := rfl
  have hzBnd : ((shiftPlSub pl0 (subRelId 673) decapsulateNeonAtom.id 0x1e64).atomAddr zetasAtom.id).toNat + 256 ≤ 2 ^ 64 := by
    rw [hz_eq]; exact hpl.zetas_bound
  ntt768_chunk_steps (chunk := 4, latch := false) to 0x08
  rw [resolve_atom_248]
  have hz_id : (shiftPlSub pl0 (subRelId 673) decapsulateNeonAtom.id 0x1e64).atomAddr
      LibsignalBinary.Generated.Crypto.lanon_20fd3809e27370e8d94213001821c248_0AtomId =
      pl0.atomAddr zetasAtom.id := rfl
  rw [hz_id]
  refine exitSub _ (regsOwn { rb with x9 := pl0.atomAddr zetasAtom.id + 248#64 } ∗ R) (by sep_perm) ?_
  exact Reaches.mono_pre (by sep_perm) hNext

private theorem step_pre_stage1_w {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (hpl : Decaps768Placement pl0) (rb0 : MachineRegs) {sp : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hrbSp : rb0.sp = sp)
    (hNext : Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x1e84#64)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗
        RODataAtomLoaded libcrux_ml_kem_cst16_off3f0Atom pl0 ∗
        regsOwn (stage1Regs rb0 rb0 sp 0#64 (pl0.atomAddr zetasAtom.id + 248#64)) ∗ R) post) :
    Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x1e54#64)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗
        RODataAtomLoaded libcrux_ml_kem_cst16_off3f0Atom pl0 ∗ regsOwn rb0 ∗ R) post := by
  subst hrbSp
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _) (step_reloc_1e54 hpl rb0 fun x11' => ?_)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _) (step_reloc_1e64 hpl _ ?_)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (with_subAtom_h (len := 0x18) (endOff := 0x1e84) wPre1Tail_sub rfl fun plSub exitSub => ?_)
  ntt768_chunk_steps (chunk := 8, latch := false) to 0x18
  refine exitSub _ _ (by sep_cancel; exact Entails.refl _) ?_
  refine align_regs (by sep_cancel; exact Entails.refl _) ?_ (by sep_cancel) hNext
  unfold stage1Regs
  have h10 : Add.add (rb0.sp + 0x5000#64) 0x160#64 = rb0.sp + 0x5160#64 := by
    change (rb0.sp + 0x5000#64) + 0x160#64 = _; rw [BitVec.add_assoc]; rfl
  rw [h10]; rfl

set_option maxHeartbeats 400000 in
set_option maxRecDepth 262144 in
private theorem step_reloc_1efc {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (hpl : Decaps768Placement pl0) (rb : MachineRegs) {R : SepProp} {post : BitVec 64 → SepProp}
    (hx9 : rb.x9 = 62209#64) (hx10 : rb.x10 = 3329#64)
    (hNext : ∀ x11' : BitVec 64,
      Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x1f0c#64)
        (CodeAtomLoaded decapsulateNeonAtom pl0 ∗
          RODataAtomLoaded libcrux_ml_kem_cst16_off400Atom pl0 ∗
          regsOwn { rb with
            x11 := x11',
            simd := { rb.simd with
              v0 := dup8x16 62209#16, v1 := dup8x16 3329#16, v7 := stage2Mask7 } } ∗ R) post) :
    Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x1efc#64)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗
        RODataAtomLoaded libcrux_ml_kem_cst16_off400Atom pl0 ∗ regsOwn rb ∗ R) post := by
  have ⟨hal400, hbnd400⟩ := rodata16_align_bound hpl libcrux_ml_kem_cst16_off400Atom.id
  refine Reaches.mono_pre
    (AtomSep.sepConj_mono (Entails.refl _) (AtomSep.sepConj_mono (roData_off400 pl0) (Entails.refl _))) ?_
  rw [show rb = { rb with x9 := 62209#64, x10 := 3329#64 } by cases rb; subst hx9 hx10; rfl]
  refine with_subRel_h (idx := 674) (start := 0x1efc) (len := 0x10) (endOff := 0x1f0c)
    wReloc1efc_sub rfl fun exitSub => ?_
  have hc_eq : (shiftPlSub pl0 (subRelId 674) decapsulateNeonAtom.id 0x1efc).atomAddr libcrux_ml_kem_cst16_off400Atom.id =
      pl0.atomAddr libcrux_ml_kem_cst16_off400Atom.id := rfl
  rw [← hc_eq] at hal400 hbnd400 ⊢
  ntt768_chunk_steps (chunk := 4, latch := false) to 0x10
  rw [hc_eq]
  refine exitSub _ _ (by sep_perm) ?_
  refine drop_discarded (a := pl0.atomAddr libcrux_ml_kem_cst16_off400Atom.id)
    (by sep_cancel; exact Entails.refl _) ?_
  refine align_regs (by sep_cancel; exact Entails.refl _) ?_ (by sep_cancel)
    (hNext (Arm64.Obj.pageOf (pl0.atomAddr libcrux_ml_kem_cst16_off400Atom.id)))
  cases rb; subst hx9 hx10; rfl

set_option maxHeartbeats 400000 in
set_option maxRecDepth 262144 in
private theorem step_reloc_1f18 {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (hpl : Decaps768Placement pl0) (rb : MachineRegs) {R : SepProp} {post : BitVec 64 → SepProp}
    (hNext : Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x1f20#64)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗
        regsOwn { rb with x9 := pl0.atomAddr zetasAtom.id + 124#64 } ∗ R) post) :
    Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x1f18#64)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗ regsOwn rb ∗ R) post := by
  refine with_subRel_h (idx := 675) (start := 0x1f18) (len := 0x08) (endOff := 0x1f20)
    wReloc1f18_sub rfl fun exitSub => ?_
  have hz_eq : (shiftPlSub pl0 (subRelId 675) decapsulateNeonAtom.id 0x1f18).atomAddr zetasAtom.id =
      pl0.atomAddr zetasAtom.id := rfl
  have hzBnd : ((shiftPlSub pl0 (subRelId 675) decapsulateNeonAtom.id 0x1f18).atomAddr zetasAtom.id).toNat + 256 ≤ 2 ^ 64 := by
    rw [hz_eq]; exact hpl.zetas_bound
  ntt768_chunk_steps (chunk := 4, latch := false) to 0x08
  rw [resolve_atom_124]
  have hz_id : (shiftPlSub pl0 (subRelId 675) decapsulateNeonAtom.id 0x1f18).atomAddr
      LibsignalBinary.Generated.Crypto.lanon_20fd3809e27370e8d94213001821c248_0AtomId =
      pl0.atomAddr zetasAtom.id := rfl
  rw [hz_id]
  refine exitSub _ (regsOwn { rb with x9 := pl0.atomAddr zetasAtom.id + 124#64 } ∗ R) (by sep_perm) ?_
  exact Reaches.mono_pre (by sep_perm) hNext

private theorem step_inter_stage_w {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (hpl : Decaps768Placement pl0) (rb0 rbS1 : MachineRegs) {sp x23Val : BitVec 64} {dq810 : Dfrac}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hNext : ∀ rbS1' : MachineRegs,
      Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x1f28#64)
        (CodeAtomLoaded decapsulateNeonAtom pl0 ∗
          RODataAtomLoaded libcrux_ml_kem_cst16_off400Atom pl0 ∗
          regsOwn (stage2Regs
            { rb0 with x12 := 62209#64, x13 := 3329#64, x14 := rbS1.x14, x23 := x23Val }
            rbS1' sp 0#64 (pl0.atomAddr zetasAtom.id + 124#64)) ∗
          ptsTo (sp + 0xa0#64) .full libcrux_ml_kem_cst16_off3f0Atom.bytes ∗
          ptsTo (sp + 0x810#64) dq810 (leBytes64 x23Val) ∗ R) post) :
    Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x1ef4#64)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗
        RODataAtomLoaded libcrux_ml_kem_cst16_off400Atom pl0 ∗
        regsOwn (stage1Regs rb0 rbS1 sp 0x200#64 (pl0.atomAddr zetasAtom.id + 120#64)) ∗
        ptsToUninit (sp + 0xa0#64) 16 ∗
        ptsTo (sp + 0x810#64) dq810 (leBytes64 x23Val) ∗ R) post := by
  unfold stage1Regs
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (with_subAtom_h (len := 0x08) (endOff := 0x1efc) wInter1_sub rfl fun plSub exitSub => ?_)
  ntt768_chunk_steps (chunk := 8, latch := false) to 0x08
  refine exitSub _ _ (by sep_cancel; exact Entails.refl _) ?_
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _) (step_reloc_1efc hpl _ rfl rfl fun x11' => ?_)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (with_subAtom_h (len := 0x0c) (endOff := 0x1f18) wInter3_sub rfl fun plSub exitSub => ?_)
  ntt768_chunk_steps (chunk := 8, latch := false) to 0x0c
  refine exitSub _ _ (by sep_cancel; exact Entails.refl _) ?_
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _) (step_reloc_1f18 hpl _ ?_)
  refine with_subAtom_h (len := 0x08) (endOff := 0x1f28) wInter4_sub rfl fun plSub exitSub => ?_
  ntt768_chunk_steps (chunk := 8, latch := false) to 0x08
  refine exitSub _ _ (by sep_cancel; exact Entails.refl _) ?_
  have hb3f0 : leBytes128 stage1Mask16 = libcrux_ml_kem_cst16_off3f0Atom.bytes := rfl
  rw [hb3f0]
  refine align_regs (by sep_cancel; exact Entails.refl _) ?_ (by sep_cancel)
    (hNext { rbS1 with x11 := x11', simd := { rbS1.simd with
      v0 := dup8x16 62209#16, v1 := dup8x16 3329#16, v7 := stage2Mask7, v16 := stage1Mask16 } })
  unfold stage2Regs
  have h10 : Add.add (sp + 0x5000#64) 0x160#64 = sp + 0x5160#64 := by
    change (sp + 0x5000#64) + 0x160#64 = _; rw [BitVec.add_assoc]; rfl
  rw [h10]

private theorem sub_pc_adv_named (atom sub : CodeAtom) (pl : LinkPlacement) (s len e : BitVec 64)
    (h : s + len = e) :
    (shiftPl pl (pl.atomAddr atom.id + s)).atomAddr sub.id + len = pl.atomAddr atom.id + e := by
  change (pl.atomAddr atom.id + s) + len = _; rw [BitVec.add_assoc, h]

private theorem cal_w37s0 (pl : LinkPlacement) : CodeAtomLoaded decapsulateNeonAtom pl ⊢ CodeAtomLoaded w37s0Atom (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x1f80#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 8310) (start := 0x1f80) (len := 0x30c) (slice_eq_of_len_w w_all_slices.2.2.2.2.2.2.2.2.1) (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) w37_norel
private theorem cal_w37s1 (pl : LinkPlacement) : CodeAtomLoaded decapsulateNeonAtom pl ⊢ CodeAtomLoaded w37s1Atom (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x228c#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 8311) (start := 0x228c) (len := 0x30c) (slice_eq_of_len_w w_all_slices.2.2.2.2.2.2.2.2.2.1) (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) w37_norel
private theorem cal_w37s2 (pl : LinkPlacement) : CodeAtomLoaded decapsulateNeonAtom pl ⊢ CodeAtomLoaded w37s2Atom (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x2598#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 8312) (start := 0x2598) (len := 0x30c) (slice_eq_of_len_w w_all_slices.2.2.2.2.2.2.2.2.2.2.1) (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) w37_norel
private theorem cal_w37s3 (pl : LinkPlacement) : CodeAtomLoaded decapsulateNeonAtom pl ⊢ CodeAtomLoaded w37s3Atom (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x28a4#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 8313) (start := 0x28a4) (len := 0x30c) (slice_eq_of_len_w w_all_slices.2.2.2.2.2.2.2.2.2.2.2.1) (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) w37_norel
private theorem cal_w37s4 (pl : LinkPlacement) : CodeAtomLoaded decapsulateNeonAtom pl ⊢ CodeAtomLoaded w37s4Atom (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x2bb0#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 8314) (start := 0x2bb0) (len := 0x30c) (slice_eq_of_len_w w_all_slices.2.2.2.2.2.2.2.2.2.2.2.2.1) (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) w37_norel
private theorem cal_w37s5 (pl : LinkPlacement) : CodeAtomLoaded decapsulateNeonAtom pl ⊢ CodeAtomLoaded w37s5Atom (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x2ebc#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 8315) (start := 0x2ebc) (len := 0x30c) (slice_eq_of_len_w w_all_slices.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) w37_norel
private theorem cal_w37s6 (pl : LinkPlacement) : CodeAtomLoaded decapsulateNeonAtom pl ⊢ CodeAtomLoaded w37s6Atom (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x31c8#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 8316) (start := 0x31c8) (len := 0x30c) (slice_eq_of_len_w w_all_slices.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) w37_norel
private theorem cal_w37s7 (pl : LinkPlacement) : CodeAtomLoaded decapsulateNeonAtom pl ⊢ CodeAtomLoaded w37s7Atom (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x34d4#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 8317) (start := 0x34d4) (len := 0x310) (slice_eq_of_len_w w_all_slices.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) w37_norel

set_option maxHeartbeats 600000 in
set_option maxRecDepth 262144 in
private theorem step_w37 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} {rb : MachineRegs} {p0 p2 : Poly16} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hsp_al : sp.toNat % 16 = 0)
    (hx10 : rb.x10 = sp + 0x5160#64) (hx12 : rb.x12 = 62209#64) (hx13 : rb.x13 = 3329#64)
    (hv0 : rb.simd.v0 = dup8x16 62209#16) (hv1 : rb.simd.v1 = dup8x16 3329#16)
    (hv7 : rb.simd.v7 = stage2Mask7)
    (hp0 : p0.size = 256)
    (hp2 : p2 = (neonInvNttStage16 4 63 false (neonInvNttStage16 2 127 true p0).1).1)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x37e4#64)
        (CodeAtomLoaded decapsulateNeonAtom pl ∗
          regsOwn { rb with
            sp := sp, x0 := sp + 0x2ed0#64, x1 := sp + 0x5160#64, x2 := 0x200#64,
            x8 := 64778#64, x9 := 573#64, x10 := sp + 0x5160#64,
            x12 := 62209#64, x13 := 3329#64, x19 := sp + 0x2ed0#64,
            fpsr := rbS'.fpsr, simd := rbS'.simd } ∗
          ptsTo (sp + 0x90#64) .full libcrux_ml_kem_cst16_off400Atom.bytes ∗
          ptsTo (sp + 0x8e0#64) .full (leBytes128 (dup8x16 20159#16)) ∗
          ptsToUninit (sp + 0x8f0#64) 64 ∗
          ptsTo (sp + 0x930#64) .full (leBytes128 (dup8x16 3329#16)) ∗
          ptsToUninit (sp + 0x940#64) 16 ∗
          ptsTo (sp + 0x5160#64) .full (poly16ToBytes (neonInvNttMontgomery16 p0)) ∗ R) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x1f80#64)
      (CodeAtomLoaded decapsulateNeonAtom pl ∗ regsOwn rb ∗
        ptsToUninit (sp + 0x90#64) 16 ∗
        invNttScratch7 sp ∗
        ptsTo (sp + 0x5160#64) .full (vec32ToBytes (PolyVec128 p2)) ∗ R) post := by
  refine Reaches.mono_pre (by sep_cancel; exact Entails.rfl : _ ⊢ ptsToUninit (sp + 0x90#64) 16 ∗ _) ?_
  rw [show sp + 0x90#64 = sp + BitVec.ofNat 64 (16 * 9) from rfl, show (16 : Nat) = 16 * 1 from rfl]
  refine Encaps1SampleBase.materialize_rawSlots16 sp 9 1 (by decide) fun f90 => ?_
  unfold invNttScratch7
  refine Reaches.mono_pre (by sep_cancel; exact Entails.rfl : _ ⊢ scratchSlot (sp + 0x8e0#64) ∗ _) (unpack_scratchSlot fun s0 => ?_)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.rfl : _ ⊢ scratchSlot (sp + 0x8f0#64) ∗ _) (unpack_scratchSlot fun s1 => ?_)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.rfl : _ ⊢ scratchSlot (sp + 0x900#64) ∗ _) (unpack_scratchSlot fun s2 => ?_)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.rfl : _ ⊢ scratchSlot (sp + 0x910#64) ∗ _) (unpack_scratchSlot fun s3 => ?_)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.rfl : _ ⊢ scratchSlot (sp + 0x920#64) ∗ _) (unpack_scratchSlot fun s4 => ?_)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.rfl : _ ⊢ scratchSlot (sp + 0x930#64) ∗ _) (unpack_scratchSlot fun s5 => ?_)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.rfl : _ ⊢ scratchSlot (sp + 0x940#64) ∗ _) (unpack_scratchSlot fun s6 => ?_)
  dsimp only [Encaps1SampleBase.rawSlots16, Nat.reduceMul, Nat.reduceAdd, Nat.add_zero]
  simp only [AtomSep.sepConj_emp]
  refine Reaches.mono_pre (by sep_perm : _ ⊢ CodeAtomLoaded decapsulateNeonAtom pl ∗ regsOwn rb ∗
    ptsTo (sp + 0x90#64) .full (leBytes128 (f90 9)) ∗
    ptsTo (sp + 0x8e0#64) .full (leBytes128 s0) ∗ ptsTo (sp + 0x8f0#64) .full (leBytes128 s1) ∗
    ptsTo (sp + 0x900#64) .full (leBytes128 s2) ∗ ptsTo (sp + 0x910#64) .full (leBytes128 s3) ∗
    ptsTo (sp + 0x920#64) .full (leBytes128 s4) ∗ ptsTo (sp + 0x930#64) .full (leBytes128 s5) ∗
    ptsTo (sp + 0x940#64) .full (leBytes128 s6) ∗
    ptsTo (sp + 0x5160#64) .full (vec32ToBytes (PolyVec128 p2)) ∗ R) ?_
  rw [ptsTo_poly16_eq_st0_5160 sp p2]
  dsimp only [natVecSlots5160, Nat.reduceMul, Nat.reduceAdd, Nat.add_zero]
  simp only [AtomSep.sepConj_assoc, AtomSep.sepConj_emp]
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, spR, pst, fpsr,
    ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
     v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩⟩
  dsimp only at hsp hx10 hx12 hx13 hv0 hv1 hv7 ⊢
  cases hsp.symm
  subst hx10 hx12 hx13 hv0 hv1 hv7
  apply with_sub_front (cal_w37s0 pl); conv => arg 2; rw [sub_pc_enter_gen decapsulateNeonAtom pl 8310 w37s0 0x1f80#64]
  fast_invntt_steps_w to 0x30c
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_named decapsulateNeonAtom w37s0Atom pl 0x1f80#64 0x30c#64 0x228c#64 rfl]
  apply with_sub_front (cal_w37s1 pl); conv => arg 2; rw [sub_pc_enter_gen decapsulateNeonAtom pl 8311 w37s1 0x228c#64]
  fast_invntt_steps_w to 0x30c
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_named decapsulateNeonAtom w37s1Atom pl 0x228c#64 0x30c#64 0x2598#64 rfl]
  apply with_sub_front (cal_w37s2 pl); conv => arg 2; rw [sub_pc_enter_gen decapsulateNeonAtom pl 8312 w37s2 0x2598#64]
  fast_invntt_steps_w to 0x30c
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_named decapsulateNeonAtom w37s2Atom pl 0x2598#64 0x30c#64 0x28a4#64 rfl]
  apply with_sub_front (cal_w37s3 pl); conv => arg 2; rw [sub_pc_enter_gen decapsulateNeonAtom pl 8313 w37s3 0x28a4#64]
  fast_invntt_steps_w to 0x30c
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_named decapsulateNeonAtom w37s3Atom pl 0x28a4#64 0x30c#64 0x2bb0#64 rfl]
  apply with_sub_front (cal_w37s4 pl); conv => arg 2; rw [sub_pc_enter_gen decapsulateNeonAtom pl 8314 w37s4 0x2bb0#64]
  fast_invntt_steps_w to 0x30c
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_named decapsulateNeonAtom w37s4Atom pl 0x2bb0#64 0x30c#64 0x2ebc#64 rfl]
  apply with_sub_front (cal_w37s5 pl); conv => arg 2; rw [sub_pc_enter_gen decapsulateNeonAtom pl 8315 w37s5 0x2ebc#64]
  fast_invntt_steps_w to 0x30c
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_named decapsulateNeonAtom w37s5Atom pl 0x2ebc#64 0x30c#64 0x31c8#64 rfl]
  apply with_sub_front (cal_w37s6 pl); conv => arg 2; rw [sub_pc_enter_gen decapsulateNeonAtom pl 8316 w37s6 0x31c8#64]
  fast_invntt_steps_w to 0x30c
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_named decapsulateNeonAtom w37s6Atom pl 0x31c8#64 0x30c#64 0x34d4#64 rfl]
  apply with_sub_front (cal_w37s7 pl); conv => arg 2; rw [sub_pc_enter_gen decapsulateNeonAtom pl 8317 w37s7 0x34d4#64]
  fast_invntt_steps_w to 0x310
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_named decapsulateNeonAtom w37s7Atom pl 0x34d4#64 0x310#64 0x37e4#64 rfl]
  apply bind_regs2; intro rb' hrb'
  sponge_free_range sp 0x8f0 0x930
  sponge_free_range sp 0x940 0x950
  have ha1 : (sp + 0x2000#64) + 0xed0#64 = sp + 0x2ed0#64 := by rw [BitVec.add_assoc]; rfl
  have ha2 : (sp + 0x5000#64) + 0x160#64 = sp + 0x5160#64 := by rw [BitVec.add_assoc]; rfl
  have hb400 : leBytes128 stage2Mask7 = libcrux_ml_kem_cst16_off400Atom.bytes := rfl
  rw [ha1, ha2] at hrb'
  have hc := hNext rb'
  subst hrb'
  dsimp only at hc
  rw [← hb400, ← stOut_5160_eq_ptsTo_poly16 sp hp0 hp2] at hc
  dsimp only [natVecSlots5160, Nat.reduceMul, Nat.reduceAdd, Nat.add_zero] at hc
  simp only [AtomSep.sepConj_assoc, AtomSep.sepConj_emp] at hc
  exact Reaches.mono_pre (by invntt_frame) hc

set_option maxHeartbeats 400000 in
set_option maxRecDepth 262144 in
/-- Full `InvNTT(w)` hardware contract (`+0x1e54` -> `+0x37e4`) on `Poly16`. -/
theorem step_invNtt_w {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Decaps768Placement pl) (rb0 : MachineRegs) {sp x23Val : BitVec 64} {dq810 : Dfrac}
    (p0 : Poly16) {R : SepProp} {post : BitVec 64 → SepProp}
    (hrbSp : rb0.sp = sp) (hsp : sp.toNat % 16 = 0) (hp0 : p0.size = 256)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x37e4#64)
        (Decaps768LoadedCtx pl ∗
          regsOwn (invNttWExitRegs rb0 rbS' sp x23Val) ∗
          ptsTo (sp + 0x90#64) .full libcrux_ml_kem_cst16_off400Atom.bytes ∗
          ptsTo (sp + 0xa0#64) .full libcrux_ml_kem_cst16_off3f0Atom.bytes ∗
          ptsTo (sp + 0x810#64) dq810 (leBytes64 x23Val) ∗
          ptsTo (sp + 0x8e0#64) .full (leBytes128 (dup8x16 20159#16)) ∗
          ptsToUninit (sp + 0x8f0#64) 64 ∗
          ptsTo (sp + 0x930#64) .full (leBytes128 (dup8x16 3329#16)) ∗
          ptsToUninit (sp + 0x940#64) 16 ∗
          ptsTo (sp + 0x5160#64) .full (poly16ToBytes (neonInvNttMontgomery16 p0)) ∗ R) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x1e54#64)
      (Decaps768LoadedCtx pl ∗
        regsOwn rb0 ∗
        ptsToUninit (sp + 0x90#64) 16 ∗
        ptsToUninit (sp + 0xa0#64) 16 ∗
        ptsTo (sp + 0x810#64) dq810 (leBytes64 x23Val) ∗
        invNttScratch7 sp ∗
        ptsTo (sp + 0x5160#64) .full (poly16ToBytes p0) ∗ R) post := by
  refine reaches_with_subCtx
    (subCtx := CodeAtomLoaded decapsulateNeonAtom pl ∗
      RODataAtomLoaded zetasAtom pl ∗
      RODataAtomLoaded libcrux_ml_kem_cst16_off3f0Atom pl ∗
      RODataAtomLoaded libcrux_ml_kem_cst16_off400Atom pl)
    (by unfold Decaps768LoadedCtx Decaps768RodataCtx Decaps768RodataMisc16Ctx; sep_cancel) ?_
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _) (step_pre_stage1_w hpl rb0 hrbSp ?_)
  have hp0Bytes : poly16ToBytes p0 = vec32ToBytes (PolyVec128 p0) := rfl
  rw [hp0Bytes]
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_stage1_w rb0 rb0 (PolyVec128 p0) fun rbS1 => ?_)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_inter_stage_w hpl rb0 rbS1 hsp fun rbS1' => ?_)
  let rbBase2 : MachineRegs :=
    { rb0 with x12 := 62209#64, x13 := 3329#64, x14 := rbS1.x14, x23 := x23Val }
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_stage2_w rbBase2 rbS1' (hwStage1Vecs (PolyVec128 p0)) fun rbS2 => ?_)
  have hv2_eq : hwStage2Vecs (hwStage1Vecs (PolyVec128 p0)) =
      PolyVec128 (neonInvNttStage16 4 63 false (neonInvNttStage16 2 127 true p0).1).1 :=
    hwStage2_eq_polyVec128 hp0 (fun _ hc => hwStage1Vecs_pair hc _) (fun _ hc => hwStage2Vecs_pair hc _)
  rw [hv2_eq]
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_w37 (sp := sp) rfl hsp rfl rfl rfl rfl rfl rfl hp0 rfl fun rbS' => ?_)
  dsimp only [stage2Regs, rbBase2]
  exact Reaches.mono_pre (by sep_cancel) (hNext { rbS' with x11 := rbS2.x11, x14 := rbS1.x14, pstate := rbS2.pstate })

end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttW
