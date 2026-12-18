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
# Full `InvNTT(v')` Hardware Block `[0xc17c .. 0xdaf8]` (`Decaps768InvNttV`)

Assembles pre-Stage-1 setup (`+0xc17c..+0xc1a8`), `step_stage1_v` (`+0xc1a8..+0xc218`),
inter-Stage setup (`+0xc218..+0xc240`), `step_stage2_v` (`+0xc240..+0xc298`), and an 8-slice
`AutoFastNttStepper` Stages 3–7 + Barrett sweep (`+0xc298..+0xdaf8`) into a clean `Poly16`-level
`neonInvNttMontgomery16` contract (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttV

open Arm64 (leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (Dfrac SepProp Entails MachineRegs Reaches regsOwn ptsTo ptsToUninit)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded RODataAtomLoaded RelocSite)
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
  decapsulateNeonAtom decapsulateNeonAtom_len zetasAtom Decaps768Placement Decaps768LoadedCtx
  Decaps768RodataCtx reaches_with_subCtx vec32ToBytes poly16ToBytes
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttB (
  hwStage2_eq_polyVec128 natVecSlots5160 ptsTo_poly16_eq_st0_5160 stOut_5160_eq_ptsTo_poly16
  unpack_scratchSlot with_subAtom_h align_regs resolve_atom_248 resolve_atom_124
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttLoops (
  hwStage1Vecs hwStage1Vecs_pair hwStage2Vecs hwStage2Vecs_pair
  stage1Mask16 stage1Regs step_stage1_v stage2Mask7 stage2Regs step_stage2_v
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttPure (st0 stOut)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step (
  with_sub_front drop_sub_front bind_regs2
)
open LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper (
  sub_pc_adv_gen sub_pc_enter_gen
)

@[expose] def invNttScratch7 (sp : BitVec 64) : SepProp :=
  scratchSlot (sp + 0x8e0#64) ∗
  scratchSlot (sp + 0x8f0#64) ∗
  scratchSlot (sp + 0x900#64) ∗
  scratchSlot (sp + 0x910#64) ∗
  scratchSlot (sp + 0x920#64) ∗
  scratchSlot (sp + 0x930#64) ∗
  scratchSlot (sp + 0x940#64)

@[expose] def invNttVExitRegs (rb0 rbS : MachineRegs) (sp : BitVec 64) : MachineRegs :=
  { rb0 with
    sp := sp
    x0 := sp + 0x5e00#64
    x1 := sp + 0x5160#64
    x2 := 0x200#64
    x8 := 64778#64
    x9 := 573#64
    x10 := sp + 0x5160#64
    x11 := rbS.x11
    x12 := 62209#64
    x13 := 3329#64
    x14 := rbS.x14
    x19 := sp + 0x5e00#64
    pstate := rbS.pstate
    fpsr := rbS.fpsr
    simd := rbS.simd }

private noncomputable def checkSlicesV (xs : List (BitVec 8)) (pos : Nat) :
    List (Nat × List (BitVec 8)) → Bool
  | [] => true
  | (start, target) :: rest =>
    if start < pos then false
    else
      let xs' := AtomSep.Process.fastDropBytes (start - pos) xs
      match AtomSep.Process.fastMatchBytes target xs' with
      | none => false
      | some rem => checkSlicesV rem (start + AtomSep.Process.fastLenBytes target) rest

private def SlicesMatchV (orig : List (BitVec 8)) : List (Nat × List (BitVec 8)) → Prop
  | [] => True
  | (start, target) :: rest =>
    target = (orig.drop start).take target.length ∧ SlicesMatchV orig rest

private theorem checkSlicesV_sound :
    ∀ (orig : List (BitVec 8)) (pos : Nat) (slices : List (Nat × List (BitVec 8))),
      checkSlicesV (orig.drop pos) pos slices = true →
      SlicesMatchV orig slices
  | _, _, [], _ => trivial
  | orig, pos, (start, target) :: rest, hchk => by
    unfold checkSlicesV at hchk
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
        exact ⟨by rw [hs, List.take_left], checkSlicesV_sound orig (start + AtomSep.Process.fastLenBytes target) rest (hrem ▸ hchk)⟩

private theorem slice_eq_of_len_v {orig target : List (BitVec 8)} {start len : Nat}
    (hm : target = (orig.drop start).take target.length)
    (hl : AtomSep.Process.fastLenBytes target = len := by rfl) :
    target = (orig.drop start).take len := by
  rw [AtomSep.Process.fastLenBytes_eq_length] at hl; exact hl ▸ hm

private theorem fast_len_eq_v {xs : List (BitVec 8)} {n : Nat}
    (h : AtomSep.Process.fastLenBytes xs = n) : xs.length = n := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]; exact h

private theorem shift8_or_eq_add_v (a b : Nat) (hb : b < 256) :
    a <<< 8 ||| b = a * 256 + b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, show a * 256 + b = 2 ^ 8 * a + b by omega,
      Nat.testBit_two_pow_mul_add a (show b < 2 ^ 8 by omega) i]
  by_cases hi : i < 8
  · simp [hi, show ¬(i ≥ 8) by omega]
  · have hb0 : b.testBit i = false := Nat.testBit_lt_two_pow (by
      have hpow : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega); omega)
    simp [hi, show i ≥ 8 by omega, hb0]

private theorem fastWordEq_v (b0 b1 b2 b3 : BitVec 8) (w : BitVec 32) :
    Nat.beq
      (Nat.add b0.toFin.val (Nat.mul 256 (Nat.add b1.toFin.val
        (Nat.mul 256 (Nat.add b2.toFin.val (Nat.mul 256 b3.toFin.val))))))
      w.toFin.val = ((b3 ++ b2 ++ b1 ++ b0) == w) := by
  have hval : (b3 ++ b2 ++ b1 ++ b0).toNat =
      b0.toFin.val + 256 * (b1.toFin.val + 256 * (b2.toFin.val + 256 * b3.toFin.val)) := by
    simp only [BitVec.toNat_append]
    rw [shift8_or_eq_add_v _ _ b2.isLt, shift8_or_eq_add_v _ _ b1.isLt, shift8_or_eq_add_v _ _ b0.isLt]
    change _ = b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)); omega
  change Nat.beq _ w.toNat = ((b3 ++ b2 ++ b1 ++ b0) == w)
  have hbeq : ((b3 ++ b2 ++ b1 ++ b0) == w) = Nat.beq (b3 ++ b2 ++ b1 ++ b0).toNat w.toNat := by
    cases h : ((b3 ++ b2 ++ b1 ++ b0) == w)
    · symm; cases hb : Nat.beq (b3 ++ b2 ++ b1 ++ b0).toNat w.toNat
      · rfl
      · have heq := BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true hb); subst heq; simp at h
    · symm; rw [beq_iff_eq] at h; subst h; exact Nat.beq_refl _
  rw [hbeq, hval]; rfl

private inductive FastBytePhaseV where
  | s0 | s1 (b0 : Nat) | s2 (b0 b1 : Nat) | s3 (b0 b1 b2 : Nat)

private noncomputable def fastNttLookupV : Ntt768SimdMoves.WordTree → Nat → Nat :=
  @Ntt768SimdMoves.WordTree.rec (fun _ => Nat → Nat)
    (fun w _ => w.toFin.val)
    (fun _ _ ihE ihO idx =>
      @Bool.rec (fun _ => Nat) (ihO (Nat.div idx 2)) (ihE (Nat.div idx 2)) (Nat.beq (Nat.mod idx 2) 0))

private theorem fastNttLookupV_eq : ∀ (t : Ntt768SimdMoves.WordTree) (idx : Nat),
    fastNttLookupV t idx = (t.lookup idx).toFin.val
  | .leaf _, _ => rfl
  | .node even odd, idx => by
    change @Bool.rec (fun _ => Nat) (fastNttLookupV odd (Nat.div idx 2)) (fastNttLookupV even (Nat.div idx 2))
      (Nat.beq (Nat.mod idx 2) 0) = _
    dsimp only [Ntt768SimdMoves.WordTree.lookup]
    cases h : Nat.beq (Nat.mod idx 2) 0
    · have h' : (idx % 2 == 0) = false := h; rw [h']; exact fastNttLookupV_eq odd (idx / 2)
    · have h' : (idx % 2 == 0) = true := h; rw [h']; exact fastNttLookupV_eq even (idx / 2)

private noncomputable def fastCheckNttWTreeV (t : Ntt768SimdMoves.WordTree) :
    List (BitVec 8) → FastBytePhaseV → Nat → Bool :=
  @List.rec (BitVec 8) (fun _ => FastBytePhaseV → Nat → Bool)
    (fun _ _ => true)
    (fun b _ ih phase base =>
      @FastBytePhaseV.rec (fun _ => Bool)
        (ih (.s1 b.toFin.val) base)
        (fun b0 => ih (.s2 b0 b.toFin.val) base)
        (fun b0 b1 => ih (.s3 b0 b1 b.toFin.val) base)
        (fun b0 b1 b2 =>
          @Bool.rec (fun _ => Bool) false (ih .s0 (Nat.succ base))
            (Nat.beq (Nat.add b0 (Nat.mul 256 (Nat.add b1 (Nat.mul 256 (Nat.add b2 (Nat.mul 256 b.toFin.val))))))
              (fastNttLookupV t base)))
        phase)

private theorem fastCheckNttWTreeV_eq (t : Ntt768SimdMoves.WordTree) : ∀ (bs : List (BitVec 8)) (base : Nat),
    fastCheckNttWTreeV t bs .s0 base = Ntt768SimdMoves.checkWordTree bs base t
  | b0 :: b1 :: b2 :: b3 :: rest, base => by
    change @Bool.rec (fun _ => Bool) false (fastCheckNttWTreeV t rest .s0 (Nat.succ base))
      (Nat.beq (Nat.add b0.toFin.val (Nat.mul 256 (Nat.add b1.toFin.val
        (Nat.mul 256 (Nat.add b2.toFin.val (Nat.mul 256 b3.toFin.val)))))) (fastNttLookupV t base)) = _
    dsimp only [Ntt768SimdMoves.checkWordTree]
    rw [fastNttLookupV_eq, fastWordEq_v]
    cases ((b3 ++ b2 ++ b1 ++ b0) == t.lookup base)
    · rfl
    · simp only [Bool.true_and]; exact fastCheckNttWTreeV_eq t rest (base + 1)
  | [], _ | [_], _ | [_, _], _ | [_, _, _], _ => rfl

private theorem fastCheckNttWTreeV_sound {t : Ntt768SimdMoves.WordTree} {bs : List (BitVec 8)}
    (h : fastCheckNttWTreeV t bs .s0 0 = true) :
    Ntt768SimdMoves.checkWordTree bs 0 t = true := by
  rw [← fastCheckNttWTreeV_eq]; exact h

private meta partial def buildNttWTreeExprV (words : Array Lean.Expr) : Lean.Expr :=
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
      (buildNttWTreeExprV evens) (buildNttWTreeExprV odds)

private meta partial def extractWordsFromNttTreeV (t : Lean.Expr) : Array Lean.Expr :=
  let tc := t.cleanupAnnotations
  if tc.isAppOfArity ``Ntt768SimdMoves.WordTree.leaf 1 then #[tc.getArg! 0]
  else if tc.isAppOfArity ``Ntt768SimdMoves.WordTree.node 2 then
    let ev := extractWordsFromNttTreeV (tc.getArg! 0)
    let od := extractWordsFromNttTreeV (tc.getArg! 1)
    Id.run do
      let mut res : Array Lean.Expr := Array.mkEmpty (ev.size + od.size)
      for i in [0 : ev.size] do
        res := res.push ev[i]!
        if i < od.size then res := res.push od[i]!
      return res
  else #[]

local elab "#derive_ntt_cached_v" id:ident : command => do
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
            | throwError "derive_ntt_cached_v: non-literal byte"
          byteVals := byteVals.push b.toNat
          cur ← Lean.Meta.whnf (cur.getArg! 2)
        let n := byteVals.size; let nWords := n / 4
        let mut wLits : Array Lean.Expr := Array.mkEmpty nWords
        for k in [0 : nWords] do
          let wNat := byteVals[4 * k]! ||| (byteVals[4 * k + 1]! <<< 8) |||
            (byteVals[4 * k + 2]! <<< 16) ||| (byteVals[4 * k + 3]! <<< 24)
          wLits := wLits.push (Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit 32) (Lean.mkNatLit wNat))
        return (n, buildNttWTreeExprV wLits)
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
      let chkPrf := Lean.mkAppN (Lean.mkConst ``fastCheckNttWTreeV_sound)
        #[tConst, bytesExpr, Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true)]
      Lean.addDecl (.thmDecl { name := cNm, levelParams := [], type := chkTy, value := chkPrf })
      Lean.enableRealizationsForConst cNm
      let lenExpr := Lean.mkApp2 (Lean.mkConst ``List.length [Lean.Level.zero])
        (Lean.mkApp (Lean.mkConst ``BitVec) (Lean.mkNatLit 8)) bytesExpr
      let lenSymmTy := Lean.mkApp3 (Lean.mkConst ``Eq [Lean.Level.one]) (Lean.mkConst ``Nat) (Lean.mkNatLit n) lenExpr
      let hLenFwd := Lean.mkAppN (Lean.mkConst ``fast_len_eq_v)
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

private meta def regToExprV : Arm64.Reg → Lean.Expr
  | .gpr r => Lean.mkApp (Lean.mkConst ``Arm64.Reg.gpr) (Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit 5) (Lean.mkNatLit r.toNat))
  | .sp => Lean.mkConst ``Arm64.Reg.sp
  | .xzr => Lean.mkConst ``Arm64.Reg.xzr

private meta def instrToExprV? (inst : Arm64.Instr) : Option Lean.Expr :=
  let bE := fun (b : Bool) => if b then Lean.mkConst ``Bool.true else Lean.mkConst ``Bool.false
  let bv := fun (w n : Nat) => Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit w) (Lean.mkNatLit n)
  let am := fun (base : Arm64.Reg) (imm : BitVec 64) => Lean.mkApp2 (Lean.mkConst ``Arm64.AddrMode.Offset) (regToExprV base) (bv 64 imm.toNat)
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
    some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.moveWide) #[Lean.mkConst ``Arm64.RegWidth.W32, Lean.mkConst ``Arm64.MoveWideOp.MOVZ, regToExprV rd, bv 16 imm16.toNat, Lean.mkNatLit hw])
  | .logicalShift .W64 .ORR rd rn rm .LSL amt =>
    some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.logicalShift) #[Lean.mkConst ``Arm64.RegWidth.W64, Lean.mkConst ``Arm64.LogicalOp.ORR, regToExprV rd, regToExprV rn, regToExprV rm, Lean.mkConst ``Arm64.ShiftType.LSL, Lean.mkNatLit amt])
  | .addSubImm .W64 .ADD rd rn imm12 sh =>
    some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.addSubImm) #[Lean.mkConst ``Arm64.RegWidth.W64, Lean.mkConst ``Arm64.AddSubOp.ADD, regToExprV rd, regToExprV rn, bv 12 imm12.toNat, bE sh])
  | .addSubImm .W64 .SUBS .xzr rn imm12 sh =>
    some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.addSubImm) #[Lean.mkConst ``Arm64.RegWidth.W64, Lean.mkConst ``Arm64.AddSubOp.SUBS, Lean.mkConst ``Arm64.Reg.xzr, regToExprV rn, bv 12 imm12.toNat, bE sh])
  | .addSubShift .W64 .ADD rd rn rm .LSL amt =>
    some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.addSubShift) #[Lean.mkConst ``Arm64.RegWidth.W64, Lean.mkConst ``Arm64.AddSubOp.ADD, regToExprV rd, regToExprV rn, regToExprV rm, Lean.mkConst ``Arm64.ShiftType.LSL, Lean.mkNatLit amt])
  | _ => none

private meta def buildCachedFastNttV? (mvarId : Lean.MVarId) :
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
    let wordLits := extractWordsFromNttTreeV ti.value
    let cb : Ntt768Step.CachedAtomFacts := {
      atomExpr := atomExpr, bytesExpr := bytesExpr, atomLen := wordLits.size * 4,
      hAtomLenSymm := Lean.mkConst lNm, hAlignAtom := Lean.mkConst aNm,
      wordTree? := some (Lean.mkConst tNm, Lean.mkConst cNm, wordLits)
    }
    let mut decoded : Array (Option (Arm64.Instr × Lean.Expr × Lean.Expr)) := Array.mkEmpty wordLits.size
    for wLit in wordLits do
      let some wBv ← AtomSep.SymExecImpl.evalClosedBitVecNat? 32 wLit | return none
      match Arm64.decode wBv >>= fun i => (instrToExprV? i).map (i, ·) with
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

private meta def rewriteDecodeFastCoreV? (e : Lean.Expr) : Lean.MetaM (Option Lean.Expr) := do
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

private meta partial def rewriteInvNttProofV (e : Lean.Expr) :
    Lean.MonadCacheT Lean.ExprStructEq Lean.Expr Lean.MetaM Lean.Expr :=
  Lean.checkCache (⟨e⟩ : Lean.ExprStructEq) fun _ => do
    if let some prf ← rewriteDecodeFastCoreV? e then return prf
    if e.isAppOfArity ``of_decide_eq_true 3 then
      let p := (e.getArg! 0).cleanupAnnotations
      if p.isAppOfArity ``LE.le 4 && (p.getArg! 0).cleanupAnnotations.isConstOf ``Nat then
        let a := p.getArg! 2; let b := p.getArg! 3
        if !a.hasLooseBVars && !b.hasLooseBVars then
          return Lean.mkApp3 (Lean.mkConst ``Nat.le_of_ble_eq_true) a b
            (Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true))
    match e with
    | .app f a => return e.updateApp! (← rewriteInvNttProofV f) (← rewriteInvNttProofV a)
    | .lam _ t b _ => return e.updateLambdaE! t (← rewriteInvNttProofV b)
    | .letE _ t v b _ => return e.updateLetE! t (← rewriteInvNttProofV v) (← rewriteInvNttProofV b)
    | .mdata _ b => return e.updateMData! (← rewriteInvNttProofV b)
    | _ => return e

private meta def atStopOffV (goal : Lean.MVarId) (stopOff : Nat) : Lean.MetaM Bool :=
  goal.withContext do
    let gTy := (← Lean.instantiateMVars (← goal.getType)).cleanupAnnotations
    if gTy.isAppOfArity ``AtomSep.Reaches 4 then
      if let some (_, _, curOff, _) ← AtomSep.SymExecImpl.parseAtomPc? (gTy.getArg! 1) then
        return curOff == stopOff
    return false

private meta def latchFpsrV (mvarId0 : Lean.MVarId) : Lean.MetaM Lean.MVarId := do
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

local syntax (name := fastInvNttVSyn) "fast_invntt_steps_v" " to " num : tactic

@[local tactic fastInvNttVSyn]
private meta def elabFastInvNttV : Lean.Elab.Tactic.Tactic
  | `(tactic| fast_invntt_steps_v to $offStx:num) => Lean.Elab.Tactic.withMainContext do
    let stopOff := offStx.getNat
    let g0 ← Lean.Elab.Tactic.getMainGoal
    let gOut ← AtomSep.SymExecImpl.withStepperRecDepth <| AtomSep.SymExecImpl.withDeepSliceMode do
      let mut curGoal ← AtomSep.SymExecImpl.normGoalRegsInPlace g0 (etaBareFVar := false)
      let dCache ← IO.mkRef ({} : Lean.ExprMap Lean.Expr)
      let some c ← buildCachedFastNttV? curGoal
        | throwError "fast_invntt_steps_v: missing cached FastNttAtomFacts"
      let (packedGoal, _) ← Ntt768Step.packBalGoalRest? curGoal
      curGoal := packedGoal
      let bv64Ty := AtomSep.SymExecImpl.bv64Type
      for _ in [0 : 64] do
        if (← atStopOffV curGoal stopOff) then break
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
            if (← atStopOffV subGoal stopOff) then hit := true; break
            subGoal ← AutoFastNttStepper.stepDirectFast dCache subGoal c
            steps := steps + 1
            if steps % 8 == 0 then subGoal ← Encaps1InvNtt37Step.foldGoalInvNtt subGoal
          subGoal ← Encaps1InvNtt37Step.foldGoalInvNtt subGoal
          if (← atStopOffV subGoal stopOff) then hit := true
          let (pcEnd, PEnd) ← subGoal.withContext do
            let endTy := (← Lean.instantiateMVars (← subGoal.getType)).cleanupAnnotations
            let (pcE, pE) := (endTy.getArg! 1, endTy.getArg! 2)
            unless (← Lean.Meta.isDefEq mPcNext pcE) && (← Lean.Meta.isDefEq mPNext pE) do
              throwError "fast_invntt_steps_v: chunk unify failed"
            subGoal.assign (Lean.mkApp3 (Lean.mkConst ``AtomSep.Reaches.refl) onExit pcE pE)
            Pure.pure (← Lean.instantiateMVars pcE, ← Lean.instantiateMVars pE)
          let chunkPrfRaw ← Lean.instantiateMVars mChunk
          let chunkPrf ← (rewriteInvNttProofV chunkPrfRaw).run
          let chunkTy ← Lean.instantiateMVars rawChunkTy
          let mNext ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (Lean.mkApp4 (Lean.mkConst ``AtomSep.Reaches) onExit pcEnd PEnd post)
          let cutBody := Lean.mkAppN (Lean.mkConst ``AtomSep.Reaches.cut_at) #[onExit, pc0, pcEnd, P0, PEnd, post, .bvar 0, mNext]
          curGoal.assign (Lean.mkApp (Lean.Expr.lam `_hChunk chunkTy cutBody .default) chunkPrf)
          Pure.pure (← latchFpsrV mNext.mvarId!, steps, hit)
        curGoal ← Encaps1InvNtt37Step.foldGoalInvNtt nextGoal
        if reachedStop || stepsDone < 48 then break
      curGoal ← Ntt768Step.unpackBalGoalRest? curGoal
      Pure.pure curGoal
    Lean.Elab.Tactic.replaceMainGoal [gOut]
  | _ => Lean.Elab.throwUnsupportedSyntax

private theorem v37_norel_win :
    decapsulateNeonAtom.relocs.all (fun r => decide (r.offset < 0xc298 ∨ 0xdaf8 ≤ r.offset)) = true := by
  decide

private theorem v37_norel {start len : Nat}
    (hge : 0xc298 ≤ start := by decide) (hle : start + len ≤ 0xdaf8 := by decide) :
    decapsulateNeonAtom.relocs.all (fun r => decide (r.offset < start ∨ start + len ≤ r.offset)) = true := by
  have hwin := List.all_eq_true.mp v37_norel_win
  rw [List.all_eq_true]
  intro r hr
  have h := of_decide_eq_true (hwin r hr)
  exact decide_eq_true (by omega)

private def vPre1ABytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xc17c 0x14
private def vRelocC190Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xc190 0x08
private def vRelocC190Relocs : List RelocSite :=
  slice_atom_relocs% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xc190 0x08
private def vPre1BBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xc198 0x10
private def vInterABytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xc218 0x1c
private def vRelocC234Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xc234 0x08
private def vRelocC234Relocs : List RelocSite :=
  slice_atom_relocs% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xc234 0x08
private def vInterBBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xc23c 0x04
set_option maxRecDepth 8192 in
private def v37s0 : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xc298 0x30c
set_option maxRecDepth 8192 in
private def v37s1 : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xc5a4 0x30c
set_option maxRecDepth 8192 in
private def v37s2 : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xc8b0 0x30c
set_option maxRecDepth 8192 in
private def v37s3 : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xcbbc 0x30c
set_option maxRecDepth 8192 in
private def v37s4 : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xcec8 0x30c
set_option maxRecDepth 8192 in
private def v37s5 : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xd1d4 0x30c
set_option maxRecDepth 8192 in
private def v37s6 : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xd4e0 0x30c
set_option maxRecDepth 8192 in
private def v37s7 : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xd7ec 0x30c

private def v37s0Atom : CodeAtom := subAtom 8300 v37s0
private def v37s1Atom : CodeAtom := subAtom 8301 v37s1
private def v37s2Atom : CodeAtom := subAtom 8302 v37s2
private def v37s3Atom : CodeAtom := subAtom 8303 v37s3
private def v37s4Atom : CodeAtom := subAtom 8304 v37s4
private def v37s5Atom : CodeAtom := subAtom 8305 v37s5
private def v37s6Atom : CodeAtom := subAtom 8306 v37s6
private def v37s7Atom : CodeAtom := subAtom 8307 v37s7
set_option maxRecDepth 8192 in #derive_ntt_cached_v v37s0Atom
set_option maxRecDepth 8192 in #derive_ntt_cached_v v37s1Atom
set_option maxRecDepth 8192 in #derive_ntt_cached_v v37s2Atom
set_option maxRecDepth 8192 in #derive_ntt_cached_v v37s3Atom
set_option maxRecDepth 8192 in #derive_ntt_cached_v v37s4Atom
set_option maxRecDepth 8192 in #derive_ntt_cached_v v37s5Atom
set_option maxRecDepth 8192 in #derive_ntt_cached_v v37s6Atom
set_option maxRecDepth 8192 in #derive_ntt_cached_v v37s7Atom

set_option maxRecDepth 16384 in
private theorem v_all_slices : SlicesMatchV decapsulateNeonAtom.bytes
    [(0xc17c, vPre1ABytes), (0xc190, vRelocC190Bytes), (0xc198, vPre1BBytes),
     (0xc218, vInterABytes), (0xc234, vRelocC234Bytes), (0xc23c, vInterBBytes),
     (0xc298, v37s0), (0xc5a4, v37s1), (0xc8b0, v37s2), (0xcbbc, v37s3),
     (0xcec8, v37s4), (0xd1d4, v37s5), (0xd4e0, v37s6), (0xd7ec, v37s7)] :=
  checkSlicesV_sound decapsulateNeonAtom.bytes 0 _ rfl

private theorem vPre1A_sub {pl0 : LinkPlacement} :
    CodeAtomLoaded decapsulateNeonAtom pl0 ⊢
      CodeAtomLoaded (subAtom 306 vPre1ABytes) (shiftPl pl0 (pl0.atomAddr decapsulateNeonAtom.id + 0xc17c#64)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x14) (slice_eq_of_len_v v_all_slices.1) (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide)
private theorem vPre1B_sub {pl0 : LinkPlacement} :
    CodeAtomLoaded decapsulateNeonAtom pl0 ⊢
      CodeAtomLoaded (subAtom 307 vPre1BBytes) (shiftPl pl0 (pl0.atomAddr decapsulateNeonAtom.id + 0xc198#64)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x10) (slice_eq_of_len_v v_all_slices.2.2.1) (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide)
private theorem vInterA_sub {pl0 : LinkPlacement} :
    CodeAtomLoaded decapsulateNeonAtom pl0 ⊢
      CodeAtomLoaded (subAtom 308 vInterABytes) (shiftPl pl0 (pl0.atomAddr decapsulateNeonAtom.id + 0xc218#64)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x1c) (slice_eq_of_len_v v_all_slices.2.2.2.1) (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide)
private theorem vInterB_sub {pl0 : LinkPlacement} :
    CodeAtomLoaded decapsulateNeonAtom pl0 ⊢
      CodeAtomLoaded (subAtom 321 vInterBBytes) (shiftPl pl0 (pl0.atomAddr decapsulateNeonAtom.id + 0xc23c#64)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x04) (slice_eq_of_len_v v_all_slices.2.2.2.2.2.1) (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide)

private theorem vRelocC190_sub {pl0 : LinkPlacement} :
    CodeAtomLoaded decapsulateNeonAtom pl0 ⊢
      CodeAtomLoaded (subAtomRel 670 vRelocC190Bytes vRelocC190Relocs)
        (shiftPlSub pl0 (subRelId 670) decapsulateNeonAtom.id 0xc190) :=
  codeAtomLoaded_subslice (idx := 670) (start := 0xc190) (len := 0x08)
    (slice_eq_of_len_v v_all_slices.2.1) rfl (by decide) (by decide) (by decide)
    (by rw [decapsulateNeonAtom_len]; omega) (by decide) (by decide) (by decide) (by decide)

private theorem vRelocC234_sub {pl0 : LinkPlacement} :
    CodeAtomLoaded decapsulateNeonAtom pl0 ⊢
      CodeAtomLoaded (subAtomRel 671 vRelocC234Bytes vRelocC234Relocs)
        (shiftPlSub pl0 (subRelId 671) decapsulateNeonAtom.id 0xc234) :=
  codeAtomLoaded_subslice (idx := 671) (start := 0xc234) (len := 0x08)
    (slice_eq_of_len_v v_all_slices.2.2.2.2.1) rfl (by decide) (by decide) (by decide)
    (by rw [decapsulateNeonAtom_len]; omega) (by decide) (by decide) (by decide) (by decide)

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

set_option maxHeartbeats 400000 in
set_option maxRecDepth 262144 in
private theorem step_reloc_c190 {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (hpl : Decaps768Placement pl0) (rb : MachineRegs) {R : SepProp} {post : BitVec 64 → SepProp}
    (hNext : Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0xc198#64)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗
        regsOwn { rb with x9 := pl0.atomAddr zetasAtom.id + 248#64 } ∗ R) post) :
    Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0xc190#64)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗ regsOwn rb ∗ R) post := by
  refine with_subRel_h (idx := 670) (start := 0xc190) (len := 0x08) (endOff := 0xc198)
    vRelocC190_sub rfl fun exitSub => ?_
  have hz_eq : (shiftPlSub pl0 (subRelId 670) decapsulateNeonAtom.id 0xc190).atomAddr zetasAtom.id =
      pl0.atomAddr zetasAtom.id := rfl
  have hzBnd : ((shiftPlSub pl0 (subRelId 670) decapsulateNeonAtom.id 0xc190).atomAddr zetasAtom.id).toNat + 256 ≤ 2 ^ 64 := by
    rw [hz_eq]; exact hpl.zetas_bound
  ntt768_chunk_steps (chunk := 4, latch := false) to 0x08
  rw [resolve_atom_248]
  have hz_id : (shiftPlSub pl0 (subRelId 670) decapsulateNeonAtom.id 0xc190).atomAddr
      LibsignalBinary.Generated.Crypto.lanon_20fd3809e27370e8d94213001821c248_0AtomId =
      pl0.atomAddr zetasAtom.id := rfl
  rw [hz_id]
  refine exitSub _ (regsOwn { rb with x9 := pl0.atomAddr zetasAtom.id + 248#64 } ∗ R) (by sep_perm) ?_
  exact Reaches.mono_pre (by sep_perm) hNext

set_option maxHeartbeats 400000 in
set_option maxRecDepth 262144 in
private theorem step_reloc_c234 {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (hpl : Decaps768Placement pl0) (rb : MachineRegs) {R : SepProp} {post : BitVec 64 → SepProp}
    (hNext : Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0xc23c#64)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗
        regsOwn { rb with x9 := pl0.atomAddr zetasAtom.id + 124#64 } ∗ R) post) :
    Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0xc234#64)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗ regsOwn rb ∗ R) post := by
  refine with_subRel_h (idx := 671) (start := 0xc234) (len := 0x08) (endOff := 0xc23c)
    vRelocC234_sub rfl fun exitSub => ?_
  have hz_eq : (shiftPlSub pl0 (subRelId 671) decapsulateNeonAtom.id 0xc234).atomAddr zetasAtom.id =
      pl0.atomAddr zetasAtom.id := rfl
  have hzBnd : ((shiftPlSub pl0 (subRelId 671) decapsulateNeonAtom.id 0xc234).atomAddr zetasAtom.id).toNat + 256 ≤ 2 ^ 64 := by
    rw [hz_eq]; exact hpl.zetas_bound
  ntt768_chunk_steps (chunk := 4, latch := false) to 0x08
  rw [resolve_atom_124]
  have hz_id : (shiftPlSub pl0 (subRelId 671) decapsulateNeonAtom.id 0xc234).atomAddr
      LibsignalBinary.Generated.Crypto.lanon_20fd3809e27370e8d94213001821c248_0AtomId =
      pl0.atomAddr zetasAtom.id := rfl
  rw [hz_id]
  refine exitSub _ (regsOwn { rb with x9 := pl0.atomAddr zetasAtom.id + 124#64 } ∗ R) (by sep_perm) ?_
  exact Reaches.mono_pre (by sep_perm) hNext

private theorem step_pre_stage1_v {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (hpl : Decaps768Placement pl0) (rb0 : MachineRegs) {sp : BitVec 64} {dqA0 : Dfrac}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hrbSp : rb0.sp = sp) (hsp : sp.toNat % 16 = 0)
    (hNext : Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0xc1a8#64)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗
        regsOwn (stage1Regs rb0 rb0 sp 0#64 (pl0.atomAddr zetasAtom.id + 248#64)) ∗
        ptsTo (sp + 0xa0#64) dqA0 libcrux_ml_kem_cst16_off3f0Atom.bytes ∗ R) post) :
    Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0xc17c#64)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗ regsOwn rb0 ∗
        ptsTo (sp + 0xa0#64) dqA0 libcrux_ml_kem_cst16_off3f0Atom.bytes ∗ R) post := by
  subst hrbSp
  have hb3f0 : libcrux_ml_kem_cst16_off3f0Atom.bytes = leBytes128 stage1Mask16 := rfl
  rw [hb3f0]
  refine with_subAtom_h (len := 0x14) (endOff := 0xc190) vPre1A_sub rfl fun plSub exitSub => ?_
  ntt768_chunk_steps (chunk := 8, latch := false) to 0x14
  refine exitSub _ _ (by sep_cancel; exact Entails.refl _) ?_
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _) (step_reloc_c190 hpl _ ?_)
  refine with_subAtom_h (len := 0x10) (endOff := 0xc1a8) vPre1B_sub rfl fun plSub exitSub => ?_
  ntt768_chunk_steps (chunk := 8, latch := false) to 0x10
  refine exitSub _ _ (by sep_cancel; exact Entails.refl _) ?_
  rw [← hb3f0]
  refine align_regs (by sep_cancel; exact Entails.refl _) ?_ (by sep_cancel) hNext
  unfold stage1Regs
  have h10 : Add.add (rb0.sp + 0x5000#64) 0x160#64 = rb0.sp + 0x5160#64 := by
    change (rb0.sp + 0x5000#64) + 0x160#64 = _; rw [BitVec.add_assoc]; rfl
  rw [h10]; rfl

private theorem step_inter_stage_v {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (hpl : Decaps768Placement pl0) (rb0 rbS1 : MachineRegs) {sp : BitVec 64} {dq90 : Dfrac}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hNext : ∀ rbS1' : MachineRegs,
      Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0xc240#64)
        (CodeAtomLoaded decapsulateNeonAtom pl0 ∗
          regsOwn (stage2Regs
            { rb0 with x11 := 20159#64, x12 := 62209#64, x13 := 3329#64, x14 := rbS1.x14 }
            rbS1' sp 0#64 (pl0.atomAddr zetasAtom.id + 124#64)) ∗
          ptsTo (sp + 0x90#64) dq90 libcrux_ml_kem_cst16_off400Atom.bytes ∗ R) post) :
    Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0xc218#64)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗
        regsOwn (stage1Regs rb0 rbS1 sp 0x200#64 (pl0.atomAddr zetasAtom.id + 120#64)) ∗
        ptsTo (sp + 0x90#64) dq90 libcrux_ml_kem_cst16_off400Atom.bytes ∗ R) post := by
  have hb400 : libcrux_ml_kem_cst16_off400Atom.bytes = leBytes128 stage2Mask7 := rfl
  rw [hb400]; unfold stage1Regs
  refine with_subAtom_h (len := 0x1c) (endOff := 0xc234) vInterA_sub rfl fun plSub exitSub => ?_
  ntt768_chunk_steps (chunk := 8, latch := false) to 0x1c
  refine exitSub _ _ (by sep_cancel; exact Entails.refl _) ?_
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _) (step_reloc_c234 hpl _ ?_)
  refine with_subAtom_h (len := 0x04) (endOff := 0xc240) vInterB_sub rfl fun plSub exitSub => ?_
  ntt768_chunk_steps (chunk := 8, latch := false) to 0x04
  refine exitSub _ _ (by sep_cancel; exact Entails.refl _) ?_
  rw [← hb400]
  refine align_regs (by sep_cancel; exact Entails.refl _) ?_ (by sep_cancel)
    (hNext { rbS1 with x11 := 20159#64, simd := { rbS1.simd with
      v0 := dup8x16 62209#16, v1 := dup8x16 3329#16, v7 := stage2Mask7, v16 := stage1Mask16 } })
  unfold stage2Regs
  have h10 : Add.add (sp + 0x5000#64) 0x160#64 = sp + 0x5160#64 := by
    change (sp + 0x5000#64) + 0x160#64 = _; rw [BitVec.add_assoc]; rfl
  rw [h10]; rfl

private theorem sub_pc_adv_named (atom sub : CodeAtom) (pl : LinkPlacement) (s len e : BitVec 64)
    (h : s + len = e) :
    (shiftPl pl (pl.atomAddr atom.id + s)).atomAddr sub.id + len = pl.atomAddr atom.id + e := by
  change (pl.atomAddr atom.id + s) + len = _; rw [BitVec.add_assoc, h]

private theorem cal_v37s0 (pl : LinkPlacement) : CodeAtomLoaded decapsulateNeonAtom pl ⊢ CodeAtomLoaded v37s0Atom (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0xc298#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 8300) (start := 0xc298) (len := 0x30c) (slice_eq_of_len_v v_all_slices.2.2.2.2.2.2.1) (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) v37_norel
private theorem cal_v37s1 (pl : LinkPlacement) : CodeAtomLoaded decapsulateNeonAtom pl ⊢ CodeAtomLoaded v37s1Atom (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0xc5a4#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 8301) (start := 0xc5a4) (len := 0x30c) (slice_eq_of_len_v v_all_slices.2.2.2.2.2.2.2.1) (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) v37_norel
private theorem cal_v37s2 (pl : LinkPlacement) : CodeAtomLoaded decapsulateNeonAtom pl ⊢ CodeAtomLoaded v37s2Atom (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0xc8b0#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 8302) (start := 0xc8b0) (len := 0x30c) (slice_eq_of_len_v v_all_slices.2.2.2.2.2.2.2.2.1) (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) v37_norel
private theorem cal_v37s3 (pl : LinkPlacement) : CodeAtomLoaded decapsulateNeonAtom pl ⊢ CodeAtomLoaded v37s3Atom (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0xcbbc#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 8303) (start := 0xcbbc) (len := 0x30c) (slice_eq_of_len_v v_all_slices.2.2.2.2.2.2.2.2.2.1) (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) v37_norel
private theorem cal_v37s4 (pl : LinkPlacement) : CodeAtomLoaded decapsulateNeonAtom pl ⊢ CodeAtomLoaded v37s4Atom (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0xcec8#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 8304) (start := 0xcec8) (len := 0x30c) (slice_eq_of_len_v v_all_slices.2.2.2.2.2.2.2.2.2.2.1) (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) v37_norel
private theorem cal_v37s5 (pl : LinkPlacement) : CodeAtomLoaded decapsulateNeonAtom pl ⊢ CodeAtomLoaded v37s5Atom (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0xd1d4#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 8305) (start := 0xd1d4) (len := 0x30c) (slice_eq_of_len_v v_all_slices.2.2.2.2.2.2.2.2.2.2.2.1) (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) v37_norel
private theorem cal_v37s6 (pl : LinkPlacement) : CodeAtomLoaded decapsulateNeonAtom pl ⊢ CodeAtomLoaded v37s6Atom (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0xd4e0#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 8306) (start := 0xd4e0) (len := 0x30c) (slice_eq_of_len_v v_all_slices.2.2.2.2.2.2.2.2.2.2.2.2.1) (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) v37_norel
private theorem cal_v37s7 (pl : LinkPlacement) : CodeAtomLoaded decapsulateNeonAtom pl ⊢ CodeAtomLoaded v37s7Atom (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0xd7ec#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 8307) (start := 0xd7ec) (len := 0x30c) (slice_eq_of_len_v v_all_slices.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) v37_norel

set_option maxHeartbeats 600000 in
set_option maxRecDepth 262144 in
private theorem step_v37 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} {rb : MachineRegs} {p0 p2 : Poly16} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hsp_al : sp.toNat % 16 = 0)
    (hx10 : rb.x10 = sp + 0x5160#64) (hx12 : rb.x12 = 62209#64) (hx13 : rb.x13 = 3329#64)
    (hv0 : rb.simd.v0 = dup8x16 62209#16) (hv1 : rb.simd.v1 = dup8x16 3329#16)
    (hp0 : p0.size = 256)
    (hp2 : p2 = (neonInvNttStage16 4 63 false (neonInvNttStage16 2 127 true p0).1).1)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0xdaf8#64)
        (CodeAtomLoaded decapsulateNeonAtom pl ∗
          regsOwn { rb with
            sp := sp, x0 := sp + 0x5e00#64, x1 := sp + 0x5160#64, x2 := 0x200#64,
            x8 := 64778#64, x9 := 573#64, x10 := sp + 0x5160#64,
            x12 := 62209#64, x13 := 3329#64, x19 := sp + 0x5e00#64,
            fpsr := rbS'.fpsr, simd := rbS'.simd } ∗
          ptsTo (sp + 0x8e0#64) .full (leBytes128 (dup8x16 20159#16)) ∗
          ptsToUninit (sp + 0x8f0#64) 64 ∗
          ptsTo (sp + 0x930#64) .full (leBytes128 (dup8x16 3329#16)) ∗
          ptsToUninit (sp + 0x940#64) 16 ∗
          ptsTo (sp + 0x5160#64) .full (poly16ToBytes (neonInvNttMontgomery16 p0)) ∗ R) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0xc298#64)
      (CodeAtomLoaded decapsulateNeonAtom pl ∗ regsOwn rb ∗
        invNttScratch7 sp ∗
        ptsTo (sp + 0x5160#64) .full (vec32ToBytes (PolyVec128 p2)) ∗ R) post := by
  unfold invNttScratch7
  refine Reaches.mono_pre (by sep_cancel; exact Entails.rfl : _ ⊢ scratchSlot (sp + 0x8e0#64) ∗ _) (unpack_scratchSlot fun s0 => ?_)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.rfl : _ ⊢ scratchSlot (sp + 0x8f0#64) ∗ _) (unpack_scratchSlot fun s1 => ?_)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.rfl : _ ⊢ scratchSlot (sp + 0x900#64) ∗ _) (unpack_scratchSlot fun s2 => ?_)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.rfl : _ ⊢ scratchSlot (sp + 0x910#64) ∗ _) (unpack_scratchSlot fun s3 => ?_)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.rfl : _ ⊢ scratchSlot (sp + 0x920#64) ∗ _) (unpack_scratchSlot fun s4 => ?_)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.rfl : _ ⊢ scratchSlot (sp + 0x930#64) ∗ _) (unpack_scratchSlot fun s5 => ?_)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.rfl : _ ⊢ scratchSlot (sp + 0x940#64) ∗ _) (unpack_scratchSlot fun s6 => ?_)
  refine Reaches.mono_pre (by sep_perm : _ ⊢ CodeAtomLoaded decapsulateNeonAtom pl ∗ regsOwn rb ∗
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
  dsimp only at hsp hx10 hx12 hx13 hv0 hv1 ⊢
  cases hsp.symm
  subst hx10 hx12 hx13 hv0 hv1
  apply with_sub_front (cal_v37s0 pl); conv => arg 2; rw [sub_pc_enter_gen decapsulateNeonAtom pl 8300 v37s0 0xc298#64]
  fast_invntt_steps_v to 0x30c
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_named decapsulateNeonAtom v37s0Atom pl 0xc298#64 0x30c#64 0xc5a4#64 rfl]
  apply with_sub_front (cal_v37s1 pl); conv => arg 2; rw [sub_pc_enter_gen decapsulateNeonAtom pl 8301 v37s1 0xc5a4#64]
  fast_invntt_steps_v to 0x30c
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_named decapsulateNeonAtom v37s1Atom pl 0xc5a4#64 0x30c#64 0xc8b0#64 rfl]
  apply with_sub_front (cal_v37s2 pl); conv => arg 2; rw [sub_pc_enter_gen decapsulateNeonAtom pl 8302 v37s2 0xc8b0#64]
  fast_invntt_steps_v to 0x30c
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_named decapsulateNeonAtom v37s2Atom pl 0xc8b0#64 0x30c#64 0xcbbc#64 rfl]
  apply with_sub_front (cal_v37s3 pl); conv => arg 2; rw [sub_pc_enter_gen decapsulateNeonAtom pl 8303 v37s3 0xcbbc#64]
  fast_invntt_steps_v to 0x30c
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_named decapsulateNeonAtom v37s3Atom pl 0xcbbc#64 0x30c#64 0xcec8#64 rfl]
  apply with_sub_front (cal_v37s4 pl); conv => arg 2; rw [sub_pc_enter_gen decapsulateNeonAtom pl 8304 v37s4 0xcec8#64]
  fast_invntt_steps_v to 0x30c
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_named decapsulateNeonAtom v37s4Atom pl 0xcec8#64 0x30c#64 0xd1d4#64 rfl]
  apply with_sub_front (cal_v37s5 pl); conv => arg 2; rw [sub_pc_enter_gen decapsulateNeonAtom pl 8305 v37s5 0xd1d4#64]
  fast_invntt_steps_v to 0x30c
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_named decapsulateNeonAtom v37s5Atom pl 0xd1d4#64 0x30c#64 0xd4e0#64 rfl]
  apply with_sub_front (cal_v37s6 pl); conv => arg 2; rw [sub_pc_enter_gen decapsulateNeonAtom pl 8306 v37s6 0xd4e0#64]
  fast_invntt_steps_v to 0x30c
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_named decapsulateNeonAtom v37s6Atom pl 0xd4e0#64 0x30c#64 0xd7ec#64 rfl]
  apply with_sub_front (cal_v37s7 pl); conv => arg 2; rw [sub_pc_enter_gen decapsulateNeonAtom pl 8307 v37s7 0xd7ec#64]
  fast_invntt_steps_v to 0x30c
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_named decapsulateNeonAtom v37s7Atom pl 0xd7ec#64 0x30c#64 0xdaf8#64 rfl]
  apply bind_regs2; intro rb' hrb'
  sponge_free_range sp 0x8f0 0x930
  sponge_free_range sp 0x940 0x950
  have ha1 : (sp + 0x5000#64) + 0xe00#64 = sp + 0x5e00#64 := by rw [BitVec.add_assoc]; rfl
  have ha2 : (sp + 0x5000#64) + 0x160#64 = sp + 0x5160#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha1, ha2] at hrb'
  have hc := hNext rb'
  subst hrb'
  dsimp only at hc
  rw [← stOut_5160_eq_ptsTo_poly16 sp hp0 hp2] at hc
  dsimp only [natVecSlots5160, Nat.reduceMul, Nat.reduceAdd, Nat.add_zero] at hc
  simp only [AtomSep.sepConj_assoc, AtomSep.sepConj_emp] at hc
  exact Reaches.mono_pre (by invntt_frame) hc

set_option maxHeartbeats 400000 in
set_option maxRecDepth 262144 in
/-- Full `InvNTT(v')` hardware contract (`+0xc17c` -> `+0xdaf8`) on `Poly16`. -/
theorem step_invNtt_v {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Decaps768Placement pl) (rb0 : MachineRegs) {sp : BitVec 64} {dq90 dqA0 : Dfrac}
    (p0 : Poly16) {R : SepProp} {post : BitVec 64 → SepProp}
    (hrbSp : rb0.sp = sp) (hsp : sp.toNat % 16 = 0) (hp0 : p0.size = 256)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0xdaf8#64)
        (Decaps768LoadedCtx pl ∗
          regsOwn (invNttVExitRegs rb0 rbS' sp) ∗
          ptsTo (sp + 0x90#64) dq90 libcrux_ml_kem_cst16_off400Atom.bytes ∗
          ptsTo (sp + 0xa0#64) dqA0 libcrux_ml_kem_cst16_off3f0Atom.bytes ∗
          ptsTo (sp + 0x8e0#64) .full (leBytes128 (dup8x16 20159#16)) ∗
          ptsToUninit (sp + 0x8f0#64) 64 ∗
          ptsTo (sp + 0x930#64) .full (leBytes128 (dup8x16 3329#16)) ∗
          ptsToUninit (sp + 0x940#64) 16 ∗
          ptsTo (sp + 0x5160#64) .full (poly16ToBytes (neonInvNttMontgomery16 p0)) ∗ R) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0xc17c#64)
      (Decaps768LoadedCtx pl ∗
        regsOwn rb0 ∗
        ptsTo (sp + 0x90#64) dq90 libcrux_ml_kem_cst16_off400Atom.bytes ∗
        ptsTo (sp + 0xa0#64) dqA0 libcrux_ml_kem_cst16_off3f0Atom.bytes ∗
        invNttScratch7 sp ∗
        ptsTo (sp + 0x5160#64) .full (poly16ToBytes p0) ∗ R) post := by
  refine reaches_with_subCtx
    (subCtx := CodeAtomLoaded decapsulateNeonAtom pl ∗ RODataAtomLoaded zetasAtom pl)
    (by unfold Decaps768LoadedCtx Decaps768RodataCtx; sep_cancel) ?_
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _) (step_pre_stage1_v hpl rb0 hrbSp hsp ?_)
  have hp0Bytes : poly16ToBytes p0 = vec32ToBytes (PolyVec128 p0) := rfl
  rw [hp0Bytes]
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_stage1_v rb0 rb0 (PolyVec128 p0) fun rbS1 => ?_)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_inter_stage_v hpl rb0 rbS1 hsp fun rbS1' => ?_)
  let rbBase2 : MachineRegs :=
    { rb0 with x11 := 20159#64, x12 := 62209#64, x13 := 3329#64, x14 := rbS1.x14 }
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_stage2_v rbBase2 rbS1' (hwStage1Vecs (PolyVec128 p0)) fun rbS2 => ?_)
  have hv2_eq : hwStage2Vecs (hwStage1Vecs (PolyVec128 p0)) =
      PolyVec128 (neonInvNttStage16 4 63 false (neonInvNttStage16 2 127 true p0).1).1 :=
    hwStage2_eq_polyVec128 hp0 (fun _ hc => hwStage1Vecs_pair hc _) (fun _ hc => hwStage2Vecs_pair hc _)
  rw [hv2_eq]
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_v37 (sp := sp) rfl hsp rfl rfl rfl rfl rfl hp0 rfl fun rbS' => ?_)
  dsimp only [stage2Regs, rbBase2]
  exact Reaches.mono_pre (by sep_cancel) (hNext { rbS' with x11 := rbS2.x11, x14 := rbS1.x14, pstate := rbS2.pstate })

end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttV
