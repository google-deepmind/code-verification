/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Prologue -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Prologue -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step
import LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper
import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopDefs
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Keccak
meta import Lean
meta import ProofLib
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper
meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Keccak

/-!
# `SampleNTT` Row Sponge Loops `E1#0..E1#5` (`Encaps1SampleSponge`)

Proves the per-row 6-permutation `SHAKE-128` sponge block (`+0x0504 .. +0x1be8`) of
`encapsulate1SerializedAtom` (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 262144

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleSponge

private theorem e1sp_fast_word32_eq {xs : List (BitVec 8)} {off : Nat} {w : BitVec 32}
    (h : AtomSep.ObjLink.headWord4 (AtomSep.Process.fastDropBytes off xs) = w) :
    AsmCore.word32OfBytesLE xs off = w := by
  rw [← AtomSep.ObjLink.headWord4_drop, ← AtomSep.Process.fastDropBytes_eq_drop]; exact h

private theorem e1sp_fast_len_eq {xs : List (BitVec 8)} {n : Nat}
    (h : AtomSep.Process.fastLenBytes xs = n) :
    xs.length = n := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]; exact h

private theorem shift8_or_eq_add_sp (a b : Nat) (hb : b < 256) :
    a <<< 8 ||| b = a * 256 + b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, show a * 256 + b = 2 ^ 8 * a + b by omega,
      Nat.testBit_two_pow_mul_add a (show b < 2 ^ 8 by omega) i]
  by_cases hi : i < 8
  · have hge : ¬(i ≥ 8) := by omega
    simp [hi, hge]
  · have hge : i ≥ 8 := by omega
    have hb0 : b.testBit i = false := Nat.testBit_lt_two_pow (by
      have hpow : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hge; omega)
    simp [hi, hge, hb0]

private theorem fastWordEq_sp2 (b0 b1 b2 b3 : BitVec 8) (w : BitVec 32) :
    Nat.beq
      (Nat.add b0.toFin.val
        (Nat.mul 256 (Nat.add b1.toFin.val
          (Nat.mul 256 (Nat.add b2.toFin.val (Nat.mul 256 b3.toFin.val))))))
      w.toFin.val =
    ((b3 ++ b2 ++ b1 ++ b0) == w) := by
  have hval : (b3 ++ b2 ++ b1 ++ b0).toNat =
      b0.toFin.val + 256 * (b1.toFin.val + 256 * (b2.toFin.val + 256 * b3.toFin.val)) := by
    simp only [BitVec.toNat_append]
    rw [shift8_or_eq_add_sp _ _ b2.isLt, shift8_or_eq_add_sp _ _ b1.isLt, shift8_or_eq_add_sp _ _ b0.isLt]
    change _ = b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)); omega
  change Nat.beq _ w.toNat = ((b3 ++ b2 ++ b1 ++ b0) == w)
  have hbeq : ((b3 ++ b2 ++ b1 ++ b0) == w) = Nat.beq (b3 ++ b2 ++ b1 ++ b0).toNat w.toNat := by
    cases h : ((b3 ++ b2 ++ b1 ++ b0) == w)
    · symm; cases hb : Nat.beq (b3 ++ b2 ++ b1 ++ b0).toNat w.toNat
      · rfl
      · have heq := BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true hb); subst heq; simp at h
    · symm; rw [beq_iff_eq] at h; subst h; exact Nat.beq_refl _
  rw [hbeq, hval]; rfl

private inductive FastBytePhaseSp where
  | s0 | s1 (b0 : Nat) | s2 (b0 b1 : Nat) | s3 (b0 b1 b2 : Nat)

private noncomputable def fastNttLookupSp :
    LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree → Nat → Nat :=
  @LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree.rec (fun _ => Nat → Nat)
    (fun w _ => w.toFin.val)
    (fun _ _ ihE ihO idx =>
      @Bool.rec (fun _ => Nat) (ihO (Nat.div idx 2)) (ihE (Nat.div idx 2)) (Nat.beq (Nat.mod idx 2) 0))

private theorem fastNttLookupSp_eq :
    ∀ (t : LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree) (idx : Nat),
      fastNttLookupSp t idx = (t.lookup idx).toFin.val
  | .leaf _, _ => rfl
  | .node even odd, idx => by
    change @Bool.rec (fun _ => Nat) (fastNttLookupSp odd (Nat.div idx 2)) (fastNttLookupSp even (Nat.div idx 2))
      (Nat.beq (Nat.mod idx 2) 0) = _
    dsimp only [LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree.lookup]
    cases h : Nat.beq (Nat.mod idx 2) 0
    · have h' : (idx % 2 == 0) = false := h; rw [h']; exact fastNttLookupSp_eq odd (idx / 2)
    · have h' : (idx % 2 == 0) = true := h; rw [h']; exact fastNttLookupSp_eq even (idx / 2)

private noncomputable def fastCheckNttWTreeSp
    (t : LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree) :
    List (BitVec 8) → FastBytePhaseSp → Nat → Bool :=
  @List.rec (BitVec 8) (fun _ => FastBytePhaseSp → Nat → Bool)
    (fun _ _ => true)
    (fun b _ ih phase base =>
      @FastBytePhaseSp.rec (fun _ => Bool)
        (ih (.s1 b.toFin.val) base)
        (fun b0 => ih (.s2 b0 b.toFin.val) base)
        (fun b0 b1 => ih (.s3 b0 b1 b.toFin.val) base)
        (fun b0 b1 b2 =>
          @Bool.rec (fun _ => Bool) false (ih .s0 (Nat.succ base))
            (Nat.beq (Nat.add b0 (Nat.mul 256 (Nat.add b1 (Nat.mul 256 (Nat.add b2 (Nat.mul 256 b.toFin.val))))))
              (fastNttLookupSp t base)))
        phase)

private theorem fastCheckNttWTreeSp_eq
    (t : LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree) :
    ∀ (bs : List (BitVec 8)) (base : Nat),
      fastCheckNttWTreeSp t bs .s0 base =
        LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.checkWordTree bs base t
  | b0 :: b1 :: b2 :: b3 :: rest, base => by
    change @Bool.rec (fun _ => Bool) false (fastCheckNttWTreeSp t rest .s0 (Nat.succ base))
      (Nat.beq (Nat.add b0.toFin.val (Nat.mul 256 (Nat.add b1.toFin.val
        (Nat.mul 256 (Nat.add b2.toFin.val (Nat.mul 256 b3.toFin.val)))))) (fastNttLookupSp t base)) = _
    dsimp only [LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.checkWordTree]
    rw [fastNttLookupSp_eq, fastWordEq_sp2]
    cases ((b3 ++ b2 ++ b1 ++ b0) == t.lookup base)
    · rfl
    · simp only [Bool.true_and]; exact fastCheckNttWTreeSp_eq t rest (base + 1)
  | [], _ | [_], _ | [_, _], _ | [_, _, _], _ => rfl

private theorem fastCheckNttWTreeSp_sound
    {t : LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree} {bs : List (BitVec 8)}
    (h : fastCheckNttWTreeSp t bs .s0 0 = true) :
    LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.checkWordTree bs 0 t = true := by
  rw [← fastCheckNttWTreeSp_eq]; exact h

private meta partial def buildNttWTreeExprSp (words : Array Lean.Expr) : Lean.Expr :=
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
      (buildNttWTreeExprSp evens) (buildNttWTreeExprSp odds)

private meta partial def extractWordsFromNttTreeSp (t : Lean.Expr) : Array Lean.Expr :=
  let tc := t.cleanupAnnotations
  if tc.isAppOfArity ``LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree.leaf 1 then #[tc.getArg! 0]
  else if tc.isAppOfArity ``LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree.node 2 then
    let ev := extractWordsFromNttTreeSp (tc.getArg! 0)
    let od := extractWordsFromNttTreeSp (tc.getArg! 1)
    Id.run do
      let mut res : Array Lean.Expr := Array.mkEmpty (ev.size + od.size)
      for i in [0 : ev.size] do
        res := res.push ev[i]!
        if i < od.size then res := res.push od[i]!
      return res
  else #[]

private meta def regToExprSp : Arm64.Reg → Lean.Expr
  | .gpr r => Lean.mkApp (Lean.mkConst ``Arm64.Reg.gpr) (Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit 5) (Lean.mkNatLit r.toNat))
  | .sp => Lean.mkConst ``Arm64.Reg.sp
  | .xzr => Lean.mkConst ``Arm64.Reg.xzr

private meta def instrToExprSp? (inst : Arm64.Instr) : Option Lean.Expr :=
  let bE := fun (b : Bool) => if b then Lean.mkConst ``Bool.true else Lean.mkConst ``Bool.false
  let bv := fun (w n : Nat) => Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit w) (Lean.mkNatLit n)
  let am := fun (base : Arm64.Reg) (imm : BitVec 64) => Lean.mkApp2 (Lean.mkConst ``Arm64.AddrMode.Offset) (regToExprSp base) (bv 64 imm.toNat)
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
    some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.moveWide) #[Lean.mkConst ``Arm64.RegWidth.W32, Lean.mkConst ``Arm64.MoveWideOp.MOVZ, regToExprSp rd, bv 16 imm16.toNat, Lean.mkNatLit hw])
  | .logicalShift .W64 .ORR rd rn rm .LSL amt =>
    some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.logicalShift) #[Lean.mkConst ``Arm64.RegWidth.W64, Lean.mkConst ``Arm64.LogicalOp.ORR, regToExprSp rd, regToExprSp rn, regToExprSp rm, Lean.mkConst ``Arm64.ShiftType.LSL, Lean.mkNatLit amt])
  | .addSubImm .W64 .ADD rd rn imm12 sh =>
    some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.addSubImm) #[Lean.mkConst ``Arm64.RegWidth.W64, Lean.mkConst ``Arm64.AddSubOp.ADD, regToExprSp rd, regToExprSp rn, bv 12 imm12.toNat, bE sh])
  | .addSubImm .W64 .SUBS .xzr rn imm12 sh =>
    some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.addSubImm) #[Lean.mkConst ``Arm64.RegWidth.W64, Lean.mkConst ``Arm64.AddSubOp.SUBS, Lean.mkConst ``Arm64.Reg.xzr, regToExprSp rn, bv 12 imm12.toNat, bE sh])
  | .addSubShift .W64 .ADD rd rn rm .LSL amt =>
    some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.addSubShift) #[Lean.mkConst ``Arm64.RegWidth.W64, Lean.mkConst ``Arm64.AddSubOp.ADD, regToExprSp rd, regToExprSp rn, regToExprSp rm, Lean.mkConst ``Arm64.ShiftType.LSL, Lean.mkNatLit amt])
  | _ => none

private meta def buildCachedFastNttSp? (mvarId : Lean.MVarId) :
    Lean.MetaM (Option LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step.FastNttAtomFacts) :=
  mvarId.withContext do
    let gTy := (← Lean.instantiateMVars (← mvarId.getType)).cleanupAnnotations
    unless gTy.isAppOfArity ``AtomSep.Reaches 4 do return none
    let pC := (gTy.getArg! 2).cleanupAnnotations
    unless pC.isAppOfArity ``AtomSep.sepConj 2 do return none
    let ctxC := (pC.getArg! 0).cleanupAnnotations
    unless ctxC.isAppOfArity ``AtomSep.ObjLink.CodeAtomLoaded 2 do return none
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
    let wordLits := extractWordsFromNttTreeSp ti.value
    let cb : LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step.CachedAtomFacts := {
      atomExpr := atomExpr, bytesExpr := bytesExpr, atomLen := wordLits.size * 4,
      hAtomLenSymm := Lean.mkConst lNm, hAlignAtom := Lean.mkConst aNm,
      wordTree? := some (Lean.mkConst tNm, Lean.mkConst cNm, wordLits)
    }
    let mut decoded : Array (Option (Arm64.Instr × Lean.Expr × Lean.Expr)) := Array.mkEmpty wordLits.size
    for wLit in wordLits do
      let some wBv ← AtomSep.SymExecImpl.evalClosedBitVecNat? 32 wLit | return none
      match Arm64.decode wBv >>= fun i => (instrToExprSp? i).map (i, ·) with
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
    return some ⟨cb, Lean.mkConst tNm, Lean.mkConst cNm, wordLits, decoded⟩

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

private meta def rewriteDecodeFastCoreSp? (e : Lean.Expr) : Lean.MetaM (Option Lean.Expr) := do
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
    if let some prf ← rewriteDecodeFastCoreSp? e then return prf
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
            return Lean.mkAppN (Lean.mkConst ``e1sp_fast_word32_eq) #[bsExpr, offExpr, rhs, hFast]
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
                return Lean.mkAppN (Lean.mkConst ``e1sp_fast_len_eq) #[bsExpr, rhs, hFast]
    match e with
    | .app f a => return e.updateApp! (← rewriteFastStepProof f) (← rewriteFastStepProof a)
    | .lam _ t b _ => return e.updateLambdaE! t (← rewriteFastStepProof b)
    | .letE _ t v b _ => return e.updateLetE! t (← rewriteFastStepProof v) (← rewriteFastStepProof b)
    | .mdata _ b => return e.updateMData! (← rewriteFastStepProof b)
    | _ => return e

private meta def atStopOffSp (goal : Lean.MVarId) (stopOff : Nat) : Lean.MetaM Bool :=
  goal.withContext do
    let gTy := (← Lean.instantiateMVars (← goal.getType)).cleanupAnnotations
    if gTy.isAppOfArity ``AtomSep.Reaches 4 then
      if let some (_, _, curOff, _) ← AtomSep.SymExecImpl.parseAtomPc? (gTy.getArg! 1) then
        return curOff == stopOff
    return false

local syntax (name := deriveNttCachedSpSyn) "#derive_ntt_cached_sp " ident : command

@[local command_elab deriveNttCachedSpSyn]
private meta def elabDeriveNttCachedSp : Lean.Elab.Command.CommandElab
  | `(#derive_ntt_cached_sp $id:ident) => do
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
              | throwError "derive_ntt_cached_sp: non-literal byte"
            byteVals := byteVals.push b.toNat
            cur ← Lean.Meta.whnf (cur.getArg! 2)
          let n := byteVals.size; let nWords := n / 4
          let mut wLits : Array Lean.Expr := Array.mkEmpty nWords
          for k in [0 : nWords] do
            let wNat := byteVals[4 * k]! ||| (byteVals[4 * k + 1]! <<< 8) |||
              (byteVals[4 * k + 2]! <<< 16) ||| (byteVals[4 * k + 3]! <<< 24)
            wLits := wLits.push (Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit 32) (Lean.mkNatLit wNat))
          return (n, buildNttWTreeExprSp wLits)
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
          (Lean.mkConst ``LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree) treeE (.regular 0) .safe [tNm]))
        Lean.enableRealizationsForConst tNm
        let tConst := Lean.mkConst tNm
        let chkTy := Lean.mkApp3 (Lean.mkConst ``Eq [Lean.Level.one]) (Lean.mkConst ``Bool)
          (Lean.mkApp3 (Lean.mkConst ``LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.checkWordTree) bytesExpr (Lean.mkNatLit 0) tConst)
          (Lean.mkConst ``Bool.true)
        let chkPrf := Lean.mkAppN (Lean.mkConst ``fastCheckNttWTreeSp_sound)
          #[tConst, bytesExpr, Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true)]
        Lean.addDecl (.thmDecl { name := cNm, levelParams := [], type := chkTy, value := chkPrf })
        Lean.enableRealizationsForConst cNm
        let lenExpr := Lean.mkApp2 (Lean.mkConst ``List.length [Lean.Level.zero])
          (Lean.mkApp (Lean.mkConst ``BitVec) (Lean.mkNatLit 8)) bytesExpr
        let lenSymmTy := Lean.mkApp3 (Lean.mkConst ``Eq [Lean.Level.one]) (Lean.mkConst ``Nat) (Lean.mkNatLit n) lenExpr
        let hLenFwd := Lean.mkAppN (Lean.mkConst ``e1sp_fast_len_eq)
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
  | _ => Lean.Elab.throwUnsupportedSyntax

local syntax (name := e1spFastNttTac) "fast_ntt768_to " num : tactic

@[local tactic e1spFastNttTac]
private meta def elabE1spFastNtt : Lean.Elab.Tactic.Tactic
  | `(tactic| fast_ntt768_to $stopStx:num) => Lean.Elab.Tactic.withMainContext do
    let stopOff := stopStx.getNat
    let g0 ← Lean.Elab.Tactic.getMainGoal
    let gOut ← AtomSep.SymExecImpl.withStepperRecDepth <| AtomSep.SymExecImpl.withDeepSliceMode do
      let mut curGoal ← AtomSep.SymExecImpl.normGoalRegsInPlace g0 (etaBareFVar := false)
      let initBaseExpr ← curGoal.withContext do
        let gTy := (← Lean.instantiateMVars (← curGoal.getType)).cleanupAnnotations
        let some (initPl, initAtomId, _, _) ← AtomSep.SymExecImpl.parseAtomPc? (gTy.getArg! 1)
          | throwError "fast_ntt768_to: bad PC"
        Pure.pure (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.LinkPlacement.atomAddr) initPl initAtomId)
      let dCache ← IO.mkRef ({} : Lean.ExprMap Lean.Expr)
      let cOpt ← buildCachedFastNttSp? curGoal
      let some c := cOpt
        | do
            let mSeg ← curGoal.withContext do Lean.Meta.mkFreshExprSyntheticOpaqueMVar (← curGoal.getType) (← curGoal.getTag)
            let gRem ← LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step.ntt768ChunkStepsCore
              mSeg.mvarId! (stopOff? := some stopOff) (latchMode := .never)
            curGoal.withContext do
              curGoal.assign (← (rewriteFastStepProof (← Lean.instantiateMVars mSeg)).run)
            return gRem
      let bv64Ty := AtomSep.SymExecImpl.bv64Type
      let (gPacked0, packedInit) ← LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step.packBalGoalRest? curGoal
      curGoal := gPacked0
      let mut isPacked := packedInit
      for _ in [0 : 64] do
        if (← atStopOffSp curGoal stopOff) then break
        let (nextGoal, stepsDone, reachedStop, nowPacked) ← curGoal.withContext do
          let goalTy := (← Lean.instantiateMVars (← curGoal.getType)).cleanupAnnotations
          let (onExit, pc0, P0, post) := (goalTy.getArg! 0, goalTy.getArg! 1, goalTy.getArg! 2, goalTy.getArg! 3)
          let (mPcNext, mPNext) := (← Lean.Meta.mkFreshExprMVar bv64Ty, ← Lean.Meta.mkFreshExprMVar (Lean.mkConst ``AtomSep.SepProp))
          let midPost := Lean.Expr.lam `pc' bv64Ty (Lean.mkApp2 (Lean.mkConst ``AtomSep.sepConj)
            (Lean.mkApp (Lean.mkConst ``AtomSep.pure) (Lean.mkApp3 (Lean.mkConst ``Eq [Lean.Level.one]) bv64Ty (.bvar 0) mPcNext)) mPNext) .default
          let rawChunkTy := Lean.mkApp4 (Lean.mkConst ``AtomSep.Reaches) onExit pc0 P0 midPost
          let mChunk ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar rawChunkTy
          let mut subGoal := mChunk.mvarId!; let mut steps := 0; let mut hit := false; let mut pk := isPacked
          while steps < 32 do
            if (← atStopOffSp subGoal stopOff) then hit := true; break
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
          if (← atStopOffSp subGoal stopOff) then hit := true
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

private theorem assoc4_r (a b c d e : AtomSep.SepProp) :
    ((a ∗ b ∗ c ∗ d) ∗ e) ⊢ (a ∗ b ∗ c ∗ d ∗ e) := by
  simp only [AtomSep.sepConj_assoc]; exact AtomSep.Entails.refl _

private def scratchListF : List (BitVec 64) → AtomSep.SepProp
  | [] => AtomSep.emp
  | [a] => SampleNttLoopKeccakBase.scratchSlot a
  | a :: tl => SampleNttLoopKeccakBase.scratchSlot a ∗ scratchListF tl

private def ptsTo128ListF : List (BitVec 64) → (Nat → BitVec 128) → Nat → AtomSep.SepProp
  | [], _, _ => AtomSep.emp
  | [a], f, i => AtomSep.ptsTo a .full (Arm64.leBytes128 (f i))
  | a :: tl, f, i => AtomSep.ptsTo a .full (Arm64.leBytes128 (f i)) ∗ ptsTo128ListF tl f (i + 1)

private theorem sepConj_exists_right_eq {α : Type} (P : AtomSep.SepProp) (Q : α → AtomSep.SepProp) :
    (P ∗ ∃ₛ x, Q x) = (∃ₛ x, P ∗ Q x) := by
  rw [AtomSep.sepConj_comm P, AtomSep.sepExists_sepConj_left Q P]
  congr 1; funext x; exact AtomSep.sepConj_comm (Q x) P

private theorem scratchListF_entails_exists : ∀ (addrs : List (BitVec 64)) (i : Nat),
    scratchListF addrs ⊢ ∃ₛ f : Nat → BitVec 128, ptsTo128ListF addrs f i
  | [], i => AtomSep.sepExists_intro (fun f => ptsTo128ListF [] f i) (fun _ => 0#128)
  | [a], i =>
    AtomSep.sepExists_elim fun v =>
      AtomSep.sepExists_intro (fun f => AtomSep.ptsTo a .full (Arm64.leBytes128 (f i))) (fun _ => v)
  | a :: b :: rest, i => by
    dsimp only [scratchListF]
    refine AtomSep.Entails.trans
      (AtomSep.sepConj_mono (AtomSep.Entails.refl _) (scratchListF_entails_exists (b :: rest) (i + 1))) ?_
    dsimp only [SampleNttLoopKeccakBase.scratchSlot]
    rw [AtomSep.sepExists_sepConj_left]
    refine AtomSep.sepExists_elim fun v => ?_
    rw [sepConj_exists_right_eq]
    refine AtomSep.sepExists_elim fun f => ?_
    refine AtomSep.Entails.trans ?_
      (AtomSep.sepExists_intro (fun g => ptsTo128ListF (a :: b :: rest) g i) (fun j => if j = i then v else f j))
    simp only [ptsTo128ListF, ↓reduceIte]
    have heq : ∀ (xs : List (BitVec 64)) (k : Nat), i < k →
        ptsTo128ListF xs f k = ptsTo128ListF xs (fun j => if j = i then v else f j) k := by
      intro xs; induction xs with
      | nil => intro _ _; rfl
      | cons x xs ih =>
        cases xs with
        | nil => intro k hk; simp [ptsTo128ListF, Nat.ne_of_gt hk]
        | cons y ys =>
          intro k hk; simp only [ptsTo128ListF, Nat.ne_of_gt hk, ↓reduceIte]
          rw [ih (k + 1) (by omega)]
    rw [← heq (b :: rest) (i + 1) (by omega)]
    exact AtomSep.Entails.refl _

private theorem reaches_open_scratchListF {onExit : Arm64.Process.ProcessOutcome → Prop} {pc : BitVec 64}
    (addrs : List (BitVec 64)) {H R : AtomSep.SepProp} {post : BitVec 64 → AtomSep.SepProp}
    (h : ∀ f : Nat → BitVec 128, AtomSep.Reaches onExit pc (H ∗ ptsTo128ListF addrs f 0 ∗ R) post) :
    AtomSep.Reaches onExit pc (H ∗ scratchListF addrs ∗ R) post :=
  AtomSep.Reaches.mono_pre
    (AtomSep.Entails.trans
      (AtomSep.sepConj_mono (AtomSep.Entails.refl H)
        (AtomSep.Entails.trans (AtomSep.sepConj_mono (scratchListF_entails_exists addrs 0) (AtomSep.Entails.refl R))
          (by rw [AtomSep.sepExists_sepConj_left]; exact AtomSep.Entails.refl _)))
      (by rw [sepConj_exists_right_eq]; exact AtomSep.Entails.refl _))
    (AtomSep.Reaches.exists_left h)

private inductive SEnv where
  | leaf (p : AtomSep.SepProp)
  | node (even odd : SEnv)

private noncomputable def SEnv.get : SEnv → Nat → AtomSep.SepProp :=
  @SEnv.rec (fun _ => Nat → AtomSep.SepProp)
    (fun p _ => p)
    (fun _ _ ihE ihO idx =>
      @Bool.rec (fun _ => AtomSep.SepProp)
        (ihO (Nat.div idx 2))
        (ihE (Nat.div idx 2))
        (Nat.beq (Nat.mod idx 2) 0))

private inductive STree where
  | emp
  | leaf (idx : Nat)
  | node (l r : STree)

private noncomputable def STree.eval (env : Nat → AtomSep.SepProp) : STree → AtomSep.SepProp :=
  @STree.rec (fun _ => AtomSep.SepProp) AtomSep.emp env (fun _ _ ihl ihr => ihl ∗ ihr)

private noncomputable def STree.flatten : STree → List Nat → List Nat :=
  @STree.rec (fun _ => List Nat → List Nat)
    (fun acc => acc)
    (fun idx acc => idx :: acc)
    (fun _ _ ihl ihr acc => ihl (ihr acc))

private noncomputable def evalNatList (env : Nat → AtomSep.SepProp) : List Nat → AtomSep.SepProp
  | [] => AtomSep.emp
  | x :: xs => env x ∗ evalNatList env xs

private theorem STree.eval_flatten (env : Nat → AtomSep.SepProp) (t : STree) (acc : List Nat) :
    t.eval env ∗ evalNatList env acc = evalNatList env (t.flatten acc) := by
  induction t generalizing acc with
  | emp => exact AtomSep.emp_sepConj _
  | leaf idx => rfl
  | node l r ihl ihr =>
    change (l.eval env ∗ r.eval env) ∗ evalNatList env acc = evalNatList env (l.flatten (r.flatten acc))
    rw [AtomSep.sepConj_assoc, ihr, ihl]

private theorem STree.eval_eq_flatten_nil (env : Nat → AtomSep.SepProp) (t : STree) :
    t.eval env = evalNatList env (t.flatten []) := by
  rw [← AtomSep.sepConj_emp (t.eval env)]
  exact STree.eval_flatten env t []

private noncomputable def splitNatList : List Nat → List Nat × List Nat :=
  @List.rec Nat (fun _ => List Nat × List Nat) ([], [])
    (fun x _ ih => (x :: ih.2, ih.1))

private theorem evalNatList_split (env : Nat → AtomSep.SepProp) (xs : List Nat) :
    evalNatList env xs = evalNatList env (splitNatList xs).1 ∗ evalNatList env (splitNatList xs).2 := by
  induction xs with
  | nil => exact (AtomSep.sepConj_emp _).symm
  | cons x rest ih =>
    change env x ∗ evalNatList env rest = (env x ∗ evalNatList env (splitNatList rest).2) ∗ evalNatList env (splitNatList rest).1
    rw [ih, AtomSep.sepConj_assoc, AtomSep.sepConj_comm (evalNatList env (splitNatList rest).1)]

private noncomputable def mergeNatList (xs : List Nat) : List Nat → List Nat :=
  @List.rec Nat (fun _ => List Nat → List Nat) (fun ys => ys)
    (fun x xs' ihX =>
      @List.rec Nat (fun _ => List Nat) (x :: xs')
        (fun y ys' ihY =>
          @Bool.rec (fun _ => List Nat) (y :: ihY) (x :: ihX (y :: ys')) (Nat.ble x y)))
    xs

private theorem evalNatList_merge (env : Nat → AtomSep.SepProp) (xs ys : List Nat) :
    evalNatList env (mergeNatList xs ys) = evalNatList env xs ∗ evalNatList env ys := by
  induction xs generalizing ys with
  | nil => exact (AtomSep.emp_sepConj _).symm
  | cons x xs' ihX =>
    induction ys with
    | nil => exact (AtomSep.sepConj_emp _).symm
    | cons y ys' ihY =>
      change evalNatList env (@Bool.rec (fun _ => List Nat)
        (y :: mergeNatList (x :: xs') ys') (x :: mergeNatList xs' (y :: ys')) (Nat.ble x y)) = _
      cases Nat.ble x y
      · change env y ∗ evalNatList env (mergeNatList (x :: xs') ys') = _
        rw [ihY]
        change env y ∗ (evalNatList env (x :: xs') ∗ evalNatList env ys') =
          evalNatList env (x :: xs') ∗ (env y ∗ evalNatList env ys')
        rw [← AtomSep.sepConj_assoc, AtomSep.sepConj_comm (env y), AtomSep.sepConj_assoc]
      · change env x ∗ evalNatList env (mergeNatList xs' (y :: ys')) = _
        rw [ihX (y :: ys')]
        exact (AtomSep.sepConj_assoc _ _ _).symm

private noncomputable def msortNatList : Nat → List Nat → List Nat :=
  @Nat.rec (fun _ => List Nat → List Nat) (fun xs => xs)
    (fun _ ih xs =>
      @List.rec Nat (fun _ => List Nat) []
        (fun x tl _ =>
          @List.rec Nat (fun _ => List Nat) [x]
            (fun _ _ _ => let p := splitNatList xs; mergeNatList (ih p.1) (ih p.2)) tl) xs)

private theorem evalNatList_msort (env : Nat → AtomSep.SepProp) (fuel : Nat) (xs : List Nat) :
    evalNatList env (msortNatList fuel xs) = evalNatList env xs := by
  induction fuel generalizing xs with
  | zero => rfl
  | succ f ih =>
    cases xs with
    | nil => rfl
    | cons x tl =>
      cases tl with
      | nil => rfl
      | cons y rest =>
        change evalNatList env (mergeNatList (msortNatList f (splitNatList (x :: y :: rest)).1)
          (msortNatList f (splitNatList (x :: y :: rest)).2)) = _
        rw [evalNatList_merge, ih, ih, ← evalNatList_split]

private noncomputable def natListBeq : List Nat → List Nat → Bool :=
  @List.rec Nat (fun _ => List Nat → Bool)
    (fun ys => @List.rec Nat (fun _ => Bool) true (fun _ _ _ => false) ys)
    (fun x _ ih ys =>
      @List.rec Nat (fun _ => Bool) false
        (fun y ys' _ => @Bool.rec (fun _ => Bool) false (ih ys') (Nat.beq x y)) ys)

private theorem natListBeq_eq : ∀ (xs ys : List Nat), natListBeq xs ys = true → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | x :: xs, y :: ys, h => by
    change @Bool.rec (fun _ => Bool) false (natListBeq xs ys) (Nat.beq x y) = true at h
    cases hx : Nat.beq x y
    · rw [hx] at h; cases h
    · rw [hx] at h
      exact congrArg₂ List.cons (Nat.eq_of_beq_eq_true hx) (natListBeq_eq xs ys h)

private theorem STree.eq_of_msort (envE : SEnv) (t1 t2 : STree)
    (h : natListBeq (msortNatList 9 (t1.flatten [])) (msortNatList 9 (t2.flatten [])) = true) :
    t1.eval (SEnv.get envE) = t2.eval (SEnv.get envE) := by
  rw [STree.eval_eq_flatten_nil, STree.eval_eq_flatten_nil,
      ← evalNatList_msort (SEnv.get envE) 9 (t1.flatten []),
      ← evalNatList_msort (SEnv.get envE) 9 (t2.flatten []),
      natListBeq_eq _ _ h]

private theorem mregs_simd_eq
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
     x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp : BitVec 64)
    (pstate : Arm64.PState) (fpsr : BitVec 32) (simd : AtomSep.SimdRegs) :
    (AtomSep.MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
      x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp pstate fpsr simd).simd = simd := rfl

private theorem simd_mk_proj_all
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
     v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 : BitVec 128) :
    let s := AtomSep.SimdRegs.mk v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
      v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31
    s.v0 = v0 ∧ s.v1 = v1 ∧ s.v2 = v2 ∧ s.v3 = v3 ∧ s.v4 = v4 ∧ s.v5 = v5 ∧ s.v6 = v6 ∧ s.v7 = v7 ∧
    s.v8 = v8 ∧ s.v9 = v9 ∧ s.v10 = v10 ∧ s.v11 = v11 ∧ s.v12 = v12 ∧ s.v13 = v13 ∧ s.v14 = v14 ∧ s.v15 = v15 ∧
    s.v16 = v16 ∧ s.v17 = v17 ∧ s.v18 = v18 ∧ s.v19 = v19 ∧ s.v20 = v20 ∧ s.v21 = v21 ∧ s.v22 = v22 ∧ s.v23 = v23 ∧
    s.v24 = v24 ∧ s.v25 = v25 ∧ s.v26 = v26 ∧ s.v27 = v27 ∧ s.v28 = v28 ∧ s.v29 = v29 ∧ s.v30 = v30 ∧ s.v31 = v31 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem eq_of_mregs_simd_proj {rb : AtomSep.MachineRegs} {s : AtomSep.SimdRegs}
    (f : AtomSep.SimdRegs → BitVec 128) {v : BitVec 128}
    (hs : rb.simd = s) (hp : f s = v) : v = f rb.simd := (hs ▸ hp).symm

section FastSpongePerm
open Lean Meta Elab Tactic

private meta def parseSpAddOffF? (sp : Expr) (addr : Expr) : MetaM (Option Nat) := do
  let ac := addr.cleanupAnnotations
  if ac.isAppOfArity ``HAdd.hAdd 6 then
    if (ac.getArg! 4).cleanupAnnotations == sp.cleanupAnnotations then
      let rhs := (ac.getArg! 5).cleanupAnnotations
      return (← AtomSep.SymExecImpl.evalClosedBitVecNat? 64 rhs).map BitVec.toNat
    else return none
  else return none

private meta partial def collectAtomsF (e : Expr) : Array Expr :=
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``AtomSep.sepConj 2 then
    collectAtomsF (ec.getArg! 0) ++ collectAtomsF (ec.getArg! 1)
  else #[ec]

private meta def mkSepChainF (xs : Array Expr) : Expr :=
  if _ : xs.size = 0 then mkConst ``AtomSep.emp
  else Id.run do
    let mut acc := xs[xs.size - 1]!
    let mut k := xs.size - 1
    while k > 0 do
      k := k - 1
      acc := mkApp2 (mkConst ``AtomSep.sepConj) xs[k]! acc
    return acc

private meta partial def findRegsOwnF? (e : Expr) : Option Expr :=
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``AtomSep.sepConj 2 then
    (findRegsOwnF? (ec.getArg! 0)).orElse fun _ => findRegsOwnF? (ec.getArg! 1)
  else if ec.isAppOfArity ``AtomSep.regsOwn 1 then some (ec.getArg! 0) else none

private meta def parsePtsTo128F? (e : Expr) : Option (Expr × Expr) :=
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``AtomSep.ptsTo 3 then
    let dq := (ec.getArg! 1).cleanupAnnotations
    let bs := (ec.getArg! 2).cleanupAnnotations
    if dq.isConstOf ``AtomSep.Dfrac.full && bs.isAppOfArity ``Arm64.leBytes128 1 then
      some (ec.getArg! 0, bs.getArg! 0)
    else none
  else none

private meta def findLeafIdxF? (acc : Array Expr) (ec : Expr) : MetaM (Option Nat) := do
  if let some idx := acc.idxOf? ec then return some idx
  for i in [:acc.size] do
    if ec.getAppFn == acc[i]!.getAppFn && (← withReducible (isDefEq ec acc[i]!)) then
      return some i
  return none

private meta partial def collectDistinctLeavesF (e : Expr) (acc : Array Expr) : MetaM (Array Expr) := do
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``AtomSep.sepConj 2 then
    let acc1 ← collectDistinctLeavesF (ec.getArg! 0) acc
    collectDistinctLeavesF (ec.getArg! 1) acc1
  else if ec.isConstOf ``AtomSep.emp then return acc
  else if (← findLeafIdxF? acc ec).isSome then return acc
  else return acc.push ec

private meta partial def buildSEnvExpr (xs : Array Expr) : Expr :=
  if _ : xs.size ≤ 1 then
    let p := if h : 0 < xs.size then xs[0] else mkConst ``AtomSep.emp
    mkApp (mkConst ``SEnv.leaf) p
  else Id.run do
    let mut ev : Array Expr := #[]
    let mut od : Array Expr := #[]
    for i in [:xs.size] do
      if i % 2 == 0 then ev := ev.push xs[i]! else od := od.push xs[i]!
    return mkApp2 (mkConst ``SEnv.node) (buildSEnvExpr ev) (buildSEnvExpr od)

private meta partial def buildSTreeExpr (e : Expr) (leaves : Array Expr) : MetaM Expr := do
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``AtomSep.sepConj 2 then
    return mkApp2 (mkConst ``STree.node)
      (← buildSTreeExpr (ec.getArg! 0) leaves)
      (← buildSTreeExpr (ec.getArg! 1) leaves)
  else if ec.isConstOf ``AtomSep.emp then
    return mkConst ``STree.emp
  else match ← findLeafIdxF? leaves ec with
    | some idx => return mkApp (mkConst ``STree.leaf) (mkNatLit idx)
    | none => throwError "buildSTreeExpr: leaf not found"

private meta def provePermAbstract (lhs rhs : Expr) : MetaM Expr := do
  let leaves1 ← collectDistinctLeavesF lhs #[]
  let leaves ← collectDistinctLeavesF rhs leaves1
  let envE := buildSEnvExpr leaves
  let tLhs ← buildSTreeExpr lhs leaves
  let tRhs ← buildSTreeExpr rhs leaves
  let hEq := mkApp4 (mkConst ``STree.eq_of_msort) envE tLhs tRhs
    (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
  return mkApp3 (mkConst ``AtomSep.Entails.of_eq) lhs rhs hEq

private meta partial def rewriteTreeF
    (sp : Expr) (e : Expr) (rbTarget : Expr)
    (scratchOffs : Array (Nat × Expr)) (laneOffs : Array (Nat × Expr × Expr)) :
    MetaM (Expr × Expr × Array MVarId) := do
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``AtomSep.sepConj 2 then
    let p := ec.getArg! 0; let q := ec.getArg! 1
    let (p', hp, gs1) ← rewriteTreeF sp p rbTarget scratchOffs laneOffs
    let (q', hq, gs2) ← rewriteTreeF sp q rbTarget scratchOffs laneOffs
    return (mkApp2 (mkConst ``AtomSep.sepConj) p' q',
      mkAppN (mkConst ``AtomSep.sepConj_mono) #[p, p', q, q', hp, hq], gs1 ++ gs2)
  else if ec.isAppOfArity ``AtomSep.regsOwn 1 then
    let rbAct := ec.getArg! 0
    let rbActC := rbAct.cleanupAnnotations
    let rbTgtUnf := ((← unfoldDefinition? rbTarget).getD rbTarget).headBeta.cleanupAnnotations
    if rbActC.isAppOfArity ``AtomSep.MachineRegs.mk 35 && rbTgtUnf.isAppOfArity ``AtomSep.MachineRegs.mk 35 then
      let sAct := (rbActC.getArg! 34).cleanupAnnotations
      let sTgt := (rbTgtUnf.getArg! 34).cleanupAnnotations
      if sAct.isAppOfArity ``AtomSep.SimdRegs.mk 32 && sTgt.isAppOfArity ``AtomSep.SimdRegs.mk 32 then
        let simdProjNames : Array Name := #[
          ``AtomSep.SimdRegs.v0, ``AtomSep.SimdRegs.v1, ``AtomSep.SimdRegs.v2, ``AtomSep.SimdRegs.v3,
          ``AtomSep.SimdRegs.v4, ``AtomSep.SimdRegs.v5, ``AtomSep.SimdRegs.v6, ``AtomSep.SimdRegs.v7,
          ``AtomSep.SimdRegs.v8, ``AtomSep.SimdRegs.v9, ``AtomSep.SimdRegs.v10, ``AtomSep.SimdRegs.v11,
          ``AtomSep.SimdRegs.v12, ``AtomSep.SimdRegs.v13, ``AtomSep.SimdRegs.v14, ``AtomSep.SimdRegs.v15,
          ``AtomSep.SimdRegs.v16, ``AtomSep.SimdRegs.v17, ``AtomSep.SimdRegs.v18, ``AtomSep.SimdRegs.v19,
          ``AtomSep.SimdRegs.v20, ``AtomSep.SimdRegs.v21, ``AtomSep.SimdRegs.v22, ``AtomSep.SimdRegs.v23,
          ``AtomSep.SimdRegs.v24, ``AtomSep.SimdRegs.v25, ``AtomSep.SimdRegs.v26, ``AtomSep.SimdRegs.v27,
          ``AtomSep.SimdRegs.v28, ``AtomSep.SimdRegs.v29, ``AtomSep.SimdRegs.v30, ``AtomSep.SimdRegs.v31
        ]
        let asArgs := sAct.getAppArgs
        let bsArgs := sTgt.getAppArgs
        let mut hSimdAct? : Option Expr := none
        let mut projAll? : Option Expr := none
        let mut hPrfs : Array Expr := #[]
        let mut sGoals : Array MVarId := #[]
        for k in [:32] do
          let ak := asArgs[k]!.cleanupAnnotations
          let bk := bsArgs[k]!.cleanupAnnotations
          if ak == bk then
            hPrfs := hPrfs.push (← mkEqRefl asArgs[k]!)
          else
            let mut handled := false
            if bk.isApp && bk.getAppNumArgs == 1 then
              let fProj := bk.getAppFn
              let inner := (bk.getArg! 0).cleanupAnnotations
              if fProj.constName? == some simdProjNames[k]! &&
                 inner.isAppOfArity ``AtomSep.MachineRegs.simd 1 &&
                 (inner.getArg! 0).cleanupAnnotations == rbActC then
                let hs := match hSimdAct? with
                  | some e => e
                  | none => mkAppN (mkConst ``mregs_simd_eq) rbActC.getAppArgs
                hSimdAct? := some hs
                let pAll := match projAll? with
                  | some e => e
                  | none => mkAppN (mkConst ``simd_mk_proj_all) asArgs
                projAll? := some pAll
                let mut pk := pAll
                for _ in [:k] do pk := Expr.proj ``And 1 pk
                if k < 31 then pk := Expr.proj ``And 0 pk
                let hk := mkAppN (mkConst ``eq_of_mregs_simd_proj) #[rbAct, sAct, fProj, asArgs[k]!, hs, pk]
                hPrfs := hPrfs.push hk
                handled := true
            if !handled then
              if (← withReducible (isDefEq asArgs[k]! bsArgs[k]!)) then
                hPrfs := hPrfs.push (← mkEqRefl asArgs[k]!)
              else
                let mSimd ← mkFreshExprSyntheticOpaqueMVar (← mkEq asArgs[k]! bsArgs[k]!)
                hPrfs := hPrfs.push mSimd
                sGoals := sGoals.push mSimd.mvarId!
        let mut abArgs : Array Expr := #[]
        for k in [:32] do
          abArgs := (abArgs.push asArgs[k]!).push bsArgs[k]!
        let hSimd := mkAppN (mkConst ``SampleNttLoopDefs.simd_ext_eq) (abArgs ++ hPrfs)
        let hScal ← mkEqRefl rbTarget
        let hFullEq := mkAppN (mkConst ``Encaps1SampleBase.regs_eq_of_simd) #[rbAct, rbTarget, hScal, hSimd]
        return (mkApp (mkConst ``AtomSep.regsOwn) rbTarget,
          mkAppN (mkConst ``SampleNttLoopKeccakBase.regsOwn_entails_of_eq) #[rbAct, rbTarget, hFullEq], sGoals)
    let mEq ← mkFreshExprSyntheticOpaqueMVar (← mkEq rbAct rbTarget)
    return (mkApp (mkConst ``AtomSep.regsOwn) rbTarget,
      mkAppN (mkConst ``SampleNttLoopKeccakBase.regsOwn_entails_of_eq) #[rbAct, rbTarget, mEq], #[mEq.mvarId!])
  else if let some (addr, actVal) := parsePtsTo128F? ec then
    if let some offNat ← parseSpAddOffF? sp addr then
      for (sOff, sAddr) in scratchOffs do
        if offNat == sOff then
          let ha ← mkEqRefl sAddr
          return (mkApp (mkConst ``SampleNttLoopKeccakBase.scratchSlot) sAddr,
            mkAppN (mkConst ``Encaps1SampleBase.ptsTo_addr_to_scratch) #[addr, sAddr, actVal, ha], #[])
      for (lOff, lAddr, tgtVal) in laneOffs do
        if offNat == lOff then
          let ha ← mkEqRefl lAddr
          let outE := mkApp3 (mkConst ``AtomSep.ptsTo) lAddr
            (mkConst ``AtomSep.Dfrac.full) (mkApp (mkConst ``Arm64.leBytes128) tgtVal)
          if actVal == tgtVal then
            let hv ← mkEqRefl tgtVal
            return (outE, mkAppN (mkConst ``Encaps1SampleBase.ptsTo_addr_val_eq) #[addr, lAddr, actVal, tgtVal, ha, hv], #[])
          else
            let mEq ← mkFreshExprSyntheticOpaqueMVar (← mkEq actVal tgtVal)
            return (outE, mkAppN (mkConst ``Encaps1SampleBase.ptsTo_addr_val_eq) #[addr, lAddr, actVal, tgtVal, ha, mEq], #[mEq.mvarId!])
    return (e, mkApp (mkConst ``AtomSep.Entails.refl) e, #[])
  else
    return (e, mkApp (mkConst ``AtomSep.Entails.refl) e, #[])

private meta partial def splitStpsInTreeF (sp : Expr) (e : Expr) : MetaM (Expr × Expr) := do
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``AtomSep.sepConj 2 then
    let p := ec.getArg! 0; let q := ec.getArg! 1
    let (p', hp) ← splitStpsInTreeF sp p
    let (q', hq) ← splitStpsInTreeF sp q
    return (mkApp2 (mkConst ``AtomSep.sepConj) p' q',
      mkAppN (mkConst ``AtomSep.sepConj_mono) #[p, p', q, q', hp, hq])
  else if ec.isAppOfArity ``AtomSep.ptsTo 3 then
    let addr := ec.getArg! 0
    let dq := (ec.getArg! 1).cleanupAnnotations
    let bs := (ec.getArg! 2).cleanupAnnotations
    if dq.isConstOf ``AtomSep.Dfrac.full && bs.isAppOfArity ``HAppend.hAppend 6 then
      let l1 := (bs.getArg! 4).cleanupAnnotations
      let l2 := (bs.getArg! 5).cleanupAnnotations
      if l1.isAppOfArity ``Arm64.leBytes128 1 && l2.isAppOfArity ``Arm64.leBytes128 1 then
        if let some offNat ← parseSpAddOffF? sp addr then
          let a := l1.getArg! 0; let b := l2.getArg! 0
          let offE := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit offNat)
          let off16E := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit (offNat + 16))
          let addr16 ← mkAdd sp off16E
          let c16 := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 16)
          let hoffPrf := mkAppN (mkConst ``BitVec.add_assoc) #[mkNatLit 64, sp, offE, c16]
          let p1 := mkApp3 (mkConst ``AtomSep.ptsTo) addr dq l1
          let p2 := mkApp3 (mkConst ``AtomSep.ptsTo) addr16 dq l2
          return (mkApp2 (mkConst ``AtomSep.sepConj) p1 p2,
            mkAppN (mkConst ``Encaps1SampleBase.split_stp128) #[sp, offE, off16E, a, b, hoffPrf])
    return (e, mkApp (mkConst ``AtomSep.Entails.refl) e)
  else
    return (e, mkApp (mkConst ``AtomSep.Entails.refl) e)

private meta partial def expandStackF (stackName : Name) (s : Expr) : MetaM Expr := do
  let sc := s.cleanupAnnotations
  if sc.isAppOfArity ``AtomSep.sepConj 2 then
    return mkApp2 (mkConst ``AtomSep.sepConj)
      (← expandStackF stackName (sc.getArg! 0))
      (← expandStackF stackName (sc.getArg! 1))
  else if sc.getAppFn.isConstOf stackName then
    return (← unfoldDefinition? sc).getD s
  else return s

private meta def mkAddrListExpr (addrs : Array Expr) : Expr :=
  let bv64 := mkApp (mkConst ``BitVec) (mkNatLit 64)
  addrs.foldr (fun a acc => mkApp3 (mkConst ``List.cons [Level.zero]) bv64 a acc)
    (mkApp (mkConst ``List.nil [Level.zero]) bv64)

private meta def mkScratchListChain (addrs : Array Expr) : Expr :=
  mkSepChainF (addrs.map fun a => mkApp (mkConst ``SampleNttLoopKeccakBase.scratchSlot) a)

private meta def mkPtsTo128Chain (addrs : Array Expr) (fVar : Expr) : Expr :=
  Id.run do
    let mut xs : Array Expr := #[]
    for i in [:addrs.size] do
      xs := xs.push (mkApp3 (mkConst ``AtomSep.ptsTo) addrs[i]! (mkConst ``AtomSep.Dfrac.full)
        (mkApp (mkConst ``Arm64.leBytes128) (mkApp fVar (mkNatLit i))))
    return mkSepChainF xs

end FastSpongePerm

open Lean Meta Elab Tactic in
local elab "sponge_open_scratches_fast" : tactic => withMainContext do
  let g ← getMainGoal
  g.withContext do
    let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
    let onExit := tgt.getArg! 0; let pc := tgt.getArg! 1
    let pre := tgt.getArg! 2; let post := tgt.getArg! 3
    let atoms := collectAtomsF pre
    let mut scratchAddrs : Array Expr := #[]
    let mut otherAtoms : Array Expr := #[]
    for a in atoms do
      if a.isAppOfArity ``SampleNttLoopKeccakBase.scratchSlot 1 then
        scratchAddrs := scratchAddrs.push (a.getArg! 0)
      else
        otherAtoms := otherAtoms.push a
    if scratchAddrs.isEmpty then return
    let headAtom := otherAtoms[0]!
    let restChain := mkSepChainF (otherAtoms.extract 1 otherAtoms.size)
    let scratchChain := mkScratchListChain scratchAddrs
    let listExpr := mkAddrListExpr scratchAddrs
    let targetDef := mkApp2 (mkConst ``AtomSep.sepConj) headAtom
      (mkApp2 (mkConst ``AtomSep.sepConj) (mkApp (mkConst ``scratchListF) listExpr) restChain)
    let targetExp := mkApp2 (mkConst ``AtomSep.sepConj) headAtom
      (mkApp2 (mkConst ``AtomSep.sepConj) scratchChain restChain)
    let hPerm ← provePermAbstract pre targetExp
    let fTy ← mkArrow (mkConst ``Nat) (mkApp (mkConst ``BitVec) (mkNatLit 128))
    let subTy ← withLocalDeclD `sf fTy fun fVar => do
      let opened := mkApp2 (mkConst ``AtomSep.sepConj) headAtom
        (mkApp2 (mkConst ``AtomSep.sepConj) (mkPtsTo128Chain scratchAddrs fVar) restChain)
      mkForallFVars #[fVar] (mkApp4 (mkConst ``AtomSep.Reaches) onExit pc opened post)
    let mSub ← mkFreshExprSyntheticOpaqueMVar subTy
    let hOpen := mkAppN (mkConst ``reaches_open_scratchListF) #[onExit, pc, listExpr, headAtom, restChain, post, mSub]
    g.assign (mkAppN (mkConst ``AtomSep.Reaches.mono_pre) #[onExit, pc, pre, targetDef, post, hPerm, hOpen])
    let (_, gNext) ← mSub.mvarId!.intro1P
    replaceMainGoal [gNext]

open Lean Meta Elab Tactic in
local elab "sponge_split_stps_fast" ppSpace spStx:term:max : tactic => withMainContext do
  let g ← getMainGoal
  g.withContext do
    let sp ← elabTerm spStx (some (mkApp (mkConst ``BitVec) (mkNatLit 64)))
    let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
    let onExit := tgt.getArg! 0; let pc := tgt.getArg! 1
    let pre := tgt.getArg! 2; let post := tgt.getArg! 3
    let atoms := collectAtomsF pre
    let mut stpAtoms : Array Expr := #[]
    let mut otherAtoms : Array Expr := #[]
    for a in atoms do
      let mut isStp := false
      if a.isAppOfArity ``AtomSep.ptsTo 3 then
        let dq := (a.getArg! 1).cleanupAnnotations
        let bs := (a.getArg! 2).cleanupAnnotations
        if dq.isConstOf ``AtomSep.Dfrac.full && bs.isAppOfArity ``HAppend.hAppend 6 then
          let l1 := (bs.getArg! 4).cleanupAnnotations
          let l2 := (bs.getArg! 5).cleanupAnnotations
          if l1.isAppOfArity ``Arm64.leBytes128 1 && l2.isAppOfArity ``Arm64.leBytes128 1 then
            if (← parseSpAddOffF? sp (a.getArg! 0)).isSome then isStp := true
      if isStp then stpAtoms := stpAtoms.push a else otherAtoms := otherAtoms.push a
    if stpAtoms.isEmpty then return
    let stpChain := mkSepChainF stpAtoms
    let otherChain := mkSepChainF otherAtoms
    let mid := mkApp2 (mkConst ``AtomSep.sepConj) stpChain otherChain
    let hPerm ← provePermAbstract pre mid
    let (stpSplit, hSplit) ← splitStpsInTreeF sp stpChain
    let pre' := mkApp2 (mkConst ``AtomSep.sepConj) stpSplit otherChain
    let hMono := mkAppN (mkConst ``AtomSep.sepConj_mono_left) #[stpChain, stpSplit, otherChain, hSplit]
    let hFull := mkAppN (mkConst ``AtomSep.Entails.trans) #[pre, mid, pre', hPerm, hMono]
    let mCont ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``AtomSep.Reaches) onExit pc pre' post)
    g.assign (mkAppN (mkConst ``AtomSep.Reaches.mono_pre) #[onExit, pc, pre, pre', post, hFull, mCont])
    replaceMainGoal [mCont.mvarId!]

open Lean Meta Elab Tactic in
local elab "sponge_step_loop_fast" ppSpace loopId:ident ppSpace regsId:ident ppSpace stackId:ident
    ppSpace plStx:term:max ppSpace spStx:term:max ppSpace s0Stx:term:max ppSpace s1Stx:term:max ppSpace hspStx:term:max : tactic =>
  withMainContext do
    let g ← getMainGoal
    g.withContext do
      let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
      let onExit := tgt.getArg! 0; let pc := tgt.getArg! 1
      let preActual := tgt.getArg! 2; let post := tgt.getArg! 3
      let some rbAct := findRegsOwnF? preActual | throwError "sponge_step_loop_fast: no regsOwn"
      let pl ← elabTerm plStx (some (mkConst ``AtomSep.ObjLink.LinkPlacement))
      let sp ← elabTerm spStx (some (mkApp (mkConst ``BitVec) (mkNatLit 64)))
      let s0 ← elabTerm s0Stx (some (mkConst ``HookDischarge.CryptoMlKem.Spec.Keccak.KeccakState))
      let s1 ← elabTerm s1Stx (some (mkConst ``HookDischarge.CryptoMlKem.Spec.Keccak.KeccakState))
      let hsp ← elabTerm hspStx none
      let regsName ← resolveGlobalConstNoOverload regsId
      let stackName ← resolveGlobalConstNoOverload stackId
      let loopName ← resolveGlobalConstNoOverload loopId
      let rcAddr := mkApp2 (mkConst ``AtomSep.ObjLink.LinkPlacement.atomAddr) pl
        (mkApp (mkConst ``AtomSep.ObjLink.ObjDataAtom.id) (mkConst ``KeccakNeonDefs.keccakRcAtom))
      let z64 := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 0)
      let rbTarget := mkAppN (mkConst regsName) #[rbAct, rbAct, sp, rcAddr, z64, s0, s1]
      let stackExpr := mkApp3 (mkConst stackName) sp s0 s1
      let stackUnf := (← unfoldDefinition? stackExpr).getD stackExpr
      let stackAtoms := collectAtomsF stackUnf
      let mut scratchOffs : Array (Nat × Expr) := #[]
      let mut laneOffs : Array (Nat × Expr × Expr) := #[]
      for a in stackAtoms do
        if a.isAppOfArity ``SampleNttLoopKeccakBase.scratchSlot 1 then
          let sa := a.getArg! 0
          let some offN ← parseSpAddOffF? sp sa | throwError m!"bad scratch addr {sa}"
          scratchOffs := scratchOffs.push (offN, sa)
        else if let some (la, tv) := parsePtsTo128F? a then
          let some offN ← parseSpAddOffF? sp la | throwError m!"bad lane addr {la}"
          laneOffs := laneOffs.push (offN, la, tv)
      let calSer := mkApp2 (mkConst ``AtomSep.ObjLink.CodeAtomLoaded) (mkConst ``Encaps1Defs.encapsulate1SerializedAtom) pl
      let roRc := mkApp2 (mkConst ``AtomSep.ObjLink.RODataAtomLoaded) (mkConst ``KeccakNeonDefs.keccakRcAtom) pl
      let regsTargetAtom := mkApp (mkConst ``AtomSep.regsOwn) rbTarget
      let keepCandidates := #[calSer, roRc] ++ stackAtoms
      let mut usedKeep : Array Bool := Array.replicate keepCandidates.size false
      let mut touchedAtoms : Array Expr := #[]
      let mut keepMidAtoms : Array Expr := #[]
      let mut restAtoms : Array Expr := #[]
      for a in collectAtomsF preActual do
        let mut isTouched := false
        if a.isAppOfArity ``AtomSep.regsOwn 1 then
          isTouched := true
        else if let some (addr, _) := parsePtsTo128F? a then
          if let some offN ← parseSpAddOffF? sp addr then
            if scratchOffs.any (·.1 == offN) || laneOffs.any (·.1 == offN) then
              isTouched := true
        if isTouched then
          touchedAtoms := touchedAtoms.push a
        else
          let mut matched := false
          for ki in [:keepCandidates.size] do
            if !usedKeep[ki]! && (a == keepCandidates[ki]! ||
                (a.getAppFn == keepCandidates[ki]!.getAppFn && (← withReducible (isDefEq a keepCandidates[ki]!)))) then
              usedKeep := usedKeep.set! ki true
              matched := true
              break
          if matched then keepMidAtoms := keepMidAtoms.push a
          else restAtoms := restAtoms.push a
      let touchedChain := mkSepChainF touchedAtoms
      let keepMidChain := mkSepChainF keepMidAtoms
      let rChain := mkSepChainF restAtoms
      let frontAct := mkApp2 (mkConst ``AtomSep.sepConj) touchedChain keepMidChain
      let mid1 := mkApp2 (mkConst ``AtomSep.sepConj) frontAct rChain
      let hSplit ← provePermAbstract preActual mid1
      let (touchedNorm, hNormT, eqGoals) ← rewriteTreeF sp touchedChain rbTarget scratchOffs laneOffs
      let frontNorm := mkApp2 (mkConst ``AtomSep.sepConj) touchedNorm keepMidChain
      let hNormF := mkAppN (mkConst ``AtomSep.sepConj_mono_left) #[touchedChain, touchedNorm, keepMidChain, hNormT]
      let targetFrontUnf := mkSepChainF #[calSer, roRc, regsTargetAtom, stackUnf]
      let hPermF ← provePermAbstract frontNorm targetFrontUnf
      let targetFrontDef := mkSepChainF #[calSer, roRc, regsTargetAtom, stackExpr]
      let hFront := mkAppN (mkConst ``AtomSep.Entails.trans) #[frontAct, frontNorm, targetFrontDef, hNormF, hPermF]
      let mid2 := mkApp2 (mkConst ``AtomSep.sepConj) targetFrontDef rChain
      let hStep := mkAppN (mkConst ``AtomSep.sepConj_mono_left) #[frontAct, targetFrontDef, rChain, hFront]
      let targetPre := mkSepChainF #[calSer, roRc, regsTargetAtom, stackExpr, rChain]
      let hAssoc := mkAppN (mkConst ``assoc4_r) #[calSer, roRc, regsTargetAtom, stackExpr, rChain]
      let hFull := mkAppN (mkConst ``AtomSep.Entails.trans)
        #[preActual, mid1, targetPre, hSplit,
          mkAppN (mkConst ``AtomSep.Entails.trans) #[mid1, mid2, targetPre, hStep, hAssoc]]
      let pPartial := mkAppN (mkConst loopName) #[onExit, pl, rbAct, rbAct, sp, s0, s1, rChain, post, hsp]
      let .forallE _ hNextTy _ _ ← inferType pPartial | throwError "sponge_step_loop_fast: expected hNext arrow"
      let mNext ← mkFreshExprSyntheticOpaqueMVar hNextTy
      let loopPrf := mkApp pPartial mNext
      g.assign (mkAppN (mkConst ``AtomSep.Reaches.mono_pre) #[onExit, pc, preActual, targetPre, post, hFull, loopPrf])
      replaceMainGoal (mNext.mvarId! :: eqGoals.toList)

open Lean Meta Elab Tactic in
local elab "sponge_match_exit_fast" ppSpace spStx:term:max ppSpace stackId:ident ppSpace targetFnStx:term:max : tactic =>
  withMainContext do
    let g ← getMainGoal
    g.withContext do
      let sp ← elabTerm spStx (some (mkApp (mkConst ``BitVec) (mkNatLit 64)))
      let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
      let onExit := tgt.getArg! 0; let pc := tgt.getArg! 1
      let preActual := tgt.getArg! 2; let post := tgt.getArg! 3
      let some rbAct := findRegsOwnF? preActual | throwError "sponge_match_exit_fast: no regsOwn"
      let fnTy ← mkArrow (mkConst ``AtomSep.MachineRegs) (mkConst ``AtomSep.SepProp)
      let targetFn ← elabTermEnsuringType targetFnStx (some fnTy)
      let targetPre := (mkApp targetFn rbAct).headBeta
      let stackName ← resolveGlobalConstNoOverload stackId
      let targetUnf ← expandStackF stackName targetPre
      let some rbTarget := findRegsOwnF? targetUnf | throwError "sponge_match_exit_fast: no target regsOwn"
      let tgtAtoms := collectAtomsF targetUnf
      let mut scratchOffs : Array (Nat × Expr) := #[]
      let mut laneOffs : Array (Nat × Expr × Expr) := #[]
      for a in tgtAtoms do
        if a.isAppOfArity ``SampleNttLoopKeccakBase.scratchSlot 1 then
          let sa := a.getArg! 0
          let some offN ← parseSpAddOffF? sp sa | throwError m!"bad scratch addr {sa}"
          scratchOffs := scratchOffs.push (offN, sa)
        else if let some (la, tv) := parsePtsTo128F? a then
          if let some offN ← parseSpAddOffF? sp la then
            laneOffs := laneOffs.push (offN, la, tv)
      let mut touchedAtoms : Array Expr := #[]
      let mut untouchedAtoms : Array Expr := #[]
      for a in collectAtomsF preActual do
        let mut isTouched := false
        if a.isAppOfArity ``AtomSep.regsOwn 1 then
          isTouched := true
        else if let some (addr, actVal) := parsePtsTo128F? a then
          if let some offN ← parseSpAddOffF? sp addr then
            if scratchOffs.any (·.1 == offN) ||
               laneOffs.any (fun (o, lAddr, tv) => o == offN && !(addr == lAddr && actVal == tv)) then
              isTouched := true
        if isTouched then touchedAtoms := touchedAtoms.push a
        else untouchedAtoms := untouchedAtoms.push a
      let touchedChain := mkSepChainF touchedAtoms
      let untouchedChain := mkSepChainF untouchedAtoms
      let mid1 := mkApp2 (mkConst ``AtomSep.sepConj) touchedChain untouchedChain
      let hSplit ← provePermAbstract preActual mid1
      let (touchedNorm, hNormT, eqGoals) ← rewriteTreeF sp touchedChain rbTarget scratchOffs laneOffs
      let mid2 := mkApp2 (mkConst ``AtomSep.sepConj) touchedNorm untouchedChain
      let hNorm := mkAppN (mkConst ``AtomSep.sepConj_mono_left) #[touchedChain, touchedNorm, untouchedChain, hNormT]
      let hPerm ← provePermAbstract mid2 targetUnf
      let hFull := mkAppN (mkConst ``AtomSep.Entails.trans)
        #[preActual, mid1, targetPre, hSplit,
          mkAppN (mkConst ``AtomSep.Entails.trans) #[mid1, mid2, targetPre, hNorm, hPerm]]
      let mCont ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``AtomSep.Reaches) onExit pc targetPre post)
      g.assign (mkAppN (mkConst ``AtomSep.Reaches.mono_pre) #[onExit, pc, preActual, targetPre, post, hFull, mCont])
      replaceMainGoal (mCont.mvarId! :: eqGoals.toList)

open Lean Meta Elab Tactic in
local elab "sponge_focus_offs_fast" ppSpace spStx:term:max ppSpace "[" offsStx:num,* "]" : tactic =>
  withMainContext do
    let g ← getMainGoal
    g.withContext do
      let sp ← elabTerm spStx (some (mkApp (mkConst ``BitVec) (mkNatLit 64)))
      let keepOffs : Array Nat := offsStx.getElems.map (·.getNat)
      let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
      let onExit := tgt.getArg! 0; let pc := tgt.getArg! 1
      let preActual := tgt.getArg! 2; let post := tgt.getArg! 3
      let atoms := collectAtomsF preActual
      let mut keepAtoms : Array Expr := #[]
      let mut frameAtoms : Array Expr := #[]
      for a in atoms do
        let ac := a.cleanupAnnotations
        let keep ←
          if (ac.isAppOfArity ``AtomSep.ObjLink.CodeAtomLoaded 2 &&
              !(ac.getArg! 0).cleanupAnnotations.isConstOf ``Encaps1Defs.encapsulate1SerializedAtom) ||
             ac.isAppOfArity ``AtomSep.regsOwn 1 then
            pure true
          else if ac.isAppOfArity ``AtomSep.ptsTo 3 || ac.isAppOfArity ``AtomSep.ptsToUninit 2 then
            match ← parseSpAddOffF? sp (ac.getArg! 0) with
            | some offN => pure (keepOffs.contains offN)
            | none => pure true
          else pure false
        if keep then keepAtoms := keepAtoms.push a
        else frameAtoms := frameAtoms.push a
      let rChain := mkSepChainF frameAtoms
      let targetPre := mkSepChainF (keepAtoms.push rChain)
      let hPerm ← provePermAbstract preActual targetPre
      let sepTy := mkConst ``AtomSep.SepProp
      let subTy ← withLocalDeclD `R_bg sepTy fun rVar => do
        let eqTy ← mkEq rVar rChain
        withLocalDeclD `hR_bg eqTy fun hEqVar => do
          let preFoc := mkSepChainF (keepAtoms.push rVar)
          mkForallFVars #[rVar, hEqVar] (mkApp4 (mkConst ``AtomSep.Reaches) onExit pc preFoc post)
      let mSub ← mkFreshExprSyntheticOpaqueMVar subTy
      let hRefl ← mkEqRefl rChain
      let contPrf := mkApp2 mSub rChain hRefl
      g.assign (mkAppN (mkConst ``AtomSep.Reaches.mono_pre) #[onExit, pc, preActual, targetPre, post, hPerm, contPrf])
      replaceMainGoal [mSub.mvarId!]

public section

open Arm64 (leBytes64 leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  MachineRegs SimdRegs SepProp Reaches AbiCallOk StackBelow
  regsOwn ptsTo ptsToUninit ptsTo_append ptsToUninit_add
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.MuslRust (memset_uninit_sym_ok)
open LibsignalBinary.Generated.Crypto (libcrux_ml_kem_cst16_off0Atom libcrux_ml_kem_cst16_off10Atom libcrux_ml_kem_cst16_off20Atom)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs (
  encapsulate1SerializedAtom Encaps1Placement Encaps1LoadedCtx ctx_ser ctx_memset dup_ctx_roData
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Prologue (
  seedDupVec seedDupSlots sampleNttConstSlots sampleNttOuterRegs
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase (
  sAbs colState0 sampleNttConstKeep cst0Vec cst10Vec cst20Vec ctx_rc seedDupVec_eq_dualLane
  zero_eq_dualLane_colState0 fneg0_eq_dualLane_colState0 rawSlots16 materialize_rawSlots16
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccakRcAtom dualLane lane64_dualLane)
open LibsignalBinary.Proofs.Crypto.MlKem.SimdEval (ext_lane64)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom shiftPl codeAtomLoaded_subslice_noRelocs)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopDefs (
  shake128InitState_getD keccakAbsorb_shake128_seed34
)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase (scratchSlot)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec (packHalfwordsLE)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Keccak (
  e10Regs e10EntryStack e10ExitStack step_e10_loop
  e11Regs e11EntryStack e11ExitStack step_e11_loop
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Keccak (
  e12Regs e12EntryStack e12ExitStack step_e12_loop
  e13Regs e13EntryStack e13ExitStack step_e13_loop
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Keccak (
  e14Regs e14EntryStack e14ExitStack step_e14_loop
  e15Regs e15EntryStack e15ExitStack step_e15_loop
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (KeccakState keccakF1600)

/-! ## 1. Post-Sponge (`+0x1be8`) Register & Stack Invariant -/

/-- Register file at `+0x1be8` after all 6 sponge loops `E1#0..E1#5`. -/
@[expose] def sponge6ExitRegs (rb : MachineRegs) (pl : LinkPlacement) (sp : BitVec 64) (r : Nat)
    (_sA1 _sB1 _sC1 _sA2 _sB2 _sC2 _sA3 _sB3 sC3 : KeccakState) : MachineRegs :=
  { rb with
    sp := sp, x8 := 0xc0#64, x19 := pl.atomAddr keccakRcAtom.id,
    x20 := sp + 0x10d0#64, x21 := sp + 0x30c0#64, x22 := BitVec.ofNat 64 r,
    x23 := sp + 0x9b8#64, x24 := 544#64, x25 := sp + 0x37c8#64,
    x26 := (sp + 0x36c0#64) + 11#64, x27 := 256#64, x28 := sp + 0x36c0#64, x29 := sp + 0x4240#64,
    simd := SimdRegs.mk
      rb.simd.v0 rb.simd.v1 rb.simd.v2 rb.simd.v3
      rb.simd.v4 rb.simd.v5 (dualLane sC3 sC3 12) (dualLane sC3 sC3 20)
      (dualLane sC3 sC3 4) rb.simd.v9 (dualLane sC3 sC3 24) (dualLane sC3 sC3 21)
      rb.simd.v12 (dualLane sC3 sC3 17) (dualLane sC3 sC3 9) (dualLane sC3 sC3 15)
      (dualLane sC3 sC3 0) (dualLane sC3 sC3 16) rb.simd.v18 (dualLane sC3 sC3 14)
      rb.simd.v20 (dualLane sC3 sC3 2) rb.simd.v22 (dualLane sC3 sC3 11)
      rb.simd.v24 rb.simd.v25 (dualLane sC3 sC3 18) rb.simd.v27
      rb.simd.v28 rb.simd.v29 (dualLane sC3 sC3 19) (dualLane sC3 sC3 22) }

private theorem sponge6ExitRegs_idem (rb : MachineRegs) (pl : LinkPlacement) (sp : BitVec 64) (r : Nat)
    (sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3 : KeccakState) :
    sponge6ExitRegs (sponge6ExitRegs rb pl sp r sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3)
      pl sp r sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3 =
    sponge6ExitRegs rb pl sp r sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3 := rfl

/-- All `128 × 16`-byte stack slots in `[sp + 0x60 .. sp + 0x150) ∪ [sp + 0x1a0 .. sp + 0x8b0)` at `+0x1be8`. -/
@[expose] def sponge6ExitStack (sp : BitVec 64)
    (sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3 : KeccakState) : SepProp :=
  ptsTo (sp + 0x60#64) .full (leBytes128 (dualLane sC2 sC2 20)) ∗ ptsTo (sp + 0x70#64) .full (leBytes128 (dualLane sC2 sC2 0)) ∗
  ptsTo (sp + 0x80#64) .full (leBytes128 (dualLane sC2 sC2 15)) ∗ ptsTo (sp + 0x90#64) .full (leBytes128 (dualLane sC2 sC2 10)) ∗
  ptsTo (sp + 0xa0#64) .full (leBytes128 (dualLane sC2 sC2 16)) ∗ ptsTo (sp + 0xb0#64) .full (leBytes128 (dualLane sC2 sC2 5)) ∗
  ptsTo (sp + 0xc0#64) .full (leBytes128 (dualLane sC2 sC2 17)) ∗ ptsTo (sp + 0xd0#64) .full (leBytes128 (dualLane sC2 sC2 11)) ∗
  ptsTo (sp + 0xe0#64) .full (leBytes128 (dualLane sC2 sC2 6)) ∗ ptsTo (sp + 0xf0#64) .full (leBytes128 (dualLane sC2 sC2 1)) ∗
  ptsTo (sp + 0x100#64) .full (leBytes128 (dualLane sC2 sC2 12)) ∗ ptsTo (sp + 0x110#64) .full (leBytes128 (dualLane sC2 sC2 18)) ∗
  ptsTo (sp + 0x120#64) .full (leBytes128 (dualLane sC2 sC2 2)) ∗ ptsTo (sp + 0x130#64) .full (leBytes128 (dualLane sC2 sC2 14)) ∗
  ptsTo (sp + 0x140#64) .full (leBytes128 (dualLane sA2 sB2 20)) ∗ ptsTo (sp + 0x1a0#64) .full (leBytes128 (dualLane sA2 sB2 0)) ∗
  ptsTo (sp + 0x1b0#64) .full (leBytes128 (dualLane sA2 sB2 10)) ∗ ptsTo (sp + 0x1c0#64) .full (leBytes128 (dualLane sA2 sB2 5)) ∗
  ptsTo (sp + 0x1d0#64) .full (leBytes128 (dualLane sA2 sB2 15)) ∗ ptsTo (sp + 0x1e0#64) .full (leBytes128 (dualLane sA2 sB2 6)) ∗
  ptsTo (sp + 0x1f0#64) .full (leBytes128 (dualLane sA2 sB2 16)) ∗ ptsTo (sp + 0x200#64) .full (leBytes128 (dualLane sA2 sB2 11)) ∗
  ptsTo (sp + 0x210#64) .full (leBytes128 (dualLane sA2 sB2 12)) ∗ ptsTo (sp + 0x220#64) .full (leBytes128 (dualLane sA2 sB2 7)) ∗
  ptsTo (sp + 0x230#64) .full (leBytes128 (dualLane sA2 sB2 18)) ∗ ptsTo (sp + 0x240#64) .full (leBytes128 (dualLane sC1 sC1 20)) ∗
  ptsTo (sp + 0x250#64) .full (leBytes128 (dualLane sC1 sC1 0)) ∗ ptsTo (sp + 0x260#64) .full (leBytes128 (dualLane sC1 sC1 15)) ∗
  ptsTo (sp + 0x270#64) .full (leBytes128 (dualLane sC1 sC1 5)) ∗ ptsTo (sp + 0x280#64) .full (leBytes128 (dualLane sC1 sC1 10)) ∗
  ptsTo (sp + 0x290#64) .full (leBytes128 (dualLane sC1 sC1 16)) ∗ ptsTo (sp + 0x2a0#64) .full (leBytes128 (dualLane sC1 sC1 17)) ∗
  ptsTo (sp + 0x2b0#64) .full (leBytes128 (dualLane sC1 sC1 11)) ∗ ptsTo (sp + 0x2c0#64) .full (leBytes128 (dualLane sC1 sC1 12)) ∗
  ptsTo (sp + 0x2d0#64) .full (leBytes128 (dualLane sC1 sC1 18)) ∗ ptsTo (sp + 0x2e0#64) .full (leBytes128 (dualLane sC1 sC1 7)) ∗
  ptsTo (sp + 0x2f0#64) .full (leBytes128 (dualLane sC1 sC1 3)) ∗ ptsTo (sp + 0x300#64) .full (leBytes128 (dualLane sA1 sB1 0)) ∗
  ptsTo (sp + 0x310#64) .full (leBytes128 (dualLane sA1 sB1 15)) ∗ ptsTo (sp + 0x320#64) .full (leBytes128 (dualLane sA1 sB1 20)) ∗
  ptsTo (sp + 0x330#64) .full (leBytes128 (dualLane sA1 sB1 10)) ∗ ptsTo (sp + 0x340#64) .full (leBytes128 (dualLane sA1 sB1 16)) ∗
  ptsTo (sp + 0x350#64) .full (leBytes128 (dualLane sA1 sB1 12)) ∗ ptsTo (sp + 0x360#64) .full (leBytes128 (dualLane sA1 sB1 1)) ∗
  ptsTo (sp + 0x370#64) .full (leBytes128 (dualLane sA1 sB1 5)) ∗ ptsTo (sp + 0x380#64) .full (leBytes128 (dualLane sA1 sB1 11)) ∗
  ptsTo (sp + 0x390#64) .full (leBytes128 (dualLane sA1 sB1 6)) ∗ ptsTo (sp + 0x3a0#64) .full (leBytes128 (dualLane sA1 sB1 2)) ∗
  ptsTo (sp + 0x3b0#64) .full (leBytes128 (dualLane sA1 sB1 18)) ∗ ptsTo (sp + 0x3c0#64) .full (leBytes128 (dualLane sA1 sB1 3)) ∗
  ptsTo (sp + 0x3d0#64) .full (leBytes128 (dualLane sA1 sB1 13)) ∗ ptsTo (sp + 0x3e0#64) .full (leBytes128 (dualLane sA1 sB1 14)) ∗
  ptsTo (sp + 0x3f0#64) .full (leBytes128 (dualLane sA3 sB3 20)) ∗ ptsTo (sp + 0x400#64) .full (leBytes128 (dualLane sA3 sB3 0)) ∗
  ptsTo (sp + 0x410#64) .full (leBytes128 (dualLane sA3 sB3 10)) ∗ ptsTo (sp + 0x420#64) .full (leBytes128 (dualLane sA3 sB3 5)) ∗
  ptsTo (sp + 0x430#64) .full (leBytes128 (dualLane sA3 sB3 16)) ∗ ptsTo (sp + 0x440#64) .full (leBytes128 (dualLane sA3 sB3 11)) ∗
  ptsTo (sp + 0x450#64) .full (leBytes128 (dualLane sA3 sB3 12)) ∗ ptsTo (sp + 0x460#64) .full (leBytes128 (dualLane sA3 sB3 17)) ∗
  ptsTo (sp + 0x470#64) .full (leBytes128 (dualLane sA3 sB3 6)) ∗ scratchSlot (sp + 0x480#64) ∗
  ptsTo (sp + 0x490#64) .full (leBytes128 (dualLane sA3 sB3 21)) ∗ scratchSlot (sp + 0x4a0#64) ∗
  ptsTo (sp + 0x4b0#64) .full (leBytes128 (dualLane sC2 sC2 13)) ∗ ptsTo (sp + 0x4c0#64) .full (leBytes128 (dualLane sC2 sC2 19)) ∗
  ptsTo (sp + 0x4d0#64) .full (leBytes128 (dualLane sC2 sC2 9)) ∗ ptsTo (sp + 0x4e0#64) .full (leBytes128 (dualLane sC2 sC2 4)) ∗
  ptsTo (sp + 0x4f0#64) .full (leBytes128 (dualLane sA2 sB2 1)) ∗ ptsTo (sp + 0x500#64) .full (leBytes128 (dualLane sA2 sB2 2)) ∗
  ptsTo (sp + 0x510#64) .full (leBytes128 (dualLane sC1 sC1 1)) ∗ ptsTo (sp + 0x520#64) .full (leBytes128 (dualLane sC1 sC1 6)) ∗
  ptsTo (sp + 0x530#64) .full (leBytes128 (dualLane sC2 sC2 3)) ∗ ptsTo (sp + 0x540#64) .full (leBytes128 (dualLane sA2 sB2 17)) ∗
  ptsTo (sp + 0x550#64) .full (leBytes128 (dualLane sA2 sB2 19)) ∗ ptsTo (sp + 0x560#64) .full (leBytes128 (dualLane sA2 sB2 13)) ∗
  ptsTo (sp + 0x570#64) .full (leBytes128 (dualLane sA2 sB2 9)) ∗ ptsTo (sp + 0x580#64) .full (leBytes128 (dualLane sA2 sB2 14)) ∗
  ptsTo (sp + 0x590#64) .full (leBytes128 (dualLane sC1 sC1 19)) ∗ ptsTo (sp + 0x5a0#64) .full (leBytes128 (dualLane sC1 sC1 13)) ∗
  ptsTo (sp + 0x5b0#64) .full (leBytes128 (dualLane sC1 sC1 8)) ∗ ptsTo (sp + 0x5c0#64) .full (leBytes128 (dualLane sC1 sC1 14)) ∗
  ptsTo (sp + 0x5d0#64) .full (leBytes128 (dualLane sC1 sC1 9)) ∗ ptsTo (sp + 0x5e0#64) .full (leBytes128 (dualLane sA1 sB1 17)) ∗
  ptsTo (sp + 0x5f0#64) .full (leBytes128 (dualLane sA2 sB2 3)) ∗ ptsTo (sp + 0x600#64) .full (leBytes128 (dualLane sA1 sB1 7)) ∗
  ptsTo (sp + 0x610#64) .full (leBytes128 (dualLane sA1 sB1 19)) ∗ ptsTo (sp + 0x620#64) .full (leBytes128 (dualLane sC3 sC3 10)) ∗
  ptsTo (sp + 0x630#64) .full (leBytes128 (dualLane sC3 sC3 5)) ∗ ptsTo (sp + 0x640#64) .full (leBytes128 (dualLane sC3 sC3 6)) ∗
  ptsTo (sp + 0x650#64) .full (leBytes128 (dualLane sC3 sC3 7)) ∗ scratchSlot (sp + 0x660#64) ∗
  ptsTo (sp + 0x670#64) .full (leBytes128 (dualLane sC3 sC3 13)) ∗ ptsTo (sp + 0x680#64) .full (leBytes128 (dualLane sC3 sC3 3)) ∗
  ptsTo (sp + 0x690#64) .full (leBytes128 (dualLane sA3 sB3 1)) ∗ ptsTo (sp + 0x6a0#64) .full (leBytes128 (dualLane sA3 sB3 13)) ∗
  ptsTo (sp + 0x6b0#64) .full (leBytes128 (dualLane sC2 sC2 7)) ∗ ptsTo (sp + 0x6c0#64) .full (leBytes128 (dualLane sC2 sC2 8)) ∗
  ptsTo (sp + 0x6d0#64) .full (leBytes128 (dualLane sC1 sC1 4)) ∗ scratchSlot (sp + 0x6e0#64) ∗
  ptsTo (sp + 0x6f0#64) .full (leBytes128 (dualLane sA1 sB1 8)) ∗ scratchSlot (sp + 0x700#64) ∗
  ptsTo (sp + 0x710#64) .full (leBytes128 (dualLane sA1 sB1 9)) ∗ ptsTo (sp + 0x720#64) .full (leBytes128 (dualLane sA3 sB3 15)) ∗
  ptsTo (sp + 0x730#64) .full (leBytes128 (dualLane sA2 sB2 8)) ∗ ptsTo (sp + 0x740#64) .full (leBytes128 (dualLane sA2 sB2 4)) ∗
  ptsTo (sp + 0x750#64) .full (leBytes128 (dualLane sA1 sB1 4)) ∗ ptsTo (sp + 0x760#64) .full (leBytes128 (dualLane sA3 sB3 7)) ∗
  ptsTo (sp + 0x770#64) .full (leBytes128 (dualLane sA3 sB3 23)) ∗ ptsTo (sp + 0x780#64) .full (leBytes128 (dualLane sC3 sC3 8)) ∗
  ptsTo (sp + 0x790#64) .full (leBytes128 (dualLane sA3 sB3 18)) ∗ ptsTo (sp + 0x7a0#64) .full (leBytes128 (dualLane sA3 sB3 8)) ∗
  ptsTo (sp + 0x7b0#64) .full (leBytes128 (dualLane sA3 sB3 9)) ∗ scratchSlot (sp + 0x7c0#64) ∗
  ptsTo (sp + 0x7d0#64) .full (leBytes128 (dualLane sC3 sC3 1)) ∗ ptsTo (sp + 0x7e0#64) .full (leBytes128 (dualLane sA3 sB3 2)) ∗
  scratchSlot (sp + 0x7f0#64) ∗ scratchSlot (sp + 0x800#64) ∗
  scratchSlot (sp + 0x810#64) ∗ scratchSlot (sp + 0x820#64) ∗
  ptsTo (sp + 0x830#64) .full (leBytes128 (dualLane sA3 sB3 19)) ∗ ptsTo (sp + 0x840#64) .full (leBytes128 (dualLane sA3 sB3 22)) ∗
  ptsTo (sp + 0x850#64) .full (leBytes128 (dualLane sA3 sB3 3)) ∗ ptsTo (sp + 0x860#64) .full (leBytes128 (dualLane sA3 sB3 14)) ∗
  ptsTo (sp + 0x870#64) .full (leBytes128 (dualLane sA3 sB3 24)) ∗ ptsTo (sp + 0x880#64) .full (leBytes128 (dualLane sC1 sC1 2)) ∗
  ptsTo (sp + 0x890#64) .full (leBytes128 (dualLane sA3 sB3 4)) ∗ ptsTo (sp + 0x8a0#64) .full (leBytes128 (dualLane sC3 sC3 23))

/-! ## 2. Relocation-Free Straight-Line Sub-Atoms (`+0x0504 .. +0x18a8`) -/

private theorem parent_len_ser : encapsulate1SerializedAtom.bytes.length = 31732 := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]; rfl

private theorem fast_slice_eq {xs sub : List (BitVec 8)} {start len : Nat}
    (hlen : AtomSep.Process.fastLenBytes sub = len := by rfl)
    (hm : (AtomSep.Process.fastMatchBytes sub (AtomSep.Process.fastDropBytes start xs)).isSome = true := by rfl) :
    sub = (xs.drop start).take len := by
  cases h : AtomSep.Process.fastMatchBytes sub (AtomSep.Process.fastDropBytes start xs) with
  | none => simp [h] at hm
  | some rem =>
    have hdrop := AtomSep.Process.fastMatchBytes_sound sub h
    rw [AtomSep.Process.fastDropBytes_eq_drop] at hdrop
    rw [AtomSep.Process.fastLenBytes_eq_length] at hlen
    rw [hdrop, ← hlen, List.take_left]

private theorem sponge_norel_win :
    encapsulate1SerializedAtom.relocs.all (fun r => decide (r.offset < 0x528 ∨ 0x18a8 ≤ r.offset)) = true := by
  decide

private theorem sponge_norel {start len : Nat}
    (hge : 0x528 ≤ start := by decide) (hle : start + len ≤ 0x18a8 := by decide) :
    encapsulate1SerializedAtom.relocs.all (fun r => decide (r.offset < start ∨ start + len ≤ r.offset)) = true := by
  have hwin := List.all_eq_true.mp sponge_norel_win
  rw [List.all_eq_true]
  intro r hr
  have h := of_decide_eq_true (hwin r hr)
  exact decide_eq_true (by omega)

private def sheadBytes : List (BitVec 8) :=
  slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x504 0x20
private def b0Bytes : List (BitVec 8) :=
  slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x528 0x8c
private def b1Bytes : List (BitVec 8) :=
  slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x8c8 0xac
private def b2Bytes : List (BitVec 8) :=
  slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0xc94 0xb8
private def b3Bytes : List (BitVec 8) :=
  slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x1080 0x7c
private def b4Bytes : List (BitVec 8) :=
  slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x1428 0xac
private def b5Bytes : List (BitVec 8) :=
  slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x180c 0x9c

private noncomputable def checkSlicesE1Sp (xs : List (BitVec 8)) (pos : Nat) :
    List (Nat × List (BitVec 8)) → Bool
  | [] => true
  | (start, target) :: rest =>
    let xs' := AtomSep.Process.fastDropBytes (start - pos) xs
    (AtomSep.Process.fastMatchBytes target xs').isSome && checkSlicesE1Sp xs' start rest

private def SlicesMatchE1Sp (orig : List (BitVec 8)) : List (Nat × List (BitVec 8)) → Prop
  | [] => True
  | (start, target) :: rest =>
    target = (orig.drop start).take target.length ∧ SlicesMatchE1Sp orig rest

private def slicesSortedE1Sp (pos : Nat) : List (Nat × List (BitVec 8)) → Bool
  | [] => true
  | (start, _) :: rest => decide (pos ≤ start) && slicesSortedE1Sp start rest

private theorem checkSlicesE1Sp_sound :
    ∀ (orig : List (BitVec 8)) (pos : Nat) (slices : List (Nat × List (BitVec 8))),
      slicesSortedE1Sp pos slices = true →
      checkSlicesE1Sp (orig.drop pos) pos slices = true →
      SlicesMatchE1Sp orig slices
  | _, _, [], _, _ => trivial
  | orig, pos, (start, target) :: rest, hsort, hchk => by
    simp only [slicesSortedE1Sp, Bool.and_eq_true, decide_eq_true_eq] at hsort
    simp only [checkSlicesE1Sp, Bool.and_eq_true] at hchk
    have hdrop : AtomSep.Process.fastDropBytes (start - pos) (orig.drop pos) = orig.drop start := by
      rw [AtomSep.Process.fastDropBytes_eq_drop, List.drop_drop, Nat.add_sub_cancel' hsort.1]
    refine ⟨?_, ?_⟩
    · have h1 := hchk.1
      rw [hdrop] at h1
      cases hm : AtomSep.Process.fastMatchBytes target (orig.drop start) with
      | none => simp [hm] at h1
      | some rem =>
        have hs := AtomSep.Process.fastMatchBytes_sound target hm
        rw [hs, List.take_left]
    · exact checkSlicesE1Sp_sound orig start rest hsort.2 (hdrop ▸ hchk.2)

private theorem slice_eq_of_len_e1sp {orig target : List (BitVec 8)} {start len : Nat}
    (hm : target = (orig.drop start).take target.length)
    (hl : AtomSep.Process.fastLenBytes target = len := by rfl) :
    target = (orig.drop start).take len := by
  rw [AtomSep.Process.fastLenBytes_eq_length] at hl; exact hl ▸ hm

set_option maxRecDepth 8000 in
private theorem e1sp_all_slices : SlicesMatchE1Sp encapsulate1SerializedAtom.bytes
    [(0x504, sheadBytes), (0x528, b0Bytes), (0x8c8, b1Bytes), (0xc94, b2Bytes),
     (0x1080, b3Bytes), (0x1428, b4Bytes), (0x180c, b5Bytes)] :=
  checkSlicesE1Sp_sound encapsulate1SerializedAtom.bytes 0 _ (by decide) rfl

private def sheadAtom : AtomSep.ObjLink.CodeAtom := subAtom 243 sheadBytes
private def b0Atom : AtomSep.ObjLink.CodeAtom := subAtom 244 b0Bytes
private def b1Atom : AtomSep.ObjLink.CodeAtom := subAtom 245 b1Bytes
private def b2Atom : AtomSep.ObjLink.CodeAtom := subAtom 246 b2Bytes
private def b3Atom : AtomSep.ObjLink.CodeAtom := subAtom 247 b3Bytes
private def b4Atom : AtomSep.ObjLink.CodeAtom := subAtom 248 b4Bytes
private def b5Atom : AtomSep.ObjLink.CodeAtom := subAtom 249 b5Bytes

#derive_ntt_cached_sp sheadAtom
#derive_ntt_cached_sp b0Atom
#derive_ntt_cached_sp b1Atom
#derive_ntt_cached_sp b2Atom
#derive_ntt_cached_sp b3Atom
#derive_ntt_cached_sp b4Atom
#derive_ntt_cached_sp b5Atom

private theorem cal_shead (pl : LinkPlacement) : Encaps1LoadedCtx pl ⊢
    CodeAtomLoaded sheadAtom (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x504#64)) :=
  (ctx_ser pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 243) (start := 0x504) (len := 0x20)
    (slice_eq_of_len_e1sp e1sp_all_slices.1) (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) (by decide))

private theorem cal_b0 (pl : LinkPlacement) : CodeAtomLoaded encapsulate1SerializedAtom pl ⊢
    CodeAtomLoaded b0Atom (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x528#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 244) (start := 0x528) (len := 0x8c)
    (slice_eq_of_len_e1sp e1sp_all_slices.2.1) (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) sponge_norel

private theorem cal_b1 (pl : LinkPlacement) : CodeAtomLoaded encapsulate1SerializedAtom pl ⊢
    CodeAtomLoaded b1Atom (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x8c8#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 245) (start := 0x8c8) (len := 0xac)
    (slice_eq_of_len_e1sp e1sp_all_slices.2.2.1) (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) sponge_norel

private theorem cal_b2 (pl : LinkPlacement) : CodeAtomLoaded encapsulate1SerializedAtom pl ⊢
    CodeAtomLoaded b2Atom (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0xc94#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 246) (start := 0xc94) (len := 0xb8)
    (slice_eq_of_len_e1sp e1sp_all_slices.2.2.2.1) (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) sponge_norel

private theorem cal_b3 (pl : LinkPlacement) : CodeAtomLoaded encapsulate1SerializedAtom pl ⊢
    CodeAtomLoaded b3Atom (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x1080#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 247) (start := 0x1080) (len := 0x7c)
    (slice_eq_of_len_e1sp e1sp_all_slices.2.2.2.2.1) (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) sponge_norel

private theorem cal_b4 (pl : LinkPlacement) : CodeAtomLoaded encapsulate1SerializedAtom pl ⊢
    CodeAtomLoaded b4Atom (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x1428#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 248) (start := 0x1428) (len := 0xac)
    (slice_eq_of_len_e1sp e1sp_all_slices.2.2.2.2.2.1) (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) sponge_norel

private theorem cal_b5 (pl : LinkPlacement) : CodeAtomLoaded encapsulate1SerializedAtom pl ⊢
    CodeAtomLoaded b5Atom (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x180c#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 249) (start := 0x180c) (len := 0x9c)
    (slice_eq_of_len_e1sp e1sp_all_slices.2.2.2.2.2.2.1) (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) sponge_norel

/-! ## 3. Stepping `E1#0..E1#5` (`+0x0528 -> +0x1be8`) and Row Header (`+0x0504 -> +0x1be8`) -/

private theorem split_dc8 (sp : BitVec 64) :
    ptsToUninit (sp + 0xdc8#64) 0xd0 =
      (ptsToUninit (sp + 0xdc8#64) 16 ∗ ptsToUninit ((sp + 0xdc8#64) + 0x10#64) 32 ∗
       ptsToUninit ((sp + 0xdc8#64) + 0x30#64) 32 ∗ ptsToUninit ((sp + 0xdc8#64) + 0x50#64) 32 ∗
       ptsToUninit ((sp + 0xdc8#64) + 0x70#64) 32 ∗ ptsToUninit ((sp + 0xdc8#64) + 0x90#64) 32 ∗
       ptsToUninit ((sp + 0xdc8#64) + 0xb0#64) 32) := by
  let a := sp + 0xdc8#64
  have ao : ∀ (m k : Nat), (a + BitVec.ofNat 64 m) + BitVec.ofNat 64 k = a + BitVec.ofNat 64 (m + k) := by
    intro m k; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  change ptsToUninit a 0xd0 = _
  rw [show (0xd0 : Nat) = 16 + 192 from rfl, ptsToUninit_add (by decide),
      show (192 : Nat) = 32 + 160 from rfl, ptsToUninit_add (by decide), ao 0x10 32,
      show (160 : Nat) = 32 + 128 from rfl, ptsToUninit_add (by decide), ao 0x30 32,
      show (128 : Nat) = 32 + 96 from rfl, ptsToUninit_add (by decide), ao 0x50 32,
      show (96 : Nat) = 32 + 64 from rfl, ptsToUninit_add (by decide), ao 0x70 32]
  conv => lhs; rhs; rhs; rhs; rhs; rhs; arg 2; rw [show (64 : Nat) = 32 + 32 from rfl]
  rw [ptsToUninit_add (by decide), ao 0x90 32]

private theorem readReg64_22 (rb : MachineRegs) :
    rb.readReg64 (Arm64.Reg.fromZRBits 22#5) = rb.x22 := rfl

private theorem pad4_eq_dualLane_01 (seed : List (BitVec 8)) {r : Nat} (hr : r < 3) :
    Ntt768SimdBase.simdZip1_2d
      (((Ntt768SimdBase.simdIns8 0#128 0 (BitVec.truncate 8 (BitVec.ofNat 64 r)) ^^^
        160963658725094870944756432904323103#128) &&& cst0Vec) ^^^
        160963658725094870944756432904323103#128)
      (((Ntt768SimdBase.simdIns8 0#128 0 (BitVec.truncate 8 (BitVec.ofNat 64 r)) ^^^
        cst10Vec) &&& cst0Vec) ^^^ cst10Vec) =
      dualLane (colState0 seed r 0) (colState0 seed r 1) 4 := by
  apply ext_lane64 <;> (
    simp [lane64_dualLane, colState0, cst0Vec, cst10Vec,
      shake128InitState_getD seed _ _ (by decide : 4 < 25)]
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;> decide)

private theorem pad_b1_4 (seed : List (BitVec 8)) {r : Nat} (hr : r < 3) :
    Ntt768SimdBase.dup2x64 (HookDischarge.CryptoMlKem.Poly.Lane16.lane64
      (((Ntt768SimdBase.simdIns8 0#128 0 (BitVec.truncate 8 (BitVec.ofNat 64 r)) ^^^
        cst20Vec) &&& cst0Vec) ^^^ cst20Vec) ⟨0, by decide⟩) =
      dualLane (colState0 seed r 2) (colState0 seed r 2) 4 := by
  apply ext_lane64 <;> (
    simp [lane64_dualLane, colState0, cst0Vec, cst20Vec,
      shake128InitState_getD seed _ _ (by decide : 4 < 25)]
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;> decide)

private theorem pad_b1_5 (seed : List (BitVec 8)) {r : Nat} (hr : r < 3) :
    Ntt768SimdBase.dup2x64 (HookDischarge.CryptoMlKem.Poly.Lane16.lane64
      (((Ntt768SimdBase.simdIns8 0#128 0 (BitVec.truncate 8 (BitVec.ofNat 64 r)) ^^^
        cst20Vec) &&& cst0Vec) ^^^ cst20Vec) ⟨1, by decide⟩) =
      dualLane (colState0 seed r 2) (colState0 seed r 2) 5 := by
  apply ext_lane64 <;> (
    simp [lane64_dualLane, colState0, cst0Vec, cst20Vec,
      shake128InitState_getD seed _ _ (by decide : 5 < 25)]
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;> decide)

attribute [local irreducible] seedDupVec dualLane Ntt768SimdBase.simdFneg2d Ntt768SimdBase.dup2x64

private theorem cst20_bytes_eq : libcrux_ml_kem_cst16_off20Atom.bytes = leBytes128 cst20Vec := by decide
private theorem cst10_bytes_eq : libcrux_ml_kem_cst16_off10Atom.bytes = leBytes128 cst10Vec := by decide
private theorem cst0_bytes_eq : libcrux_ml_kem_cst16_off0Atom.bytes = leBytes128 cst0Vec := by decide

private theorem reaches_dc8_zero_to_uninit {onExit : ProcessOutcome → Prop} {pc sp : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ptsToUninit (sp + 0xdc8#64) 0xd0 ∗ R) post) :
    Reaches onExit pc
      ((ptsTo (sp + 0xdc8#64) .full (leBytes128 0#128) ∗
        ptsTo ((sp + 0xdc8#64) + 0x10#64) .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
        ptsTo ((sp + 0xdc8#64) + 0x30#64) .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
        ptsTo ((sp + 0xdc8#64) + 0x50#64) .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
        ptsTo ((sp + 0xdc8#64) + 0x70#64) .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
        ptsTo ((sp + 0xdc8#64) + 0x90#64) .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
        ptsTo ((sp + 0xdc8#64) + 0xb0#64) .full (leBytes128 0#128 ++ leBytes128 0#128)) ∗ R) post := by
  have hz16 : (leBytes128 0#128).length = 16 := AtomSep.length_leBytes128 _
  have hz32 : (leBytes128 0#128 ++ leBytes128 0#128).length = 32 := by simp
  sep_apply (AtomSep.stackFrame_ptsTo_to_uninit_len (addr := sp + 0xdc8#64) hz16)
  sep_apply (AtomSep.stackFrame_ptsTo_to_uninit_len (addr := (sp + 0xdc8#64) + 0x10#64) hz32)
  sep_apply (AtomSep.stackFrame_ptsTo_to_uninit_len (addr := (sp + 0xdc8#64) + 0x30#64) hz32)
  sep_apply (AtomSep.stackFrame_ptsTo_to_uninit_len (addr := (sp + 0xdc8#64) + 0x50#64) hz32)
  sep_apply (AtomSep.stackFrame_ptsTo_to_uninit_len (addr := (sp + 0xdc8#64) + 0x70#64) hz32)
  sep_apply (AtomSep.stackFrame_ptsTo_to_uninit_len (addr := (sp + 0xdc8#64) + 0x90#64) hz32)
  sep_apply (AtomSep.stackFrame_ptsTo_to_uninit_len (addr := (sp + 0xdc8#64) + 0xb0#64) hz32)
  rw [split_dc8 sp] at h
  exact Reaches.mono_pre (by sep_perm) h

private theorem step_sponge_body {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {sp : BitVec 64} {r : Nat} {seed : List (BitVec 8)}
    (f0 f1 : Nat → BitVec 128) {Q : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hr : r < 3)
    (hrb : rb.sp = sp ∧ rb.x19 = pl.atomAddr keccakRcAtom.id ∧ rb.x20 = sp + 0x10d0#64 ∧
      rb.x21 = sp + 0x30c0#64 ∧ rb.x22 = BitVec.ofNat 64 r ∧ rb.x23 = sp + 0x9b8#64 ∧
      rb.x24 = 544#64 ∧ rb.x25 = sp + 0x37c8#64 ∧ rb.x26 = (sp + 0x36c0#64) + 11#64 ∧
      rb.x27 = 256#64 ∧ rb.x28 = sp + 0x36c0#64 ∧ rb.x29 = sp + 0x4240#64)
    (hcont : ∀ (rbEnd : MachineRegs),
      let sA1 := keccakF1600 (colState0 seed r 0)
      let sB1 := keccakF1600 (colState0 seed r 1)
      let sC1 := keccakF1600 (colState0 seed r 2)
      let sA2 := keccakF1600 sA1; let sB2 := keccakF1600 sB1; let sC2 := keccakF1600 sC1
      let sA3 := keccakF1600 sA2; let sB3 := keccakF1600 sB2; let sC3 := keccakF1600 sC2
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x1be8#64)
        (Encaps1LoadedCtx pl ∗ regsOwn (sponge6ExitRegs rbEnd pl sp r sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3) ∗
          sampleNttConstKeep sp seed ∗ sponge6ExitStack sp sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3 ∗
          ptsToUninit (sp + 0xdc8#64) 0xd0 ∗ Q) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x528#64)
      (Encaps1LoadedCtx pl ∗ regsOwn rb ∗ sampleNttConstKeep sp seed ∗
        rawSlots16 sp 6 f0 15 ∗ rawSlots16 sp 26 f1 113 ∗
        ptsToUninit (sp + 0xdc8#64) 0xd0 ∗ Q) post := by
  rcases hrb with ⟨hsp_r, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hx29⟩
  rw [show rb = { rb with
      sp := sp, x19 := pl.atomAddr keccakRcAtom.id, x20 := sp + 0x10d0#64, x21 := sp + 0x30c0#64,
      x22 := BitVec.ofNat 64 r, x23 := sp + 0x9b8#64, x24 := 544#64, x25 := sp + 0x37c8#64,
      x26 := (sp + 0x36c0#64) + 11#64, x27 := 256#64, x28 := sp + 0x36c0#64, x29 := sp + 0x4240#64 }
    by cases rb; simp_all]
  refine Reaches.mono_pre (AtomSep.sepConj_mono_left _ (dup_ctx_roData (ctx_rc pl))) ?_
  rw [AtomSep.sepConj_assoc]
  refine Reaches.mono_pre (AtomSep.sepConj_mono_left _ (dup_ctx_roData (ctx_ser pl))) ?_
  rw [AtomSep.sepConj_comm (Encaps1LoadedCtx pl) (CodeAtomLoaded encapsulate1SerializedAtom pl), AtomSep.sepConj_assoc]
  unfold sampleNttConstKeep seedDupSlots
  rw [cst20_bytes_eq, cst10_bytes_eq, cst0_bytes_eq]
  dsimp only [rawSlots16, Nat.reduceMul, Nat.reduceAdd]
  simp only [AtomSep.sepConj_emp]
  -- 1. B0 (`+0x0528 -> +0x05b4`) + E1#0 (`+0x05b4 -> +0x08c8`)
  refine Reaches.mono_pre (AtomSep.sepConj_mono_left _ (dup_ctx_roData (cal_b0 pl))) ?_
  rw [show pl.atomAddr encapsulate1SerializedAtom.id + 0x528#64 =
    (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x528#64)).atomAddr b0Atom.id from rfl]
  sponge_focus_offs_fast sp [0x40, 0x150, 0x160, 0x170, 0x180, 0x190, 0x600, 0x6f0, 0x710, 0x750, 0x880]
  intro R_bg0 hR_bg0
  fast_ntt768_to 0x8c
  refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
  subst hR_bg0
  rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x528#64)).atomAddr b0Atom.id + 0x8c#64 =
    pl.atomAddr encapsulate1SerializedAtom.id + 0x5b4#64 by
      change (pl.atomAddr encapsulate1SerializedAtom.id + 0x528#64) + 0x8c#64 = _; rw [BitVec.add_assoc]; rfl]
  sponge_step_loop_fast step_e10_loop e10Regs e10EntryStack pl sp (colState0 seed r 0) (colState0 seed r 1) hsp
  · intro rbS0
    generalize hsA1 : keccakF1600 (colState0 seed r 0) = sA1
    generalize hsB1 : keccakF1600 (colState0 seed r 1) = sB1
    dsimp only [e10Regs, e10ExitStack]; sponge_open_scratches_fast
    -- 2. B1 (`+0x08c8 -> +0x0974`) + E1#1 (`+0x0974 -> +0x0c94`)
    refine Reaches.mono_pre (AtomSep.sepConj_mono_left _ (dup_ctx_roData (cal_b1 pl))) ?_
    rw [show pl.atomAddr encapsulate1SerializedAtom.id + 0x8c8#64 =
      (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x8c8#64)).atomAddr b1Atom.id from rfl]
    sponge_focus_offs_fast sp [0x30, 0x150, 0x160, 0x170, 0x180, 0x190, 0x300, 0x310, 0x320, 0x330, 0x340, 0x350, 0x360, 0x370, 0x380, 0x390, 0x3a0, 0x3b0, 0x3c0, 0x3d0, 0x3e0, 0x490, 0x5e0, 0x610, 0x6d0, 0x770, 0x840, 0x870, 0x880]
    intro R_bg1 hR_bg1
    fast_ntt768_to 0xac
    refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
    subst hR_bg1
    rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x8c8#64)).atomAddr b1Atom.id + 0xac#64 =
      pl.atomAddr encapsulate1SerializedAtom.id + 0x974#64 by
        change (pl.atomAddr encapsulate1SerializedAtom.id + 0x8c8#64) + 0xac#64 = _; rw [BitVec.add_assoc]; rfl]
    sponge_step_loop_fast step_e11_loop e11Regs e11EntryStack pl sp (colState0 seed r 2) (colState0 seed r 2) hsp
    · intro rbS1
      generalize hsC1 : keccakF1600 (colState0 seed r 2) = sC1
      dsimp only [e11Regs, e11ExitStack]; sponge_open_scratches_fast
      -- 3. B2 (`+0x0c94 -> +0x0d4c`) + E1#2 (`+0x0d4c -> +0x1080`)
      rw [split_dc8 sp]
      refine Reaches.mono_pre (AtomSep.sepConj_mono_left _ (dup_ctx_roData (cal_b2 pl))) ?_
      rw [show pl.atomAddr encapsulate1SerializedAtom.id + 0xc94#64 =
        (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0xc94#64)).atomAddr b2Atom.id from rfl]
      sponge_focus_offs_fast sp [0x28, 0x240, 0x250, 0x260, 0x270, 0x280, 0x290, 0x2a0, 0x2b0, 0x2c0, 0x2d0, 0x2e0, 0x2f0, 0x300, 0x310, 0x320, 0x330, 0x340, 0x350, 0x360, 0x370, 0x380, 0x390, 0x3a0, 0x3b0, 0x3c0, 0x3d0, 0x3e0, 0x480, 0x490, 0x4a0, 0x590, 0x5a0, 0x5b0, 0x5c0, 0x5d0, 0x5e0, 0x5f0, 0x600, 0x610, 0x6f0, 0x710, 0x730, 0x740, 0x750, 0x770, 0x7c0, 0x840, 0x870, 0x8a0, 0xdc8]
      intro R_bg2 hR_bg2
      fast_ntt768_to 0xb8
      refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
      rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0xc94#64)).atomAddr b2Atom.id + 0xb8#64 =
        pl.atomAddr encapsulate1SerializedAtom.id + 0xd4c#64 by
          change (pl.atomAddr encapsulate1SerializedAtom.id + 0xc94#64) + 0xb8#64 = _; rw [BitVec.add_assoc]; rfl]
      refine Reaches.mono_pre (by sep_cancel; exact AtomSep.Entails.refl _) (reaches_dc8_zero_to_uninit ?_)
      subst hR_bg2
      sponge_step_loop_fast step_e12_loop e12Regs e12EntryStack pl sp sA1 sB1 hsp
      intro rbS2
      generalize hsA2 : keccakF1600 sA1 = sA2
      generalize hsB2 : keccakF1600 sB1 = sB2
      dsimp only [e12Regs, e12ExitStack]; sponge_open_scratches_fast
      -- 4. B3 (`+0x1080 -> +0x10fc`) + E1#3 (`+0x10fc -> +0x1428`)
      refine Reaches.mono_pre (AtomSep.sepConj_mono_left _ (dup_ctx_roData (cal_b3 pl))) ?_
      rw [show pl.atomAddr encapsulate1SerializedAtom.id + 0x1080#64 =
        (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x1080#64)).atomAddr b3Atom.id from rfl]
      sponge_focus_offs_fast sp [0x140, 0x1a0, 0x1b0, 0x1c0, 0x1d0, 0x1e0, 0x1f0, 0x200, 0x210, 0x220, 0x230, 0x540, 0x550, 0x560, 0x570, 0x580, 0x5f0, 0x690, 0x720, 0x730, 0x740, 0x760, 0x860]
      intro R_bg3 hR_bg3
      fast_ntt768_to 0x7c
      refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
      subst hR_bg3
      rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x1080#64)).atomAddr b3Atom.id + 0x7c#64 =
        pl.atomAddr encapsulate1SerializedAtom.id + 0x10fc#64 by
          change (pl.atomAddr encapsulate1SerializedAtom.id + 0x1080#64) + 0x7c#64 = _; rw [BitVec.add_assoc]; rfl]
      sponge_step_loop_fast step_e13_loop e13Regs e13EntryStack pl sp sA2 sB2 hsp
      intro rbS3
      generalize hsA3 : keccakF1600 sA2 = sA3
      generalize hsB3 : keccakF1600 sB2 = sB3
      dsimp only [e13Regs, e13ExitStack]; sponge_open_scratches_fast
      -- 5. B4 (`+0x1428 -> +0x14d4`) + E1#4 (`+0x14d4 -> +0x180c`)
      refine Reaches.mono_pre (AtomSep.sepConj_mono_left _ (dup_ctx_roData (cal_b4 pl))) ?_
      rw [show pl.atomAddr encapsulate1SerializedAtom.id + 0x1428#64 =
        (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x1428#64)).atomAddr b4Atom.id from rfl]
      sponge_focus_offs_fast sp [0x240, 0x250, 0x260, 0x270, 0x280, 0x290, 0x2a0, 0x2b0, 0x2c0, 0x2d0, 0x2e0, 0x2f0, 0x3f0, 0x400, 0x410, 0x420, 0x430, 0x440, 0x450, 0x460, 0x470, 0x480, 0x490, 0x4a0, 0x510, 0x520, 0x530, 0x590, 0x5a0, 0x5b0, 0x5c0, 0x5d0, 0x6a0, 0x6b0, 0x6c0, 0x6d0, 0x770, 0x790, 0x7a0, 0x7b0, 0x7c0, 0x7e0, 0x830, 0x840, 0x850, 0x870, 0x880, 0x890]
      intro R_bg4 hR_bg4
      fast_ntt768_to 0xac
      refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
      subst hR_bg4
      rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x1428#64)).atomAddr b4Atom.id + 0xac#64 =
        pl.atomAddr encapsulate1SerializedAtom.id + 0x14d4#64 by
          change (pl.atomAddr encapsulate1SerializedAtom.id + 0x1428#64) + 0xac#64 = _; rw [BitVec.add_assoc]; rfl]
      sponge_step_loop_fast step_e14_loop e14Regs e14EntryStack pl sp sC1 sC1 hsp
      intro rbS4
      generalize hsC2 : keccakF1600 sC1 = sC2
      dsimp only [e14Regs, e14ExitStack]; sponge_open_scratches_fast
      -- 6. B5 (`+0x180c -> +0x18a8`) + E1#5 (`+0x18a8 -> +0x1be8`)
      refine Reaches.mono_pre (AtomSep.sepConj_mono_left _ (dup_ctx_roData (cal_b5 pl))) ?_
      rw [show pl.atomAddr encapsulate1SerializedAtom.id + 0x180c#64 =
        (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x180c#64)).atomAddr b5Atom.id from rfl]
      sponge_focus_offs_fast sp [0x60, 0x70, 0x80, 0x90, 0xa0, 0xb0, 0xc0, 0xd0, 0xe0, 0xf0, 0x100, 0x110, 0x120, 0x130, 0x4b0, 0x4c0, 0x4d0, 0x4e0, 0x530, 0x620, 0x630, 0x640, 0x650, 0x670, 0x680, 0x6b0, 0x6c0, 0x780, 0x7d0]
      intro R_bg5 hR_bg5
      fast_ntt768_to 0x9c
      refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
      subst hR_bg5
      rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x180c#64)).atomAddr b5Atom.id + 0x9c#64 =
        pl.atomAddr encapsulate1SerializedAtom.id + 0x18a8#64 by
          change (pl.atomAddr encapsulate1SerializedAtom.id + 0x180c#64) + 0x9c#64 = _; rw [BitVec.add_assoc]; rfl]
      sponge_step_loop_fast step_e15_loop e15Regs e15EntryStack pl sp sC2 sC2 hsp
      intro rbS5
      generalize hsC3 : keccakF1600 sC2 = sC3
      dsimp only [e15Regs, e15ExitStack]
      refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
      refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
      sponge_match_exit_fast sp sponge6ExitStack (fun rbAct =>
        Encaps1LoadedCtx pl ∗
        regsOwn (sponge6ExitRegs rbAct pl sp r sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3) ∗
        (ptsTo (sp + 0x28#64) .full (leBytes64 (sp + 0xdc8#64)) ∗
         ptsTo (sp + 0x30#64) .full (leBytes128 cst20Vec) ∗
         ptsTo (sp + 0x40#64) .full (leBytes128 cst10Vec) ∗
         ptsToUninit (sp + 0x50#64) 8 ∗
         ptsTo (sp + 0x58#64) .full (leBytes64 ((sp + 0x8b0#64) + 11#64)) ∗
         ptsTo (sp + 0x150#64) .full (leBytes128 cst0Vec) ∗
         (ptsTo (sp + 0x160#64) .full (leBytes128 (seedDupVec seed 3)) ∗
          ptsTo (sp + 0x170#64) .full (leBytes128 (seedDupVec seed 2)) ∗
          ptsTo (sp + 0x180#64) .full (leBytes128 (seedDupVec seed 1)) ∗
          ptsTo (sp + 0x190#64) .full (leBytes128 (seedDupVec seed 0)))) ∗
        sponge6ExitStack sp sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3 ∗
        ptsToUninit (sp + 0xdc8#64) 0xd0 ∗ Q)
      grab_regs_own rbFinal
      have hfin := hcont rbFinal
      dsimp only at hfin
      rw [hsA1] at hfin; rw [hsB1] at hfin; rw [hsC1] at hfin
      rw [hsA2] at hfin; rw [hsB2] at hfin; rw [hsC2] at hfin
      rw [hsA3] at hfin; rw [hsB3] at hfin; rw [hsC3] at hfin
      unfold sampleNttConstKeep seedDupSlots at hfin
      rw [cst20_bytes_eq, cst10_bytes_eq, cst0_bytes_eq] at hfin
      refine Reaches.mono_pre (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_left _
        (SampleNttLoopKeccakBase.regsOwn_entails_of_eq
          (sponge6ExitRegs_idem _ pl sp r sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3).symm))) hfin
    all_goals first
      | exact seedDupVec_eq_dualLane seed r 2 2 _ (by decide)
      | (try rw [show HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 0#16 = 0#128 by decide]
         exact zero_eq_dualLane_colState0 seed r 2 2 _ (by decide) (by decide) (by decide))
      | (try rw [show HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 0#16 = 0#128 by decide]
         exact fneg0_eq_dualLane_colState0 seed r 2 2)
      | (repeat rw [readReg64_22]
         first | exact pad_b1_4 seed hr | exact pad_b1_5 seed hr)
  all_goals first
    | exact seedDupVec_eq_dualLane seed r 0 1 _ (by decide)
    | exact zero_eq_dualLane_colState0 seed r 0 1 _ (by decide) (by decide) (by decide)
    | exact fneg0_eq_dualLane_colState0 seed r 0 1
    | (repeat rw [readReg64_22]
       exact pad4_eq_dualLane_01 seed hr)

private theorem packHalfwordsLE_replicate_zero :
    ∀ n : Nat, packHalfwordsLE (List.replicate n 0#16) = List.replicate (2 * n) 0#8
  | 0 => rfl
  | n + 1 => by
    simp only [List.replicate_succ, packHalfwordsLE, List.map_cons, List.flatten_cons,
      List.cons_append, List.nil_append, Nat.mul_add, Nat.mul_one]
    exact congrArg (0#8 :: 0#8 :: ·) (packHalfwordsLE_replicate_zero n)

private theorem zero1632_split (sp : BitVec 64) :
    ptsTo (sp + 0x10d0#64) .full (List.replicate 1632 ((0#64).truncate 8)) =
      (ptsTo (sp + 0x10d0#64) .full (packHalfwordsLE (List.replicate 272 0#16)) ∗
       ptsTo (sp + 0x12f0#64) .full (packHalfwordsLE (List.replicate 272 0#16)) ∗
       ptsTo (sp + 0x1510#64) .full (packHalfwordsLE (List.replicate 272 0#16))) := by
  have hz544 : List.replicate 544 (0#8 : BitVec 8) = packHalfwordsLE (List.replicate 272 0#16) :=
    (packHalfwordsLE_replicate_zero 272).symm
  change ptsTo (sp + 0x10d0#64) .full (List.replicate 1632 0#8) = _
  rw [show List.replicate 1632 0#8 =
        List.replicate 544 0#8 ++ (List.replicate 544 0#8 ++ List.replicate 544 0#8) by
        rw [List.replicate_append_replicate, List.replicate_append_replicate],
      ptsTo_append (by simp), ptsTo_append (by simp)]
  simp only [List.length_replicate]; rw [hz544]
  rw [show (sp + 0x10d0#64) + BitVec.ofNat 64 544 = sp + 0x12f0#64 by rw [BitVec.add_assoc]; rfl,
      show (sp + 0x12f0#64) + BitVec.ofNat 64 544 = sp + 0x1510#64 by rw [BitVec.add_assoc]; rfl]

/-- Full row-sponge theorem (`+0x0504 -> +0x1be8`) for row `r < 3`. -/
theorem step_sample_sponge6 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Encaps1Placement pl) (rbP : MachineRegs) {sp : BitVec 64} {capSub r : Nat}
    {seed : List (BitVec 8)} {Q : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 17056 ≤ 2 ^ 64)
    (hr : r < 3) (hseed : seed.length = 32)
    (hcont : ∀ (rbEnd : MachineRegs),
      let sA1 := sAbs seed r 0; let sB1 := sAbs seed r 1; let sC1 := sAbs seed r 2
      let sA2 := keccakF1600 sA1; let sB2 := keccakF1600 sB1; let sC2 := keccakF1600 sC1
      let sA3 := keccakF1600 sA2; let sB3 := keccakF1600 sB2; let sC3 := keccakF1600 sC2
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x1be8#64)
        (Encaps1LoadedCtx pl ∗ regsOwn (sponge6ExitRegs rbEnd pl sp r sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3) ∗
          StackBelow sp capSub ∗ sampleNttConstKeep sp seed ∗
          sponge6ExitStack sp sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3 ∗
          ptsToUninit (sp + 0x8b0#64) 0x5e8 ∗ ptsToUninit (sp + 0xe98#64) 0x238 ∗
          ptsTo (sp + 0x10d0#64) .full (packHalfwordsLE (List.replicate 272 0#16)) ∗
          ptsTo (sp + 0x12f0#64) .full (packHalfwordsLE (List.replicate 272 0#16)) ∗
          ptsTo (sp + 0x1510#64) .full (packHalfwordsLE (List.replicate 272 0#16)) ∗
          ptsToUninit (sp + 0x1730#64) 0x360 ∗
          ptsTo (sp + 0x30c0#64) .full (leBytes64 0#64) ∗
          ptsTo (sp + 0x30c8#64) .full (leBytes64 0#64) ∗
          ptsTo (sp + 0x30d0#64) .full (leBytes64 0#64) ∗ Q) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x504#64)
      (Encaps1LoadedCtx pl ∗ regsOwn (sampleNttOuterRegs rbP pl sp (BitVec.ofNat 64 r)) ∗
        StackBelow sp capSub ∗ sampleNttConstSlots sp seed ∗ ptsToUninit (sp + 0x1a0#64) 0x18f0 ∗
        ptsToUninit (sp + 0x30c0#64) 0x18 ∗ Q) post := by
  have hu_1a0 : ptsToUninit (sp + 0x1a0#64) 0x18f0 =
      (ptsToUninit (sp + 0x1a0#64) 0x710 ∗ ptsToUninit (sp + 0x8b0#64) 0x518 ∗
       ptsToUninit (sp + 0xdc8#64) 0xd0 ∗ ptsToUninit (sp + 0xe98#64) 0x238 ∗
       ptsToUninit (sp + 0x10d0#64) 0x660 ∗ ptsToUninit (sp + 0x1730#64) 0x360) := by
    have ao : ∀ (m k : Nat), (sp + BitVec.ofNat 64 m) + BitVec.ofNat 64 k = sp + BitVec.ofNat 64 (m + k) := by
      intro m k; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [show (0x18f0 : Nat) = 0x710 + 0x11e0 from rfl, ptsToUninit_add (by decide), ao 0x1a0 0x710,
        show (0x11e0 : Nat) = 0x518 + 0xcc8 from rfl, ptsToUninit_add (by decide), ao 0x8b0 0x518,
        show (0xcc8 : Nat) = 0xd0 + 0xbf8 from rfl, ptsToUninit_add (by decide), ao 0xdc8 0xd0,
        show (0xbf8 : Nat) = 0x238 + 0x9c0 from rfl, ptsToUninit_add (by decide), ao 0xe98 0x238,
        show (0x9c0 : Nat) = 0x660 + 0x360 from rfl, ptsToUninit_add (by decide), ao 0x10d0 0x660]
  have hu_30c0 : ptsToUninit (sp + 0x30c0#64) 0x18 =
      (ptsToUninit (sp + 0x30c0#64) 16 ∗ ptsToUninit (sp + 0x30d0#64) 8) := by
    rw [show (0x18 : Nat) = 16 + 8 from rfl, ptsToUninit_add (by decide),
        show (sp + 0x30c0#64) + BitVec.ofNat 64 16 = sp + 0x30d0#64 by rw [BitVec.add_assoc]; rfl]
  rw [hu_1a0, hu_30c0]
  dsimp only [sampleNttOuterRegs]
  refine Reaches.mono_pre (AtomSep.sepConj_mono_left _ (dup_ctx_roData (cal_shead pl))) ?_
  rw [show pl.atomAddr encapsulate1SerializedAtom.id + 0x504#64 =
    (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x504#64)).atomAddr sheadAtom.id from rfl]
  fast_ntt768_to 0x20
  refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
  rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x504#64)).atomAddr sheadAtom.id + 0x20#64 =
    pl.atomAddr encapsulate1SerializedAtom.id + 0x524#64 by
      change (pl.atomAddr encapsulate1SerializedAtom.id + 0x504#64) + 0x20#64 = _; rw [BitVec.add_assoc]; rfl]
  have hx0_10d0 : Add.add (sp + 4096#64) 208#64 = sp + 0x10d0#64 := by
    change (sp + 4096#64) + 208#64 = sp + 0x10d0#64; rw [BitVec.add_assoc]; rfl
  have hx1_z : BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
       BitVec.zeroExtend 64 (BitVec.truncate 32 0#64))) = 0#64 := rfl
  have hx2_1632 : BitVec.zeroExtend 64 (BitVec.truncate 32 1632#64) = 1632#64 := rfl
  have hb_10d0 : (sp + 0x10d0#64).toNat + 1632 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (0x10d0#64 : BitVec 64).toNat = 4304 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  rw [hx0_10d0, hx1_z, hx2_1632]
  have hven_0524 := hpl.ven_0524
  have hcall_ms := AbiCallOk.mono_ctx (ctx_memset pl) (memset_uninit_sym_ok (onExit := onExit) hpl.sym_memset)
  sym_call hcall_ms
  have hz30c0 : ptsTo (sp + 0x30c0#64) .full (leBytes128 0#128) =
      (ptsTo (sp + 0x30c0#64) .full (leBytes64 0#64) ∗ ptsTo (sp + 0x30c8#64) .full (leBytes64 0#64)) := by
    rw [show leBytes128 0#128 = leBytes64 0#64 ++ leBytes64 0#64 by decide,
        ptsTo_append (by simp), AtomSep.Pure.leBytes64_length,
        show (sp + 0x30c0#64) + BitVec.ofNat 64 8 = sp + 0x30c8#64 by rw [BitVec.add_assoc]; rfl]
  sep_rw [zero1632_split sp, hz30c0]
  have hconst_eq : sampleNttConstSlots sp seed =
      (ptsToUninit (sp + 0x60#64) 0xf0 ∗ sampleNttConstKeep sp seed) := by
    unfold sampleNttConstSlots sampleNttConstKeep; sep_perm
  sep_rw [hconst_eq]
  grab_regs_own rbPostMs
  refine Reaches.mono_pre ((by sep_perm) : _ ⊢
    ptsToUninit (sp + BitVec.ofNat 64 (16 * 6)) (16 * 15) ∗
      (ptsToUninit (sp + BitVec.ofNat 64 (16 * 26)) (16 * 113) ∗
       (Encaps1LoadedCtx pl ∗ regsOwn rbPostMs ∗ sampleNttConstKeep sp seed ∗
        ptsToUninit (sp + 0xdc8#64) 0xd0 ∗
        (StackBelow sp capSub ∗ ptsToUninit (sp + 0x8b0#64) 0x518 ∗ ptsToUninit (sp + 0xe98#64) 0x238 ∗
         ptsTo (sp + 0x10d0#64) .full (packHalfwordsLE (List.replicate 272 0#16)) ∗
         ptsTo (sp + 0x12f0#64) .full (packHalfwordsLE (List.replicate 272 0#16)) ∗
         ptsTo (sp + 0x1510#64) .full (packHalfwordsLE (List.replicate 272 0#16)) ∗
         ptsToUninit (sp + 0x1730#64) 0x360 ∗
         ptsTo (sp + 0x30c0#64) .full (leBytes64 0#64) ∗
         ptsTo (sp + 0x30c8#64) .full (leBytes64 0#64) ∗
         ptsTo (sp + 0x30d0#64) .full (leBytes64 0#64) ∗ Q)))) ?_
  refine materialize_rawSlots16 sp 6 15 (by decide) fun f0 => ?_
  rw [← AtomSep.sepConj_assoc, AtomSep.sepConj_comm (rawSlots16 _ _ _ _) _, AtomSep.sepConj_assoc]
  refine materialize_rawSlots16 sp 26 113 (by decide) fun f1 => ?_
  refine Reaches.mono_pre (by sep_perm)
    (step_sponge_body (seed := seed)
      (Q := StackBelow sp capSub ∗ ptsToUninit (sp + 0x8b0#64) 0x518 ∗ ptsToUninit (sp + 0xe98#64) 0x238 ∗
        ptsTo (sp + 0x10d0#64) .full (packHalfwordsLE (List.replicate 272 0#16)) ∗
        ptsTo (sp + 0x12f0#64) .full (packHalfwordsLE (List.replicate 272 0#16)) ∗
        ptsTo (sp + 0x1510#64) .full (packHalfwordsLE (List.replicate 272 0#16)) ∗
        ptsToUninit (sp + 0x1730#64) 0x360 ∗
        ptsTo (sp + 0x30c0#64) .full (leBytes64 0#64) ∗
        ptsTo (sp + 0x30c8#64) .full (leBytes64 0#64) ∗
        ptsTo (sp + 0x30d0#64) .full (leBytes64 0#64) ∗ Q)
      rbPostMs f0 f1 hsp hr
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      fun rbEnd => ?_)
  dsimp only
  have heqA : keccakF1600 (colState0 seed r 0) = sAbs seed r 0 :=
    (keccakAbsorb_shake128_seed34 hseed (BitVec.ofNat 8 r) 0#8).symm
  have heqB : keccakF1600 (colState0 seed r 1) = sAbs seed r 1 :=
    (keccakAbsorb_shake128_seed34 hseed (BitVec.ofNat 8 r) 1#8).symm
  have heqC : keccakF1600 (colState0 seed r 2) = sAbs seed r 2 :=
    (keccakAbsorb_shake128_seed34 hseed (BitVec.ofNat 8 r) 2#8).symm
  rw [heqA, heqB, heqC]
  have hu_8b0 : (ptsToUninit (sp + 0x8b0#64) 0x518 ∗ ptsToUninit (sp + 0xdc8#64) 0xd0) =
      ptsToUninit (sp + 0x8b0#64) 0x5e8 := by
    rw [show sp + 0xdc8#64 = (sp + 0x8b0#64) + BitVec.ofNat 64 0x518 by rw [BitVec.add_assoc]; rfl]
    exact (ptsToUninit_add (m := 0x518) (n := 0xd0) (by decide)).symm
  refine Reaches.mono_pre ?_ (hcont rbEnd)
  sep_rw [hu_8b0]
  sep_perm

end

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleSponge
