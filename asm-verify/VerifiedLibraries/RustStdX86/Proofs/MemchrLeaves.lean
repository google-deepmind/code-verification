/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.Object.ObjUnit
public import VerifiedLibraries.RustStdX86.Generated.RustStdX86Atoms
public import VerifiedLibraries.RustStdX86.Proofs.Spec

meta import Lean
import ProofLib.Core.V4.Tactics.ErasedStep
import ProofLib.X86.Lowering.Cert
import ProofLib.X86.Program.Tiers
import VerifiedLibraries.RustStdX86.Generated.RustStdX86StdinCerts

/-!
# Verified `memchr_aligned` Leaf (`VerifiedLibraries.RustStdX86.Proofs.MemchrLeaves`)

Placement-generic ProofLib V5 proof for x86-64 `core::slice::memchr::memchr_aligned`:
full 3-phase prefix byte loop, 16-byte SWAR main loop, and suffix byte loop proving exact
functional equivalence with `findFirstByte`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStdX86

open X86 X86.ObjLink
open ProofLib.V4 ProofLib.Core.V5 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Program
open ProofLib.X86.Lowering
open VerifiedLibraries.RustStdX86.Generated.RustStdX86StdinCerts
open scoped X86.SepNotation

-- ═════════════════════════════════════════════════════════════════════════════
-- Pure Specification & Search Helpers
-- ═════════════════════════════════════════════════════════════════════════════

public section

/-- Search `bs` starting at index `i` for the first byte equal to `needle`, returning its index
    in `bs` (or `none` if no byte at index `≥ i` matches). -/
@[expose] def findFirstByteFrom (bs : List (BitVec 8)) (needle : BitVec 8) : Nat → Option Nat
  | i =>
    if h : i < bs.length then
      if bs[i] = needle then some i else findFirstByteFrom bs needle (i + 1)
    else
      none
termination_by i => bs.length - i

/-- Index of the first occurrence of `needle` in `bs`, if any. -/
@[expose] def findFirstByte (bs : List (BitVec 8)) (needle : BitVec 8) : Option Nat :=
  findFirstByteFrom bs needle 0

end

private theorem findFirstByteFrom_ge {bs : List (BitVec 8)} {needle : BitVec 8} {i : Nat}
    (h : bs.length ≤ i) : findFirstByteFrom bs needle i = none := by
  unfold findFirstByteFrom
  have hNot : ¬ i < bs.length := by omega
  simp [hNot]

private theorem findFirstByteFrom_step_eq {bs : List (BitVec 8)} {needle : BitVec 8} {i : Nat}
    (hi : i < bs.length) (heq : bs[i] = needle) :
    findFirstByteFrom bs needle i = some i := by
  unfold findFirstByteFrom
  simp [hi, heq]

private theorem findFirstByteFrom_step_ne {bs : List (BitVec 8)} {needle : BitVec 8} {i : Nat}
    (hi : i < bs.length) (hne : bs[i] ≠ needle) :
    findFirstByteFrom bs needle i = findFirstByteFrom bs needle (i + 1) := by
  conv => lhs; unfold findFirstByteFrom
  simp [hi, hne]

private theorem findFirstByteFrom_step_range {bs : List (BitVec 8)} {needle : BitVec 8}
    {cur n : Nat} (hBound : cur + n ≤ bs.length)
    (hNone : ∀ j (hj : j < n), bs[cur + j]'(by omega) ≠ needle) :
    findFirstByteFrom bs needle cur = findFirstByteFrom bs needle (cur + n) := by
  induction n generalizing cur with
  | zero => simp
  | succ k ih =>
    have h0 : bs[cur]'(by omega) ≠ needle := by simpa using hNone 0 (by omega)
    rw [findFirstByteFrom_step_ne (by omega) h0]
    have hRec := ih (cur := cur + 1) (by omega) (fun j hj => by
      have h := hNone (j + 1) (by omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using h)
    simpa [Nat.add_assoc, Nat.add_comm 1 k] using hRec

-- ═════════════════════════════════════════════════════════════════════════════
-- Local Separation & SWAR Bitvector Helpers
-- ═════════════════════════════════════════════════════════════════════════════

private theorem lookup_ccSysv6Ret2 :
    x86CertCallConvTable.lookup ccSysv6Ret2 = some sysv6Ret2Cc := rfl

private theorem entails_lhs_eq {P P' Q : X86.SepProp} (h : P = P') (hQ : P' ⊢ Q) : P ⊢ Q :=
  h ▸ hQ

private theorem sep_ite_true {b : Bool} {P A B : X86.SepProp} {inst : Decidable (b = true)}
    (hb : b = true) (hA : P ⊢ A) : P ⊢ @ite X86.SepProp (b = true) inst A B := by
  have : inst = instDecidableEqBool b true := Subsingleton.elim _ _
  subst this; simp [hb]; exact hA

private theorem sep_ite_false {b : Bool} {P A B : X86.SepProp} {inst : Decidable (b = true)}
    (hb : b = false) (hB : P ⊢ B) : P ⊢ @ite X86.SepProp (b = true) inst A B := by
  have : inst = instDecidableEqBool b true := Subsingleton.elim _ _
  subst this; simp [hb]; exact hB

local macro "rw_lhs " "[" rules:Lean.Parser.Tactic.rwRule,* "]" : tactic =>
  `(tactic| (apply entails_lhs_eq; · rw [$rules,*]))

local macro "norm_l2" : tactic =>
  `(tactic| simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, evalBinOp, evalCmpPred, L2.cmpPredInvert])

private theorem memchr_l2_block_eq (blkId : BlockId) (b0 bOut : V4Block)
    (hGet : rNvNtNtCs9L9tuJX2du2_4core5slice6memchr14memchr_alignedL1Fn.blocks[blkId]? = some b0)
    (hRaise : L2.raiseBlock .erased {} b0 = bOut) :
    rNvNtNtCs9L9tuJX2du2_4core5slice6memchr14memchr_alignedCert.toMidFn.fn.blocks[blkId]? =
      some bOut :=
  L2.raiseFn_blocks_getElem?_eq_of_raiseBlock .erased
    rNvNtNtCs9L9tuJX2du2_4core5slice6memchr14memchr_alignedL1Fn {} blkId (Or.inl rfl) hGet hRaise

meta section
open Lean Meta Elab Tactic

/-- Enter a `memchr_aligned` L2 block by reducing ONLY that single block via `memchr_l2_block_eq`
    (avoiding kernel re-evaluation of the 81-op SWAR block when stepping other blocks). -/
private def runMemchrEnter : TacticM Unit := withMainContext do
  let goal ← getMainGoal
  let some (ops, pre, rhs0) ← extractProgEntails? (← instantiateMVars (← goal.getType))
    | throwError "memchr_enter: goal is not an entailment"
  let rhs ← whnfR rhs0
  if !rhs.isAppOfArity ``wpBlockTerm 12 then
    throwError "memchr_enter: RHS is not `wpBlockTerm`"
  let ba := rhs.getAppArgs
  let (fn, blkId, args) := (ba[5]!, ba[10]!, ba[11]!)
  let some blkIdx ← evalNatLit? blkId | throwError "memchr_enter: non-literal block id"
  let l1Fn := mkConst ``rNvNtNtCs9L9tuJX2du2_4core5slice6memchr14memchr_alignedL1Fn
  let l1Lookup ← whnfDefault (← mkAppM ``GetElem?.getElem? #[mkApp (mkConst ``V4Fn.blocks) l1Fn, mkNatLit blkIdx])
  if !l1Lookup.isAppOfArity ``Option.some 2 then
    throwError "memchr_enter: L1 block lookup failed"
  let someL1 := l1Lookup.getAppArgs
  let b0 := someL1[1]!
  let emptyHints ← elabTerm (← `(({} : ProofLib.V4.L2.L2Hints))) (some (mkConst ``L2.L2Hints))
  let blkW ← whnfDefault (mkApp3 (mkConst ``L2.raiseBlock) (mkConst ``LeakModel.erased) emptyHints b0)
  let paramsRed ← whnfDefault (mkApp (mkConst ``V4Block.params) blkW)
  let opsRed ← whnfDefault (mkApp (mkConst ``V4Block.ops) blkW)
  let termRed ← whnfDefault (mkApp (mkConst ``V4Block.term) blkW)
  let bOut := mkApp3 (mkConst ``V4Block.mk) paramsRed opsRed termRed
  let hGet ← mkEqRefl l1Lookup
  let hRaise ← mkEqRefl bOut
  let hBlk := mkApp5 (mkConst ``memchr_l2_block_eq) (mkNatLit blkIdx) b0 bOut hGet hRaise
  let (argElems, _) ← unpackListPrefix args
  let revArgs := packListPrefix (mkConst ``Val) argElems.reverse none
  let hRev ← mkEqRefl revArgs
  let jumpFn := mkAppN (mkConst ``wpBlockTerm)
    #[ops.propTy, ba[1]!, ba[2]!, ba[3]!, ba[4]!, fn, ba[6]!, ba[7]!, ba[8]!, ba[9]!]
  let valListTy := mkApp (mkConst ``List [0]) (mkConst ``Val)
  let kLam ← withLocalDeclD `env' valListTy fun env' =>
    mkLambdaFVars #[env'] (mkAppN (mkConst ``wpTerm)
      #[ops.propTy, ba[1]!, ba[2]!, ba[3]!, blkId, jumpFn, ba[7]!, ba[8]!, termRed, env'])
  let nextWp := mkAppN (mkConst ``wpOps)
    #[ops.propTy, ba[1]!, ba[2]!, ba[3]!, ba[4]!, ba[6]!, ba[9]!, opsRed, revArgs, kLam]
  let mv ← mkFreshExprMVar (mkApp4 (mkConst ``AtomSep.IPM.IpmLogic.Entails) ops.propTy ops.logic pre nextWp)
  goal.assign (mkAppN (mkConst ``wpBlockTerm_enter_erased_eq)
    #[ops.propTy, ba[1]!, ba[3]!, ba[4]!, fn, ba[6]!, ba[7]!, ba[8]!, ba[9]!,
      blkId, args, revArgs, bOut, pre, hBlk, hRev, mv])
  replaceMainGoal [mv.mvarId!]
  restoreConcreteEntailsGoal

end

local syntax "memchr_enter" : tactic
local elab_rules : tactic | `(tactic| memchr_enter) => runMemchrEnter

private theorem leBytes64_word64OfBytesLE {bs : List (BitVec 8)} {off : Nat}
    (h8 : off + 8 ≤ bs.length) :
    AsmCore.leBytes64 (X86.Obj.word64OfBytesLE bs off) = (bs.drop off).take 8 := by
  have hDrop : (bs.drop off).take 8 =
      [bs.getD off 0#8, bs.getD (off + 1) 0#8, bs.getD (off + 2) 0#8, bs.getD (off + 3) 0#8,
       bs.getD (off + 4) 0#8, bs.getD (off + 5) 0#8, bs.getD (off + 6) 0#8, bs.getD (off + 7) 0#8] := by
    apply List.ext_getElem
    · simp; omega
    · intro i hi1 hi2
      have hi8 : i < 8 := by simpa using hi2
      simp only [List.getElem_take, List.getElem_drop]
      rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i'
      · simp [List.getD, List.getElem?_eq_getElem (show off < bs.length by omega)]
      · simp [List.getD, List.getElem?_eq_getElem (show off + 1 < bs.length by omega)]
      · simp [List.getD, List.getElem?_eq_getElem (show off + 2 < bs.length by omega)]
      · simp [List.getD, List.getElem?_eq_getElem (show off + 3 < bs.length by omega)]
      · simp [List.getD, List.getElem?_eq_getElem (show off + 4 < bs.length by omega)]
      · simp [List.getD, List.getElem?_eq_getElem (show off + 5 < bs.length by omega)]
      · simp [List.getD, List.getElem?_eq_getElem (show off + 6 < bs.length by omega)]
      · simp [List.getD, List.getElem?_eq_getElem (show off + 7 < bs.length by omega)]
      · omega
  rw [hDrop]
  have hByte : ∀ (b7 b6 b5 b4 b3 b2 b1 b0 : BitVec 8),
      AsmCore.leBytes64 (((b7 ++ b6 ++ b5 ++ b4) ++ (b3 ++ b2 ++ b1 ++ b0))) =
      [b0, b1, b2, b3, b4, b5, b6, b7] := by
    intro b7 b6 b5 b4 b3 b2 b1 b0
    have h0 := b0.isLt; have h1 := b1.isLt; have h2 := b2.isLt; have h3 := b3.isLt
    have h4 := b4.isLt; have h5 := b5.isLt; have h6 := b6.isLt; have h7 := b7.isLt
    have hOrAdd : ∀ (a b n : Nat), b < 2 ^ n → (a <<< n ||| b) = a * 2 ^ n + b := by
      intro a b n hlt
      rw [← Nat.shiftLeft_add_eq_or_of_lt hlt, Nat.shiftLeft_eq]
    have hVal : (((b7 ++ b6 ++ b5 ++ b4) ++ (b3 ++ b2 ++ b1 ++ b0))).toNat =
        (((((((b7.toNat * 256 + b6.toNat) * 256 + b5.toNat) * 256 + b4.toNat) * 256 +
          b3.toNat) * 256 + b2.toNat) * 256 + b1.toNat) * 256 + b0.toNat) := by
      simp only [BitVec.toNat_append]
      rw [hOrAdd _ _ 8 h6, hOrAdd _ _ 8 h5, hOrAdd _ _ 8 h4,
          hOrAdd _ _ 8 h2, hOrAdd _ _ 8 h1, hOrAdd _ _ 8 h0,
          hOrAdd _ _ (8 + 8 + 8 + 8) (by omega)]
      omega
    simp only [AsmCore.leBytes64, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      · apply BitVec.eq_of_toNat_eq
        simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, hVal]
        omega
  exact hByte _ _ _ _ _ _ _ _

public theorem ptsTo_split_byte {ptr : BitVec 64} {dq : AtomSep.Dfrac}
    {bs : List (BitVec 8)} {cur : Nat}
    (hcur : cur < bs.length) (hNoWrap : bs.length < 2 ^ 64) :
    X86.ptsTo ptr dq bs =
      (X86.ptsTo (ptr + BitVec.ofNat 64 cur) dq [bs[cur]'hcur] ∗
       (X86.ptsTo ptr dq (bs.take cur) ∗
        X86.ptsTo (ptr + BitVec.ofNat 64 (cur + 1)) dq (bs.drop (cur + 1)))) := by
  have hEq : bs = bs.take cur ++ ([bs[cur]'hcur] ++ bs.drop (cur + 1)) := by
    rw [List.cons_append, List.nil_append, List.getElem_cons_drop, List.take_append_drop]
  conv => lhs; rw [hEq]
  have h1 := X86.ptsTo_append (addr := ptr) (q := dq)
    (bs1 := bs.take cur) (bs2 := [bs[cur]'hcur] ++ bs.drop (cur + 1)) (by simp; omega)
  have hLen1 : (bs.take cur).length = cur := by simp; omega
  rw [h1, hLen1]
  have h2 := X86.ptsTo_append (addr := ptr + BitVec.ofNat 64 cur) (q := dq)
    (bs1 := [bs[cur]'hcur]) (bs2 := bs.drop (cur + 1)) (by simp; omega)
  rw [h2]
  have hLen2 : ([bs[cur]'hcur] : List (BitVec 8)).length = 1 := rfl
  rw [hLen2, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [X86.sepConj_comm (X86.ptsTo ptr dq (bs.take cur)), X86.sepConj_assoc,
      X86.sepConj_comm (X86.ptsTo (ptr + BitVec.ofNat 64 (cur + 1)) dq (bs.drop (cur + 1)))]

public theorem ptsTo_split_word64 {ptr : BitVec 64} {dq : AtomSep.Dfrac}
    {bs : List (BitVec 8)} {cur : Nat}
    (h8 : cur + 8 ≤ bs.length) (hNoWrap : bs.length < 2 ^ 64) :
    X86.ptsTo ptr dq bs =
      (X86.ptsTo (ptr + BitVec.ofNat 64 cur) dq (AsmCore.leBytes64 (X86.Obj.word64OfBytesLE bs cur)) ∗
       (X86.ptsTo ptr dq (bs.take cur) ∗
        X86.ptsTo (ptr + BitVec.ofNat 64 (cur + 8)) dq (bs.drop (cur + 8)))) := by
  have hEq : bs = bs.take cur ++ ((bs.drop cur).take 8 ++ bs.drop (cur + 8)) := by
    rw [show bs.drop (cur + 8) = (bs.drop cur).drop 8 by rw [List.drop_drop, Nat.add_comm],
        List.take_append_drop, List.take_append_drop]
  conv => lhs; rw [hEq]
  have h1 := X86.ptsTo_append (addr := ptr) (q := dq)
    (bs1 := bs.take cur) (bs2 := (bs.drop cur).take 8 ++ bs.drop (cur + 8)) (by simp; omega)
  have hLen1 : (bs.take cur).length = cur := by simp; omega
  rw [h1, hLen1]
  have h2 := X86.ptsTo_append (addr := ptr + BitVec.ofNat 64 cur) (q := dq)
    (bs1 := (bs.drop cur).take 8) (bs2 := bs.drop (cur + 8)) (by simp; omega)
  have hLen2 : ((bs.drop cur).take 8).length = 8 := by simp; omega
  rw [h2, hLen2, ← leBytes64_word64OfBytesLE h8]
  simp only [show ptr + BitVec.ofNat 64 cur + BitVec.ofNat 64 8 = ptr + BitVec.ofNat 64 (cur + 8) by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
  rw [X86.sepConj_comm (X86.ptsTo ptr dq (bs.take cur)), X86.sepConj_assoc,
      X86.sepConj_comm (X86.ptsTo (ptr + BitVec.ofNat 64 (cur + 8)) dq (bs.drop (cur + 8)))]

/-- Alignment offset `((p + 7) &&& ~7) - p` always satisfies `.toNat ≤ 7` (even if `p + 7` wraps). -/
public theorem alignOff_toNat_le_seven (p : BitVec 64) :
    (((p + 7#64) &&& 0xfffffffffffffff8#64) - p).toNat ≤ 7 := by
  have hMod : ((p + 7#64) &&& 0xfffffffffffffff8#64).toNat = (p + 7#64).toNat - (p + 7#64).toNat % 8 := by
    have hAnd : ∀ x : BitVec 64, (x &&& 0xfffffffffffffff8#64).toNat = x.toNat - x.toNat % 8 := by
      intro x
      have hEq : (x &&& 0xfffffffffffffff8#64) = (x >>> 3) <<< 3 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
        by_cases h0 : i = 0
        · subst h0; simp
        · by_cases h1 : i = 1
          · subst h1; simp
          · by_cases h2 : i = 2
            · subst h2; simp
            · have hi3 : 3 ≤ i := by omega
              have hMask : (0xfffffffffffffff8#64).getLsbD i = true := by
                have hAll : ∀ k : Fin 64, 3 ≤ k.val → (0xfffffffffffffff8#64).getLsbD k.val = true := by decide
                exact hAll ⟨i, hi⟩ hi3
              rw [hMask, Bool.and_true]
              simp only [show ¬ i < 3 by omega, decide_false, Bool.not_false, Bool.true_and,
                show 3 + (i - 3) = i by omega, hi, decide_true, Bool.and_true]
      rw [hEq]
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
        Nat.shiftRight_eq_div_pow]
      have hx := x.isLt
      have hMulLt : (x.toNat / 8) * 8 < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt hMulLt]
      omega
    exact hAnd (p + 7#64)
  have hp := p.isLt
  have hAdd : (p + 7#64).toNat = (p.toNat + 7) % 2 ^ 64 := by
    simp [BitVec.toNat_add]
  have hSub : (((p + 7#64) &&& 0xfffffffffffffff8#64) - p).toNat =
      (2 ^ 64 - p.toNat + ((p + 7#64) &&& 0xfffffffffffffff8#64).toNat) % 2 ^ 64 := by
    rw [BitVec.toNat_sub]
  rw [hSub, hMod, hAdd]
  by_cases hWrap : p.toNat + 7 < 2 ^ 64
  · rw [Nat.mod_eq_of_lt hWrap]; omega
  · have hEq : (p.toNat + 7) % 2 ^ 64 = p.toNat + 7 - 2 ^ 64 := by
      have hModSub : (p.toNat + 7) % 2 ^ 64 = (p.toNat + 7 - 2 ^ 64) % 2 ^ 64 := by
        have h1 : p.toNat + 7 = (p.toNat + 7 - 2 ^ 64) + 2 ^ 64 := by omega
        conv => lhs; rw [h1]
        rw [Nat.add_mod_right]
      rw [hModSub, Nat.mod_eq_of_lt (by omega)]
    rw [hEq]; omega

private theorem nat_add_sub_split {A B C D : Nat} (h1 : C ≤ A) (h2 : D ≤ B) :
    A + B - (C + D) = (A - C) + (B - D) := by omega

/-- Abstract byte-wise SWAR lemma: if byte `j` of `x` is `0` and byte `j` of `C` is `0` (for `j = 0`)
    or `1` (for `j ≥ 1`), then bit `8 * j + 7` of `(2^64 + C - x) mod 2^64` is `0`. -/
private theorem sub_byte_msb_false {C x j : Nat} (hj : j < 8) (hxLt : x < 2 ^ 64)
    (hxZero : (x / 2 ^ (8 * j)) % 256 = 0)
    (hCByte : (C / 2 ^ (8 * j)) % 256 = if j = 0 then 0 else 1) :
    ((2 ^ 64 + C - x) % 2 ^ 64 / 2 ^ (8 * j + 7)) % 2 = 0 := by
  have hmPos : 0 < 2 ^ (8 * j) := Nat.pow_pos (by decide)
  have hPow7 : 2 ^ (8 * j + 7) = 128 * 2 ^ (8 * j) := by
    rw [Nat.pow_add, Nat.mul_comm]
  have hPow8 : 2 ^ (8 * j + 8) = 256 * 2 ^ (8 * j) := by
    rw [Nat.pow_add, Nat.mul_comm]
  have hDvd : 256 * 2 ^ (8 * j) ∣ 2 ^ 64 := by
    rw [← hPow8]
    exact Nat.pow_dvd_pow 2 (by omega)
  obtain ⟨K, hK⟩ := hDvd
  generalize hm : 2 ^ (8 * j) = m at hmPos hPow7 hPow8 hK hxZero hCByte ⊢
  have h128Pos : 0 < 128 * m := Nat.mul_pos (by decide) hmPos
  have h256Pos : 0 < 256 * m := Nat.mul_pos (by decide) hmPos
  have hMod256 : ((2 ^ 64 + C - x) % 2 ^ 64) % (256 * m) = (2 ^ 64 + C - x) % (256 * m) :=
    Nat.mod_mod_of_dvd _ ⟨K, hK⟩
  have hBitMod : ∀ D : Nat, (D / (128 * m)) % 2 = (D % (256 * m)) / (128 * m) := by
    intro D
    have hDivMod := Nat.div_add_mod D (256 * m)
    have hSplit : D / (128 * m) = 2 * (D / (256 * m)) + (D % (256 * m)) / (128 * m) := by
      have hEq : D = (128 * m) * (2 * (D / (256 * m))) + D % (256 * m) := by
        calc D = (256 * m) * (D / (256 * m)) + D % (256 * m) := hDivMod.symm
          _ = (128 * m) * (2 * (D / (256 * m))) + D % (256 * m) := by
              have h256 : 256 * m = (128 * m) * 2 := by omega
              rw [h256, Nat.mul_assoc]
      conv => lhs; rw [hEq]
      rw [Nat.mul_add_div h128Pos]
    rw [hSplit, Nat.mul_add_mod]
    have hLt2 : (D % (256 * m)) / (128 * m) < 2 :=
      Nat.div_lt_of_lt_mul (by
        have hLt := Nat.mod_lt D h256Pos
        omega)
    exact Nat.mod_eq_of_lt hLt2
  rw [hPow7, hBitMod, hMod256]
  have hxDecomp : x = (x / (256 * m)) * (256 * m) + x % m := by
    have h1 := Nat.div_add_mod x m
    have h2 := Nat.div_add_mod (x / m) 256
    rw [hxZero, Nat.add_zero] at h2
    have h3 : x / m / 256 = x / (256 * m) := by
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm]
    rw [h3] at h2
    calc x = m * (x / m) + x % m := h1.symm
      _ = m * (256 * (x / (256 * m))) + x % m := by rw [← h2]
      _ = (x / (256 * m)) * (256 * m) + x % m := by
          rw [← Nat.mul_assoc, Nat.mul_comm m 256, Nat.mul_comm (256 * m)]
  have hcDecomp : C = (C / (256 * m)) * (256 * m) + ((C / m) % 256) * m + C % m := by
    have h1 := Nat.div_add_mod C m
    have h2 := Nat.div_add_mod (C / m) 256
    have h3 : C / m / 256 = C / (256 * m) := by
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm]
    rw [h3] at h2
    calc C = m * (C / m) + C % m := h1.symm
      _ = m * (256 * (C / (256 * m)) + (C / m) % 256) + C % m := by conv => lhs; rw [← h2]
      _ = (C / (256 * m)) * (256 * m) + ((C / m) % 256) * m + C % m := by
          rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm m 256,
              Nat.mul_comm (256 * m), Nat.mul_comm m]
  have hxHiLt : x / (256 * m) < K := by
    rw [hK] at hxLt
    exact Nat.div_lt_of_lt_mul hxLt
  have hxLoLt : x % m < m := Nat.mod_lt _ hmPos
  have hcLoLt : C % m < m := Nat.mod_lt _ hmPos
  have hLt128 : (2 ^ 64 + C - x) % (256 * m) < 128 * m := by
    by_cases hj0 : j = 0
    · subst hj0
      have hm1 : m = 1 := hm.symm
      have hCByte0 : (C / m) % 256 = 0 := by simpa using hCByte
      have hxLo0 : x % m = 0 := by rw [hm1]; exact Nat.mod_one x
      have hcLo0 : C % m = 0 := by rw [hm1]; exact Nat.mod_one C
      have hRem : 2 ^ 64 + C - x = (K + C / (256 * m) - x / (256 * m)) * (256 * m) := by
        have hA : x / (256 * m) * (256 * m) ≤ (K + C / (256 * m)) * (256 * m) :=
          Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_of_lt hxHiLt) (Nat.le_add_right K _))
        conv => lhs; rw [hK, hcDecomp, hCByte0, hxDecomp]
        rw [Nat.zero_mul, Nat.add_zero, hxLo0, hcLo0, Nat.add_zero, Nat.add_zero,
            Nat.mul_comm (256 * m) K, ← Nat.add_mul, ← Nat.sub_mul]
      rw [hRem, Nat.mul_mod_left]
      exact h128Pos
    · have hCByte1 : (C / m) % 256 = 1 := by simpa [hj0] using hCByte
      have hRem : 2 ^ 64 + C - x =
          (K + C / (256 * m) - x / (256 * m)) * (256 * m) + (m + C % m - x % m) := by
        have hA : x / (256 * m) * (256 * m) ≤ (K + C / (256 * m)) * (256 * m) :=
          Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_of_lt hxHiLt) (Nat.le_add_right K _))
        have hB : x % m ≤ m + C % m := by omega
        conv => lhs; rw [hK, hcDecomp, hCByte1, Nat.one_mul, hxDecomp]
        rw [Nat.mul_comm (256 * m) K, ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_mul,
            Nat.add_assoc ((K + C / (256 * m)) * (256 * m)) m (C % m),
            nat_add_sub_split hA hB, ← Nat.sub_mul]
      rw [hRem, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      omega
  exact Nat.div_eq_of_lt hLt128

private theorem bv64_getLsbD_false_of_div {v : BitVec 64} {k : Nat} (hk : k < 64)
    (h : (v.toNat / 2 ^ k) % 2 = 0) : v.getLsbD k = false := by
  rw [BitVec.getLsbD_eq_getElem?_getD]
  simp only [BitVec.getElem?_eq_getElem hk, Option.getD_some,
    BitVec.getElem_eq_testBit_toNat, Nat.testBit_eq_decide_div_mod_eq, h]
  rfl

private theorem swar_c_byte {j : Nat} (hj : j < 8) :
    (0x0101010101010100 / 2 ^ (8 * j)) % 256 = if j = 0 then 0 else 1 := by
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j'
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · omega

/-- Core SWAR soundness: if `((0x0101010101010100 - x) ||| x) &&& 0x8080808080808080 = 0x8080808080808080`,
    then none of the 8 bytes of `x` is zero. -/
private theorem swar_no_zero_byte {x : BitVec 64}
    (hSwar : (((0x0101010101010100#64 - x) ||| x) &&& 0x8080808080808080#64) = 0x8080808080808080#64)
    {j : Nat} (hj : j < 8) :
    (x.toNat / 2 ^ (8 * j)) % 256 ≠ 0 := by
  intro hZero
  have hBit : (((0x0101010101010100#64 - x) ||| x) &&& 0x8080808080808080#64).getLsbD (8 * j + 7) =
      (0x8080808080808080#64).getLsbD (8 * j + 7) := by rw [hSwar]
  have hMask : (0x8080808080808080#64).getLsbD (8 * j + 7) = true := by
    rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j'
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · omega
  rw [hMask, BitVec.getLsbD_and, hMask, Bool.and_true, BitVec.getLsbD_or] at hBit
  have hxBit : x.getLsbD (8 * j + 7) = false := by
    apply bv64_getLsbD_false_of_div (by omega)
    have hDiv : x.toNat / 2 ^ (8 * j + 7) = (x.toNat / 2 ^ (8 * j)) / 128 := by
      rw [Nat.pow_add, Nat.div_div_eq_div_mul]
    rw [hDiv]; omega
  have hSubBit : (0x0101010101010100#64 - x).getLsbD (8 * j + 7) = false := by
    apply bv64_getLsbD_false_of_div (by omega)
    have hSubNat : (0x0101010101010100#64 - x).toNat =
        (2 ^ 64 + 0x0101010101010100 - x.toNat) % 2 ^ 64 := by
      have hxLe : x.toNat ≤ 2 ^ 64 := Nat.le_of_lt x.isLt
      have hModC : (0x0101010101010100#64).toNat = 0x0101010101010100 := by
        simp [BitVec.toNat_ofNat]
      rw [BitVec.toNat_sub, hModC, Nat.sub_add_comm hxLe]
    rw [hSubNat]
    exact sub_byte_msb_false hj x.isLt hZero (swar_c_byte hj)
  simp [hxBit, hSubBit] at hBit

/-- Byte `j` of `word64OfBytesLE bs cur` equals `bs[cur + j]`. -/
private theorem word64OfBytesLE_byte {bs : List (BitVec 8)} {cur j : Nat}
    (h8 : cur + 8 ≤ bs.length) (hj : j < 8) :
    ((X86.Obj.word64OfBytesLE bs cur).toNat / 2 ^ (8 * j)) % 256 = (bs[cur + j]'(by omega)).toNat := by
  have hLe := leBytes64_word64OfBytesLE h8
  have hElem : (AsmCore.leBytes64 (X86.Obj.word64OfBytesLE bs cur))[j]'(by simp [AsmCore.leBytes64]; omega) =
      ((bs.drop cur).take 8)[j]'(by simp; omega) := by
    simp only [hLe]
  have hRhs : ((bs.drop cur).take 8)[j]'(by simp; omega) = bs[cur + j]'(by omega) := by
    simp [List.getElem_take, List.getElem_drop]
  rw [hRhs] at hElem
  have hLhs : ((AsmCore.leBytes64 (X86.Obj.word64OfBytesLE bs cur))[j]'(by simp [AsmCore.leBytes64]; omega)).toNat =
      ((X86.Obj.word64OfBytesLE bs cur).toNat / 2 ^ (8 * j)) % 256 := by
    rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j'
    · simp [AsmCore.leBytes64, BitVec.extractLsb', Nat.shiftRight_eq_div_pow]
    · simp [AsmCore.leBytes64, BitVec.extractLsb', Nat.shiftRight_eq_div_pow]
    · simp [AsmCore.leBytes64, BitVec.extractLsb', Nat.shiftRight_eq_div_pow]
    · simp [AsmCore.leBytes64, BitVec.extractLsb', Nat.shiftRight_eq_div_pow]
    · simp [AsmCore.leBytes64, BitVec.extractLsb', Nat.shiftRight_eq_div_pow]
    · simp [AsmCore.leBytes64, BitVec.extractLsb', Nat.shiftRight_eq_div_pow]
    · simp [AsmCore.leBytes64, BitVec.extractLsb', Nat.shiftRight_eq_div_pow]
    · simp [AsmCore.leBytes64, BitVec.extractLsb', Nat.shiftRight_eq_div_pow]
    · omega
  rw [← hLhs, hElem]

/-- Byte `j` of `0x0101010101010101#64 * b.zeroExtend 64` equals `b`. -/
private theorem repByte64_byte (b : BitVec 8) {j : Nat} (hj : j < 8) :
    ((0x0101010101010101#64 * b.zeroExtend 64).toNat / 2 ^ (8 * j)) % 256 = b.toNat := by
  have hb := b.isLt
  have hMul : (0x0101010101010101#64 * b.zeroExtend 64).toNat =
      0x0101010101010101 * b.toNat := by
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.zeroExtend, BitVec.toNat_setWidth]
    rw [Nat.mod_eq_of_lt (show 0x0101010101010101 < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show b.toNat < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show 0x0101010101010101 * b.toNat < 2 ^ 64 by omega)]
  rw [hMul]
  have hDecomp :
      0x0101010101010101 = (0x0101010101010101 / 2 ^ (8 * j)) * 2 ^ (8 * j) + 0x0101010101010101 % 2 ^ (8 * j) ∧
      (0x0101010101010101 / 2 ^ (8 * j)) % 256 = 1 ∧
      (0x0101010101010101 % 2 ^ (8 * j)) * 255 < 2 ^ (8 * j) := by
    rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j' <;> omega
  let m := 2 ^ (8 * j)
  obtain ⟨hEq, hMod1, hLoLt⟩ := hDecomp
  have hProd : 0x0101010101010101 * b.toNat =
      m * ((0x0101010101010101 / m) * b.toNat) + (0x0101010101010101 % m) * b.toNat := by
    conv => lhs; rw [hEq]
    rw [Nat.add_mul, Nat.mul_comm (0x0101010101010101 / m) m, Nat.mul_assoc]
  have hRemLt : (0x0101010101010101 % m) * b.toNat < m := by
    calc (0x0101010101010101 % m) * b.toNat
        ≤ (0x0101010101010101 % m) * 255 := Nat.mul_le_mul_left _ (by omega)
      _ < m := hLoLt
  change (0x0101010101010101 * b.toNat / m) % 256 = b.toNat
  rw [hProd, Nat.mul_add_div (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hRemLt, Nat.add_zero,
      Nat.mul_mod, hMod1, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hb]

/-- If `y0 &&& 0x8080... &&& y1 = 0x8080...` for the two 8-byte words at `cur` and `cur + 8`,
    then none of the 16 bytes `bs[cur .. cur + 15]` equals `needle.truncate 8`. -/
public theorem swar16_no_match {bs : List (BitVec 8)} {cur : Nat} {needle : BitVec 64}
    (h16 : cur + 16 ≤ bs.length)
    (hTest :
      let rep := (0x0101010101010100#64 + 1#64) * (needle.truncate 8).zeroExtend 64
      let x0 := X86.Obj.word64OfBytesLE bs cur ^^^ rep
      let x1 := X86.Obj.word64OfBytesLE bs (cur + 8) ^^^ rep
      (((0x0101010101010100#64 - x0) ||| x0) &&& 0x8080808080808080#64) &&&
        ((0x0101010101010100#64 - x1) ||| x1) = 0x8080808080808080#64) :
    ∀ j (hj : j < 16), bs[cur + j]'(by omega) ≠ needle.truncate 8 := by
  dsimp only at hTest
  have hRepEq : (0x0101010101010100#64 + 1#64) * (needle.truncate 8).zeroExtend 64 =
      0x0101010101010101#64 * (needle.truncate 8).zeroExtend 64 := rfl
  rw [hRepEq] at hTest
  let rep := 0x0101010101010101#64 * (needle.truncate 8).zeroExtend 64
  let x0 := X86.Obj.word64OfBytesLE bs cur ^^^ rep
  let x1 := X86.Obj.word64OfBytesLE bs (cur + 8) ^^^ rep
  have hAndSplit : ∀ a b m : BitVec 64, ((a &&& m) &&& b = m) → (a &&& m = m ∧ b &&& m = m) := by
    intro a b m h
    constructor
    · apply BitVec.eq_of_getLsbD_eq; intro i _
      have hbi := congrArg (fun v => v.getLsbD i) h
      simp only [BitVec.getLsbD_and] at hbi ⊢
      revert hbi
      cases a.getLsbD i <;> cases b.getLsbD i <;> cases m.getLsbD i <;> decide
    · apply BitVec.eq_of_getLsbD_eq; intro i _
      have hbi := congrArg (fun v => v.getLsbD i) h
      simp only [BitVec.getLsbD_and] at hbi ⊢
      revert hbi
      cases a.getLsbD i <;> cases b.getLsbD i <;> cases m.getLsbD i <;> decide
  obtain ⟨hSwar0, hSwar1⟩ := hAndSplit
    ((0x0101010101010100#64 - x0) ||| x0) ((0x0101010101010100#64 - x1) ||| x1)
    0x8080808080808080#64 hTest
  have hXorZero : ∀ (w : BitVec 64) (j : Nat), j < 8 →
      (w.toNat / 2 ^ (8 * j)) % 256 = (rep.toNat / 2 ^ (8 * j)) % 256 →
      ((w ^^^ rep).toNat / 2 ^ (8 * j)) % 256 = 0 := by
    intro w j hj hEqByte
    have hBitEq : ∀ k < 8, (w ^^^ rep).toNat.testBit (8 * j + k) = false := by
      intro k hk
      have hLt64 : 8 * j + k < 64 := by omega
      have hXorBit : (w ^^^ rep).toNat.testBit (8 * j + k) =
          (w.toNat.testBit (8 * j + k) != rep.toNat.testBit (8 * j + k)) := by
        rw [← BitVec.getElem_eq_testBit_toNat (x := w ^^^ rep) (i := 8 * j + k) (h := hLt64),
            BitVec.getElem_xor,
            BitVec.getElem_eq_testBit_toNat (x := w) (i := 8 * j + k) (h := hLt64),
            BitVec.getElem_eq_testBit_toNat (x := rep) (i := 8 * j + k) (h := hLt64)]
      rw [hXorBit]
      have hSub : ∀ n : Nat, n.testBit (8 * j + k) = ((n / 2 ^ (8 * j)) % 256).testBit k := by
        intro n
        rw [show (256 : Nat) = 2 ^ 8 by rfl, Nat.testBit_mod_two_pow]
        simp only [hk, decide_true, Bool.true_and, Nat.testBit_div_two_pow, Nat.add_comm]
      rw [hSub w.toNat, hSub rep.toNat, hEqByte, bne_self_eq_false]
    have hModZero : ∀ m : Nat, (∀ k < 8, m.testBit k = false) → m % 256 = 0 := by
      intro m hBits
      apply Nat.eq_of_testBit_eq
      intro k
      rw [show (256 : Nat) = 2 ^ 8 by rfl, Nat.testBit_mod_two_pow]
      by_cases hk : k < 8
      · simp [hk, hBits k hk]
      · simp [hk]
    apply hModZero
    intro k hk
    rw [Nat.testBit_div_two_pow, Nat.add_comm]
    exact hBitEq k hk
  intro j hj hEq
  by_cases hj8 : j < 8
  · have hZero := hXorZero (X86.Obj.word64OfBytesLE bs cur) j hj8 (by
      rw [word64OfBytesLE_byte (by omega) hj8, repByte64_byte _ hj8, hEq])
    exact swar_no_zero_byte hSwar0 hj8 hZero
  · have hj' : j - 8 < 8 := by omega
    have hZero := hXorZero (X86.Obj.word64OfBytesLE bs (cur + 8)) (j - 8) hj' (by
      rw [word64OfBytesLE_byte (by omega) hj', repByte64_byte _ hj']
      have hIdx : cur + 8 + (j - 8) = cur + j := by omega
      simp only [hIdx, hEq])
    exact swar_no_zero_byte hSwar1 hj' hZero

/-- Metadata lemmas for `memchr_aligned`'s L2 function (avoiding full-function reduction). -/
private theorem memchr_l2_cc :
    rNvNtNtCs9L9tuJX2du2_4core5slice6memchr14memchr_alignedCert.toMidFn.fn.cc = 10 :=
  (L2.raiseFn_meta .erased rNvNtNtCs9L9tuJX2du2_4core5slice6memchr14memchr_alignedL1Fn {}).1

private theorem memchr_l2_allocas :
    rNvNtNtCs9L9tuJX2du2_4core5slice6memchr14memchr_alignedCert.toMidFn.fn.allocas = [] :=
  (L2.raiseFn_meta .erased rNvNtNtCs9L9tuJX2du2_4core5slice6memchr14memchr_alignedL1Fn {}).2.2

private theorem memchr_l2_entry :
    rNvNtNtCs9L9tuJX2du2_4core5slice6memchr14memchr_alignedCert.toMidFn.fn.entry = 0 :=
  (L2.raiseFn_meta .erased rNvNtNtCs9L9tuJX2du2_4core5slice6memchr14memchr_alignedL1Fn {}).2.1

public section

-- ═════════════════════════════════════════════════════════════════════════════
-- `core::slice::memchr::memchr_aligned`
-- ═════════════════════════════════════════════════════════════════════════════

/-- `FnSpec` for `core::slice::memchr::memchr_aligned(needle, dataPtr, len)` on byte slices
    of length `≥ 16`. Returns `Option<usize>` in `(rax, rdx)`:
    - `[1, idx]` when `findFirstByte bs (needle.truncate 8) = some idx`,
    - `[0, len]` when `findFirstByte bs (needle.truncate 8) = none`. -/
@[expose] def memchrAlignedFnSpec (needle dataPtr : BitVec 64) (dq : AtomSep.Dfrac)
    (bs : List (BitVec 8)) (stackNeed : Nat := 16)
    (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Ret2Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := 10
      pre := fun args =>
        match args with
        | [.int .w64 a0, .int .w64 a1, .int .w64 a2, .int .w64 _, .int .w64 _, .int .w64 _] =>
          ⌜a0 = needle ∧ a1 = dataPtr ∧ a2 = BitVec.ofNat 64 bs.length ∧
            16 ≤ bs.length ∧ bs.length < 2 ^ 64⌝ ∗
          X86.ptsTo dataPtr dq bs
        | _ => ⌜False⌝
      post := fun _ rets =>
        ⌜match findFirstByte bs (needle.truncate 8) with
         | some idx => rets = [.int .w64 1#64, .int .w64 (BitVec.ofNat 64 idx)]
         | none => rets = [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 bs.length)]⌝ ∗
        X86.ptsTo dataPtr dq bs }

set_option maxRecDepth 4000 in
/-- Placement-generic ProofLib V5 proof of `core::slice::memchr::memchr_aligned`. -/
theorem memchrAligned_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (needle dataPtr : BitVec 64) (dq : AtomSep.Dfrac) (bs : List (BitVec 8))
    (hCode : ctx ⊢ CodeAtomLoaded rNvNtNtCs9L9tuJX2du2_4core5slice6memchr14memchr_alignedAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none) :
    FnSpecAt runCfg (pl.atomAddr rNvNtNtCs9L9tuJX2du2_4core5slice6memchr14memchr_alignedAtomId) ctx
      (memchrAlignedFnSpec needle dataPtr dq bs 16 tls) := by
  let env : ProofLib.X86.Program.X86EnvCtx :=
    { symAddr := fun _ => pl.atomAddr rNvNtNtCs9L9tuJX2du2_4core5slice6memchr14memchr_alignedAtomId
      calls := fun _ _ _ => False
      callsInd := fun _ _ _ => False
      callConvs := x86CertCallConvTable
      ctx := ctx, ctxPers := inferInstance
      stackOf := fun s => if s = 0 then 16 else 0
      tls := tls }
  let prog : MidProg := MidProg.empty.add 0
    rNvNtNtCs9L9tuJX2du2_4core5slice6memchr14memchr_alignedCert.toMidFn
  have hLinked : X86ProgLinked runCfg .erased prog env := by
    refine x86ProgLinked_single (fun _ _ _ _ hCall _ => False.elim hCall)
      (by show x86CertCallConvTable.lookup
            rNvNtNtCs9L9tuJX2du2_4core5slice6memchr14memchr_alignedCert.toMidFn.fn.cc = some sysv6Ret2Cc
          rw [memchr_l2_cc]; exact lookup_ccSysv6Ret2)
      (fun _ _ _ _ => ?_)
    exact rNvNtNtCs9L9tuJX2du2_4core5slice6memchr14memchr_alignedLowerCert
      (calleeStack := env.stackOf)
      { codeLoaded := hCode, noExtern := hNoExt
        calleeAddrs := fun _ hc => by
          simp [rNvNtNtCs9L9tuJX2du2_4core5slice6memchr14memchr_alignedCert] at hc
        calleeSound := fun _ hc _ _ _ _ => by
          simp [rNvNtNtCs9L9tuJX2du2_4core5slice6memchr14memchr_alignedCert] at hc
        calleeGotSlots := fun _ hc _ => by
          simp [rNvNtNtCs9L9tuJX2du2_4core5slice6memchr14memchr_alignedCert] at hc
        calleeStacks := fun _ hc => by
          simp [rNvNtNtCs9L9tuJX2du2_4core5slice6memchr14memchr_alignedCert] at hc
        dataRefAddrs := fun _ hd => by
          simp [rNvNtNtCs9L9tuJX2du2_4core5slice6memchr14memchr_alignedCert] at hd
        dataRefGotSlots := fun _ hd _ => by
          simp [rNvNtNtCs9L9tuJX2du2_4core5slice6memchr14memchr_alignedCert] at hd
        callIndSound := fun hCI => by cases hCI
        switchTables := fun _ hsw => by cases hsw }
  refine x86_fnSpec_of_midProg (sym := 0) hLinked lookup_ccSysv6Ret2 fun args => ?_
  dsimp only [memchrAlignedFnSpec]; split
  · refine X86.pure_sepConj_elim_left fun ⟨h0, h1, h2, hGe16, hLenLt⟩ => ?_
    rcases h0.symm with rfl; rcases h1.symm with rfl; rcases h2.symm with rfl
    refine wpProgCall_enter (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) memchr_l2_cc fun ab _ => ?_
    rw [memchr_l2_allocas]
    dsimp only [midAllocaRes, midAllocaResAux, wpFnTerm]
    change (X86.ptsTo dataPtr dq bs ∗ X86.emp) ⊢ _
    rw [X86.sepConj_emp, memchr_l2_entry]
    let arch := progArch x86V4Arch .erased prog env.toV4 env.callCfg (fun o _ => runCfg.onExit o)
    let fn := rNvNtNtCs9L9tuJX2du2_4core5slice6memchr14memchr_alignedCert.toMidFn.fn
    let post : List Val → X86.SepProp := fun rets =>
      X86.bupd (X86.emp ∗ (⌜match findFirstByte bs (needle.truncate 8) with
         | some idx => rets = [.int .w64 1#64, .int .w64 (BitVec.ofNat 64 idx)]
         | none => rets = [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 bs.length)]⌝ ∗
        X86.ptsTo dataPtr dq bs))
    let res : X86.SepProp := X86.ptsTo dataPtr dq bs
    let end16 : BitVec 64 := BitVec.ofNat 64 (bs.length - 16)
    have hEnd16 : BitVec.ofNat 64 bs.length + 0xfffffffffffffff0#64 = end16 := by
      apply BitVec.eq_of_toNat_eq
      have hConst : (0xfffffffffffffff0#64).toNat = 2 ^ 64 - 16 := rfl
      rw [BitVec.toNat_add, hConst, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hLenLt, Nat.mod_eq_of_lt (show bs.length - 16 < 2 ^ 64 by omega)]
      have hEqSum : bs.length + (2 ^ 64 - 16) = (bs.length - 16) + 2 ^ 64 := by
        have h16lt : 16 ≤ 2 ^ 64 := by decide
        omega
      rw [hEqSum, Nat.add_mod_right, Nat.mod_eq_of_lt (show bs.length - 16 < 2 ^ 64 by omega)]
    -- Block 14: return `none` (`[0, len]`)
    have hBlk14 : findFirstByte bs (needle.truncate 8) = none →
        res ⊢ wpBlockTerm arch .erased env.toV4 env.callCfg fn ab post post
          (fun o _ => runCfg.onExit o) 14
          [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 bs.length)] := by
      intro hNone
      memchr_enter
      prog_steps
      refine X86.Entails.trans ?_ (X86.bupd_intro _)
      rw [X86.emp_sepConj, hNone]
      exact X86.pure_sepConj_intro_left rfl (X86.Entails.refl _)
    -- Block 15 & Block 16: return `some cur` (`[1, cur]`)
    have hBlk15 : ∀ (cur : Nat), findFirstByte bs (needle.truncate 8) = some cur →
        res ⊢ wpBlockTerm arch .erased env.toV4 env.callCfg fn ab post post
          (fun o _ => runCfg.onExit o) 15 [.int .w64 (BitVec.ofNat 64 cur)] := by
      intro cur hSome
      memchr_enter
      prog_steps
      refine X86.Entails.trans ?_ (X86.bupd_intro _)
      rw [X86.emp_sepConj, hSome]
      exact X86.pure_sepConj_intro_left rfl (X86.Entails.refl _)
    have hBlk16 : ∀ (cur : Nat), findFirstByte bs (needle.truncate 8) = some cur →
        res ⊢ wpBlockTerm arch .erased env.toV4 env.callCfg fn ab post post
          (fun o _ => runCfg.onExit o) 16 [.int .w64 (BitVec.ofNat 64 cur)] := by
      intro cur hSome
      memchr_enter
      prog_steps
      refine X86.Entails.trans ?_ (X86.bupd_intro _)
      rw [X86.emp_sepConj, hSome]
      exact X86.pure_sepConj_intro_left rfl (X86.Entails.refl _)
    -- Block 12: suffix byte loop (`cur .. bs.length - 1`)
    have hBlk12 : ∀ (rem cur : Nat), cur + rem = bs.length → cur < bs.length →
        findFirstByte bs (needle.truncate 8) = findFirstByteFrom bs (needle.truncate 8) cur →
        res ⊢ wpBlockTerm arch .erased env.toV4 env.callCfg fn ab post post
          (fun o _ => runCfg.onExit o) 12
          [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 bs.length),
           .int .w64 (BitVec.ofNat 64 cur), .int .w64 dataPtr, .int .w64 needle] := by
      intro rem
      induction rem with
      | zero => intro cur hEq hLt; omega
      | succ k ih =>
        intro cur hEq hLt hInv
        dsimp only [res]
        memchr_enter
        prog_steps 2
        norm_l2
        rw_lhs [ptsTo_split_byte (cur := cur) hLt hLenLt]
        prog_steps
        rw_lhs [← ptsTo_split_byte (cur := cur) hLt hLenLt]
        by_cases hMatch : bs[cur]'hLt = needle.truncate 8
        · refine sep_ite_true (by simp [hMatch]) ?_
          exact hBlk15 cur (hInv.trans (findFirstByteFrom_step_eq hLt hMatch))
        · refine sep_ite_false (by simp [beq_eq_false_iff_ne, hMatch]) ?_
          memchr_enter
          prog_steps
          norm_l2
          have hNext64 : BitVec.ofNat 64 cur + 1#64 = BitVec.ofNat 64 (cur + 1) := by
            rw [← BitVec.ofNat_add]
          have hInv' := hInv.trans (findFirstByteFrom_step_ne hLt hMatch)
          by_cases hNextLt : cur + 1 < bs.length
          · refine sep_ite_true ?_ ?_
            · rw [hNext64]
              simp only [bne_iff_ne]
              intro hEq64
              have hTo := congrArg BitVec.toNat hEq64
              simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLenLt,
                Nat.mod_eq_of_lt (show cur + 1 < 2 ^ 64 by omega)] at hTo
              omega
            · rw [hNext64]
              exact ih (cur + 1) (by omega) hNextLt hInv'
          · have hEqEnd : cur + 1 = bs.length := by omega
            refine sep_ite_false (by rw [hNext64, hEqEnd]; simp) ?_
            rw [hNext64, hEqEnd]
            exact hBlk14 (hInv'.trans (findFirstByteFrom_ge (by omega)))
    -- Block 10: suffix loop entry (`cur ≤ bs.length`)
    have hBlk10 : ∀ (cur : Nat), cur ≤ bs.length →
        findFirstByte bs (needle.truncate 8) = findFirstByteFrom bs (needle.truncate 8) cur →
        res ⊢ wpBlockTerm arch .erased env.toV4 env.callCfg fn ab post post
          (fun o _ => runCfg.onExit o) 10
          [.int .w64 (BitVec.ofNat 64 bs.length), .int .w64 (BitVec.ofNat 64 cur),
           .int .w64 dataPtr, .int .w64 needle] := by
      intro cur hLe hInv
      memchr_enter
      prog_steps
      by_cases hEnd : cur = bs.length
      · subst hEnd
        refine sep_ite_true (by simp) ?_
        exact hBlk14 (hInv.trans (findFirstByteFrom_ge (Nat.le_refl _)))
      · refine sep_ite_false ?_ ?_
        · simp only [beq_eq_false_iff_ne]
          intro hEq64
          have hTo := congrArg BitVec.toNat hEq64
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLenLt,
            Nat.mod_eq_of_lt (show cur < 2 ^ 64 by omega)] at hTo
          omega
        · memchr_enter
          prog_steps 2
          exact hBlk12 (bs.length - cur) cur (by omega) (by omega) hInv
    -- Block 8: 16-byte SWAR main loop (`cur + 16 ≤ bs.length`)
    let repNeedle : BitVec 64 := (0x0101010101010100#64 + 1#64) * (needle.truncate 8).zeroExtend 64
    have hBlk8 : ∀ (rem cur : Nat), cur + rem = bs.length → cur + 16 ≤ bs.length →
        findFirstByte bs (needle.truncate 8) = findFirstByteFrom bs (needle.truncate 8) cur →
        res ⊢ wpBlockTerm arch .erased env.toV4 env.callCfg fn ab post post
          (fun o _ => runCfg.onExit o) 8
          [.int .w64 end16, .int .w64 (BitVec.ofNat 64 bs.length),
           .int .w64 (BitVec.ofNat 64 cur), .int .w64 dataPtr, .int .w64 needle,
           .int .w64 0x8080808080808080#64, .int .w64 0x0101010101010100#64,
           .int .w64 repNeedle] := by
      intro rem
      induction rem using Nat.strongRecOn with
      | _ rem ih =>
        intro cur hEq h16 hInv
        dsimp only [res]
        -- Load first 8-byte word at `dataPtr + cur`
        memchr_enter
        prog_steps 2
        norm_l2
        rw_lhs [ptsTo_split_word64 (cur := cur) (by omega) hLenLt]
        prog_steps
        rw_lhs [← ptsTo_split_word64 (cur := cur) (by omega) hLenLt]
        -- Load second 8-byte word at `dataPtr + cur + 8`
        rw_lhs [ptsTo_split_word64 (cur := cur + 8) (by omega) hLenLt]
        rw_lhs [show dataPtr + BitVec.ofNat 64 (cur + 8) =
            dataPtr + BitVec.ofNat 64 cur + 8#64 by
            rw [BitVec.ofNat_add]; bv_omega]
        prog_steps
        rw_lhs [show dataPtr + BitVec.ofNat 64 cur + 8#64 =
            dataPtr + BitVec.ofNat 64 (cur + 8) by
            rw [BitVec.ofNat_add]; bv_omega]
        rw_lhs [← ptsTo_split_word64 (cur := cur + 8) (by omega) hLenLt]
        -- Branch on SWAR mask test
        by_cases hHit :
            (((0x0101010101010100#64 - (X86.Obj.word64OfBytesLE bs cur ^^^ repNeedle)) |||
              (X86.Obj.word64OfBytesLE bs cur ^^^ repNeedle)) &&& 0x8080808080808080#64) &&&
            ((0x0101010101010100#64 - (X86.Obj.word64OfBytesLE bs (cur + 8) ^^^ repNeedle)) |||
              (X86.Obj.word64OfBytesLE bs (cur + 8) ^^^ repNeedle)) = 0x8080808080808080#64
        · refine sep_ite_false (by simp [hHit]) ?_
          have hNone16 := swar16_no_match h16 hHit
          have hInv' := hInv.trans (findFirstByteFrom_step_range h16 hNone16)
          memchr_enter
          prog_steps
          have hAdd16 : BitVec.ofNat 64 cur + 0x10#64 = BitVec.ofNat 64 (cur + 16) := by
            rw [← BitVec.ofNat_add]
          by_cases hMore : cur + 32 ≤ bs.length
          · refine sep_ite_true ?_ ?_
            · rw [hAdd16]
              simp only [end16, BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (show cur + 16 < 2 ^ 64 by omega),
                Nat.mod_eq_of_lt (show bs.length - 16 < 2 ^ 64 by omega)]
              omega
            · rw [hAdd16]
              exact ih (rem - 16) (by omega) (cur + 16) (by omega) (by omega) hInv'
          · refine sep_ite_false ?_ ?_
            · rw [hAdd16]
              simp only [end16, BitVec.ule, decide_eq_false_iff_not, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (show cur + 16 < 2 ^ 64 by omega),
                Nat.mod_eq_of_lt (show bs.length - 16 < 2 ^ 64 by omega)]
              omega
            · rw [hAdd16]
              exact hBlk10 (cur + 16) (by omega) hInv'
        · refine sep_ite_true (by simp [bne_iff_ne, hHit]) ?_
          exact hBlk10 cur (by omega) hInv
    -- Block 7: SWAR setup
    have hBlk7 : ∀ (cur : Nat), cur + 16 ≤ bs.length →
        findFirstByte bs (needle.truncate 8) = findFirstByteFrom bs (needle.truncate 8) cur →
        res ⊢ wpBlockTerm arch .erased env.toV4 env.callCfg fn ab post post
          (fun o _ => runCfg.onExit o) 7
          [.int .w64 end16, .int .w64 (BitVec.ofNat 64 bs.length),
           .int .w64 (BitVec.ofNat 64 cur), .int .w64 dataPtr, .int .w64 needle] := by
      intro cur h16 hInv
      memchr_enter
      prog_steps 2
      exact hBlk8 (bs.length - cur) cur (by omega) h16 hInv
    -- Block 6: dispatch from prefix end to SWAR (B7) or suffix (B10)
    have hBlk6 : ∀ (prefixEnd : Nat), prefixEnd ≤ bs.length →
        findFirstByte bs (needle.truncate 8) = findFirstByteFrom bs (needle.truncate 8) prefixEnd →
        res ⊢ wpBlockTerm arch .erased env.toV4 env.callCfg fn ab post post
          (fun o _ => runCfg.onExit o) 6
          [.int .w64 (BitVec.ofNat 64 bs.length), .int .w64 (BitVec.ofNat 64 prefixEnd),
           .int .w64 dataPtr, .int .w64 needle] := by
      intro prefixEnd hLe hInv
      memchr_enter
      prog_steps
      norm_l2
      by_cases h16 : prefixEnd + 16 ≤ bs.length
      · refine sep_ite_false ?_ ?_
        · rw [hEnd16]
          simp only [end16, BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (show prefixEnd < 2 ^ 64 by omega),
            Nat.mod_eq_of_lt (show bs.length - 16 < 2 ^ 64 by omega)]
          omega
        · rw [hEnd16]
          exact hBlk7 prefixEnd h16 hInv
      · refine sep_ite_true ?_ ?_
        · rw [hEnd16]
          simp only [end16, BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (show prefixEnd < 2 ^ 64 by omega),
            Nat.mod_eq_of_lt (show bs.length - 16 < 2 ^ 64 by omega)]
          omega
        · exact hBlk10 prefixEnd hLe hInv
    -- Block 4: prefix byte loop (`cur .. prefixEnd - 1`)
    have hBlk4 : ∀ (prefixEnd rem cur : Nat), prefixEnd ≤ bs.length →
        cur + rem = prefixEnd → cur < prefixEnd →
        findFirstByte bs (needle.truncate 8) = findFirstByteFrom bs (needle.truncate 8) cur →
        res ⊢ wpBlockTerm arch .erased env.toV4 env.callCfg fn ab post post
          (fun o _ => runCfg.onExit o) 4
          [.int .w64 (BitVec.ofNat 64 bs.length), .int .w64 (BitVec.ofNat 64 prefixEnd),
           .int .w64 dataPtr, .int .w64 needle, .int .w64 (BitVec.ofNat 64 cur)] := by
      intro prefixEnd rem
      induction rem with
      | zero => intro cur _ hEq hLt; omega
      | succ k ih =>
        intro cur hPrefLe hEq hLt hInv
        have hCurLt : cur < bs.length := by omega
        dsimp only [res]
        memchr_enter
        prog_steps 2
        norm_l2
        rw_lhs [ptsTo_split_byte (cur := cur) hCurLt hLenLt]
        prog_steps
        rw_lhs [← ptsTo_split_byte (cur := cur) hCurLt hLenLt]
        by_cases hMatch : bs[cur]'hCurLt = needle.truncate 8
        · refine sep_ite_true (by simp [hMatch]) ?_
          exact hBlk16 cur (hInv.trans (findFirstByteFrom_step_eq hCurLt hMatch))
        · refine sep_ite_false (by simp [beq_eq_false_iff_ne, hMatch]) ?_
          memchr_enter
          prog_steps
          norm_l2
          have hNext64 : BitVec.ofNat 64 cur + 1#64 = BitVec.ofNat 64 (cur + 1) := by
            rw [← BitVec.ofNat_add]
          have hInv' := hInv.trans (findFirstByteFrom_step_ne hCurLt hMatch)
          by_cases hNextLt : cur + 1 < prefixEnd
          · refine sep_ite_true ?_ ?_
            · rw [hNext64]
              simp only [bne_iff_ne]
              intro hEq64
              have hTo := congrArg BitVec.toNat hEq64
              simp only [BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (show prefixEnd < 2 ^ 64 by omega),
                Nat.mod_eq_of_lt (show cur + 1 < 2 ^ 64 by omega)] at hTo
              omega
            · rw [hNext64]
              exact ih (cur + 1) hPrefLe (by omega) hNextLt hInv'
          · have hEqEnd : cur + 1 = prefixEnd := by omega
            refine sep_ite_false (by rw [hNext64, hEqEnd]; simp) ?_
            exact hBlk6 prefixEnd hPrefLe (hEqEnd ▸ hInv')
    -- Entry Block 0 -> Block 1 (aligned) or Block 2 (unaligned)
    memchr_enter
    prog_steps
    norm_l2
    have hAlignLe : (((dataPtr + 7#64) &&& 0xfffffffffffffff8#64) - dataPtr).toNat ≤ 7 :=
      alignOff_toNat_le_seven dataPtr
    by_cases hAligned : ((dataPtr + 7#64) &&& 0xfffffffffffffff8#64) = dataPtr
    · refine sep_ite_false (by simp [hAligned]) ?_
      memchr_enter
      prog_steps 2
      rw [hEnd16]
      exact hBlk7 0 (by omega) rfl
    · refine sep_ite_true (by simp [bne_iff_ne, hAligned]) ?_
      memchr_enter
      prog_steps
      have hUltFalse :
          BitVec.ult (BitVec.ofNat 64 bs.length) (((dataPtr + 7#64) &&& 0xfffffffffffffff8#64) - dataPtr) = false := by
        simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hLenLt]
        omega
      refine sep_ite_false ?_ ?_
      · rw [BitVec.and_self]
        simp only [beq_eq_false_iff_ne]
        intro hZero
        have hTo := congrArg BitVec.toNat hZero
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLenLt] at hTo
        omega
      · simp only [hUltFalse, Bool.false_eq_true, ↓reduceIte]
        memchr_enter
        prog_steps 2
        let alignOff := ((dataPtr + 7#64) &&& 0xfffffffffffffff8#64) - dataPtr
        have hAlignPos : 0 < alignOff.toNat := by
          have hNe0 : alignOff.toNat ≠ 0 := by
            intro h0
            have hSub0 : ((dataPtr + 7#64) &&& 0xfffffffffffffff8#64) - dataPtr = 0#64 :=
              BitVec.eq_of_toNat_eq h0
            exact hAligned (by bv_omega)
          omega
        have hAlignLe' : alignOff.toNat ≤ 7 := hAlignLe
        have hAlignOfNat :
            ((dataPtr + 7#64) &&& 0xfffffffffffffff8#64) - dataPtr = BitVec.ofNat 64 alignOff.toNat := by
          apply BitVec.eq_of_toNat_eq
          simp [alignOff]
        rw [hAlignOfNat]
        exact hBlk4 alignOff.toNat alignOff.toNat 0 (by omega) (by omega) hAlignPos rfl
  · exact X86.pure_elim False.elim

end

end VerifiedLibraries.RustStdX86
