/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.BV.Bitfield
public meta import Lean
public meta import ProofLib.Core.BV.Bitfield
public meta import ProofLib.Core.BV.Norm
public meta import ProofLib.Core.BV.Addr

/-!
# Width-Independent Bitwise Extensionality & Disjoint-OR Rewriting (`ProofLib.BV.BitExt`)

- **Layer / Role**: Untrusted bitvector proof automation (`ProofLib:Proof`, zero extra axioms).
- **Purpose**:
  - Registers the core `ProofLib.BV.Norm` lemmas and concrete-mask simprocs into `@[bv_norm]`.
  - Provides `bv_bits`: width-independent bitwise extensionality via `BitVec.eq_of_getLsbD_eq`,
    concrete-mask `getLsbD` simprocs, single-bit tests, and small-width finite `decide +kernel`.
  - Provides `bv_disjoint_or`: detects `a ||| b` subterms whose operands are provably bit-disjoint
    (`a &&& b = 0#w` via shift bounds, power-of-two alignment, or bitwise extensionality) and
    rewrites `a ||| b` to `a + b`.
-/

set_option autoImplicit false

public section

namespace AtomSep.BV

/-- Non-`rfl` wrappers for `BitVec.toNat_*` lemmas so `simp` emits explicit rewrite steps
    instead of eliding `rfl` proofs and forcing the kernel to unroll large constants in unary. -/
theorem bv_toNat_add_noRfl {w : Nat} (x y : BitVec w) :
    (x + y).toNat = (x.toNat + y.toNat) % 2 ^ w :=
  BitVec.toNat_add x y

theorem bv_toNat_sub_noRfl {w : Nat} (x y : BitVec w) :
    (x - y).toNat = ((2 ^ w - y.toNat) + x.toNat) % 2 ^ w :=
  BitVec.toNat_sub x y

theorem bv_toNat_ofNat_noRfl (w n : Nat) :
    (BitVec.ofNat w n).toNat = n % 2 ^ w :=
  BitVec.toNat_ofNat n w

theorem bv_toNat_shiftLeft_noRfl {w : Nat} (x : BitVec w) (k : Nat) :
    (x <<< k).toNat = (x.toNat <<< k) % 2 ^ w :=
  BitVec.toNat_shiftLeft

theorem bv_toNat_setWidth_noRfl {w : Nat} (v : Nat) (x : BitVec w) :
    (x.setWidth v).toNat = x.toNat % 2 ^ v :=
  BitVec.toNat_setWidth v x

/-! ## 1. Register `ProofLib.BV.Norm` Core Lemmas & Simprocs into `@[bv_norm]` -/

attribute [bv_norm]
  bv_zeroExtend_eq_setWidth
  bv_truncate_eq_setWidth
  bv_setWidth_setWidth_of_le
  bv_setWidth_setWidth_of_le_left
  bv_setWidth_eq
  bv_setWidth_zero
  bv_toNat_setWidth_of_le
  bv_setWidth_ofNat_of_le
  bv_setWidth_and
  bv_setWidth_or
  bv_setWidth_xor
  bv_toInt_signExtend_of_le
  bv_signExtend_self
  bv_signExtend_zero
  bv_setWidth_signExtend_of_le
  bv_signExtend_signExtend_of_le
  bv_signExtend_setWidth_of_lt
  bv_setWidth_ushiftRight_of_le
  bv_setWidth_add_of_le
  bv_setWidth_sub_of_le
  bv_setWidth_mul_of_le
  bv_setWidth_shiftLeft_of_le
  bv_truncate_zeroExtend_eq
  bv_ushiftRight_zero
  bv_shiftLeft_zero
  bv_ofInt_ofNat
  bv_ofInt_zero
  bv_ofInt_neg_ofNat
  bv_add_neg_eq_sub
  bv_ofNat_zero
  bv_add_zero
  bv_zero_add
  bv_sub_zero
  bv_sub_self
  bv_add_sub_cancel
  bv_sub_add_cancel
  bv_add_ofNat_assoc
  bv_sub_add_ofNat
  bv_add_sub_ofNat
  bv_ofNat_add_sub_mod
  bv_add_ofNat_two_compl
  addWithCarry_signExtend_not_msb
  addWithCarry_signExtend_not_msb_comm
  addWithCarry_setWidth_not_msb
  addWithCarry_setWidth_not_msb_comm
  addWithCarry_zeroExtend_not_msb
  xor_add_and_shl
  and_add_or
  or_add_and
  and_not_mask_add_and_mask
  and_mask_add_and_not_mask
  toNat_mul_setWidth_of_le
  toNat_umulh_of_le
  AtomSep.AddWithCarry_add_fst
  AtomSep.AddWithCarry_sub_fst
  AtomSep.AddWithCarry64_add_fst
  AtomSep.AddWithCarry32_add_fst
  AtomSep.AddWithCarry64_sub_fst
  AtomSep.AddWithCarry32_sub_fst
  AtomSep.adcVal_false
  AtomSep.adcVal_true
  AtomSep.sbcVal_true
  AtomSep.sbcVal_false
  AtomSep.conditionHolds_AL
  AtomSep.conditionHolds_NV
  AtomSep.conditionHolds_EQ_sub
  AtomSep.conditionHolds_NE_sub
  AtomSep.conditionHolds_CS_sub
  AtomSep.conditionHolds_CC_sub
  AtomSep.conditionHolds_HI_sub
  AtomSep.conditionHolds_LS_sub
  AtomSep.conditionHolds_GE_sub
  AtomSep.conditionHolds_LT_sub
  AtomSep.conditionHolds_GT_sub
  AtomSep.conditionHolds_LE_sub
  AtomSep.conditionHolds_MI_sub
  AtomSep.conditionHolds_PL_sub
  AtomSep.conditionHolds_EQ_subPState
  AtomSep.conditionHolds_NE_subPState
  AtomSep.conditionHolds_CS_subPState
  AtomSep.conditionHolds_CC_subPState
  AtomSep.conditionHolds_HI_subPState
  AtomSep.conditionHolds_LS_subPState
  AtomSep.conditionHolds_GE_subPState
  AtomSep.conditionHolds_LT_subPState
  AtomSep.conditionHolds_GT_subPState
  AtomSep.conditionHolds_LE_subPState
  AtomSep.conditionHolds_MI_subPState
  AtomSep.conditionHolds_PL_subPState
  AtomSep.conditionHolds_EQ_sub64
  AtomSep.conditionHolds_NE_sub64
  AtomSep.conditionHolds_CS_sub64
  AtomSep.conditionHolds_CC_sub64
  AtomSep.conditionHolds_HI_sub64
  AtomSep.conditionHolds_LS_sub64
  AtomSep.conditionHolds_GE_sub64
  AtomSep.conditionHolds_LT_sub64
  AtomSep.conditionHolds_GT_sub64
  AtomSep.conditionHolds_LE_sub64
  AtomSep.conditionHolds_MI_sub64
  AtomSep.conditionHolds_PL_sub64
  AtomSep.conditionHolds_EQ_sub32
  AtomSep.conditionHolds_NE_sub32
  AtomSep.conditionHolds_CS_sub32
  AtomSep.conditionHolds_CC_sub32
  AtomSep.conditionHolds_HI_sub32
  AtomSep.conditionHolds_LS_sub32
  AtomSep.conditionHolds_GE_sub32
  AtomSep.conditionHolds_LT_sub32
  AtomSep.conditionHolds_GT_sub32
  AtomSep.conditionHolds_LE_sub32
  AtomSep.conditionHolds_MI_sub32
  AtomSep.conditionHolds_PL_sub32
  AtomSep.conditionHolds_EQ_add
  AtomSep.conditionHolds_NE_add
  AtomSep.conditionHolds_CS_add
  AtomSep.conditionHolds_CC_add
  AtomSep.conditionHolds_HI_add
  AtomSep.conditionHolds_LS_add
  AtomSep.conditionHolds_MI_add
  AtomSep.conditionHolds_PL_add
  AtomSep.conditionHolds_GE_add
  AtomSep.conditionHolds_LT_add
  AtomSep.conditionHolds_GT_add
  AtomSep.conditionHolds_LE_add
  AtomSep.conditionHolds_VS_add
  AtomSep.conditionHolds_VC_add
  AtomSep.conditionHolds_EQ_addPState
  AtomSep.conditionHolds_NE_addPState
  AtomSep.conditionHolds_CS_addPState
  AtomSep.conditionHolds_CC_addPState
  AtomSep.conditionHolds_HI_addPState
  AtomSep.conditionHolds_LS_addPState
  AtomSep.conditionHolds_MI_addPState
  AtomSep.conditionHolds_PL_addPState
  AtomSep.conditionHolds_GE_addPState
  AtomSep.conditionHolds_LT_addPState
  AtomSep.conditionHolds_GT_addPState
  AtomSep.conditionHolds_LE_addPState
  AtomSep.conditionHolds_VS_addPState
  AtomSep.conditionHolds_VC_addPState
  AtomSep.conditionHolds_EQ_add64
  AtomSep.conditionHolds_NE_add64
  AtomSep.conditionHolds_CS_add64
  AtomSep.conditionHolds_CC_add64
  AtomSep.conditionHolds_HI_add64
  AtomSep.conditionHolds_LS_add64
  AtomSep.conditionHolds_MI_add64
  AtomSep.conditionHolds_PL_add64
  AtomSep.conditionHolds_GE_add64
  AtomSep.conditionHolds_LT_add64
  AtomSep.conditionHolds_GT_add64
  AtomSep.conditionHolds_LE_add64
  AtomSep.conditionHolds_VS_add64
  AtomSep.conditionHolds_VC_add64
  AtomSep.conditionHolds_EQ_add32
  AtomSep.conditionHolds_NE_add32
  AtomSep.conditionHolds_CS_add32
  AtomSep.conditionHolds_CC_add32
  AtomSep.conditionHolds_HI_add32
  AtomSep.conditionHolds_LS_add32
  AtomSep.conditionHolds_MI_add32
  AtomSep.conditionHolds_PL_add32
  AtomSep.conditionHolds_GE_add32
  AtomSep.conditionHolds_LT_add32
  AtomSep.conditionHolds_GT_add32
  AtomSep.conditionHolds_LE_add32
  AtomSep.conditionHolds_VS_add32
  AtomSep.conditionHolds_VC_add32
  AtomSep.conditionHolds_EQ_logical
  AtomSep.conditionHolds_NE_logical
  AtomSep.conditionHolds_MI_logical
  AtomSep.conditionHolds_PL_logical
  AtomSep.conditionHolds_CS_logical
  AtomSep.conditionHolds_CC_logical
  AtomSep.conditionHolds_VS_logical
  AtomSep.conditionHolds_VC_logical
  AtomSep.conditionHolds_HI_logical
  AtomSep.conditionHolds_LS_logical
  AtomSep.conditionHolds_GE_logical
  AtomSep.conditionHolds_LT_logical
  AtomSep.conditionHolds_GT_logical
  AtomSep.conditionHolds_LE_logical
  AtomSep.conditionHolds_EQ_logicalPState
  AtomSep.conditionHolds_NE_logicalPState
  AtomSep.conditionHolds_MI_logicalPState
  AtomSep.conditionHolds_PL_logicalPState
  AtomSep.conditionHolds_CS_logicalPState
  AtomSep.conditionHolds_CC_logicalPState
  AtomSep.conditionHolds_VS_logicalPState
  AtomSep.conditionHolds_VC_logicalPState
  AtomSep.conditionHolds_HI_logicalPState
  AtomSep.conditionHolds_LS_logicalPState
  AtomSep.conditionHolds_GE_logicalPState
  AtomSep.conditionHolds_LT_logicalPState
  AtomSep.conditionHolds_GT_logicalPState
  AtomSep.conditionHolds_LE_logicalPState
  AtomSep.Pure.pageOf_add_lo12Of
  AtomSep.Pure.lo12Of_add_pageOf
  AtomSep.Pure.lo12Of_pageOf
  AtomSep.Pure.pageOf_lo12Of
  AtomSep.Pure.pageOf_idem
  AtomSep.Pure.lo12Of_idem
  AtomSep.Pure.zeroExtend64_and_0xfff32_setWidth32

attribute [bv_norm]
  bvMaskToNatSimproc
  bvComplementAddSimproc
  bvSingleBitBneSimproc
  bvSingleBitBeqSimproc
  bvToNatLitSimproc
  bvAddWithCarryMsbSimproc
  bvUmulhToNatSimproc
  bvTwoComplAddCancelSimproc
  bvOfNatTwoComplCancelSimproc

/-! ## 2. Width-Parametric `getLsbD` Concrete-Mask & Finite-Domain Lemmas -/

theorem forall_bitVec_iff_fin {w : Nat} (P : BitVec w → Prop) :
    (∀ x : BitVec w, P x) ↔ ∀ n : Fin (2 ^ w), P (BitVec.ofFin n) :=
  ⟨fun h n => h (BitVec.ofFin n), fun h x => h x.toFin⟩

theorem getLsbD_two_pow_sub_one {w k i : Nat} (hk : k ≤ w) :
    (BitVec.ofNat w (2 ^ k - 1)).getLsbD i = decide (i < k) := by
  rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < k
  · have hiw : i < w := Nat.lt_of_lt_of_le hi hk
    simp [hi, hiw]
  · simp [hi]

theorem getLsbD_two_pow_sub_one_eq {w k i : Nat} (m : BitVec w) (hk : k ≤ w)
    (hm : m = BitVec.ofNat w (2 ^ k - 1)) :
    m.getLsbD i = decide (i < k) := by
  rw [hm, getLsbD_two_pow_sub_one hk]

theorem getLsbD_not_two_pow_sub_one {w k i : Nat} (hk : k ≤ w) :
    (~~~(BitVec.ofNat w (2 ^ k - 1))).getLsbD i = (decide (k ≤ i) && decide (i < w)) := by
  rw [BitVec.getLsbD_not, getLsbD_two_pow_sub_one hk]
  by_cases hiw : i < w <;> by_cases hik : i < k <;> simp [hiw, hik] <;> omega

theorem getLsbD_not_two_pow_sub_one_eq {w k i : Nat} (m : BitVec w) (hk : k ≤ w)
    (hm : m = ~~~(BitVec.ofNat w (2 ^ k - 1))) :
    m.getLsbD i = (decide (k ≤ i) && decide (i < w)) := by
  rw [hm, getLsbD_not_two_pow_sub_one hk]

theorem getLsbD_single_bit_eq {w k i : Nat} (m : BitVec w) (hk : k < w)
    (hm : m = BitVec.ofNat w (2 ^ k)) :
    m.getLsbD i = decide (k = i) := by
  rw [hm, BitVec.getLsbD_ofNat, Nat.testBit_two_pow]
  by_cases hki : k = i
  · subst hki; simp [hk]
  · simp [hki]

theorem getLsbD_not_single_bit_eq {w k i : Nat} (m : BitVec w) (hk : k < w)
    (hm : m = ~~~(BitVec.ofNat w (2 ^ k))) :
    m.getLsbD i = (decide (i < w) && !decide (k = i)) := by
  rw [hm, BitVec.getLsbD_not, getLsbD_single_bit_eq (BitVec.ofNat w (2 ^ k)) hk rfl]

theorem getLsbD_zero_eq {w i : Nat} (m : BitVec w) (hm : m = 0#w) :
    m.getLsbD i = false := by
  rw [hm, BitVec.getLsbD_zero]

/-- Bitwise AND vanishes when `m.toNat < 2 ^ k` and `x` is `2 ^ k`-aligned (`x.toNat % 2 ^ k = 0`). -/
theorem and_eq_zero_of_lt_mod_two_pow {w k : Nat} {x m : BitVec w}
    (hm : m.toNat < 2 ^ k) (hdiv : x.toNat % 2 ^ k = 0) :
    m &&& x = 0#w := by
  rw [BitVec.and_comm]
  exact and_eq_zero_of_mod_two_pow hdiv hm

end AtomSep.BV

end

/-! ## 3. `bvMaskGetLsbDSimproc`, `bv_bits`, and `bv_disjoint_or` -/

public meta section

namespace AtomSep.BV

open Lean Meta Elab Tactic Simp

/-- Simproc: rewrite `m.getLsbD i` for concrete bitmasks (`0`, `2^k - 1`, `~~~(2^k - 1)`,
    `2^k`, `~~~(2^k)`) into symbolic index comparisons on `i`. -/
simproc_decl bvMaskGetLsbDSimproc (BitVec.getLsbD _ _) := fun e => do
  unless e.isAppOfArity ``BitVec.getLsbD 3 do return .continue
  let m := e.getArg! 1
  let iExpr := e.getArg! 2
  -- If `i` is a concrete Nat literal, let default reduction evaluate directly.
  if (← getNatValue? iExpr).isSome then
    return .continue
  let some ⟨w, bv⟩ ← evalConcreteBV? m | return .continue
  let wExpr := mkNatLit w
  let v := bv.toNat
  if v == 0 then
    let zeroM := mkApp2 (mkConst ``BitVec.ofNat) wExpr (mkNatLit 0)
    let hm ← mkKernelDecideProof (← mkEq m zeroM)
    let prf := mkAppN (mkConst ``getLsbD_zero_eq) #[wExpr, iExpr, m, hm]
    return .done { expr := mkConst ``Bool.false, proof? := some prf }
  if let some k := isPow2SubOne? w v then
    let kExpr := mkNatLit k
    let hk ← mkKernelDecideProof (← mkAppM ``LE.le #[kExpr, wExpr])
    let twoPowSubOne ← mkAppM ``HSub.hSub #[← mkAppM ``HPow.hPow #[mkNatLit 2, kExpr], mkNatLit 1]
    let targetMask := mkApp2 (mkConst ``BitVec.ofNat) wExpr twoPowSubOne
    let hm ← mkKernelDecideProof (← mkEq m targetMask)
    let prf := mkAppN (mkConst ``getLsbD_two_pow_sub_one_eq) #[wExpr, kExpr, iExpr, m, hk, hm]
    let ltProp ← mkAppM ``LT.lt #[iExpr, kExpr]
    let resExpr ← mkDecideExpr ltProp
    return .done { expr := resExpr, proof? := some prf }
  if let some k := isNotPow2SubOne? w v then
    let kExpr := mkNatLit k
    let hk ← mkKernelDecideProof (← mkAppM ``LE.le #[kExpr, wExpr])
    let twoPowSubOne ← mkAppM ``HSub.hSub #[← mkAppM ``HPow.hPow #[mkNatLit 2, kExpr], mkNatLit 1]
    let innerMask := mkApp2 (mkConst ``BitVec.ofNat) wExpr twoPowSubOne
    let targetMask ← mkAppM ``Complement.complement #[innerMask]
    let hm ← mkKernelDecideProof (← mkEq m targetMask)
    let prf := mkAppN (mkConst ``getLsbD_not_two_pow_sub_one_eq) #[wExpr, kExpr, iExpr, m, hk, hm]
    let d1 ← mkDecideExpr (← mkAppM ``LE.le #[kExpr, iExpr])
    let d2 ← mkDecideExpr (← mkAppM ``LT.lt #[iExpr, wExpr])
    let resExpr := mkApp2 (mkConst ``and) d1 d2
    return .done { expr := resExpr, proof? := some prf }
  if let some k := isSingleBit? w v then
    let kExpr := mkNatLit k
    let hk ← mkKernelDecideProof (← mkAppM ``LT.lt #[kExpr, wExpr])
    let powExpr ← mkAppM ``HPow.hPow #[mkNatLit 2, kExpr]
    let targetMask := mkApp2 (mkConst ``BitVec.ofNat) wExpr powExpr
    let hm ← mkKernelDecideProof (← mkEq m targetMask)
    let prf := mkAppN (mkConst ``getLsbD_single_bit_eq) #[wExpr, kExpr, iExpr, m, hk, hm]
    let resExpr ← mkDecideExpr (← mkEq kExpr iExpr)
    return .done { expr := resExpr, proof? := some prf }
  let full := (1 <<< w) - 1
  if v ≤ full then
    if let some k := isSingleBit? w (full - v) then
      let kExpr := mkNatLit k
      let hk ← mkKernelDecideProof (← mkAppM ``LT.lt #[kExpr, wExpr])
      let powExpr ← mkAppM ``HPow.hPow #[mkNatLit 2, kExpr]
      let innerMask := mkApp2 (mkConst ``BitVec.ofNat) wExpr powExpr
      let targetMask ← mkAppM ``Complement.complement #[innerMask]
      let hm ← mkKernelDecideProof (← mkEq m targetMask)
      let prf := mkAppN (mkConst ``getLsbD_not_single_bit_eq) #[wExpr, kExpr, iExpr, m, hk, hm]
      let d1 ← mkDecideExpr (← mkAppM ``LT.lt #[iExpr, wExpr])
      let d2 := mkApp (mkConst ``not) (← mkDecideExpr (← mkEq kExpr iExpr))
      let resExpr := mkApp2 (mkConst ``and) d1 d2
      return .done { expr := resExpr, proof? := some prf }
  return .continue

/-- Return `some w` if `ty` is `BitVec w` for a concrete width `w`. -/
def isConcreteBitVecType? (ty : Expr) : MetaM (Option Nat) := do
  let ty ← whnf ty
  if ty.isAppOfArity ``BitVec 1 then
    getNatValue? ty.appArg!
  else
    return none

/-- Attempt to close a small-width finite `BitVec` goal (total search space `≤ 256` states)
    using `forall_bitVec_iff_fin` and kernel-checked `decide +kernel`. -/
def trySmallWidthDecide : TacticM Bool := do
  let s ← saveState
  try
    let mvar ← getMainGoal
    let target ← mvar.getType
    -- Collect leading universal BitVec quantifiers or small BitVec fvars used in target.
    let fvars ← mvar.withContext do
      let lctx ← getLCtx
      let mut smalls : Array FVarId := #[]
      let mut totalBits : Nat := 0
      for ldecl in lctx do
        if ldecl.isImplementationDetail then continue
        if target.containsFVar ldecl.fvarId then
          if let some w ← isConcreteBitVecType? ldecl.type then
            if w ≤ 8 && totalBits + w ≤ 8 then
              smalls := smalls.push ldecl.fvarId
              totalBits := totalBits + w
            else
              return none
          else
            -- Non-BitVec free variable referenced in target: not a closed finite BV goal.
            return none
      return some (smalls, totalBits)
    let some (smalls, usedBits) := fvars | do
      restoreState s
      return false
    -- Also inspect leading `∀ x : BitVec w` binders in target to ensure totalBits ≤ 8.
    let mut t := target
    let mut binderBits := usedBits
    let mut hasAnyBv := !smalls.isEmpty
    while t.isForall do
      if t.isArrow then
        t := t.bindingBody!
      else
        let dom := t.bindingDomain!
        if let some w ← mvar.withContext (isConcreteBitVecType? dom) then
          if w ≤ 8 && binderBits + w ≤ 8 then
            binderBits := binderBits + w
            hasAnyBv := true
            t := t.bindingBody!
          else
            restoreState s; return false
        else
          restoreState s; return false
    unless hasAnyBv do
      restoreState s; return false
    -- Revert small BitVec fvars so all small BitVecs are universally quantified.
    let mvar ←
      if smalls.isEmpty then pure mvar
      else pure (← mvar.revert smalls).2
    replaceMainGoal [mvar]
    evalTactic (← `(tactic| simp only [AtomSep.BV.forall_bitVec_iff_fin]))
    evalTactic (← `(tactic| decide +kernel))
    if (← getGoals).isEmpty then
      return true
    restoreState s
    return false
  catch _ =>
    restoreState s
    return false

/-- Return `true` if `e` contains arithmetic (`+`, `-`, `*`, `/`, `%`, `BitVec.add`, `BitVec.sub`,
    `BitVec.mul`) on `BitVec` operands (ignoring `Nat` arithmetic inside `BitVec` width indices),
    so `bv_bits` can quickly bail on arithmetic goals. -/
private partial def hasBvArithOp (e : Expr) : Bool :=
  let rec go (cur : Expr) : Bool :=
    if cur.isAppOf ``BitVec.add || cur.isAppOf ``BitVec.sub ||
       cur.isAppOf ``BitVec.mul || cur.isAppOf ``BitVec.udiv ||
       cur.isAppOf ``BitVec.umod then
      true
    else if (cur.isAppOfArity ``HAdd.hAdd 6 || cur.isAppOfArity ``HSub.hSub 6 ||
             cur.isAppOfArity ``HMul.hMul 6) && (cur.getArg! 2).isAppOf ``BitVec then
      true
    else
      match cur with
      | .app f x => go f || go x
      | .lam _ d b _ => go d || go b
      | .forallE _ d b _ => go d || go b
      | .letE _ t v b _ => go t || go v || go b
      | .mdata _ inner => go inner
      | .proj _ _ inner => go inner
      | _ => false
  go e

/-- Run `tac` with a dedicated heartbeat cap (in Lean `maxHeartbeats` units).
    Catches both ordinary tactic errors and local `maxHeartbeat` runtime exceptions,
    restores tactic state and message log, and returns `true` iff `tac` closes all goals
    cleanly with no new error messages. -/
def tryWithHeartbeats (maxHB : Nat) (tac : TacticM Unit) : TacticM Bool := do
  let s ← saveState
  let msgs ← Core.getMessageLog
  let prevErrCount : Nat := msgs.toList.foldl (fun acc m => if m.severity == .error then acc + 1 else acc) 0
  let curr ← IO.getNumHeartbeats
  let ctx0 ← readThe Core.Context
  let outerMax := ctx0.toCold.maxHeartbeats
  let outerInit := ctx0.toCold.initHeartbeats
  if outerMax > 0 && curr - outerInit ≥ outerMax then
    return false
  let localLim := maxHB * 1000
  let rem := if outerMax == 0 then localLim else outerMax - (curr - outerInit)
  let cappedLocally := outerMax == 0 || localLim < rem
  let cap := Nat.min rem localLim
  if cap == 0 then
    return false
  let ok ←
    MonadRuntimeException.tryCatchRuntimeEx
      (do
        withOptions (fun opts => maxHeartbeats.set opts (cap / 1000)) do
          withTheReader Core.Context
            (fun ctx => { ctx with toCold := { ctx.toCold with initHeartbeats := curr, maxHeartbeats := cap } }) do
            try
              withoutRecover tac
              let curMsgs ← Core.getMessageLog
              let curErrCount : Nat := curMsgs.toList.foldl (fun acc m => if m.severity == .error then acc + 1 else acc) 0
              if curErrCount > prevErrCount then
                return false
              return (← getGoals).isEmpty
            catch _ =>
              return false)
      (fun ex => do
        restoreState s
        Core.setMessageLog msgs
        if ex.isInterrupt then
          throw ex
        if ex.isMaxHeartbeat && !cappedLocally then
          throw ex
        return false)
  if ok then
    return true
  else
    restoreState s
    Core.setMessageLog msgs
    return false

/-- Run a transforming tactic `tac` under a dedicated local heartbeat cap (in Lean
    `maxHeartbeats` units). Unlike `tryWithHeartbeats`, `tac` need not close all goals:
    on success with no new error messages the updated tactic state is kept and `true` is
    returned; on tactic failure or local heartbeat exhaustion state and messages are
    rolled back and `false` is returned. -/
private def runWithHeartbeatsCap (maxHB : Nat) (tac : TacticM Unit) : TacticM Bool := do
  let s ← saveState
  let msgs ← Core.getMessageLog
  let prevErrCount : Nat := msgs.toList.foldl (fun acc m => if m.severity == .error then acc + 1 else acc) 0
  let curr ← IO.getNumHeartbeats
  let ctx0 ← readThe Core.Context
  let outerMax := ctx0.toCold.maxHeartbeats
  let outerInit := ctx0.toCold.initHeartbeats
  if outerMax > 0 && curr - outerInit ≥ outerMax then
    return false
  let localLim := maxHB * 1000
  let rem := if outerMax == 0 then localLim else outerMax - (curr - outerInit)
  let cappedLocally := outerMax == 0 || localLim < rem
  let cap := Nat.min rem localLim
  if cap == 0 then
    return false
  let ok ←
    MonadRuntimeException.tryCatchRuntimeEx
      (do
        withOptions (fun opts => maxHeartbeats.set opts (cap / 1000)) do
          withTheReader Core.Context
            (fun ctx => { ctx with toCold := { ctx.toCold with initHeartbeats := curr, maxHeartbeats := cap } }) do
            try
              withoutRecover tac
              let curMsgs ← Core.getMessageLog
              let curErrCount : Nat := curMsgs.toList.foldl (fun acc m => if m.severity == .error then acc + 1 else acc) 0
              return curErrCount == prevErrCount
            catch _ =>
              return false)
      (fun ex => do
        restoreState s
        Core.setMessageLog msgs
        if ex.isInterrupt then
          throw ex
        if ex.isMaxHeartbeat && !cappedLocally then
          throw ex
        return false)
  if ok then
    return true
  else
    restoreState s
    Core.setMessageLog msgs
    return false

/-- Return `true` if `e` mentions `BitVec.getLsbD`. -/
private partial def hasGetLsbDOp (e : Expr) : Bool :=
  let rec go (cur : Expr) : Bool :=
    if cur.isAppOf ``BitVec.getLsbD then
      true
    else
      match cur with
      | .app f x => go f || go x
      | .lam _ d b _ => go d || go b
      | .forallE _ d b _ => go d || go b
      | .letE _ t v b _ => go t || go v || go b
      | .mdata _ inner => go inner
      | .proj _ _ inner => go inner
      | _ => false
  go e

/-- Heartbeat cap (in Lean `maxHeartbeats` units) for fast `omega` inside `bv_bits`. -/
private def bvBitsOmegaMaxHB : Nat := 2000

/-- Default heartbeat cap (in Lean `maxHeartbeats` units) for internal `grind` calls inside
    `bv_bits` when `bv_solve` has `bv_kernel` fallback enabled (`useSat := true`). -/
def bvBitsGrindMaxHB : Nat := 6000

/-- Heartbeat cap (in Lean `maxHeartbeats` units) for standalone `bv_bits` and `bv_solve_fast`
    (`useSat := false`) on pruned `BitVec` extensionality goals (e.g. multi-byte `bswap` trees). -/
def bvBitsFastGrindMaxHB : Nat := 60000

/-- Heartbeat cap (in Lean `maxHeartbeats` units) for the bounded `simp_all; omega` fallback
    inside `bv_bits`. -/
private def bvBitsFallbackMaxHB : Nat := 4000

/-- Core implementation of `bv_bits`: width-independent bitwise extensionality.
    When `alreadyPruned` is `false`, spatial/program hypotheses are stripped before invoking
    any search tactic; internal `grind` and `simp_all` calls are strictly heartbeat-capped,
    and when `simpMaxHB?` is set the initial bitwise `simp` reduction is also heartbeat-capped. -/
def bvBitsCore (skipSmallDecide : Bool := false) (alreadyPruned : Bool := false)
    (grindMaxHB : Nat := bvBitsGrindMaxHB) (simpMaxHB? : Option Nat := none) : TacticM Unit := do
  -- 1. Try small-width finite kernel decide first (handles `BitVec 8` iff/disjunctions in <5ms).
  if !skipSmallDecide then
    if ← trySmallWidthDecide then
      return
  evalTactic (← `(tactic| intros))
  if (← getGoals).isEmpty then return
  if !alreadyPruned then
    let g ← getMainGoal
    let g' ← AtomSep.BV.Addr.pruneSpatialOnlyContext g
    if g' != g then
      replaceMainGoal [g']
  let runCappedSimp (tac : TacticM Unit) : TacticM Unit := do
    match simpMaxHB? with
    | some cap =>
      unless ← runWithHeartbeatsCap cap tac do
        throwError "bv_bits: simp exceeded local heartbeat cap"
    | none => tac
  let mvar ← getMainGoal
  let target ← mvar.withContext do whnf (← mvar.getType)
  -- 2. BitVec equality `a = b`: reduce via `BitVec.eq_of_getLsbD_eq`.
  if let some (ty, lhs, rhs) := target.eq? then
    let tyW ← mvar.withContext (whnf ty)
    if tyW.isAppOfArity ``BitVec 1 then
      if hasBvArithOp lhs || hasBvArithOp rhs then
        throwError "bv_bits: target contains BitVec arithmetic; skipping bitwise extensionality"
      evalTactic (← `(tactic| apply BitVec.eq_of_getLsbD_eq))
      evalTactic (← `(tactic| intro _bv_i _bv_hi))
      runCappedSimp (evalTactic (← `(tactic|
        try simp only [
          AtomSep.BV.bvEvalBitfieldSimproc,
          BitVec.zeroExtend_eq_setWidth, BitVec.truncate_eq_setWidth,
          BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_not,
          BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_sshiftRight,
          BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, BitVec.getLsbD_extractLsb',
          BitVec.getLsbD_append, BitVec.getLsbD_rotateLeft, BitVec.getLsbD_rotateRight,
          BitVec.getLsbD_replicate, BitVec.getLsbD_allOnes, BitVec.getLsbD_zero,
          BitVec.getLsbD_twoPow, BitVec.getLsbD_ofBool,
          AtomSep.BV.bvMaskGetLsbDSimproc,
          _bv_hi, Nat.sub_zero, Nat.zero_add, Nat.add_zero, Nat.zero_mod,
          Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false,
          Bool.true_or, Bool.or_true, Bool.false_or, Bool.or_false,
          Bool.not_true, Bool.not_false, decide_true, decide_false, Nat.not_lt_zero])))
      if (← getGoals).isEmpty then return
      if ← AtomSep.BV.Addr.tryFastRflGoal? then return
      if ← tryWithHeartbeats bvBitsOmegaMaxHB (evalTactic (← `(tactic| omega))) then return
      if ← tryWithHeartbeats grindMaxHB (evalTactic (← `(tactic| grind))) then return
      if ← tryWithHeartbeats bvBitsFallbackMaxHB (evalTactic (← `(tactic| (simp_all; omega)))) then
        return
      throwError "bv_bits: BitVec extensionality did not close goal"
    -- 3. Bool equality (e.g. single-bit test `(x &&& 2#64 != 0#64) = ...`):
    if tyW.isConstOf ``Bool then
      let tgtBefore ← (← getMainGoal).withContext do instantiateMVars (← (← getMainGoal).getType)
      runCappedSimp (evalTactic (← `(tactic|
        try simp only [
          AtomSep.BV.bvEvalBitfieldSimproc,
          BitVec.zeroExtend_eq_setWidth, BitVec.truncate_eq_setWidth,
          AtomSep.BV.bvSingleBitBneSimproc, AtomSep.BV.bvSingleBitBeqSimproc,
          BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_not,
          BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_sshiftRight,
          BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, BitVec.getLsbD_extractLsb',
          BitVec.getLsbD_append, BitVec.getLsbD_rotateLeft, BitVec.getLsbD_rotateRight,
          BitVec.getLsbD_replicate, BitVec.getLsbD_allOnes, BitVec.getLsbD_zero,
          BitVec.getLsbD_twoPow, BitVec.getLsbD_ofBool,
          AtomSep.BV.bvMaskGetLsbDSimproc,
          Nat.sub_zero, Nat.zero_add, Nat.add_zero, Nat.zero_mod,
          Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false,
          Bool.true_or, Bool.or_true, Bool.false_or, Bool.or_false,
          Bool.not_true, Bool.not_false, decide_true, decide_false])))
      if (← getGoals).isEmpty then return
      if ← AtomSep.BV.Addr.tryFastRflGoal? then return
      let tgtAfter ← (← getMainGoal).withContext do instantiateMVars (← (← getMainGoal).getType)
      if tgtAfter == tgtBefore && !hasGetLsbDOp tgtAfter then
        throwError "bv_bits: Bool equality made no bitwise progress; skipping grind"
      if ← tryWithHeartbeats (Nat.min grindMaxHB bvBitsGrindMaxHB) (evalTactic (← `(tactic| grind))) then
        return
      throwError "bv_bits: Bool equality did not close under capped grind"
  throwError "bv_bits: unsupported goal shape (expected BitVec equality, Bool bit-test equality, or small-width decidable BitVec goal)"

/-- Width-independent bitwise extensionality tactic (`BitVec` equality, single-bit `Bool` tests,
    and small-width finite `decide +kernel`). -/
elab "bv_bits" : tactic => bvBitsCore (grindMaxHB := bvBitsFastGrindMaxHB)

/-! ## 4. Disjoint-Bits `|||` → `+` Rewriting (`bv_disjoint_or`) -/

/-- Match `a ||| b` (`HOr.hOr` or `BitVec.or`). -/
def matchBvOr? (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity ``HOr.hOr 6 then
    some (e.getArg! 4, e.getArg! 5)
  else if e.isAppOfArity ``BitVec.or 3 then
    some (e.getArg! 1, e.getArg! 2)
  else none

/-- Match `a <<< k` (`HShiftLeft.hShiftLeft` or `BitVec.shiftLeft`). -/
def matchBvShiftLeft? (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity ``HShiftLeft.hShiftLeft 6 then
    some (e.getArg! 4, e.getArg! 5)
  else if e.isAppOfArity ``BitVec.shiftLeft 3 then
    some (e.getArg! 1, e.getArg! 2)
  else none

/-- Collect all `(a, b)` pairs appearing in `BitVec` bitwise-OR subterms `a ||| b` of `e`.
    When `bottomUp := true` (used in `fastOnly` arithmetic mode), inner pairs are visited first
    so nested shift-OR chains lower inner pairs to `+` before probing outer pairs.
    When `bottomUp := false` (used when `bv_bits` Strategy 3 is enabled), outer pairs are visited
    first so pure bitwise outer ORs are proved before an inner `|||` turns into `+`. -/
private partial def collectBvOrPairs (e : Expr) (bottomUp : Bool := true) :
    MetaM (Array (Expr × Expr)) := do
  let pushIfOr (cur : Expr) (acc : Array (Expr × Expr)) : MetaM (Array (Expr × Expr)) := do
    if !cur.hasLooseBVars then
      if let some (a, b) := matchBvOr? cur then
        let ty ← whnf (← inferType cur)
        if ty.isAppOfArity ``BitVec 1 then
          if !acc.any (fun (a', b') => a == a' && b == b') then
            return acc.push (a, b)
    return acc
  let rec visit (cur : Expr) (acc : Array (Expr × Expr)) : MetaM (Array (Expr × Expr)) := do
    let mut out := acc
    if !bottomUp then
      out ← pushIfOr cur out
    match cur with
    | .app f x =>
      out ← visit f out
      out ← visit x out
    | .lam _ d body _ =>
      out ← visit d out
      out ← visit body out
    | .forallE _ d body _ =>
      out ← visit d out
      out ← visit body out
    | .letE _ t v body _ =>
      out ← visit t out
      out ← visit v out
      out ← visit body out
    | .mdata _ inner => out ← visit inner out
    | .proj _ _ inner => out ← visit inner out
    | _ => pure ()
    if bottomUp then
      out ← pushIfOr cur out
    return out
  visit e #[]

/-- Return a guaranteed positive bit alignment `k` (so `e.toNat % 2^k = 0`) when `e` is a
    left-shift `x <<< k`, a `setWidth`/`zeroExtend`/`truncate` of an aligned term, or a sum
    of aligned terms with concrete positive shift amounts. -/
private partial def minShiftLeftAlign? (e : Expr) : MetaM (Option Nat) := do
  let cur := e.cleanupAnnotations
  if let some (_, kExpr) := matchBvShiftLeft? cur then
    if let some k ← getNatValue? kExpr then
      if k > 0 then return some k
    return none
  if cur.isAppOfArity ``BitVec.setWidth 3 ||
     cur.isAppOfArity ``BitVec.zeroExtend 3 ||
     cur.isAppOfArity ``BitVec.truncate 3 then
    let some v ← getNatValue? (cur.getArg! 1) | return none
    let some k ← minShiftLeftAlign? (cur.getArg! 2) | return none
    let m := Nat.min v k
    if m > 0 then return some m
    return none
  if let some (lhs, rhs) := matchBvAdd? cur then
    let some k1 ← minShiftLeftAlign? lhs | return none
    let some k2 ← minShiftLeftAlign? rhs | return none
    return some (Nat.min k1 k2)
  return none

/-- Heartbeat cap (in Lean `maxHeartbeats` units) for fast `assumption`/`omega` disjointness probes. -/
private def disjointProbeOmegaMaxHB : Nat := 4000

/-- Heartbeat cap (in Lean `maxHeartbeats` units) for fallback `grind` disjointness probes
    (only attempted when `fastOnly := false`). -/
private def disjointProbeGrindMaxHB : Nat := 4000

/-- Heartbeat cap (in Lean `maxHeartbeats` units) for fallback `bv_bits` disjointness probes
    (only attempted when `fastOnly := false`). -/
private def disjointProbeBitsMaxHB : Nat := 10000

/-- Try to prove `prop` in the current local context using `tac` under a local heartbeat cap
    (in Lean `maxHeartbeats` units). Catches tactic failures and local heartbeat exhaustion,
    restoring state and message log on failure so false disjointness probes fail fast. -/
private def tryProvePropCapped (prop : Expr) (maxHB : Nat) (tac : TacticM Unit) :
    TermElabM (Option Expr) := do
  let s ← saveState
  let msgs ← Core.getMessageLog
  let prevErrCount : Nat := msgs.toList.foldl (fun acc m => if m.severity == .error then acc + 1 else acc) 0
  let curr ← IO.getNumHeartbeats
  let ctx0 ← readThe Core.Context
  let outerMax := ctx0.toCold.maxHeartbeats
  let outerInit := ctx0.toCold.initHeartbeats
  if outerMax > 0 && curr - outerInit ≥ outerMax then
    return none
  let localLim := maxHB * 1000
  let rem := if outerMax == 0 then localLim else outerMax - (curr - outerInit)
  let cappedLocally := outerMax == 0 || localLim < rem
  let cap := Nat.min rem localLim
  if cap == 0 then
    return none
  let res? ←
    MonadRuntimeException.tryCatchRuntimeEx
      (do
        withOptions (fun opts => maxHeartbeats.set opts (cap / 1000)) do
          withTheReader Core.Context
            (fun ctx => { ctx with toCold := { ctx.toCold with initHeartbeats := curr, maxHeartbeats := cap } }) do
            try
              let mvar ← mkFreshExprSyntheticOpaqueMVar prop
              let goals ← Tactic.run mvar.mvarId! (withoutRecover tac)
              let curMsgs ← Core.getMessageLog
              let curErrCount : Nat := curMsgs.toList.foldl (fun acc m => if m.severity == .error then acc + 1 else acc) 0
              if curErrCount == prevErrCount && goals.isEmpty then
                return some (← instantiateMVars mvar)
              return none
            catch _ =>
              return none)
      (fun ex => do
        restoreState s
        Core.setMessageLog msgs
        if ex.isInterrupt then
          throw ex
        if ex.isMaxHeartbeat && !cappedLocally then
          throw ex
        return none)
  match res? with
  | some prf => return some prf
  | none =>
    restoreState s
    Core.setMessageLog msgs
    return none

/-- Try to synthesize a proof of `a &&& b = 0#w` in the current goal's local context.
    When `fastOnly := true`, skips `grind` and `bv_bits` fallbacks so probing stays fast. -/
private def tryProveAndZero (g : MVarId) (wExpr a b : Expr)
    (fastOnly : Bool := false) : TermElabM (Option Expr) := do
  g.withContext do
    let zeroExpr := mkApp2 (mkConst ``BitVec.ofNat) wExpr (mkNatLit 0)
    let andExpr ← mkAppM ``HAnd.hAnd #[a, b]
    let eqTy ← mkEq andExpr zeroExpr
    let tryProveWithFallback (prop : Expr) (fastTac : TacticM Unit) : TermElabM (Option Expr) := do
      if let some prf ← tryProvePropCapped prop disjointProbeOmegaMaxHB fastTac then
        return some prf
      if !fastOnly then
        if let some prf ← tryProvePropCapped prop disjointProbeGrindMaxHB (evalTactic (← `(tactic| grind))) then
          return some prf
      return none
    let fastShiftTac : TacticM Unit :=
      evalTactic (← `(tactic|
        first
        | (with_reducible assumption)
        | (simp only [
            BitVec.lt_def, BitVec.le_def,
            BitVec.zeroExtend_eq_setWidth, BitVec.truncate_eq_setWidth,
            AtomSep.BV.bvToNatLitSimproc,
            AtomSep.BV.bv_toNat_ofNat_noRfl, AtomSep.BV.bv_toNat_setWidth_noRfl,
            AtomSep.BV.bv_toNat_shiftLeft_noRfl, AtomSep.BV.bv_toNat_add_noRfl,
            Nat.shiftLeft_eq] at *; omega)))
    -- Strategy 1: Shift-left disjointness (`a &&& (y <<< k) = 0` or `(x <<< k) &&& b = 0`).
    if let some (y, k) := matchBvShiftLeft? b then
      -- 1a. `BitVec.ofNat w aNat &&& (y <<< k) = 0` when `aNat < 2 ^ k`.
      if a.isAppOfArity ``BitVec.ofNat 2 then
        let aNat := a.appArg!
        let ltProp ← mkAppM ``LT.lt #[aNat, ← mkAppM ``HPow.hPow #[mkNatLit 2, k]]
        let fastTac : TacticM Unit :=
          evalTactic (← `(tactic| first | (with_reducible assumption) | omega))
        if let some hlt ← tryProveWithFallback ltProp fastTac then
          return some (mkAppN (mkConst ``ofNat_and_shiftLeft_eq_zero) #[wExpr, aNat, k, y, hlt])
      -- 1b. General `a.toNat < 2 ^ k`.
      let aToNat := mkApp2 (mkConst ``BitVec.toNat) wExpr a
      let ltProp ← mkAppM ``LT.lt #[aToNat, ← mkAppM ``HPow.hPow #[mkNatLit 2, k]]
      if let some hlt ← tryProveWithFallback ltProp fastShiftTac then
        return some (mkAppN (mkConst ``and_shiftLeft_eq_zero_of_lt) #[wExpr, k, a, y, hlt])
    if let some (x, k) := matchBvShiftLeft? a then
      let bToNat := mkApp2 (mkConst ``BitVec.toNat) wExpr b
      let ltProp ← mkAppM ``LT.lt #[bToNat, ← mkAppM ``HPow.hPow #[mkNatLit 2, k]]
      if let some hlt ← tryProveWithFallback ltProp fastShiftTac then
        return some (mkAppN (mkConst ``shiftLeft_and_eq_zero_of_lt) #[wExpr, k, x, b, hlt])
    -- Strategy 1c: Sum of left-shifted terms aligned to `2 ^ k` disjoint from a `< 2 ^ k` operand.
    if (matchBvShiftLeft? a).isNone then
      if let some k ← minShiftLeftAlign? a then
        let kExpr := mkNatLit k
        let powExpr ← mkAppM ``HPow.hPow #[mkNatLit 2, kExpr]
        let bToNat := mkApp2 (mkConst ``BitVec.toNat) wExpr b
        let ltProp ← mkAppM ``LT.lt #[bToNat, powExpr]
        if let some hlt ← tryProveWithFallback ltProp fastShiftTac then
          let aToNat := mkApp2 (mkConst ``BitVec.toNat) wExpr a
          let modExpr ← mkAppM ``HMod.hMod #[aToNat, powExpr]
          let eq0 ← mkEq modExpr (mkNatLit 0)
          if let some hdiv ← tryProveWithFallback eq0 fastShiftTac then
            return some (mkAppN (mkConst ``and_eq_zero_of_mod_two_pow)
              #[wExpr, kExpr, a, b, hdiv, hlt])
    if (matchBvShiftLeft? b).isNone then
      if let some k ← minShiftLeftAlign? b then
        let kExpr := mkNatLit k
        let powExpr ← mkAppM ``HPow.hPow #[mkNatLit 2, kExpr]
        let aToNat := mkApp2 (mkConst ``BitVec.toNat) wExpr a
        let ltProp ← mkAppM ``LT.lt #[aToNat, powExpr]
        if let some hlt ← tryProveWithFallback ltProp fastShiftTac then
          let bToNat := mkApp2 (mkConst ``BitVec.toNat) wExpr b
          let modExpr ← mkAppM ``HMod.hMod #[bToNat, powExpr]
          let eq0 ← mkEq modExpr (mkNatLit 0)
          if let some hdiv ← tryProveWithFallback eq0 fastShiftTac then
            return some (mkAppN (mkConst ``and_eq_zero_of_lt_mod_two_pow)
              #[wExpr, kExpr, b, a, hlt, hdiv])
    -- Strategy 2: Concrete mask on RHS (single-bit or low-bit mask with alignment in context).
    if let some ⟨w, bv⟩ ← evalConcreteBV? b then
      let fastModTac : TacticM Unit :=
        evalTactic (← `(tactic|
          first
          | (with_reducible assumption)
          | omega
          | (simp only [
              AtomSep.BV.bvToNatLitSimproc,
              AtomSep.BV.bv_toNat_add_noRfl, AtomSep.BV.bv_toNat_sub_noRfl,
              AtomSep.BV.bv_toNat_ofNat_noRfl, AtomSep.BV.bv_toNat_setWidth_noRfl]; omega)))
      if let some k := isSingleBit? w bv.toNat then
        let kExpr := mkNatLit k
        let s ← saveState
        try
          let hk ← mkKernelDecideProof (← mkAppM ``LT.lt #[kExpr, wExpr])
          let powExpr ← mkAppM ``HPow.hPow #[mkNatLit 2, kExpr]
          let targetMask := mkApp2 (mkConst ``BitVec.ofNat) wExpr powExpr
          let hm ← mkKernelDecideProof (← mkEq b targetMask)
          let aToNat := mkApp2 (mkConst ``BitVec.toNat) wExpr a
          let divExpr ← mkAppM ``HDiv.hDiv #[aToNat, powExpr]
          let modExpr ← mkAppM ``HMod.hMod #[divExpr, mkNatLit 2]
          let eq0 ← mkEq modExpr (mkNatLit 0)
          if let some hPrf ← tryProveWithFallback eq0 fastModTac then
            return some (mkAppN (mkConst ``and_two_pow_eq_zero_of_div_mod)
              #[wExpr, kExpr, a, b, hk, hm, hPrf])
          restoreState s
        catch _ => restoreState s
      if bv.toNat > 0 then
        let k := bv.toNat.log2 + 1
        let kExpr := mkNatLit k
        let s ← saveState
        try
          let powExpr ← mkAppM ``HPow.hPow #[mkNatLit 2, kExpr]
          let aToNat := mkApp2 (mkConst ``BitVec.toNat) wExpr a
          let modExpr ← mkAppM ``HMod.hMod #[aToNat, powExpr]
          let eq0 ← mkEq modExpr (mkNatLit 0)
          if let some hDiv ← tryProveWithFallback eq0 fastModTac then
            let bToNat := mkApp2 (mkConst ``BitVec.toNat) wExpr b
            let hm ← mkKernelDecideProof (← mkAppM ``LT.lt #[bToNat, powExpr])
            return some (mkAppN (mkConst ``and_eq_zero_of_mod_two_pow)
              #[wExpr, kExpr, a, b, hDiv, hm])
          restoreState s
        catch _ => restoreState s
    -- Strategy 3: Pure bitwise disjointness via `bv_bits` (skipped in `fastOnly` mode).
    if !fastOnly then
      if let some prf ← tryProvePropCapped eqTy disjointProbeBitsMaxHB bvBitsCore then
        return some prf
    return none

/-- Rewrite provably bit-disjoint `a ||| b` subterms in the main goal to `a + b`.
    Returns `true` if at least one rewrite was performed.
    When `fastOnly := true`, uses only fast `omega`/`assumption` disjointness proofs. -/
def bvDisjointOrCore (fastOnly : Bool := false) : TacticM Bool := do
  let mut changed := false
  for _ in [0:8] do
    let mvar ← getMainGoal
    let target ← mvar.withContext do instantiateMVars (← mvar.getType)
    let pairs ← mvar.withContext (collectBvOrPairs target (bottomUp := fastOnly))
    let mut stepChanged := false
    for (a, b) in pairs do
      let wExpr? ← mvar.withContext do
        let ty ← whnf (← inferType a)
        if ty.isAppOfArity ``BitVec 1 then return some ty.appArg!
        else return none
      let some wExpr := wExpr? | continue
      if let some hDisj ← tryProveAndZero mvar wExpr a b (fastOnly := fastOnly) then
        let eqPrf := mkAppN (mkConst ``or_eq_add_of_and_eq_zero) #[wExpr, a, b, hDisj]
        let (mvar', rwRes) ← mvar.withContext do
          let res ← mvar.rewrite target eqPrf
          let mvar' ← mvar.replaceTargetEq res.eNew res.eqProof
          return (mvar', res)
        let _ := rwRes
        replaceMainGoal [mvar']
        changed := true
        stepChanged := true
        break
    unless stepChanged do
      break
  return changed

/-- Rewrite provably bit-disjoint `a ||| b` subterms in the goal target to `a + b`. -/
elab "bv_disjoint_or" : tactic => do
  let _ ← bvDisjointOrCore

end AtomSep.BV

end
