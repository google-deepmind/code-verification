/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public meta import Lean.Meta.Sym.Grind
public import ProofLib.Core.V5.Tier1.Tactics
public import ProofLib.Core.V5.MidProg.VCGen
public import ProofLib.Core.V5.SymGrind

/-!
# Tier-1 (`BufReaches`) `Sym.Grind`-Backed VC Generator (`ProofLib.Core.V5.Tier1.VCGen`)

- **Layer / Role**: ISA-agnostic V5 Tier-1 tactic engine (`prooflib-core`, `Role::Proof`, zero
  target-ISA imports, zero extra axioms).
- **Capabilities**:
  1. **Auto-indexed `BufCell` load & store** (`buf_load_auto`, `buf_store_auto`, and inside
     `v5_vcgen`): automatically discovers which cell index in `m : BufMem` owns `addr` and
     discharges all `BufCell.read` / `BufCell.write` offset, length, and `≤ 2^64` obligations via
     the persistent `Sym.Grind.Goal` E-graph (zero manual cell indices or raw side goals).
  2. **Dead-branch pruning & auto-splitting**: resolves or splits `condBr` branches via
     `stepIteBranchGrind`, pruning infeasible branches silently.
  3. **Pure VC & CFG jump discharge**: closes trivial postconditions at `Term.ret` and matching
     CFG-table `hJump` transitions via `Goal.grind`.
-/

set_option autoImplicit false

namespace ProofLib.Core.V5

open ProofLib.V4
open AtomSep (Dfrac)

public section

/-! ## 1. Address-Equality Transport Helpers for `BufCell.read` / `BufCell.write` -/

theorem bufCell_read_of_addr_eq {c : BufCell} {addr addr' : BitVec 64} {w : MemW} {v : Val}
    (hAddr : addr = addr') (hRead : c.read addr' w = some v) :
    c.read addr w = some v := by
  rwa [hAddr]

theorem bufCell_write_of_addr_eq {c : BufCell} {addr addr' : BitVec 64} {w : MemW} {v : Val}
    {cs' : List BufCell} (hAddr : addr = addr') (hWrite : c.write addr' w v = some cs') :
    c.write addr w v = some cs' := by
  rwa [hAddr]

theorem bufCell_write_uninit_zero_eq_of {base addr : BitVec 64} {len : Nat} {w : MemW} {v : Val}
    (hAddr : addr = base) (hLen : len = w.bytes) :
    (BufCell.uninit base len).write addr w v = some [.init base .full (Val.encodeLE w v)] := by
  rw [hAddr, hLen]
  exact BufCell.write_uninit_zero_eq base w v

theorem bufCell_write_uninit_zero_gt_of {base addr : BitVec 64} {len : Nat} {w : MemW} {v : Val}
    (hAddr : addr = base) (hBound : len ≤ 2 ^ 64) (hGt : w.bytes < len) :
    (BufCell.uninit base len).write addr w v =
      some [.init base .full (Val.encodeLE w v),
            .uninit (base + BitVec.ofNat 64 w.bytes) (len - w.bytes)] := by
  rw [hAddr]
  exact BufCell.write_uninit_zero_gt base len w v hBound hGt

theorem bufCell_write_uninit_at_tail_of {base addr : BitVec 64} {len off : Nat} {w : MemW} {v : Val}
    (hAddr : addr = base + BitVec.ofNat 64 off) (hLen : len = off + w.bytes)
    (hPos : 0 < off) (hBound : off + w.bytes ≤ 2 ^ 64) :
    (BufCell.uninit base len).write addr w v =
      some [.uninit base off, .init (base + BitVec.ofNat 64 off) .full (Val.encodeLE w v)] := by
  rw [hAddr, hLen]
  exact BufCell.write_uninit_at_tail base off w v hPos hBound

theorem bufCell_write_init_w8_eq (base : BitVec 64) (bs bs' : List (BitVec 8))
    (off : Nat) (b : BitVec 8) (hBound : bs.length ≤ 2 ^ 64) (hLt : off < bs.length)
    (hSet : bs.set off b = bs') :
    (BufCell.init base .full bs).write (base + BitVec.ofNat 64 off) .w8 (.int .w8 b) =
      some [.init base .full bs'] := by
  rw [← hSet]
  exact BufCell.write_init_w8 base bs off b hBound hLt

theorem list_set_replicate_same {α : Type} (n k : Nat) (v : α) :
    (List.replicate n v).set k v = List.replicate n v := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
      cases k with
      | zero => rfl
      | succ k => exact congrArg (v :: ·) (ih k)

theorem nat_le_of_eq_left {a b c : Nat} (hEq : a = b) (hLe : b ≤ c) : a ≤ c :=
  hEq ▸ hLe

theorem nat_lt_of_eq_right {a b c : Nat} (hEq : b = c) (hLt : a < c) : a < b :=
  hEq ▸ hLt

theorem nat_le_of_eq_right {a b c : Nat} (hEq : b = c) (hLe : a ≤ c) : a ≤ b :=
  hEq ▸ hLe

syntax "buf_load_auto" : tactic
syntax "buf_store_auto" : tactic

end

/-! ## 2. Tier-1 `Sym.Grind`-Backed Auto Load, Auto Store, & VCGen Engine -/

public meta section

open Lean Meta Elab Tactic
open Lean.Meta.Grind (GrindM)

/-- Structurally peel nested `List.set`, `List.replicate`, and concrete `List.cons ... List.nil`
    spines in `O(depth)` pure `MetaM` without invoking `Sym.Grind`, returning
    `(baseLen, hLenEq : bs.length = baseLen)`. Prevents `Sym.Grind`'s generation limit from
    stalling on long sequential `.w8` store chains (32+ stores). -/
private partial def peelListLength (elemTy bs : Expr) : MetaM (Expr × Expr) := do
  let bsC := bs.consumeMData
  if bsC.isAppOfArity ``List.set 4 then
    let args := bsC.getAppArgs
    let inner := args[1]!
    let idx := args[2]!
    let val := args[3]!
    let (baseLen, hInner) ← peelListLength elemTy inner
    let hSet := mkApp4 (mkConst ``List.length_set [Level.zero]) elemTy inner idx val
    let hEq ← mkEqTrans hSet hInner
    return (baseLen, hEq)
  if bsC.isAppOfArity ``List.replicate 3 then
    let args := bsC.getAppArgs
    let n := args[1]!
    let val := args[2]!
    return (n, mkApp3 (mkConst ``List.length_replicate [Level.zero]) elemTy n val)
  let (elems, tail?) ← unpackListPrefix bsC
  if tail?.isNone then
    let nExpr := mkNatLit elems.length
    let lenExpr := mkApp2 (mkConst ``List.length [Level.zero]) elemTy bsC
    let eqTy ← mkEq lenExpr nExpr
    let hRefl ← mkEqRefl nExpr
    if ← isDefEq (← inferType hRefl) eqTy then
      return (nExpr, hRefl)
  let lenExpr := mkApp2 (mkConst ``List.length [Level.zero]) elemTy bs
  return (lenExpr, ← mkEqRefl lenExpr)

/-- Simplify ground-index `List.set bs off b` on concrete `List.cons` prefixes (definitional
    `rfl` replacement), redundant same-index overwrites (`List.set_set`), and same-value
    `List.replicate` updates (`list_set_replicate_same`). Returns `(bs', hEq : bs.set off b = bs')`. -/
private def reduceGroundListSet? (elemTy bs offExpr b : Expr) : MetaM (Option (Expr × Expr)) := do
  let some k ← evalNatLit? offExpr | return none
  let bsC := bs.consumeMData
  -- 1. Concrete `List.cons` prefix covering index `k`: direct definitional replacement.
  let (elems, tail?) ← unpackListPrefix bsC
  if k < elems.length then
    let elems' := elems.set k b
    let bs' := packListPrefix elemTy elems' tail?
    let lhs := mkApp4 (mkConst ``List.set [Level.zero]) elemTy bs offExpr b
    let hRefl ← mkEqRefl bs'
    if ← isDefEq (← inferType hRefl) (← mkEq lhs bs') then
      return some (bs', hRefl)
  -- 2. Redundant overwrite at the same ground index: `(inner.set k v).set k b = inner.set k b`.
  if bsC.isAppOfArity ``List.set 4 then
    let args := bsC.getAppArgs
    if let some j ← evalNatLit? args[2]! then
      if j == k then
        let inner := args[1]!
        let oldV := args[3]!
        let bs' := mkApp4 (mkConst ``List.set [Level.zero]) elemTy inner offExpr b
        let hEq := mkApp5 (mkConst ``List.set_set [Level.zero]) elemTy inner offExpr oldV b
        if ← withTransparency .reducible <|
            isDefEq (← inferType hEq) (← mkEq (mkApp4 (mkConst ``List.set [Level.zero]) elemTy bs offExpr b) bs') then
          return some (bs', hEq)
  -- 3. Same-value store into `List.replicate n v`: `(List.replicate n v).set k v = List.replicate n v`.
  if bsC.isAppOfArity ``List.replicate 3 then
    let args := bsC.getAppArgs
    let n := args[1]!
    let v := args[2]!
    if b == v || (← withTransparency .reducible <| isDefEq b v) then
      let hEq := mkApp4 (mkConst ``list_set_replicate_same) elemTy n offExpr v
      if ← withTransparency .reducible <|
          isDefEq (← inferType hEq) (← mkEq (mkApp4 (mkConst ``List.set [Level.zero]) elemTy bs offExpr b) bsC) then
        return some (bsC, hEq)
  return none

/-- Fast `Eq.refl` lookup for `m[idx]? = some c`, falling back to `v5GrindDischarge?` only if needed. -/
private def dischargeBufAt? (goal : Grind.Goal) (mExpr idxExpr cExpr : Expr) :
    GrindM (Option Expr) := do
  let someC := mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``BufCell) cExpr
  let hAtTy ← mkAppM ``Eq #[← mkAppM ``GetElem?.getElem? #[mExpr, idxExpr], someC]
  let hRefl ← mkEqRefl someC
  if ← withTransparency .reducible <| isDefEq (← inferType hRefl) hAtTy then
    return some hRefl
  v5GrindDischarge? goal hAtTy 15000

/-- Auto-indexed `BufFuncMReaches` `.load` stepper powered by the persistent `Grind.Goal`:
    scans `m : BufMem`, resolves `addr` against each `.init base dq bs`, discharges `BufCell.read`
    side conditions automatically, and steps `buf_step_load_at` in one shot. -/
def stepBufLoadGrind (goal : Grind.Goal) : GrindM (Option MVarId) := do
  let mvarId := goal.mvarId
  let headInfo? ← mvarId.withContext do
    let ty := (← instantiateMVars (← mvarId.getType)).consumeMData
    let some a := matchBufFuncMReaches? ty | return none
    let prog ← whnfR a[2]!
    if !prog.isAppOfArity ``evalPromotedOps 8 then return none
    let e := prog.getAppArgs
    let ops ← whnfR e[4]!
    if !ops.isAppOfArity ``List.cons 3 then return none
    let hd ← whnfR ops.getAppArgs[1]!
    if !hd.isAppOfArity ``PromotedOp.orig 1 then return none
    let inner ← whnfR hd.getAppArgs[0]!
    if !inner.isAppOfArity ``ProofLib.V4.Op.load 2 then return none
    return some (a, e, inner, ops.getAppArgs[2]!)
  let some (a, e, inner, opTl) := headInfo? | return none
  let (w, addrVar) := (inner.getAppArgs[0]!, inner.getAppArgs[1]!)
  let bv8Ty := mkApp (mkConst ``BitVec) (mkNatLit 8)
  let bsListTy := mkApp (mkConst ``List [Level.zero]) bv8Ty
  let getInst := mkApp (mkConst ``List.instGetElemNatLtLength [Level.zero]) bv8Ty
  let valTy := mkConst ``ProofLib.V4.Val
  let wBytes := mkApp (mkConst ``ProofLib.V4.MemW.bytes) w
  let boundCap ← mvarId.withContext (mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64])
  mvarId.withContext do
    let (addr, hAddr) ← evalEnvAs64Pf e[5]! addrVar
    let (cells, _) ← unpackListPrefix a[1]!
    let isW8 := (← whnfR w).isConstOf ``ProofLib.V4.MemW.w8
    for idx in [:cells.length] do
      let c := cells[idx]!
      let cW ← whnfR c
      if cW.isAppOfArity ``BufCell.init 3 then
        let (base, dq, bs) := (cW.getArg! 0, cW.getArg! 1, cW.getArg! 2)
        let bsLen := mkApp2 (mkConst ``List.length [Level.zero]) bv8Ty bs
        let (baseLen, hLenEq) ← peelListLength bv8Ty bs
        let boundTy ← mkAppM ``LE.le #[baseLen, boundCap]
        let some hBound0 ← v5GrindDischarge? goal boundTy 25000 | continue
        let hBound := mkApp5 (mkConst ``nat_le_of_eq_left) bsLen baseLen boundCap hLenEq hBound0
        let idxExpr := mkNatLit idx
        let some hAt ← dischargeBufAt? goal a[1]! idxExpr c | continue
        -- Try offset-0 fast path (`addr = base`) for non-w8 widths first so result is `bs.take w.bytes`.
        if !isW8 then
          if let some hAddrBase ← v5GrindDischarge? goal (← mkEq addr base) 25000 then
            let rangeTy ← mkAppM ``LE.le #[wBytes, baseLen]
            if let some hRange0 ← v5GrindDischarge? goal rangeTy 30000 then
              let hRange := mkApp5 (mkConst ``nat_le_of_eq_right) wBytes bsLen baseLen hLenEq hRange0
              let valExpr := mkApp2 (mkConst ``ProofLib.V4.Val.decodeLE) w
                (mkApp3 (mkConst ``List.take [Level.zero]) bv8Ty wBytes bs)
              let hRead0 := mkApp6 (mkConst ``BufCell.read_init_zero) base dq bs w hBound hRange
              let hRead ← mkAppOptM ``bufCell_read_of_addr_eq
                #[some c, some addr, some base, some w, some valExpr, some hAddrBase, some hRead0]
              let contTy := mkBufFuncMReaches a[0]! a[1]!
                (mkApp8 (mkConst ``evalPromotedOps) a[0]! e[1]! e[2]! e[3]! opTl
                  (mkApp3 (mkConst ``List.cons [Level.zero]) valTy valExpr e[5]!) e[6]! e[7]!) a[3]! a[4]!
              let contMv ← mkFreshExprSyntheticOpaqueMVar contTy `buf_load
              let pf := mkAppN (mkConst ``buf_step_load_at)
                #[a[0]!, e[1]!, e[2]!, e[3]!, opTl, e[5]!, e[6]!, e[7]!, a[1]!, a[3]!, a[4]!,
                  w, addrVar, idxExpr, c, addr, valExpr, hAddr, hAt, hRead, contMv]
              if ← isDefEq (← inferType pf) (← mvarId.getType) then
                mvarId.assign pf
                return some contMv.mvarId!
        -- General offset resolution via E-graph!
        let cands ← v5ResolveAddrCandidates goal addr base
        for (offExpr, hOffEq) in cands do
          let addr' ← mkAppM ``HAdd.hAdd #[base, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) offExpr]
          if isW8 then
            let ltTy ← mkAppM ``LT.lt #[offExpr, baseLen]
            if let some hLt0 ← v5GrindDischarge? goal ltTy 35000 then
              let hLt := mkApp5 (mkConst ``nat_lt_of_eq_right) offExpr bsLen baseLen hLenEq hLt0
              let byteExpr ← mkAppOptM ``GetElem.getElem
                #[some bsListTy, some (mkConst ``Nat), some bv8Ty, none, some getInst,
                  some bs, some offExpr, some hLt]
              let valExpr := mkApp2 (mkConst ``ProofLib.V4.Val.int) (mkConst ``ProofLib.V4.W.w8) byteExpr
              let hRead0 := mkApp6 (mkConst ``BufCell.read_init_w8) base dq bs offExpr hBound hLt
              let hRead ← mkAppOptM ``bufCell_read_of_addr_eq
                #[some c, some addr, some addr', some w, some valExpr, some hOffEq, some hRead0]
              let contTy := mkBufFuncMReaches a[0]! a[1]!
                (mkApp8 (mkConst ``evalPromotedOps) a[0]! e[1]! e[2]! e[3]! opTl
                  (mkApp3 (mkConst ``List.cons [Level.zero]) valTy valExpr e[5]!) e[6]! e[7]!) a[3]! a[4]!
              let contMv ← mkFreshExprSyntheticOpaqueMVar contTy `buf_load_w8
              let pf := mkAppN (mkConst ``buf_step_load_at)
                #[a[0]!, e[1]!, e[2]!, e[3]!, opTl, e[5]!, e[6]!, e[7]!, a[1]!, a[3]!, a[4]!,
                  w, addrVar, idxExpr, c, addr, valExpr, hAddr, hAt, hRead, contMv]
              if ← isDefEq (← inferType pf) (← mvarId.getType) then
                mvarId.assign pf
                return some contMv.mvarId!
          else
            let wW ← whnfR w
            let specialized? : Option (Nat × Expr × Name) :=
              if wW.isConstOf ``ProofLib.V4.MemW.w16 then
                some (2, mkApp2 (mkConst ``ProofLib.V4.Val.int) (mkConst ``ProofLib.V4.W.w16)
                  (mkApp2 (mkConst ``AsmCore.word16OfBytesLE) bs offExpr), ``BufCell.read_init_w16)
              else if wW.isConstOf ``ProofLib.V4.MemW.w32 then
                some (4, mkApp2 (mkConst ``ProofLib.V4.Val.int) (mkConst ``ProofLib.V4.W.w32)
                  (mkApp2 (mkConst ``AsmCore.word32OfBytesLE) bs offExpr), ``BufCell.read_init_w32)
              else if wW.isConstOf ``ProofLib.V4.MemW.w64 then
                some (8, mkApp2 (mkConst ``ProofLib.V4.Val.int) (mkConst ``ProofLib.V4.W.w64)
                  (mkApp2 (mkConst ``AsmCore.word64OfBytesLE) bs offExpr), ``BufCell.read_init_w64)
              else if wW.isConstOf ``ProofLib.V4.MemW.w128 then
                some (16, mkApp (mkConst ``ProofLib.V4.Val.v128)
                  (mkApp2 (mkConst ``AsmCore.word128OfBytesLE) bs offExpr), ``BufCell.read_init_w128)
              else none
            if let some (nBytes, valExpr, readLem) := specialized? then
              let lhsRange ← mkAppM ``HAdd.hAdd #[offExpr, mkNatLit nBytes]
              let rangeTy ← mkAppM ``LE.le #[lhsRange, baseLen]
              if let some hRange0 ← v5GrindDischarge? goal rangeTy 35000 then
                let hRange := mkApp5 (mkConst ``nat_le_of_eq_right) lhsRange bsLen baseLen hLenEq hRange0
                let hRead0 := mkApp6 (mkConst readLem) base dq bs offExpr hBound hRange
                let hRead ← mkAppOptM ``bufCell_read_of_addr_eq
                  #[some c, some addr, some addr', some w, some valExpr, some hOffEq, some hRead0]
                let contTy := mkBufFuncMReaches a[0]! a[1]!
                  (mkApp8 (mkConst ``evalPromotedOps) a[0]! e[1]! e[2]! e[3]! opTl
                    (mkApp3 (mkConst ``List.cons [Level.zero]) valTy valExpr e[5]!) e[6]! e[7]!) a[3]! a[4]!
                let contMv ← mkFreshExprSyntheticOpaqueMVar contTy `buf_load
                let pf := mkAppN (mkConst ``buf_step_load_at)
                  #[a[0]!, e[1]!, e[2]!, e[3]!, opTl, e[5]!, e[6]!, e[7]!, a[1]!, a[3]!, a[4]!,
                    w, addrVar, idxExpr, c, addr, valExpr, hAddr, hAt, hRead, contMv]
                if ← isDefEq (← inferType pf) (← mvarId.getType) then
                  mvarId.assign pf
                  return some contMv.mvarId!
            else
              let lhsRange ← mkAppM ``HAdd.hAdd #[offExpr, wBytes]
              let rangeTy ← mkAppM ``LE.le #[lhsRange, baseLen]
              if let some hRange0 ← v5GrindDischarge? goal rangeTy 35000 then
                let hRange := mkApp5 (mkConst ``nat_le_of_eq_right) lhsRange bsLen baseLen hLenEq hRange0
                let dropBs := mkApp3 (mkConst ``List.drop [Level.zero]) bv8Ty offExpr bs
                let sliceBs := mkApp3 (mkConst ``List.take [Level.zero]) bv8Ty wBytes dropBs
                let valExpr := mkApp2 (mkConst ``ProofLib.V4.Val.decodeLE) w sliceBs
                let hRead0 := mkApp7 (mkConst ``BufCell.read_init_at) base dq bs offExpr w hBound hRange
                let hRead ← mkAppOptM ``bufCell_read_of_addr_eq
                  #[some c, some addr, some addr', some w, some valExpr, some hOffEq, some hRead0]
                let contTy := mkBufFuncMReaches a[0]! a[1]!
                  (mkApp8 (mkConst ``evalPromotedOps) a[0]! e[1]! e[2]! e[3]! opTl
                    (mkApp3 (mkConst ``List.cons [Level.zero]) valTy valExpr e[5]!) e[6]! e[7]!) a[3]! a[4]!
                let contMv ← mkFreshExprSyntheticOpaqueMVar contTy `buf_load
                let pf := mkAppN (mkConst ``buf_step_load_at)
                  #[a[0]!, e[1]!, e[2]!, e[3]!, opTl, e[5]!, e[6]!, e[7]!, a[1]!, a[3]!, a[4]!,
                    w, addrVar, idxExpr, c, addr, valExpr, hAddr, hAt, hRead, contMv]
                if ← isDefEq (← inferType pf) (← mvarId.getType) then
                  mvarId.assign pf
                  return some contMv.mvarId!
    return none

/-- Auto-indexed `BufFuncMReaches` `.store` stepper powered by the persistent `Grind.Goal`:
    scans `m : BufMem`, matches either `.init base .full bs` or `.uninit base len`, discharges
    `BufCell.write` side conditions automatically, reduces `BufMem.replaceAt`, and steps
    `buf_step_store_at_eq` in one shot. -/
def stepBufStoreGrind (goal : Grind.Goal) : GrindM (Option MVarId) := do
  let mvarId := goal.mvarId
  let headInfo? ← mvarId.withContext do
    let ty := (← instantiateMVars (← mvarId.getType)).consumeMData
    let some a := matchBufFuncMReaches? ty | return none
    let prog ← whnfR a[2]!
    if !prog.isAppOfArity ``evalPromotedOps 8 then return none
    let e := prog.getAppArgs
    let ops ← whnfR e[4]!
    if !ops.isAppOfArity ``List.cons 3 then return none
    let hd ← whnfR ops.getAppArgs[1]!
    if !hd.isAppOfArity ``PromotedOp.orig 1 then return none
    let inner ← whnfR hd.getAppArgs[0]!
    if !inner.isAppOfArity ``ProofLib.V4.Op.store 3 then return none
    return some (a, e, inner, ops.getAppArgs[2]!)
  let some (a, e, inner, opTl) := headInfo? | return none
  let (w, addrVar, valVar) := (inner.getAppArgs[0]!, inner.getAppArgs[1]!, inner.getAppArgs[2]!)
  let bv8Ty := mkApp (mkConst ``BitVec) (mkNatLit 8)
  let bufCellTy := mkConst ``BufCell
  let wBytes := mkApp (mkConst ``ProofLib.V4.MemW.bytes) w
  let boundCap ← mvarId.withContext (mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64])
  mvarId.withContext do
    let (addr, hAddr) ← evalEnvAs64Pf e[5]! addrVar
    let (val, hVal) ← evalEnvGetPf e[5]! valVar
    let (cells, _) ← unpackListPrefix a[1]!
    let isW8 := (← whnfR w).isConstOf ``ProofLib.V4.MemW.w8
    let finishStore (idxExpr c cs' hAt hWrite : Expr) : MetaM (Option MVarId) := do
      let (mNext, hRep) ← reduceBufReplaceAt a[1]! idxExpr cs'
      let contTy := mkBufFuncMReaches a[0]! mNext
        (mkApp8 (mkConst ``evalPromotedOps) a[0]! e[1]! e[2]! e[3]! opTl e[5]! e[6]! e[7]!) a[3]! a[4]!
      let contMv ← mkFreshExprSyntheticOpaqueMVar contTy `buf_store
      let pf := mkAppN (mkConst ``buf_step_store_at_eq)
        #[a[0]!, e[1]!, e[2]!, e[3]!, opTl, e[5]!, e[6]!, e[7]!, a[1]!, a[3]!, a[4]!,
          w, addrVar, valVar, idxExpr, c, addr, val, cs', mNext, hAddr, hVal, hAt, hWrite, hRep, contMv]
      if ← isDefEq (← inferType pf) (← mvarId.getType) then
        mvarId.assign pf
        return some contMv.mvarId!
      return none
    for idx in [:cells.length] do
      let c := cells[idx]!
      let cW ← whnfR c
      let idxExpr := mkNatLit idx
      let some hAt ← dischargeBufAt? goal a[1]! idxExpr c | continue
      -- Case 1: `.init base .full bs`
      if cW.isAppOfArity ``BufCell.init 3 then
        let (base, dq, bs) := (cW.getArg! 0, cW.getArg! 1, cW.getArg! 2)
        if !(← withTransparency .reducible <| isDefEq dq (mkConst ``Dfrac.full)) then continue
        let bsLen := mkApp2 (mkConst ``List.length [Level.zero]) bv8Ty bs
        let (baseLen, hLenEq) ← peelListLength bv8Ty bs
        let boundTy ← mkAppM ``LE.le #[baseLen, boundCap]
        let some hBound0 ← v5GrindDischarge? goal boundTy 25000 | continue
        let hBound := mkApp5 (mkConst ``nat_le_of_eq_left) bsLen baseLen boundCap hLenEq hBound0
        let cands ← v5ResolveAddrCandidates goal addr base
        for (offExpr, hOffEq) in cands do
          let addr' ← mkAppM ``HAdd.hAdd #[base, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) offExpr]
          if isW8 then
            let vW ← whnfR val
            if vW.isAppOfArity ``ProofLib.V4.Val.int 2 then
              if ← withTransparency .reducible <| isDefEq (vW.getArg! 0) (mkConst ``ProofLib.V4.W.w8) then
                let b := vW.getArg! 1
                let ltTy ← mkAppM ``LT.lt #[offExpr, baseLen]
                if let some hLt0 ← v5GrindDischarge? goal ltTy 35000 then
                  let hLt := mkApp5 (mkConst ``nat_lt_of_eq_right) offExpr bsLen baseLen hLenEq hLt0
                  let (newBs, hWrite0) ← match ← reduceGroundListSet? bv8Ty bs offExpr b with
                    | some (bs', hSet) =>
                        pure (bs', mkApp8 (mkConst ``bufCell_write_init_w8_eq) base bs bs' offExpr b hBound hLt hSet)
                    | none =>
                        pure (mkApp4 (mkConst ``List.set [Level.zero]) bv8Ty bs offExpr b,
                          mkApp6 (mkConst ``BufCell.write_init_w8) base bs offExpr b hBound hLt)
                  let newCell := mkApp3 (mkConst ``BufCell.init) base (mkConst ``Dfrac.full) newBs
                  let cs' := mkApp3 (mkConst ``List.cons [Level.zero]) bufCellTy newCell
                    (mkApp (mkConst ``List.nil [Level.zero]) bufCellTy)
                  let hWrite ← mkAppOptM ``bufCell_write_of_addr_eq
                    #[some c, some addr, some addr', some w, some val, some cs', some hOffEq, some hWrite0]
                  if let some ng ← finishStore idxExpr c cs' hAt hWrite then return some ng
          let lhsRange ← mkAppM ``HAdd.hAdd #[offExpr, wBytes]
          let rangeTy ← mkAppM ``LE.le #[lhsRange, baseLen]
          if let some hRange0 ← v5GrindDischarge? goal rangeTy 35000 then
            let hRange := mkApp5 (mkConst ``nat_le_of_eq_right) lhsRange bsLen baseLen hLenEq hRange0
            let newBs := mkApp3 (mkConst ``updateBytes) bs offExpr (mkApp2 (mkConst ``ProofLib.V4.Val.encodeLE) w val)
            let newCell := mkApp3 (mkConst ``BufCell.init) base (mkConst ``Dfrac.full) newBs
            let cs' := mkApp3 (mkConst ``List.cons [Level.zero]) bufCellTy newCell
              (mkApp (mkConst ``List.nil [Level.zero]) bufCellTy)
            let hWrite0 := mkApp7 (mkConst ``BufCell.write_init_at) base bs offExpr w val hBound hRange
            let hWrite ← mkAppOptM ``bufCell_write_of_addr_eq
              #[some c, some addr, some addr', some w, some val, some cs', some hOffEq, some hWrite0]
            if let some ng ← finishStore idxExpr c cs' hAt hWrite then return some ng
      -- Case 2: `.uninit base len`
      else if cW.isAppOfArity ``BufCell.uninit 2 then
        let (base, len) := (cW.getArg! 0, cW.getArg! 1)
        let encVal := mkApp2 (mkConst ``ProofLib.V4.Val.encodeLE) w val
        -- 2a. Offset 0 (`addr = base`)
        if let some hAddrBase ← v5GrindDischarge? goal (← mkEq addr base) 25000 then
          if let some hLenEq ← v5GrindDischarge? goal (← mkEq len wBytes) 25000 then
            let cs' := mkApp3 (mkConst ``List.cons [Level.zero]) bufCellTy
              (mkApp3 (mkConst ``BufCell.init) base (mkConst ``Dfrac.full) encVal)
              (mkApp (mkConst ``List.nil [Level.zero]) bufCellTy)
            let hWrite ← mkAppOptM ``bufCell_write_uninit_zero_eq_of
              #[some base, some addr, some len, some w, some val, some hAddrBase, some hLenEq]
            if let some ng ← finishStore idxExpr c cs' hAt hWrite then return some ng
          let boundTy ← mkAppM ``LE.le #[len, boundCap]
          let gtTy ← mkAppM ``LT.lt #[wBytes, len]
          if let some hBound ← v5GrindDischarge? goal boundTy 25000 then
            if let some hGt ← v5GrindDischarge? goal gtTy 25000 then
              let tailBase ← mkAppM ``HAdd.hAdd #[base, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) wBytes]
              let tailLen ← mkAppM ``HSub.hSub #[len, wBytes]
              let cs' := mkApp3 (mkConst ``List.cons [Level.zero]) bufCellTy
                (mkApp3 (mkConst ``BufCell.init) base (mkConst ``Dfrac.full) encVal)
                (mkApp3 (mkConst ``List.cons [Level.zero]) bufCellTy
                  (mkApp2 (mkConst ``BufCell.uninit) tailBase tailLen)
                  (mkApp (mkConst ``List.nil [Level.zero]) bufCellTy))
              let hWrite ← mkAppOptM ``bufCell_write_uninit_zero_gt_of
                #[some base, some addr, some len, some w, some val, some hAddrBase, some hBound, some hGt]
              if let some ng ← finishStore idxExpr c cs' hAt hWrite then return some ng
        -- 2b. Exact tail (`addr = base + off`, `len = off + w.bytes`, `0 < off`)
        let cands ← v5ResolveAddrCandidates goal addr base
        for (offExpr, hOffEq) in cands do
          let sumExpr ← mkAppM ``HAdd.hAdd #[offExpr, wBytes]
          if let some hLenEq ← v5GrindDischarge? goal (← mkEq len sumExpr) 25000 then
            if let some hPos ← v5GrindDischarge? goal (← mkAppM ``LT.lt #[mkNatLit 0, offExpr]) 25000 then
              if let some hBound ← v5GrindDischarge? goal (← mkAppM ``LE.le #[sumExpr, boundCap]) 25000 then
                let addr' ← mkAppM ``HAdd.hAdd #[base, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) offExpr]
                let cs' := mkApp3 (mkConst ``List.cons [Level.zero]) bufCellTy
                  (mkApp2 (mkConst ``BufCell.uninit) base offExpr)
                  (mkApp3 (mkConst ``List.cons [Level.zero]) bufCellTy
                    (mkApp3 (mkConst ``BufCell.init) addr' (mkConst ``Dfrac.full) encVal)
                    (mkApp (mkConst ``List.nil [Level.zero]) bufCellTy))
                let hWrite ← mkAppOptM ``bufCell_write_uninit_at_tail_of
                  #[some base, some addr, some len, some offExpr, some w, some val,
                    some hOffEq, some hLenEq, some hPos, some hBound]
                if let some ng ← finishStore idxExpr c cs' hAt hWrite then return some ng
    return none

private structure BufVCWorkItem where
  goal : Grind.Goal
  enteredBlock : Bool
  visitedBlocks : Array Nat
  splitsUsed : Nat

/-- Inspect whether `mvarId` is a `BufReaches` goal, returning `some blkId?`. -/
private def inspectBufReaches? (mvarId : MVarId) : MetaM (Option (Option Nat)) := mvarId.withContext do
  let ty := (← instantiateMVars (← mvarId.getType)).consumeMData
  if let some a := matchBufReaches? ty then
    return some (← evalNatLit? a[5]!)
  return none

/-- Try dispatching a `BufReaches` jump goal against a CFG-table / loop `hJump` in local context,
    committing ONLY if `Sym.Grind` discharges all side conditions (`b' ∈ blocks`, `k' < k`, `Inv`). -/
private def tryDispatchBufCfgJump (goal : Grind.Goal) (extraHints : Array Expr) : GrindM Bool := do
  let mvarId := goal.mvarId
  let some _ ← inspectBufReaches? mvarId | return false
  let cands ← mvarId.withContext do
    let mut arr : Array Expr := extraHints
    for decl in (← getLCtx) do
      if decl.isImplementationDetail then continue
      let ty := decl.type
      if ty.isForall && (ty.find? (fun e => e.isConstOf ``BufReaches || e.isConstOf ``BufReachesAux)).isSome then
        arr := arr.push decl.toExpr
    return arr
  if cands.isEmpty then return false
  let natVars ← mvarId.withContext do
    let mut arr : Array Expr := #[]
    for decl in (← getLCtx) do
      if decl.isImplementationDetail then continue
      if (← whnfR decl.type).isConstOf ``Nat then
        arr := arr.push decl.toExpr
    return arr
  for cand in cands do
    let st ← saveState
    try
      let (mvars, _, candBody) ← mvarId.withContext (forallMetaTelescopeReducing (← inferType cand))
      let target ← mvarId.withContext do instantiateMVars (← mvarId.getType)
      if !(← mvarId.withContext (isDefEq candBody target)) then
        restoreState st
        continue
      -- Backtrack `k' := v - 1` across `natVars.reverse` (most recent `Nat` measure first)
      -- together with propositional side-condition discharge (`b' ∈ blocks`, `k' < k`, `Inv`).
      let mut natMvs : Array Expr := #[]
      for mv in mvars do
        if ← mv.mvarId!.isAssigned then continue
        let mvTy ← mvarId.withContext do instantiateMVars (← mv.mvarId!.getType)
        if (← mvarId.withContext (whnfR mvTy)).isConstOf ``Nat then
          natMvs := natMvs.push mv
      let measureChoices : Array (Option Expr) :=
        if natMvs.isEmpty then #[none]
        else natVars.reverse.map some
      for mChoice? in measureChoices do
        let stM ← saveState
        try
          if let some v := mChoice? then
            let pred ← mvarId.withContext (mkAppM ``HSub.hSub #[v, mkNatLit 1])
            for nmv in natMvs do
              let _ ← mvarId.withContext (isDefEq nmv pred)
          let mut allOk := true
          for mv in mvars do
            if ← mv.mvarId!.isAssigned then continue
            let mvTy ← mvarId.withContext do instantiateMVars (← mv.mvarId!.getType)
            if ← mvarId.withContext (isProp mvTy) then
              if let some pf ← mvarId.withContext (v5GrindDischarge? goal mvTy 35000) then
                mv.mvarId!.assign pf
              else
                allOk := false
                break
            else
              allOk := false
              break
          if allOk then
            let pf ← mvarId.withContext (instantiateMVars (mkAppN cand mvars))
            if ← mvarId.withContext (isDefEq (← inferType pf) target) then
              mvarId.assign pf
              return true
          restoreState stM
        catch _ =>
          restoreState stM
      restoreState st
    catch _ =>
      restoreState st
  return false

/-- Fast definitional closer for ground postcondition equalities and conjunctions
    (e.g. `out = .ret [] [] ∧ m' = [.init base .full (List.replicate 32 0#8)]`).
    Uses `.reducible` transparency by default to avoid unfolding large symbolic specs, and
    only allows `.default` reduction when `List.replicate` appears in the equality. -/
private partial def tryClosePureRefl? (mvarId : MVarId) : MetaM Bool := do
  mvarId.withContext do
    let ty := (← instantiateMVars (← mvarId.getType)).consumeMData
    if ty.isAppOfArity ``Eq 3 then
      let lhs := ty.getArg! 1
      let rhs := ty.getArg! 2
      if ← withTransparency .reducible <| isDefEq lhs rhs then
        mvarId.assign (← mkEqRefl lhs)
        return true
      let hasReplicate :=
        (lhs.find? (·.isConstOf ``List.replicate)).isSome ||
        (rhs.find? (·.isConstOf ``List.replicate)).isSome
      if hasReplicate then
        if ← isDefEq lhs rhs then
          mvarId.assign (← mkEqRefl lhs)
          return true
      return false
    if ty.isAppOfArity ``And 2 then
      let p1 := ty.getArg! 0
      let p2 := ty.getArg! 1
      let m1 ← mkFreshExprSyntheticOpaqueMVar p1
      let m2 ← mkFreshExprSyntheticOpaqueMVar p2
      if (← tryClosePureRefl? m1.mvarId!) && (← tryClosePureRefl? m2.mvarId!) then
        mvarId.assign (mkApp4 (mkConst ``And.intro) p1 p2 m1 m2)
        return true
      return false
    return false

/-- Main Tier-1 (`BufReaches` / `BufFuncMReaches`) `Sym.Grind`-backed basic-block VC generator. -/
def runBufVCGen (stopAtBr : Bool) (extraHints : Array Expr := #[])
    (maxSteps : Nat := 256) (maxSplits : Nat := 16) : TacticM Unit :=
  withOptions (fun o => maxRecDepth.set o (Nat.max (maxRecDepth.get o) 65536)) do
  let g0 ← getMainGoal
  let remaining ← withV5Grind do
    let initGrind ← v5GrindSync none g0
    let mut worklist : Array BufVCWorkItem :=
      #[{ goal := initGrind, enteredBlock := false, visitedBlocks := #[], splitsUsed := 0 }]
    let mut outGoals : Array MVarId := #[]
    let mut totalSteps := 0
    while totalSteps < maxSteps do
      let some item := worklist.back? | break
      worklist := worklist.pop
      totalSteps := totalSteps + 1
      let mv0 := item.goal.mvarId
      if ← mv0.isAssigned then continue
      -- 1. Sync E-graph & prune inconsistent branches silently!
      let gSync ← v5GrindSync (some item.goal) mv0
      if ← v5GrindCheckInconsistent gSync then continue
      let target := (← mv0.withContext do instantiateMVars (← mv0.getType)).consumeMData
      -- 2. Resolve or split `if c = true then ... else ...` branches!
      if target.isAppOfArity ``ite 5 then
        let allowSplit := item.splitsUsed < maxSplits
        if let some (brGoals, didSplit) ← stepIteBranchGrind gSync allowSplit then
          let nextSplits := if didSplit then item.splitsUsed + 1 else item.splitsUsed
          for bg in brGoals.reverse do
            worklist := worklist.push { item with goal := { gSync with mvarId := bg }, splitsUsed := nextSplits }
          continue
        outGoals := outGoals.push mv0
        continue
      -- 3. Check `BufReaches` block entry / CFG-table `hJump` dispatch.
      if let some blkId? ← inspectBufReaches? mv0 then
        if item.enteredBlock then
          if ← tryDispatchBufCfgJump gSync extraHints then continue
          if stopAtBr then
            outGoals := outGoals.push mv0
            continue
          if let some b := blkId? then
            if item.visitedBlocks.contains b then
              outGoals := outGoals.push mv0
              continue
        if let some gs ← runSingleGoalTactic? mv0 runBufEnter then
          let visited' := match blkId? with
            | some b => item.visitedBlocks.push b
            | none => item.visitedBlocks
          for ng in gs.reverse do
            worklist := worklist.push
              { item with goal := { gSync with mvarId := ng }, enteredBlock := true, visitedBlocks := visited' }
          continue
        outGoals := outGoals.push mv0
        continue
      -- 4. Inside `BufFuncMReaches`: step pure ops, `Op.isaRaw`, auto-indexed loads/stores, and terminators!
      if (matchBufFuncMReaches? target).isSome then
        if let some gs ← runSingleGoalTactic? mv0 (runBufPure none) then
          for ng in gs.reverse do
            worklist := worklist.push { item with goal := { gSync with mvarId := ng } }
          continue
        if let some gs ← runSingleGoalTactic? mv0 runBufIsaRaw then
          for ng in gs.reverse do
            worklist := worklist.push { item with goal := { gSync with mvarId := ng } }
          continue
        if let some gLoad ← stepBufLoadGrind gSync then
          worklist := worklist.push { item with goal := { gSync with mvarId := gLoad } }
          continue
        if let some gStore ← stepBufStoreGrind gSync then
          worklist := worklist.push { item with goal := { gSync with mvarId := gStore } }
          continue
        outGoals := outGoals.push mv0
        continue
      -- 5. Pure postcondition VC (e.g. after `Term.ret`): try bounded definitional `rfl`/`And.intro`,
      --    then fall back to `Goal.grind`.
      if ← (try withGrindHeartbeats 8000 (tryClosePureRefl? mv0) catch _ => pure false) then continue
      if ← v5GrindClosePure? gSync 45000 then continue
      outGoals := outGoals.push mv0
    for item in worklist.reverse do
      if !(← item.goal.mvarId.isAssigned) then
        outGoals := outGoals.push item.goal.mvarId
    return outGoals.toList
  replaceMainGoal remaining

elab_rules : tactic
  | `(tactic| buf_load_auto) => do
      let g0 ← getMainGoal
      let res? ← withV5Grind do
        let gSync ← v5GrindSync none g0
        stepBufLoadGrind gSync
      match res? with
      | some ng => replaceMainGoal [ng]
      | none => throwError "buf_load_auto: could not auto-resolve owning `BufCell` and discharge `BufCell.read`"
  | `(tactic| buf_store_auto) => do
      let g0 ← getMainGoal
      let res? ← withV5Grind do
        let gSync ← v5GrindSync none g0
        stepBufStoreGrind gSync
      match res? with
      | some ng => replaceMainGoal [ng]
      | none => throwError "buf_store_auto: could not auto-resolve owning `BufCell` and discharge `BufCell.write`"

end

end ProofLib.Core.V5
