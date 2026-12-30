/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MallocngX86.Proofs.HeapInv
public import VerifiedLibraries.MallocngX86.Proofs.GetMeta
public import VerifiedLibraries.MallocngX86.Proofs.ReallocBase
public import VerifiedLibraries.MallocngX86.Generated.X86.LibcReallocCert

meta import Lean
meta import ProofLib.Core.V4.L2.Raise
meta import VerifiedLibraries.MallocngX86.Generated.X86.LibcReallocCert

import ProofLib.X86.ABI.Contract
import ProofLib.X86.Lowering.Cert
import ProofLib.X86.Program.Tiers
import ProofLib.X86.Sep.Tactics
import ProofLib.Core.V4.Tactics.ErasedStep
import VerifiedLibraries.Mallocng.Proofs.Pure.FreePure
import VerifiedLibraries.MallocngX86.Proofs.Spec
import VerifiedLibraries.MallocngX86.Proofs.Deps
import VerifiedLibraries.MallocngX86.Proofs.MallocImplEnframe
import VerifiedLibraries.MallocngX86.Proofs.FreeImplDefs
import VerifiedLibraries.MallocngX86.Proofs.HeapOps
import VerifiedLibraries.MallocngX86.Proofs.Leaves
import VerifiedLibraries.MallocngX86.Proofs.V5Helpers

/-!
# Entry `get_meta` / `get_nominal_size` / `size_to_class` V5 WP Proofs (`ReallocEntryWp`)

Proves `realloc_size_to_class_b67_wp`, `realloc_nominal_b53_wp`, and `realloc_get_meta_b0_wp`
(`B0..B28`, `B49..B71`) in parallel with `ReallocMremapWp`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MallocngX86.Realloc

open _root_.X86 (X86_USER_VA_LIMIT)
open _root_.X86.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open AtomSep (Dfrac VaGranularity)
open ProofLib.V4 ProofLib.V4.L1 ProofLib.Core.V5 ProofLib.X86.V4 ProofLib.X86.ABI
open ProofLib.X86.Program ProofLib.X86.Lowering
open VerifiedLibraries.Mallocng
open VerifiedLibraries.MallocngX86
open VerifiedLibraries.MallocngX86.Generated.X86.LibcReallocCert
open scoped X86.SepNotation

private theorem reallocL1_blocks_eq :
    libc_reallocL1Fn.blocks =
      libc_reallocL1Blocks_0 ++ (libc_reallocL1Blocks_1 ++ libc_reallocL1Blocks_2) := rfl

private theorem reallocL1_getElem?_of_s0 (bid : Nat) (hk : bid < 32) {b : V4Block}
    (h : libc_reallocL1Blocks_0[bid]? = some b) :
    libc_reallocL1Fn.blocks[bid]? = some b := by
  have h0 : libc_reallocL1Blocks_0.length = 32 := by decide +kernel
  rw [reallocL1_blocks_eq, List.getElem?_append_left (by omega)]
  exact h

private theorem reallocL1_getElem?_of_s1 (bid : Nat) (hlo : 32 ≤ bid) (hhi : bid < 64) {b : V4Block}
    (h : libc_reallocL1Blocks_1[bid - 32]? = some b) :
    libc_reallocL1Fn.blocks[bid]? = some b := by
  have h0 : libc_reallocL1Blocks_0.length = 32 := by decide +kernel
  have h1 : libc_reallocL1Blocks_1.length = 32 := by decide +kernel
  rw [reallocL1_blocks_eq, List.getElem?_append_right (by omega), h0,
      List.getElem?_append_left (by omega)]
  exact h

private theorem reallocL1_getElem?_of_s2 (bid : Nat) (hlo : 64 ≤ bid) {b : V4Block}
    (h : libc_reallocL1Blocks_2[bid - 64]? = some b) :
    libc_reallocL1Fn.blocks[bid]? = some b := by
  have h0 : libc_reallocL1Blocks_0.length = 32 := by decide +kernel
  have h1 : libc_reallocL1Blocks_1.length = 32 := by decide +kernel
  rw [reallocL1_blocks_eq, List.getElem?_append_right (by omega), h0,
      List.getElem?_append_right (by omega), h1,
      show bid - 32 - 32 = bid - 64 by omega]
  exact h

private theorem realloc_raiseBlock_getElem? (bid : Nat) {b0 bOut : V4Block}
    (hRo : libc_reallocL2Hints.rodata = [] ∨ L2.fnHasSyscall libc_reallocL1Fn = false)
    (hGet : libc_reallocL1Fn.blocks[bid]? = some b0)
    (hRaise : L2.raiseBlock .erased libc_reallocL2Hints b0 = bOut) :
    (L2.raiseFn .erased libc_reallocL1Fn libc_reallocL2Hints).blocks[bid]? = some bOut :=
  L2.raiseFn_blocks_getElem?_eq_of_raiseBlock .erased libc_reallocL1Fn libc_reallocL2Hints
    bid hRo hGet hRaise

section ReallocEnterTactic
open Lean Meta Elab Tactic

private meta def qList (ty : Expr) (xs : List Expr) : Expr :=
  xs.foldr (fun x acc => mkApp3 (mkConst ``List.cons [0]) ty x acc) (mkApp (mkConst ``List.nil [0]) ty)

private meta def qNatList (xs : List Nat) : Expr :=
  qList (mkConst ``Nat) (xs.map mkNatLit)

private meta def qBool (b : Bool) : Expr :=
  if b then mkConst ``Bool.true else mkConst ``Bool.false

private meta def qBoolList (xs : List Bool) : Expr :=
  qList (mkConst ``Bool) (xs.map qBool)

private meta def qInt (i : Int) : Expr :=
  if i ≥ 0 then mkApp (mkConst ``Int.ofNat) (mkNatLit i.toNat)
  else mkApp (mkConst ``Int.negSucc) (mkNatLit ((-i - 1).toNat))

private meta def qW : W → Expr
  | .w8 => mkConst ``W.w8 | .w16 => mkConst ``W.w16
  | .w32 => mkConst ``W.w32 | .w64 => mkConst ``W.w64

private meta def qMemW : MemW → Expr
  | .w8 => mkConst ``MemW.w8 | .w16 => mkConst ``MemW.w16
  | .w32 => mkConst ``MemW.w32 | .w64 => mkConst ``MemW.w64 | .w128 => mkConst ``MemW.w128

private meta def qTy : Ty → Expr
  | .int w => mkApp (mkConst ``Ty.int) (qW w)
  | .v128 => mkConst ``Ty.v128
  | .bool => mkConst ``Ty.bool

private meta def qBinOp : BinOp → Expr
  | .add => mkConst ``BinOp.add | .sub => mkConst ``BinOp.sub
  | .mul => mkConst ``BinOp.mul | .mulhU => mkConst ``BinOp.mulhU
  | .mulhS => mkConst ``BinOp.mulhS | .udiv => mkConst ``BinOp.udiv
  | .sdiv => mkConst ``BinOp.sdiv | .urem => mkConst ``BinOp.urem
  | .srem => mkConst ``BinOp.srem | .and => mkConst ``BinOp.and
  | .or => mkConst ``BinOp.or | .xor => mkConst ``BinOp.xor
  | .shl => mkConst ``BinOp.shl | .lshr => mkConst ``BinOp.lshr
  | .ashr => mkConst ``BinOp.ashr | .rol => mkConst ``BinOp.rol | .ror => mkConst ``BinOp.ror

private meta def qUnOp : UnOp → Expr
  | .neg => mkConst ``UnOp.neg | .not => mkConst ``UnOp.not
  | .clz => mkConst ``UnOp.clz | .ctz => mkConst ``UnOp.ctz
  | .popcnt => mkConst ``UnOp.popcnt | .bswap => mkConst ``UnOp.bswap | .rbit => mkConst ``UnOp.rbit

private meta def qCmpPred : CmpPred → Expr
  | .eq => mkConst ``CmpPred.eq | .ne => mkConst ``CmpPred.ne
  | .ult => mkConst ``CmpPred.ult | .ule => mkConst ``CmpPred.ule
  | .ugt => mkConst ``CmpPred.ugt | .uge => mkConst ``CmpPred.uge
  | .slt => mkConst ``CmpPred.slt | .sle => mkConst ``CmpPred.sle
  | .sgt => mkConst ``CmpPred.sgt | .sge => mkConst ``CmpPred.sge

private meta def qOvfPred : OvfPred → Expr
  | .addU => mkConst ``OvfPred.addU | .addS => mkConst ``OvfPred.addS
  | .subU => mkConst ``OvfPred.subU | .subS => mkConst ``OvfPred.subS
  | .mulU => mkConst ``OvfPred.mulU | .mulS => mkConst ``OvfPred.mulS | .negS => mkConst ``OvfPred.negS

private meta def qAtomOrd : AtomOrd → Expr
  | .relaxed => mkConst ``AtomOrd.relaxed | .acquire => mkConst ``AtomOrd.acquire
  | .release => mkConst ``AtomOrd.release | .acqRel => mkConst ``AtomOrd.acqRel | .seqCst => mkConst ``AtomOrd.seqCst

private meta def qRmwOp : RmwOp → Expr
  | .xchg => mkConst ``RmwOp.xchg | .add => mkConst ``RmwOp.add
  | .sub => mkConst ``RmwOp.sub | .and => mkConst ``RmwOp.and
  | .or => mkConst ``RmwOp.or | .xor => mkConst ``RmwOp.xor
  | .umax => mkConst ``RmwOp.umax | .umin => mkConst ``RmwOp.umin
  | .smax => mkConst ``RmwOp.smax | .smin => mkConst ``RmwOp.smin

private meta def qCorePureOp : CorePureOp → Expr
  | .const w v => mkApp2 (mkConst ``CorePureOp.const) (qW w)
      (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit w.bits) (mkNatLit v.toNat))
  | .const128 v => mkApp (mkConst ``CorePureOp.const128)
      (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 128) (mkNatLit v.toNat))
  | .constBool b => mkApp (mkConst ``CorePureOp.constBool) (qBool b)
  | .symAddr sym off => mkApp2 (mkConst ``CorePureOp.symAddr) (mkNatLit sym) (qInt off)
  | .allocaAddr slot off => mkApp2 (mkConst ``CorePureOp.allocaAddr) (mkNatLit slot) (qInt off)
  | .tlsBase => mkConst ``CorePureOp.tlsBase
  | .bin op w => mkApp2 (mkConst ``CorePureOp.bin) (qBinOp op) (qW w)
  | .un op w => mkApp2 (mkConst ``CorePureOp.un) (qUnOp op) (qW w)
  | .adc w => mkApp (mkConst ``CorePureOp.adc) (qW w)
  | .adcCarry w => mkApp (mkConst ``CorePureOp.adcCarry) (qW w)
  | .adcOvf w => mkApp (mkConst ``CorePureOp.adcOvf) (qW w)
  | .sbb w => mkApp (mkConst ``CorePureOp.sbb) (qW w)
  | .sbbBorrow w => mkApp (mkConst ``CorePureOp.sbbBorrow) (qW w)
  | .sbbOvf w => mkApp (mkConst ``CorePureOp.sbbOvf) (qW w)
  | .cmp p w => mkApp2 (mkConst ``CorePureOp.cmp) (qCmpPred p) (qW w)
  | .ovf p w => mkApp2 (mkConst ``CorePureOp.ovf) (qOvfPred p) (qW w)
  | .zext s d => mkApp2 (mkConst ``CorePureOp.zext) (qW s) (qW d)
  | .sext s d => mkApp2 (mkConst ``CorePureOp.sext) (qW s) (qW d)
  | .trunc s d => mkApp2 (mkConst ``CorePureOp.trunc) (qW s) (qW d)
  | .insertBits w lo wd => mkApp3 (mkConst ``CorePureOp.insertBits) (qW w) (mkNatLit lo) (mkNatLit wd)
  | .insertLane128 lo wd => mkApp2 (mkConst ``CorePureOp.insertLane128) (mkNatLit lo) (mkNatLit wd)
  | .parity8 => mkConst ``CorePureOp.parity8
  | .select ty => mkApp (mkConst ``CorePureOp.select) (qTy ty)
  | .boolNot => mkConst ``CorePureOp.boolNot
  | .boolAnd => mkConst ``CorePureOp.boolAnd
  | .boolOr => mkConst ``CorePureOp.boolOr
  | .boolXor => mkConst ``CorePureOp.boolXor

private meta def qOp : Op → Expr
  | .pure pop args => mkApp2 (mkConst ``Op.pure) (qCorePureOp pop) (qNatList args)
  | .undef ty => mkApp (mkConst ``Op.undef) (qTy ty)
  | .assert c => mkApp (mkConst ``Op.assert) (mkNatLit c)
  | .load w a => mkApp2 (mkConst ``Op.load) (qMemW w) (mkNatLit a)
  | .store w a v => mkApp3 (mkConst ``Op.store) (qMemW w) (mkNatLit a) (mkNatLit v)
  | .loadAtm w o a => mkApp3 (mkConst ``Op.loadAtm) (qMemW w) (qAtomOrd o) (mkNatLit a)
  | .storeAtm w o a v => mkApp4 (mkConst ``Op.storeAtm) (qMemW w) (qAtomOrd o) (mkNatLit a) (mkNatLit v)
  | .rmwAtm op w o a v => mkApp5 (mkConst ``Op.rmwAtm) (qRmwOp op) (qMemW w) (qAtomOrd o) (mkNatLit a) (mkNatLit v)
  | .casAtm w os of a e d => mkAppN (mkConst ``Op.casAtm)
      #[qMemW w, qAtomOrd os, qAtomOrd of, mkNatLit a, mkNatLit e, mkNatLit d]
  | .loadExcl w o a => mkApp3 (mkConst ``Op.loadExcl) (qMemW w) (qAtomOrd o) (mkNatLit a)
  | .storeExcl w o a v => mkApp4 (mkConst ``Op.storeExcl) (qMemW w) (qAtomOrd o) (mkNatLit a) (mkNatLit v)
  | .call s cc args => mkApp3 (mkConst ``Op.call) (mkNatLit s) (mkNatLit cc) (qNatList args)
  | .callInd t cc args => mkApp3 (mkConst ``Op.callInd) (mkNatLit t) (mkNatLit cc) (qNatList args)
  | .syscall nr args => mkApp2 (mkConst ``Op.syscall) (mkNatLit nr) (qNatList args)
  | .isaRaw id args => mkApp2 (mkConst ``Op.isaRaw) (mkNatLit id) (qNatList args)

private meta def qOpList (ops : List Op) : Expr :=
  qList (mkConst ``Op) (ops.map qOp)

private meta def qTargetPair (p : BlockId × List VarId) : Expr :=
  mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``Nat) (mkApp (mkConst ``List [0]) (mkConst ``Nat))
    (mkNatLit p.1) (qNatList p.2)

private meta def qTerm : ProofLib.V4.Term → Expr
  | .br t args => mkApp2 (mkConst ``ProofLib.V4.Term.br) (mkNatLit t) (qNatList args)
  | .condBr c tb ta eb ea => mkApp5 (mkConst ``ProofLib.V4.Term.condBr)
      (mkNatLit c) (mkNatLit tb) (qNatList ta) (mkNatLit eb) (qNatList ea)
  | .switch s arms defTgt =>
      let pairTy := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Nat) (mkApp (mkConst ``List [0]) (mkConst ``Nat))
      let defE := match defTgt with
        | none => mkApp (mkConst ``Option.none [0]) pairTy
        | some p => mkApp2 (mkConst ``Option.some [0]) pairTy (qTargetPair p)
      mkApp3 (mkConst ``ProofLib.V4.Term.switch) (mkNatLit s) (qList pairTy (arms.map qTargetPair)) defE
  | .ret vs => mkApp (mkConst ``ProofLib.V4.Term.ret) (qNatList vs)
  | .tailCall s cc args => mkApp3 (mkConst ``ProofLib.V4.Term.tailCall) (mkNatLit s) (mkNatLit cc) (qNatList args)
  | .tailCallInd t cc args => mkApp3 (mkConst ``ProofLib.V4.Term.tailCallInd) (mkNatLit t) (mkNatLit cc) (qNatList args)
  | .unreachable => mkConst ``ProofLib.V4.Term.unreachable

private meta def qV4Block (b : V4Block) : Expr :=
  mkApp3 (mkConst ``V4Block.mk) (qList (mkConst ``Ty) (b.params.map qTy)) (qOpList b.ops) (qTerm b.term)

private meta def qL2PassKind : L2.L2PassKind → Expr
  | .explodedFlagCmpFusion => mkConst ``L2.L2PassKind.explodedFlagCmpFusion
  | .partialRegInsertFold => mkConst ``L2.L2PassKind.partialRegInsertFold
  | .rodataConstFold => mkConst ``L2.L2PassKind.rodataConstFold
  | .algebraicSimplify => mkConst ``L2.L2PassKind.algebraicSimplify
  | .storeCoalesce => mkConst ``L2.L2PassKind.storeCoalesce
  | .deadCodeElim => mkConst ``L2.L2PassKind.deadCodeElim

private meta def mkRefl (ty e : Expr) : Expr :=
  mkApp2 (mkConst ``Eq.refl [1]) ty e

private meta def buildReallocStoreCoalesceStep (b : V4Block) (bE : Expr) : MetaM (V4Block × Expr × Expr × Bool) := do
  let natTy := mkConst ``Nat
  let boolTy := mkConst ``Bool
  let listOpTy := mkApp (mkConst ``List [0]) (mkConst ``Op)
  let termTy := mkConst ``ProofLib.V4.Term
  let c0 := L2.countStores b.ops
  if c0 == 0 then
    return (b, bE, mkApp2 (mkConst ``L2.storeCoalesceBlockStep_of_countStores_zero) bE (mkRefl natTy (mkNatLit 0)), false)
  let ops1 := L2.hoistPurePastStoresAux b.ops []
  let ops1E := qOpList ops1
  let hHoist := mkRefl listOpTy ops1E
  let (ops', term') := L2.storeCoalesceOps [] ops1 b.term
  let ops'E := qOpList ops'; let term'E := qTerm term'
  let pairTy := mkApp2 (mkConst ``Prod [0, 0]) listOpTy termTy
  let hCoal := mkRefl pairTy (mkApp4 (mkConst ``Prod.mk [0, 0]) listOpTy termTy ops'E term'E)
  let c' := L2.countStores ops'
  let c0E := mkNatLit c0; let c'E := mkNatLit c'
  let hC0 := mkRefl natTy c0E; let hC' := mkRefl natTy c'E
  if c' < c0 then
    let b' : V4Block := { b with ops := ops', term := term' }
    let b'E := mkApp3 (mkConst ``V4Block.mk) (qList (mkConst ``Ty) (b.params.map qTy)) ops'E term'E
    return (b', b'E, mkAppN (mkConst ``L2.storeCoalesceBlockStep_eq_changed)
      #[bE, ops1E, ops'E, term'E, c0E, c'E, hHoist, hCoal, hC0, hC', mkRefl boolTy (mkConst ``Bool.true)], true)
  else
    return (b, bE, mkAppN (mkConst ``L2.storeCoalesceBlockStep_eq_unchanged)
      #[bE, ops1E, ops'E, term'E, c0E, c'E, hHoist, hCoal, hC0, hC', mkRefl boolTy (mkConst ``Bool.false)], false)

private meta def buildReallocPassStep (p : L2.L2PassKind) (b : V4Block) (bE : Expr) : MetaM (V4Block × Expr × Expr) := do
  let lmE := mkConst ``LeakModel.erased
  let hintsE := mkConst ``libc_reallocL2Hints
  let hints := libc_reallocL2Hints
  let blkTy := mkConst ``V4Block
  let boolTy := mkConst ``Bool
  let natTy := mkConst ``Nat
  match p with
  | .rodataConstFold =>
      if hints.rodata.isEmpty then
        let roTy := mkApp (mkConst ``List [0]) (mkConst ``L2.RodataEntry)
        return (b, bE, mkApp4 (mkConst ``L2.runL2PassBlock_rodata_empty) lmE hintsE bE
          (mkRefl roTy (mkApp (mkConst ``List.nil [0]) (mkConst ``L2.RodataEntry))))
      let b' := L2.runL2PassBlock .erased hints p b
      let b'E := qV4Block b'
      return (b', b'E, mkRefl blkTy b'E)
  | .explodedFlagCmpFusion =>
      if !L2.blockCanTriggerExplodedFlags .erased b then
        return (b, bE, mkApp4 (mkConst ``L2.runL2PassBlock_explodedFlags_noop)
          lmE hintsE bE (mkRefl boolTy (mkConst ``Bool.false)))
      let b' := L2.runL2PassBlock .erased hints p b
      let b'E := qV4Block b'
      return (b', b'E, mkRefl blkTy b'E)
  | .partialRegInsertFold =>
      if !L2.blockCanTriggerPartialReg b then
        return (b, bE, mkApp4 (mkConst ``L2.runL2PassBlock_partialReg_noop)
          lmE hintsE bE (mkRefl boolTy (mkConst ``Bool.false)))
      let b' := L2.runL2PassBlock .erased hints p b
      let b'E := qV4Block b'
      return (b', b'E, mkRefl blkTy b'E)
  | .algebraicSimplify =>
      let b' := L2.runL2PassBlock .erased hints p b
      let b'E := qV4Block b'
      return (b', b'E, mkRefl blkTy b'E)
  | .storeCoalesce =>
      let hEn := mkRefl boolTy (mkConst ``Bool.true)
      if L2.countStores b.ops == 0 then
        return (b, bE, mkApp4 (mkConst ``L2.runL2PassBlock_storeCoalesce_erased_of_countStores_zero)
          hintsE bE hEn (mkRefl natTy (mkNatLit 0)))
      let (b1, b1E, h1, ch1) ← buildReallocStoreCoalesceStep b bE
      if !ch1 then
        return (b, bE, mkApp5 (mkConst ``L2.runL2PassBlock_storeCoalesce_erased_eq) hintsE bE bE hEn
          (mkApp2 (mkConst ``L2.storeCoalesceBlock_of_step_eq_self) bE h1))
      let (b2, b2E, h2, ch2) ← buildReallocStoreCoalesceStep b1 b1E
      let (_b3, b3E, h3, b4, b4E, h4) ←
        if !ch2 then pure (b1, b1E, h2, b1, b1E, h2)
        else
          let (b3', b3'E, h3', ch3) ← buildReallocStoreCoalesceStep b2 b2E
          if !ch3 then pure (b2, b2E, h3', b2, b2E, h3')
          else
            let (b4', b4'E, h4', _) ← buildReallocStoreCoalesceStep b3' b3'E
            pure (b3', b3'E, h3', b4', b4'E, h4')
      let hAll := mkAppN (mkConst ``L2.storeCoalesceBlock_eq) #[bE, b1E, b2E, b3E, b4E, h1, h2, h3, h4]
      return (b4, b4E, mkApp5 (mkConst ``L2.runL2PassBlock_storeCoalesce_erased_eq) hintsE bE b4E hEn hAll)
  | .deadCodeElim =>
      let rawTable := L2.rawTableLookup hints.rawTable
      let rawTableE := mkApp (mkConst ``L2.rawTableLookup) (mkApp (mkConst ``L2.L2Hints.rawTable) hintsE)
      let plan := L2.computeDcePlan .erased rawTable b
      let listBoolTy := mkApp (mkConst ``List [0]) boolTy
      let planE := qBoolList plan
      let hPlan := mkRefl listBoolTy planE
      if plan.all id then
        let hDce := mkAppN (mkConst ``L2.dceBlock_of_plan_all_true)
          #[lmE, rawTableE, bE, planE, hPlan, mkRefl boolTy (mkConst ``Bool.true), mkRefl natTy (mkNatLit plan.length)]
        return (b, bE, mkApp5 (mkConst ``L2.runL2PassBlock_dce_eq) lmE hintsE bE bE hDce)
      match L2.applyDceOps .erased rawTable [] plan b.ops with
      | some (ops', maskEnd) =>
          match L2.termRemapVarsM (L2.remapVar maskEnd) b.term with
          | some term' =>
              let ops'E := qOpList ops'; let maskEndE := qBoolList maskEnd; let term'E := qTerm term'
              let listOpTy := mkApp (mkConst ``List [0]) (mkConst ``Op)
              let pairTy := mkApp2 (mkConst ``Prod [0, 0]) listOpTy listBoolTy
              let hOps := mkRefl (mkApp (mkConst ``Option [0]) pairTy)
                (mkApp2 (mkConst ``Option.some [0]) pairTy
                  (mkApp4 (mkConst ``Prod.mk [0, 0]) listOpTy listBoolTy ops'E maskEndE))
              let hTerm := mkRefl (mkApp (mkConst ``Option [0]) (mkConst ``ProofLib.V4.Term))
                (mkApp2 (mkConst ``Option.some [0]) (mkConst ``ProofLib.V4.Term) term'E)
              let bOut : V4Block := { b with ops := ops', term := term' }
              let bOutE := mkApp3 (mkConst ``V4Block.mk) (qList (mkConst ``Ty) (b.params.map qTy)) ops'E term'E
              let hDce := mkAppN (mkConst ``L2.dceBlock_eq)
                #[lmE, rawTableE, bE, planE, maskEndE, ops'E, term'E, hPlan, hOps, hTerm]
              return (bOut, bOutE, mkApp5 (mkConst ``L2.runL2PassBlock_dce_eq) lmE hintsE bE bOutE hDce)
          | none =>
              let bOut := L2.runL2PassBlock .erased hints p b; let bOutE := qV4Block bOut
              return (bOut, bOutE, mkRefl blkTy bOutE)
      | none =>
          let bOut := L2.runL2PassBlock .erased hints p b; let bOutE := qV4Block bOut
          return (bOut, bOutE, mkRefl blkTy bOutE)

private meta def mkNatLtProof (a b : Nat) : Expr :=
  mkApp3 (mkConst ``of_decide_eq_true)
    (mkApp4 (mkConst ``LT.lt [0]) (mkConst ``Nat) (mkConst ``instLTNat) (mkNatLit a) (mkNatLit b))
    (mkApp2 (mkConst ``Nat.decLt) (mkNatLit a) (mkNatLit b))
    (mkRefl (mkConst ``Bool) (mkConst ``Bool.true))

private meta def mkNatLeProof (a b : Nat) : Expr :=
  mkApp3 (mkConst ``of_decide_eq_true)
    (mkApp4 (mkConst ``LE.le [0]) (mkConst ``Nat) (mkConst ``instLENat) (mkNatLit a) (mkNatLit b))
    (mkApp2 (mkConst ``Nat.decLe) (mkNatLit a) (mkNatLit b))
    (mkRefl (mkConst ``Bool) (mkConst ``Bool.true))

private meta def getOrBuildReallocBlk (bid : Nat) : MetaM (Expr × Expr) := do
  let b0Opt :=
    if bid < 32 then libc_reallocL1Blocks_0[bid]?
    else if bid < 64 then libc_reallocL1Blocks_1[bid - 32]?
    else libc_reallocL1Blocks_2[bid - 64]?
  let some b0 := b0Opt
    | throwError "realloc_enter: block {bid} out of range"
  let b0E := qV4Block b0
  let optBlkTy := mkApp (mkConst ``Option [0]) (mkConst ``V4Block)
  let someB0E := mkApp2 (mkConst ``Option.some [0]) (mkConst ``V4Block) b0E
  let hShardRefl := mkRefl optBlkTy someB0E
  let hGet : Expr :=
    if bid < 32 then
      mkApp4 (mkConst ``reallocL1_getElem?_of_s0) (mkNatLit bid) (mkNatLtProof bid 32) b0E hShardRefl
    else if bid < 64 then
      mkApp5 (mkConst ``reallocL1_getElem?_of_s1) (mkNatLit bid) (mkNatLeProof 32 bid) (mkNatLtProof bid 64) b0E hShardRefl
    else
      mkApp4 (mkConst ``reallocL1_getElem?_of_s2) (mkNatLit bid) (mkNatLeProof 64 bid) b0E hShardRefl
  let lmE := mkConst ``LeakModel.erased
  let hintsE := mkConst ``libc_reallocL2Hints
  let fn1E := mkConst ``libc_reallocL1Fn
  let roTy := mkApp (mkConst ``List [0]) (mkConst ``L2.RodataEntry)
  let nilRo := mkApp (mkConst ``List.nil [0]) (mkConst ``L2.RodataEntry)
  let roProp := mkApp3 (mkConst ``Eq [1]) roTy (mkApp (mkConst ``L2.L2Hints.rodata) hintsE) nilRo
  let noSysProp := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) (mkApp (mkConst ``L2.fnHasSyscall) fn1E) (mkConst ``Bool.false)
  let hRo :=
    if libc_reallocL2Hints.rodata.isEmpty then
      mkApp3 (mkConst ``Or.inl) roProp noSysProp (mkRefl roTy nilRo)
    else
      mkApp3 (mkConst ``Or.inr) roProp noSysProp (mkRefl (mkConst ``Bool) (mkConst ``Bool.false))
  let mut cur := b0; let mut curE := b0E
  let mut steps : Array (Expr × Expr × Expr × Expr) := #[]
  for p in libc_reallocL2Hints.passes do
    let (next, nextE, hStep) ← buildReallocPassStep p cur curE
    steps := steps.push (qL2PassKind p, curE, nextE, hStep)
    cur := next; curE := nextE
  let bOutE := curE
  let passTy := mkConst ``L2.L2PassKind
  let mut hChain := mkApp3 (mkConst ``L2.foldl_runL2PassBlock_nil) lmE hintsE bOutE
  let mut remPs := mkApp (mkConst ``List.nil [0]) passTy
  for idx in [:steps.size] do
    let (pE, bInE, bNextE, hStep) := steps[steps.size - 1 - idx]!
    hChain := mkAppN (mkConst ``L2.foldl_runL2PassBlock_cons)
      #[lmE, hintsE, pE, remPs, bInE, bNextE, bOutE, hStep, hChain]
    remPs := mkApp3 (mkConst ``List.cons [0]) passTy pE remPs
  let hRaise := mkAppN (mkConst ``L2.raiseBlock_eq)
    #[lmE, hintsE, remPs, b0E, bOutE, mkRefl (mkApp (mkConst ``List [0]) passTy) remPs, hChain]
  let hBlk := mkAppN (mkConst ``realloc_raiseBlock_getElem?) #[mkNatLit bid, b0E, bOutE, hRo, hGet, hRaise]
  let fnE := mkApp3 (mkConst ``L2.raiseFn) lmE fn1E hintsE
  let lhsLookup ← mkAppM ``GetElem?.getElem? #[mkApp (mkConst ``V4Fn.blocks) fnE, mkNatLit bid]
  let hBlkTy := mkApp3 (mkConst ``Eq [1]) optBlkTy lhsLookup (mkApp2 (mkConst ``Option.some [0]) (mkConst ``V4Block) bOutE)
  let auxName ← mkAuxDeclName `reallocBlk
  addDecl (.thmDecl { name := auxName, levelParams := [], type := hBlkTy, value := hBlk })
  return (bOutE, mkConst auxName)

private meta partial def unpackValList (e : Expr) (acc : Array Expr := #[]) : Option (Array Expr) :=
  let eC := e.consumeMData
  if eC.isAppOfArity ``List.nil 1 then some acc
  else if eC.isAppOfArity ``List.cons 3 then
    unpackValList eC.getAppArgs[2]! (acc.push eC.getAppArgs[1]!)
  else none

private meta def evalReallocEnter : TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let gType := (← instantiateMVars (← g.getType)).consumeMData
    let some (lhs, rhs0) :=
      if gType.isAppOfArity ``AtomSep.IPM.IpmLogic.Entails 4 then
        some (gType.getAppArgs[2]!, gType.getAppArgs[3]!)
      else if gType.isAppOfArity ``X86.Entails 2 then
        some (gType.getAppArgs[0]!, gType.getAppArgs[1]!)
      else none
      | throwError "realloc_enter: expected Entails goal"
    let rhs := (← whnfR rhs0.consumeMData).consumeMData
    let args := rhs.getAppArgs
    if rhs.getAppFn.constName? != some ``wpBlockTerm then
      throwError "realloc_enter: expected wpBlockTerm"
    let arch := args[1]!; let envCtx := args[3]!; let cfg := args[4]!
    let fnExpr := args[5]!; let ab := args[6]!; let post := args[7]!
    let tailPost := args[8]!; let onExit := args[9]!; let blkId := args[10]!; let blkArgs := args[11]!
    let some bid := (← whnfR blkId).nat?
      | throwError "realloc_enter: block id is not a nat literal: {blkId}"
    let (bOutE, hBlk) ← getOrBuildReallocBlk bid
    let propTy := mkConst ``X86.SepProp
    let valTy := mkConst ``Val
    let listValTy := mkApp (mkConst ``List [0]) valTy
    let logicE := mkApp2 (mkConst ``V4Arch.logic) propTy (mkConst ``x86V4Arch)
    let revArgs := match unpackValList blkArgs with
      | some elems => qList valTy elems.reverse.toList
      | none => mkApp2 (mkConst ``List.reverse [0]) valTy blkArgs
    let blkOps := bOutE.getAppArgs[1]!
    let blkTerm := bOutE.getAppArgs[2]!
    let jumpFn := mkAppN (mkConst ``wpBlockTerm)
      #[propTy, arch, mkConst ``LeakModel.erased, envCtx, cfg, fnExpr, ab, post, tailPost, onExit]
    let kExpr := Expr.lam `env' listValTy
      (mkAppN (mkConst ``wpTerm)
        #[propTy, arch, mkConst ``LeakModel.erased, envCtx, blkId, jumpFn, post, tailPost, blkTerm, Expr.bvar 0])
      .default
    let bodyWp := mkAppN (mkConst ``wpOps)
      #[propTy, arch, mkConst ``LeakModel.erased, envCtx, cfg, ab, onExit, blkOps, revArgs, kExpr]
    let mv ← mkFreshExprMVar (mkApp4 (mkConst ``AtomSep.IPM.IpmLogic.Entails) propTy logicE lhs bodyWp)
    let pf := mkAppN (mkConst ``ProofLib.V4.Tactics.wpBlockTerm_enter_erased)
      #[propTy, arch, envCtx, cfg, fnExpr, ab, post, tailPost, onExit, blkId, bOutE, blkArgs, lhs, hBlk, mv]
    g.assign pf
    replaceMainGoal [mv.mvarId!]

end ReallocEnterTactic

private theorem bv64_ofNat_shr4_sub_one (m : Nat) (h1 : 0 < m) (h2 : m * 4096 < 2 ^ 64) :
    BitVec.ofNat 64 (m * 4096) >>> 4 - 1#64 = BitVec.ofNat 64 (m * 256 - 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt h2, Nat.shiftRight_eq_div_pow]
  omega

/-- `size_to_class(newReq)` + in-place vs fallback dispatch (`B67 -> B31 | B68..B70 -> B71 -> B32 | B72`)
    for `newReq < MMAP_THRESHOLD` and `newReq ≤ availSize`. -/
public theorem realloc_size_to_class_b67_wp
    {pl : LinkPlacement} {tp ptr : BitVec 64}
    {bs bsTail : List (BitVec 8)}
    {oldReq newReq physAvail : Nat}
    {st : Pure.MallocngState} {gPos idx offUnits : Nat}
    {hgPos : gPos < st.groups.length}
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : ProofLib.X86.V4.X86CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {post : List Val → X86.SepProp}
    {v2 v3 : Val} {Pheap : X86.SepProp}
    (hInv : Pure.MallocngStateInv st)
    (hNewLtThr : newReq < Pure.MMAP_THRESHOLD)
    (hSym2 : envCtx.symAddr 2 = pl.atomAddr malloc_size_classesAtomId)
    (hSym6 : envCtx.symAddr 6 = pl.atomAddr debruijn32_3475AtomId)
    (hInPlace : (st.groups[gPos]'hgPos).sc < 48 →
      let g := st.groups[gPos]'hgPos
      let availSize := (g.stride - Pure.IB) - Pure.UNIT * offUnits
      (X86.ptsTo ptr .full bs ∗
       X86.ptsTo (ptr + BitVec.ofNat 64 bs.length) .full bsTail ∗
       Pheap ∗
       AllocatorExtraInv physAvail st ∗
       ErrnoOwn tp) ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg libc_reallocCert.l2Fn ab post post onExit 32
          [.int .w64 (g.slotEndAddr idx), .int .w64 ptr, .int .w64 (BitVec.ofNat 64 availSize),
           .int .w64 (BitVec.ofNat 64 newReq)])
    (hFb : ∀ (v0' v1' v3' v4' v5' : Val),
      (X86.ptsTo ptr .full bs ∗
       X86.ptsTo (ptr + BitVec.ofNat 64 bs.length) .full bsTail ∗
       Pheap ∗
       AllocatorExtraInv physAvail st ∗
       ErrnoOwn tp) ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg libc_reallocCert.l2Fn ab post post onExit 72
          [v0', v1', .int .w64 ptr, v3', v4', v5', .int .w64 (BitVec.ofNat 64 newReq),
           .int .w64 (ptr + BitVec.ofNat 64 oldReq)]) :
    let g := st.groups[gPos]'hgPos
    let availSize := (g.stride - Pure.IB) - Pure.UNIT * offUnits
    (RODataAtomLoaded malloc_size_classesAtom pl ∗
     RODataAtomLoaded debruijn32_3475Atom pl ∗
     X86.ptsTo ptr .full bs ∗
     X86.ptsTo (ptr + BitVec.ofNat 64 bs.length) .full bsTail ∗
     Pheap ∗
     AllocatorExtraInv physAvail st ∗
     ErrnoOwn tp) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg libc_reallocCert.l2Fn ab post post onExit 67
        [.int .w64 (g.slotEndAddr idx), .int .w64 ptr, .int .w64 (BitVec.ofNat 64 availSize),
         .int .w64 (BitVec.ofNat 64 g.sc), v3, v2, .int .w64 (BitVec.ofNat 64 newReq),
         .int .w64 (ptr + BitVec.ofNat 64 oldReq)] := by
  intro g availSize
  rw [show libc_reallocCert.l2Fn = L2.raiseFn .erased libc_reallocL1Fn libc_reallocL2Hints from rfl]
  have hgw := hInv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g (List.getElem_mem hgPos)
  have hScCases : g.sc < 48 ∨ g.sc = Pure.MMAP_SC := hgw.2.2.2.2.2.2.2.2.1
  -- Shared B71 dispatcher (`g.sc ≤ newSc` -> B32, else -> B72) for any `newSc ≤ 48`
  have hB71 : ∀ (newSc : Nat) (vq v3' v2' : Val), newSc ≤ 48 →
      (X86.ptsTo ptr .full bs ∗
       X86.ptsTo (ptr + BitVec.ofNat 64 bs.length) .full bsTail ∗
       Pheap ∗
       AllocatorExtraInv physAvail st ∗
       ErrnoOwn tp) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg libc_reallocCert.l2Fn ab post post onExit 71
        [.int .w64 (BitVec.ofNat 64 newSc), vq, .int .w64 (g.slotEndAddr idx), .int .w64 ptr,
         .int .w64 (BitVec.ofNat 64 availSize), .int .w64 (BitVec.ofNat 64 g.sc), v3', v2',
         .int .w64 (BitVec.ofNat 64 newReq), .int .w64 (ptr + BitVec.ofNat 64 oldReq)] := by
    intro newSc vq v3' v2' hNewSc48
    rw [show libc_reallocCert.l2Fn = L2.raiseFn .erased libc_reallocL1Fn libc_reallocL2Hints from rfl]
    wp_erased_steps
    wp_erased_term
    simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      ↓reduceDIte, W.bits]
    by_cases hCmp : (BitVec.zeroExtend 32 (BitVec.truncate 8 (BitVec.ofNat 64 g.sc))).sle
        (BitVec.truncate 32 (BitVec.ofNat 64 newSc)) = true
    · simp only [hCmp, ↓reduceIte]
      have hSc48 : g.sc < 48 := by
        rcases hScCases with h48 | h63
        · exact h48
        · exfalso
          have h1 : BitVec.zeroExtend 32 (BitVec.truncate 8 (BitVec.ofNat 64 g.sc)) = 63#32 := by
            rw [h63]; decide
          have h2 : BitVec.truncate 32 (BitVec.ofNat 64 newSc) = BitVec.ofNat 32 newSc := by bv_omega
          rw [h1, h2] at hCmp
          have hI : (BitVec.ofNat 32 newSc).toInt = (newSc : Int) := by
            rw [BitVec.toInt_eq_toNat_cond]; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : newSc < 2 ^ 32)]
            intro h; omega
          simp [BitVec.sle, hI] at hCmp; omega
      exact hInPlace hSc48
    · simp only [hCmp]
      exact hFb _ _ _ _ _
  -- Enter B67: compute `q = (newReq + 3) >> 4`, check `newReq + 3 ≤ 0x9f`
  have hNewLtThr' : newReq < 131052 := hNewLtThr
  have hQeq : (BitVec.ofNat 64 newReq + 3#64) >>> ((4#64).toNat % 64) = BitVec.ofNat 64 ((newReq + 3) / 16) := by
    change (BitVec.ofNat 64 newReq + 3#64) >>> 4 = _
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : newReq < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : newReq + 3 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : (newReq + 3) / 16 < 2 ^ 64),
        Nat.shiftRight_eq_div_pow]
  wp_erased_steps
  wp_erased_term
  simp only [Bool.false_eq_true, ↓reduceIte, evalCorePureOp, evalBinOp, Val.asInt, W.bits,
    argAt, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte,
    show (4#8).toNat = 4 from rfl, hQeq]
  by_cases hSmall : newReq + 3 ≤ 159
  · have hUle : (BitVec.ofNat 64 newReq + 3#64).ule 0x9f#64 = true := by
      simp only [BitVec.ule, BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : newReq < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : newReq + 3 < 2 ^ 64)]
      exact decide_eq_true (by omega)
    simp only [hUle, ↓reduceIte]
    -- B31: `newSc = (newReq + 3) / 16 + 1 ≤ 10 < 48` -> B71
    wp_erased_steps
    wp_erased_term
    have hZextSmall : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 ((newReq + 3) / 16) + 1#64)) =
        BitVec.ofNat 64 ((newReq + 3) / 16 + 1) := by bv_omega
    simp only [
      
      hZextSmall]
    refine X86.Entails.trans (X86.sepConj_elim_right _ _)
      (X86.Entails.trans (X86.sepConj_elim_right _ _) (hB71 ((newReq + 3) / 16 + 1) _ v3 v2 (by omega)))
  · have hUle : (BitVec.ofNat 64 newReq + 3#64).ule 0x9f#64 = false := by
      simp only [BitVec.ule, BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : newReq < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : newReq + 3 < 2 ^ 64)]
      exact decide_eq_false (by omega)
    simp only [hUle, Bool.false_eq_true, ↓reduceIte]
    -- B68: `9 < q < 8191`, compute `k` from `debruijn32` (`3 ≤ k ≤ 12`), load `size_classes[(k-1)*4+1]`
    let q := (newReq + 3) / 16
    have hqLo : 9 < q := by dsimp only [q]; omega
    have hqHi : q < 8191 := by dsimp only [q]; omega
    have hBounds := Pure.sizeToClassFromQ_large_bounds hqLo hqHi
    let w1 : BitVec 32 := BitVec.ofNat 32 (q + 1)
    let dbIdx := Pure.sizeClassDebruijnIdx w1
    let kb : BitVec 8 := Pure.debruijn32Bytes.getD dbIdx 0#8
    have hDbLt : dbIdx < 32 := hBounds.1
    have hKLo : 3 ≤ kb.toNat := hBounds.2.1
    have hKHi : kb.toNat ≤ 12 := hBounds.2.2.1
    have hBase3 : (kb.toNat - 1) * 4 + 3 < 48 := hBounds.2.2.2.1
    have hAdd1 : BitVec.ofNat 64 ((newReq + 3) / 16) + 1#64 = BitVec.ofNat 64 (q + 1) := by
      dsimp only [q]; bv_omega
    have hTruncW1 : BitVec.truncate 32 (BitVec.ofNat 64 (q + 1)) = w1 := by
      dsimp only [w1]; bv_omega
    have hSmear := realloc_smear_p2_eq w1
    have hDbAddr : envCtx.symAddr 6 +
        BitVec.zeroExtend 64 ((Pure.sizeClassBitSmearP2 w1 * 0x076be629#32) >>> 27) =
        pl.atomAddr debruijn32_3475AtomId + BitVec.ofNat 64 dbIdx := by
      rw [hSym6]; congr 1
      dsimp only [dbIdx, Pure.sizeClassDebruijnIdx]
      have h32 : ∀ x : BitVec 32, BitVec.zeroExtend 64 x = BitVec.ofNat 64 x.toNat := fun x => by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 64)]
      exact h32 _
    -- Pull `debruijn32[dbIdx]` from persistent `RODataAtomLoaded debruijn32_3475Atom pl`
    run_tac evalReallocEnter
    repeat wp_erased_pure1
    have hDupDb : RODataAtomLoaded debruijn32_3475Atom pl ⊢
        X86.ptsTo (pl.atomAddr debruijn32_3475AtomId + BitVec.ofNat 64 dbIdx) .discarded [kb] ∗
        RODataAtomLoaded debruijn32_3475Atom pl :=
      X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup _)) (X86.sepConj_mono_left _ (rodata_debruijn32_3475_u8 pl hDbLt))
    refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ hDupDb)) ?_
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (pl.atomAddr debruijn32_3475AtomId + BitVec.ofNat 64 dbIdx) .discarded [kb] ∗
           (RODataAtomLoaded malloc_size_classesAtom pl ∗
            X86.ptsTo ptr .full bs ∗
            X86.ptsTo (ptr + BitVec.ofNat 64 bs.length) .full bsTail ∗
            Pheap ∗
            AllocatorExtraInv physAvail st ∗
            ErrnoOwn tp ∗
            RODataAtomLoaded debruijn32_3475Atom pl))) ?_
    refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w8)
      (a := pl.atomAddr debruijn32_3475AtomId + BitVec.ofNat 64 dbIdx) (dq := .discarded) (bs := [kb])
      ?_ (by simp [MemW.bytes]) ?_
    · simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64,
        W.bits, x86V4Arch, x86V4ArchWith,
        show BitVec.ofInt 64 (Int.ofNat 0) = 0#64 from rfl, BitVec.add_zero,
        show (1#32).toNat % 32 = 1 from rfl, show (2#32).toNat % 32 = 2 from rfl,
        show (4#32).toNat % 32 = 4 from rfl, show (8#32).toNat % 32 = 8 from rfl,
        show (27#32).toNat % 32 = 27 from rfl]
      rw [hAdd1, hTruncW1, hSmear, hDbAddr]
    simp only [ProofLib.V4.Tactics.val_decodeLE_w8]
    -- Continue B68 pure ops up to load `size_classes[(k-1)*4 + 1]`
    repeat wp_erased_pure
    have hKFacts := realloc_k_base_eq kb hKLo hKHi
    let base := (kb.toNat - 1) * 4
    have hSc1Addr : envCtx.symAddr 2 + BitVec.ofNat 64 (base + 1) <<< 1 =
        pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * (base + 1)) := by
      rw [hSym2]; congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
      dsimp only [base] at hBase3 ⊢
      rw [Nat.mod_eq_of_lt (by omega : (kb.toNat - 1) * 4 + 1 < 2 ^ 64), Nat.shiftLeft_eq]
      congr 1; omega
    have hDupSc1 : RODataAtomLoaded malloc_size_classesAtom pl ⊢
        X86.ptsTo (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * (base + 1))) .discarded
          (AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits (base + 1)))) ∗
        RODataAtomLoaded malloc_size_classesAtom pl :=
      X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup _))
        (X86.sepConj_mono_left _ (rodata_size_classes_u16 pl (by dsimp only [base]; omega)))
    refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ hDupSc1)) ?_
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * (base + 1))) .discarded
             (AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits (base + 1)))) ∗
           (RODataAtomLoaded malloc_size_classesAtom pl ∗
            X86.ptsTo ptr .full bs ∗
            X86.ptsTo (ptr + BitVec.ofNat 64 bs.length) .full bsTail ∗
            Pheap ∗
            AllocatorExtraInv physAvail st ∗
            ErrnoOwn tp ∗
            X86.ptsTo (pl.atomAddr debruijn32_3475AtomId + BitVec.ofNat 64 dbIdx) .discarded [kb] ∗
            RODataAtomLoaded debruijn32_3475Atom pl))) ?_
    refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w16)
      (a := pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * (base + 1))) (dq := .discarded)
      (bs := AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits (base + 1))))
      ?_ (by simp [MemW.bytes, AsmCore.leBytes16]) ?_
    · simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64,
        W.bits, x86V4Arch, x86V4ArchWith,
        show BitVec.ofInt 64 (Int.ofNat 0) = 0#64 from rfl, BitVec.add_zero]
      rw [hKFacts.1, hKFacts.2.1, hKFacts.2.2.1]
      exact hSc1Addr
    simp only [ProofLib.V4.Tactics.val_decodeLE_w16]
    wp_erased_steps
    simp only [hAdd1, hKFacts.1, hKFacts.2.1]
    -- Shared B70 helper for `cur ∈ {base, base + 2}` (`cur + 1 < 48`)
    have hB70 : ∀ (cur : Nat), cur + 1 < 48 →
        (RODataAtomLoaded malloc_size_classesAtom pl ∗
         X86.ptsTo ptr .full bs ∗
         X86.ptsTo (ptr + BitVec.ofNat 64 bs.length) .full bsTail ∗
         Pheap ∗
         AllocatorExtraInv physAvail st ∗
         ErrnoOwn tp) ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg
          (L2.raiseFn .erased libc_reallocL1Fn libc_reallocL2Hints) ab post post onExit 70
          [.int .w64 (BitVec.ofNat 64 (cur + 1)), .int .w64 (BitVec.ofNat 64 (q + 1)),
           .int .w64 (g.slotEndAddr idx), .int .w64 ptr, .int .w64 (BitVec.ofNat 64 availSize),
           .int .w64 (BitVec.ofNat 64 g.sc), .int .w64 (BitVec.ofNat 64 cur),
           .int .w64 (envCtx.symAddr 2), .int .w64 (BitVec.ofNat 64 newReq),
           .int .w64 (ptr + BitVec.ofNat 64 oldReq)] := by
      intro cur hCur48
      run_tac evalReallocEnter
      repeat wp_erased_pure1
      have hCurAddr : envCtx.symAddr 2 +
          BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 cur)) <<< 1 =
          pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * cur) := by
        rw [hSym2]; congr 1
        have hSe : BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 cur)) = BitVec.ofNat 64 cur := by
          have hAll : ∀ c : Fin 48, BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 c.1)) =
              BitVec.ofNat 64 c.1 := by decide
          exact hAll ⟨cur, by omega⟩
        rw [hSe]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : cur < 2 ^ 64), Nat.shiftLeft_eq]
        congr 1; omega
      have hDupScC : RODataAtomLoaded malloc_size_classesAtom pl ⊢
          X86.ptsTo (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * cur)) .discarded
            (AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits cur))) ∗
          RODataAtomLoaded malloc_size_classesAtom pl :=
        X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup _))
          (X86.sepConj_mono_left _ (rodata_size_classes_u16 pl (by omega)))
      refine X86.Entails.trans (X86.sepConj_mono_left _ hDupScC) ?_
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.ptsTo (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * cur)) .discarded
               (AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits cur))) ∗
             (X86.ptsTo ptr .full bs ∗
              X86.ptsTo (ptr + BitVec.ofNat 64 bs.length) .full bsTail ∗
              Pheap ∗
              AllocatorExtraInv physAvail st ∗
              ErrnoOwn tp ∗
              RODataAtomLoaded malloc_size_classesAtom pl))) ?_
      refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w16)
        (a := pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * cur)) (dq := .discarded)
        (bs := AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits cur)))
        ?_ (by simp [MemW.bytes, AsmCore.leBytes16]) ?_
      · simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64,
          W.bits, show (1#64).toNat % 64 = 1 from rfl]
        exact hCurAddr
      simp only [ProofLib.V4.Tactics.val_decodeLE_w16]
      repeat wp_erased_pure1
      wp_erased_term
      simp only [W.bits]
      let carry := (BitVec.zeroExtend 64 (BitVec.ofNat 16 (Pure.sizeClassUnits cur))).ult (BitVec.ofNat 64 (q + 1))
      have hAdc : BitVec.zeroExtend 64
          (evalAdc W.w32 (BitVec.truncate 32 (BitVec.ofNat 64 (cur + 1))) 0#32 carry) =
          BitVec.ofNat 64 (cur + 1 + if carry then 1 else 0) := by
        have hAll : ∀ (c : Fin 48) (b : Bool),
            BitVec.zeroExtend 64 (evalAdc W.w32 (BitVec.truncate 32 (BitVec.ofNat 64 (c.1 + 1))) 0#32 b) =
            BitVec.ofNat 64 (c.1 + 1 + if b then 1 else 0) := by decide
        exact hAll ⟨cur, by omega⟩ carry
      rw [hAdc]
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.ptsTo ptr .full bs ∗
              X86.ptsTo (ptr + BitVec.ofNat 64 bs.length) .full bsTail ∗
              Pheap ∗
              AllocatorExtraInv physAvail st ∗
              ErrnoOwn tp) ∗
             (X86.ptsTo (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * cur)) .discarded
                (AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits cur))) ∗
              RODataAtomLoaded malloc_size_classesAtom pl))) ?_
      refine X86.Entails.trans (X86.sepConj_elim_left _ _)
        (hB71 (cur + 1 + if carry then 1 else 0) _ _ _ (by cases carry <;> simp <;> omega))
    -- Split `q + 1 ≤ size_classes[base + 1]` (True -> B70 with `base`, False -> B69 -> B70 with `base + 2`)
    have hBaseZextAll : ∀ b : Fin 48,
        BitVec.zeroExtend 64 (BitVec.ofNat 32 b.1) = BitVec.ofNat 64 b.1 ∧
        BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 b.1) + 1#64)) =
          BitVec.ofNat 64 (b.1 + 1) ∧
        BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 b.1)) + 2#32) =
          BitVec.ofNat 64 (b.1 + 2) ∧
        BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 b.1) + 3#64)) =
          BitVec.ofNat 64 (b.1 + 3) := by decide
    have hBZ := hBaseZextAll ⟨base, by dsimp only [base]; omega⟩
    by_cases hCmp1 : (BitVec.ofNat 64 (q + 1)).ule
        (BitVec.zeroExtend 64 (BitVec.ofNat 16 (Pure.sizeClassUnits (base + 1)))) = true
    · simp only [hCmp1, ↓reduceIte, x86V4Arch, x86V4ArchWith,
        show BitVec.ofInt 64 (Int.ofNat 0) = 0#64 from rfl, BitVec.add_zero]
      rw [hBZ.2.1, hBZ.1]
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((RODataAtomLoaded malloc_size_classesAtom pl ∗
              X86.ptsTo ptr .full bs ∗
              X86.ptsTo (ptr + BitVec.ofNat 64 bs.length) .full bsTail ∗
              Pheap ∗
              AllocatorExtraInv physAvail st ∗
              ErrnoOwn tp) ∗
             (X86.ptsTo (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * (base + 1))) .discarded
                (AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits (base + 1)))) ∗
              X86.ptsTo (pl.atomAddr debruijn32_3475AtomId + BitVec.ofNat 64 dbIdx) .discarded [kb] ∗
              RODataAtomLoaded debruijn32_3475Atom pl))) ?_
      exact X86.Entails.trans (X86.sepConj_elim_left _ _) (hB70 base (by omega))
    · simp only [hCmp1, Bool.false_eq_true, ↓reduceIte, x86V4Arch, x86V4ArchWith,
        show BitVec.ofInt 64 (Int.ofNat 0) = 0#64 from rfl, BitVec.add_zero]
      run_tac evalReallocEnter
      repeat wp_erased_pure1
      wp_erased_term
      have hBZ1 : BitVec.zeroExtend 64 (BitVec.ofNat 32 ((kb.toNat - 1) * 4)) = BitVec.ofNat 64 base := hBZ.1
      have hBZ2 : BitVec.zeroExtend 64
          (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 ((kb.toNat - 1) * 4))) + 2#32) =
          BitVec.ofNat 64 (base + 2) := hBZ.2.2.1
      have hBZ3 : BitVec.zeroExtend 64
          (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 ((kb.toNat - 1) * 4)) + 3#64)) =
          BitVec.ofNat 64 (base + 3) := hBZ.2.2.2
      rw [hBZ2, hBZ3]
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((RODataAtomLoaded malloc_size_classesAtom pl ∗
              X86.ptsTo ptr .full bs ∗
              X86.ptsTo (ptr + BitVec.ofNat 64 bs.length) .full bsTail ∗
              Pheap ∗
              AllocatorExtraInv physAvail st ∗
              ErrnoOwn tp) ∗
             (X86.ptsTo (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * (base + 1))) .discarded
                (AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits (base + 1)))) ∗
              X86.ptsTo (pl.atomAddr debruijn32_3475AtomId + BitVec.ofNat 64 dbIdx) .discarded [kb] ∗
              RODataAtomLoaded debruijn32_3475Atom pl))) ?_
      exact X86.Entails.trans (X86.sepConj_elim_left _ _) (hB70 (base + 2) (by omega))




/-! ## 5. Entry `get_meta` / `get_stride` / `get_nominal_size` (`B0..B28`, `B49..B66`) & Top-Level Grow Theorem -/

public theorem realloc_slotEnd_add_eq (a : BitVec 64) (idx stride : Nat) :
    a + BitVec.ofNat 64 (idx * stride) + 16#64 + BitVec.ofNat 64 stride + 0xfffffffffffffffc#64 =
      a + BitVec.ofNat 64 (12 + (idx + 1) * stride) := by
  have h16 : (16#64 : BitVec 64) = BitVec.ofNat 64 16 := rfl
  rw [← add_neg4, h16, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hSum : idx * stride + 16 + stride = (12 + (idx + 1) * stride) + 4 := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  rw [← Nat.add_assoc, hSum, BitVec.ofNat_add, ← BitVec.add_assoc]
  generalize a + BitVec.ofNat 64 (12 + (idx + 1) * stride) = x
  bv_omega

public theorem realloc_slotEnd_sub_ptr_eq (a : BitVec 64) (idx stride offUnits req : Nat)
    (hFit : 16 * offUnits + req + 4 ≤ stride) :
    (a + BitVec.ofNat 64 (12 + (idx + 1) * stride)) -
      (a + BitVec.ofNat 64 (16 + idx * stride) + BitVec.ofNat 64 (16 * offUnits)) =
    BitVec.ofNat 64 (req + (stride - 4 - (16 * offUnits + req))) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hDiff : 12 + (idx + 1) * stride =
      (16 + idx * stride + 16 * offUnits) + (req + (stride - 4 - (16 * offUnits + req))) := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  rw [hDiff, BitVec.ofNat_add, ← BitVec.add_assoc]
  generalize a + BitVec.ofNat 64 (16 + idx * stride + 16 * offUnits) = x
  generalize BitVec.ofNat 64 (req + (stride - 4 - (16 * offUnits + req))) = y
  bv_omega

public theorem realloc_slotEnd_sub_rem_eq (ptr slotEnd : BitVec 64) (oldReq remSlack : Nat)
    (hSub : slotEnd - ptr = BitVec.ofNat 64 (oldReq + remSlack)) :
    slotEnd - BitVec.ofNat 64 remSlack = ptr + BitVec.ofNat 64 oldReq := by
  have h1 : slotEnd = ptr + BitVec.ofNat 64 (oldReq + remSlack) := by
    rw [← hSub]; bv_omega
  rw [h1, BitVec.ofNat_add, ← BitVec.add_assoc]
  bv_omega

public theorem realloc_load_u64_lo8 {envCtx : x86V4Arch.EnvCtx}
    {cfg : x86V4Arch.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → X86.SepProp}
    {base : BitVec 64} {dq : Dfrac} {v : BitVec 64} {F : X86.SepProp}
    (hAddr : (envGet env addrVar).as64 = base)
    (hCont : (X86.ptsTo base dq (AsmCore.leBytes64 v) ∗ F) ⊢
      wpOps x86V4Arch .erased envCtx cfg ab onExit rest (.int .w8 (v.truncate 8) :: env) k) :
    (X86.ptsTo base dq (AsmCore.leBytes64 v) ∗ F) ⊢
      wpOps x86V4Arch .erased envCtx cfg ab onExit (.load .w8 addrVar :: rest) env k := by
  have hSp : X86.ptsTo base dq (AsmCore.leBytes64 v) =
      (X86.ptsTo base dq [v.truncate 8] ∗ X86.ptsTo (base + 1#64) dq ((AsmCore.leBytes64 v).drop 1)) := by
    simpa [X86.ptsToU64, X86.ptsToU8] using ptsToU64_split_lo8 base dq v
  rw [hSp, X86.sepConj_assoc]
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w8)
    (a := base) (dq := dq) (bs := [v.truncate 8]) hAddr (by simp [MemW.bytes]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w8]
  change (X86.ptsTo base dq [v.truncate 8] ∗
    (X86.ptsTo (base + 1#64) dq ((AsmCore.leBytes64 v).drop 1) ∗ F)) ⊢ _
  rw [← X86.sepConj_assoc, ← hSp]
  exact hCont

public theorem realloc_load_u64_lo16 {envCtx : x86V4Arch.EnvCtx}
    {cfg : x86V4Arch.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → X86.SepProp}
    {base : BitVec 64} {dq : Dfrac} {v : BitVec 64} {F : X86.SepProp}
    (hAddr : (envGet env addrVar).as64 = base)
    (hCont : (X86.ptsTo base dq (AsmCore.leBytes64 v) ∗ F) ⊢
      wpOps x86V4Arch .erased envCtx cfg ab onExit rest (.int .w16 (v.truncate 16) :: env) k) :
    (X86.ptsTo base dq (AsmCore.leBytes64 v) ∗ F) ⊢
      wpOps x86V4Arch .erased envCtx cfg ab onExit (.load .w16 addrVar :: rest) env k := by
  have hSp : X86.ptsTo base dq (AsmCore.leBytes64 v) =
      (X86.ptsTo base dq (AsmCore.leBytes16 (v.truncate 16)) ∗ X86.ptsTo (base + 2#64) dq ((AsmCore.leBytes64 v).drop 2)) := by
    simpa [X86.ptsToU64, X86.ptsToU16] using ptsToU64_split_lo16 base dq v
  rw [hSp, X86.sepConj_assoc]
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w16)
    (a := base) (dq := dq) (bs := AsmCore.leBytes16 (v.truncate 16)) hAddr
    (by simp [MemW.bytes, AsmCore.leBytes16]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w16]
  change (X86.ptsTo base dq (AsmCore.leBytes16 (v.truncate 16)) ∗
    (X86.ptsTo (base + 2#64) dq ((AsmCore.leBytes64 v).drop 2) ∗ F)) ⊢ _
  rw [← X86.sepConj_assoc, ← hSp]
  exact hCont

/-- `B53 -> {B60 | B54 -> B56 -> B58 -> B60} -> B62 -> B64 -> B66 -> {B37 | B67}`:
    computes `slotStart`, `slotEnd`, `remSlack`, `availSize`, `oldEnd = ptr + oldReq`,
    verifies the end-of-payload and end-of-slot zero canaries, and dispatches to `B37`
    (`min availSize 0x1ffeb < newReq`) or `B67` (`newReq ≤ min availSize 0x1ffeb`). -/
public theorem realloc_nominal_b53_wp
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64}
    {post : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {g : Pure.GroupDesc} {ptr : BitVec 64} {idx oldReq newReq offUnits : Nat}
    {a5 : Val} {Psuf Frest : X86.SepProp}
    (hPEq : ptr = g.slotAddr idx + BitVec.ofNat 64 (Pure.UNIT * offUnits))
    (hIdx32 : idx < 32) (hLast32 : g.lastIdx < 32) (hSc64 : g.sc < 64)
    (hFit : 16 * offUnits + oldReq + 4 ≤ g.stride)
    (hStrideLt : g.stride < Pure.PURE_USER_VA_LIMIT)
    (hRemLt32 : (g.stride - Pure.IB) - (Pure.UNIT * offUnits + oldReq) < 2 ^ 32)
    (hNewLt64 : newReq < 2 ^ 64)
    (hSufGe5 : 5 ≤ (g.stride - Pure.IB) - (Pure.UNIT * offUnits + oldReq) →
      ∃ Fsuf, Psuf =
        (X86.ptsTo (g.slotEndAddr idx + 0xfffffffffffffffb#64) .full [0#8] ∗
         X86.ptsTo (g.slotEndAddr idx + 0xfffffffffffffffc#64) .full
           (AsmCore.leBytes32 (BitVec.ofNat 32 ((g.stride - Pure.IB) - (Pure.UNIT * offUnits + oldReq)))) ∗
         Fsuf))
    (hSufPos : 0 < (g.stride - Pure.IB) - (Pure.UNIT * offUnits + oldReq) →
      ∃ Fsuf, Psuf = (X86.ptsTo (ptr + BitVec.ofNat 64 oldReq) .full [0#8] ∗ Fsuf))
    (hToB37 : ∀ (v9 : Val),
      min ((g.stride - Pure.IB) - Pure.UNIT * offUnits) 0x1ffeb < newReq →
      (X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗
       X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes64 (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages)) ∗
       X86.ptsToU8 (g.slotEndAddr idx) .full 0#8 ∗ Psuf ∗ Frest) ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg libc_reallocCert.l2Fn ab post post onExit 37
          [.int .w64 (BitVec.zeroExtend 64 (BitVec.truncate 16 (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages))),
           v9, .int .w64 (g.slotEndAddr idx), .int .w64 g.metaAddr, .int .w64 ptr,
           .int .w64 (BitVec.ofNat 64 ((g.stride - Pure.IB) - Pure.UNIT * offUnits)),
           .int .w64 (BitVec.ofNat 64 g.sc), .int .w64 (g.slotAddr idx),
           a5, .int .w64 (BitVec.ofNat 64 newReq), .int .w64 (ptr + BitVec.ofNat 64 oldReq)])
    (hToB67 :
      newReq ≤ min ((g.stride - Pure.IB) - Pure.UNIT * offUnits) 0x1ffeb →
      (X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗
       X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes64 (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages)) ∗
       X86.ptsToU8 (g.slotEndAddr idx) .full 0#8 ∗ Psuf ∗ Frest) ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg libc_reallocCert.l2Fn ab post post onExit 67
          [.int .w64 (g.slotEndAddr idx), .int .w64 ptr,
           .int .w64 (BitVec.ofNat 64 ((g.stride - Pure.IB) - Pure.UNIT * offUnits)),
           .int .w64 (BitVec.ofNat 64 g.sc), .int .w64 (g.slotAddr idx),
           a5, .int .w64 (BitVec.ofNat 64 newReq), .int .w64 (ptr + BitVec.ofNat 64 oldReq)]) :
    let remSlack := (g.stride - Pure.IB) - (Pure.UNIT * offUnits + oldReq)
    let ibByte := Pure.ibHdrByte idx remSlack
    (X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗
     X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes64 (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages)) ∗
     X86.ptsToU8 (g.slotEndAddr idx) .full 0#8 ∗ Psuf ∗ Frest) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg libc_reallocCert.l2Fn ab post post onExit 53
        [.int .w64 (BitVec.ofNat 64 g.stride), .int .w64 (BitVec.zeroExtend 64 ibByte),
         .int .w64 (BitVec.ofNat 64 idx), .int .w64 g.metaAddr, .int .w64 ptr, a5,
         .int .w64 (BitVec.ofNat 64 newReq)] := by
  intro remSlack ibByte
  rw [show libc_reallocCert.l2Fn = L2.raiseFn .erased libc_reallocL1Fn libc_reallocL2Hints from rfl]
  let availSize := (g.stride - Pure.IB) - Pure.UNIT * offUnits
  let slotStart := g.slotAddr idx
  let slotEnd := g.slotEndAddr idx
  let flags := Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages
  have hAvailEq : availSize = oldReq + remSlack := by
    dsimp only [availSize, remSlack, Pure.IB, Pure.UNIT]; omega
  have hAvailLt64 : availSize < 2 ^ 64 := by
    dsimp only [availSize, Pure.IB, Pure.UNIT]; unfold Pure.PURE_USER_VA_LIMIT at hStrideLt; omega
  have hRemLt64 : remSlack < 2 ^ 64 := by omega
  have hSlotEndSub : slotEnd - ptr = BitVec.ofNat 64 availSize := by
    dsimp only [slotEnd]
    rw [hPEq, hAvailEq]
    dsimp only [remSlack]
    unfold Pure.GroupDesc.slotEndAddr Pure.GroupDesc.slotAddr Pure.UNIT Pure.IB
    exact realloc_slotEnd_sub_ptr_eq g.groupAddr idx g.stride offUnits oldReq hFit
  have hOldEndEq : slotEnd - BitVec.ofNat 64 remSlack = ptr + BitVec.ofNat 64 oldReq :=
    realloc_slotEnd_sub_rem_eq ptr slotEnd oldReq remSlack (by rw [hSlotEndSub, hAvailEq])
  -- Shared continuation from `B60` (`remSlack64 = BitVec.ofNat 64 remSlack`)
  have hB60 :
      (X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗
       X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes64 flags) ∗
       X86.ptsToU8 slotEnd .full 0#8 ∗ Psuf ∗ Frest) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg libc_reallocCert.l2Fn ab post post onExit 60
        [.int .w64 (BitVec.ofNat 64 remSlack), .int .w64 slotEnd, .int .w64 g.metaAddr,
         .int .w64 ptr, .int .w64 slotStart, a5, .int .w64 (BitVec.ofNat 64 newReq)] := by
    -- B60: `availSize = slotEnd - ptr`, `availSize ≥ remSlack` (TRUE) -> B62
    rw [show libc_reallocCert.l2Fn = L2.raiseFn .erased libc_reallocL1Fn libc_reallocL2Hints from rfl]
    wp_erased_steps
    wp_erased_term
    rw [hSlotEndSub]
    have hUge : BitVec.ule (BitVec.ofNat 64 remSlack) (BitVec.ofNat 64 availSize) = true := by
      simp only [BitVec.ule, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hAvailLt64, Nat.mod_eq_of_lt hRemLt64]
      exact decide_eq_true (by omega)
    simp only [hUge, ↓reduceIte]
    -- B62: `oldEnd = slotEnd - remSlack = ptr + oldReq`, load `u8 oldEnd = 0#8`, check `== 0#8` -> B64
    have hB64 :
        (X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗
         X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes64 flags) ∗
         X86.ptsToU8 slotEnd .full 0#8 ∗ Psuf ∗ Frest) ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg libc_reallocCert.l2Fn ab post post onExit 64
          [.int .w64 slotEnd, .int .w64 g.metaAddr, .int .w64 ptr,
           .int .w64 (BitVec.ofNat 64 availSize), .int .w64 slotStart, a5,
           .int .w64 (BitVec.ofNat 64 newReq), .int .w64 (ptr + BitVec.ofNat 64 oldReq)] := by
      -- B64: load `u8 (slotEnd + 0#64) = 0#8`, check `== 0#8` -> B66
      rw [show libc_reallocCert.l2Fn = L2.raiseFn .erased libc_reallocL1Fn libc_reallocL2Hints from rfl]
      wp_erased_enter_l2
      repeat wp_erased_pure1
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.ptsTo slotEnd .full [0#8] ∗
             (X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗
              X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes64 flags) ∗
              Psuf ∗ Frest))) ?_
      refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w8)
        (a := slotEnd) (dq := .full) (bs := [0#8])
        (by simp [envGet, List.getD, Option.getD_some, Val.as64])
        (by simp [MemW.bytes]) ?_
      simp only [ProofLib.V4.Tactics.val_decodeLE_w8]
      wp_erased_steps
      simp only [beq_self_eq_true, ↓reduceIte]
      -- B66: load `u16 (g.metaAddr + 32#64)` = `flags.truncate 16`, extract `sc`, dispatch `B37 | B67`
      run_tac evalReallocEnter
      repeat wp_erased_pure
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes64 flags) ∗
             (X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗
              X86.ptsToU8 slotEnd .full 0#8 ∗ Psuf ∗ Frest))) ?_
      refine realloc_load_u64_lo16 (base := g.metaAddr + 32#64) (dq := .full) (v := flags)
        (by simp [envGet, List.getD, Option.getD_some, Val.as64]) ?_
      wp_erased_steps
      have hScIns : BitVec.zeroExtend 64
          (BitVec.truncate 32 (bvInsertBits 0 16 (BitVec.zeroExtend 64 (BitVec.truncate 16 flags))
            (BitVec.zeroExtend 64 (BitVec.truncate 16 flags >>> 6))) &&& 63#32) =
          BitVec.ofNat 64 g.sc := by
        have h1 := packMetaFlags_sc_insert16 (lastIdx := g.lastIdx) (freeable := g.freeable)
          (sc := g.sc) (mapPages := g.mapPages) hLast32 hSc64
        simp only [W.bits] at h1
        dsimp only [flags]; rw [h1]
        have hAll : ∀ s : Fin 64, BitVec.zeroExtend 64 (BitVec.ofNat 32 s.1) = BitVec.ofNat 64 s.1 := by decide
        exact hAll ⟨g.sc, hSc64⟩
      have hSelEq :
          (if (BitVec.ofNat 64 availSize).ule 0x1ffeb#64 = true then
             BitVec.ofNat 64 availSize else 0x1ffeb#64) =
          BitVec.ofNat 64 (min availSize 0x1ffeb) := by
        by_cases hLe : availSize ≤ 0x1ffeb
        · have hT : (BitVec.ofNat 64 availSize).ule 0x1ffeb#64 = true := by
            simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hAvailLt64]
            exact decide_eq_true (by omega)
          simp [hT, Nat.min_eq_left hLe]
        · have hF : (BitVec.ofNat 64 availSize).ule 0x1ffeb#64 = false := by
            simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hAvailLt64]
            exact decide_eq_false (by omega)
          simp [hF, Nat.min_eq_right (Nat.le_of_not_le hLe)]
      have hMinLt64 : min availSize 0x1ffeb < 2 ^ 64 := by omega
      by_cases hGt : min availSize 0x1ffeb < newReq
      · have hCond : BitVec.ult (BitVec.ofNat 64 (min availSize 0x1ffeb)) (BitVec.ofNat 64 newReq) = true := by
          simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hMinLt64, Nat.mod_eq_of_lt hNewLt64]
          exact decide_eq_true hGt
        simp only [hSelEq, hCond, ↓reduceIte, hScIns]
        exact X86.Entails.trans (by sep_perm) (hToB37 _ hGt)
      · have hCond : BitVec.ult (BitVec.ofNat 64 (min availSize 0x1ffeb)) (BitVec.ofNat 64 newReq) = false := by
          simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hMinLt64, Nat.mod_eq_of_lt hNewLt64]
          exact decide_eq_false hGt
        simp only [hSelEq, hCond, Bool.false_eq_true, ↓reduceIte, hScIns]
        exact X86.Entails.trans (by sep_perm) (hToB67 (by omega))
    -- Step B62: either `remSlack = 0` (`oldEnd = slotEnd`) or `0 < remSlack` (use `hSufPos`)
    wp_erased_enter_l2
    repeat wp_erased_pure
    by_cases hR0 : remSlack = 0
    · have hOldIsEnd : ptr + BitVec.ofNat 64 oldReq = slotEnd := by
        rw [← hOldEndEq, hR0]; bv_omega
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.ptsTo slotEnd .full [0#8] ∗
             (X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗
              X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes64 flags) ∗
              Psuf ∗ Frest))) ?_
      refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w8)
        (a := slotEnd) (dq := .full) (bs := [0#8])
        (by simp [envGet, List.getD, Option.getD_some, Val.as64]; rw [hOldEndEq, hOldIsEnd])
        (by simp [MemW.bytes]) ?_
      simp only [ProofLib.V4.Tactics.val_decodeLE_w8]
      wp_erased_steps
      simp only [beq_self_eq_true, ↓reduceIte, hOldEndEq]
      exact X86.Entails.trans (by sep_perm) hB64
    · obtain ⟨Fsuf, hPsufEq⟩ := hSufPos (by omega)
      rw [hPsufEq]
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.ptsTo (ptr + BitVec.ofNat 64 oldReq) .full [0#8] ∗
             (X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗
              X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes64 flags) ∗
              X86.ptsToU8 slotEnd .full 0#8 ∗ Fsuf ∗ Frest))) ?_
      refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w8)
        (a := ptr + BitVec.ofNat 64 oldReq) (dq := .full) (bs := [0#8])
        (by simp [envGet, List.getD, Option.getD_some, Val.as64]; exact hOldEndEq)
        (by simp [MemW.bytes]) ?_
      simp only [ProofLib.V4.Tactics.val_decodeLE_w8]
      wp_erased_steps
      simp only [beq_self_eq_true, ↓reduceIte, hOldEndEq]
      refine X86.Entails.trans ?_ hB64
      rw [hPsufEq]; sep_perm
  -- Step B53: load `g.groupAddr` from `g.metaAddr + 16#64`, compute `slotStart`/`slotEnd`, branch on `tag5 ≤ 4`
  wp_erased_enter_l2
  repeat wp_erased_pure
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
    (a := g.metaAddr + 16#64) (dq := .full) (bs := AsmCore.leBytes64 g.groupAddr)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64]) (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
  wp_erased_steps
  have hIdxZext : BitVec.zeroExtend 64 (BitVec.truncate 8 (BitVec.ofNat 64 idx)) = BitVec.ofNat 64 idx := by
    have hAll : ∀ i : Fin 32, BitVec.zeroExtend 64 (BitVec.truncate 8 (BitVec.ofNat 64 i.1)) = BitVec.ofNat 64 i.1 := by decide
    exact hAll ⟨idx, hIdx32⟩
  have hSlotStartEq : g.groupAddr + BitVec.ofNat 64 idx * BitVec.ofNat 64 g.stride + 16#64 = slotStart := by
    dsimp only [slotStart]; unfold Pure.GroupDesc.slotAddr
    rw [← BitVec.ofNat_mul, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
      BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm]
  have hSlotEndEq : g.groupAddr + BitVec.ofNat 64 idx * BitVec.ofNat 64 g.stride + 16#64 +
      BitVec.ofNat 64 g.stride + 0xfffffffffffffffc#64 = slotEnd := by
    dsimp only [slotEnd]; unfold Pure.GroupDesc.slotEndAddr
    rw [← BitVec.ofNat_mul]; exact realloc_slotEnd_add_eq g.groupAddr idx g.stride
  have hTag5Eq : BitVec.truncate 8 (BitVec.truncate 32 (BitVec.zeroExtend 64 ibByte)) >>> 5 =
      BitVec.ofNat 8 (Pure.ibHdrTag5 remSlack) := by
    have hT : BitVec.truncate 8 (BitVec.truncate 32 (BitVec.zeroExtend 64 ibByte)) = ibByte := by
      have hAll : ∀ b : BitVec 8, BitVec.truncate 8 (BitVec.truncate 32 (BitVec.zeroExtend 64 b)) = b := by decide
      exact hAll ibByte
    rw [hT]; dsimp only [ibByte]
    apply BitVec.eq_of_toNat_eq
    have hS := Pure.ibHdrByte_shr5 (idx := idx) (remSlack := remSlack) hIdx32
    have hTagLt : Pure.ibHdrTag5 remSlack < 6 := by
      unfold Pure.ibHdrTag5
      by_cases h0 : remSlack = 0
      · simp [h0]
      · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte]
        by_cases h4 : remSlack ≤ 4 <;> simp [h4] <;> omega
    simpa [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : Pure.ibHdrTag5 remSlack < 256)] using hS
  have hInsTag5 :
      bvInsertBits 0 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 ibByte)))
        (BitVec.zeroExtend 64 (BitVec.ofNat 8 (Pure.ibHdrTag5 remSlack))) =
      BitVec.ofNat 64 (Pure.ibHdrTag5 remSlack) := by
    have hTagLt : Pure.ibHdrTag5 remSlack < 6 := by
      unfold Pure.ibHdrTag5
      by_cases h0 : remSlack = 0
      · simp [h0]
      · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte]
        by_cases h4 : remSlack ≤ 4 <;> simp [h4] <;> omega
    have hZeroHi : ∀ b : BitVec 8,
        BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b)) &&&
          ~~~(BitVec.ofNat 64 (2 ^ 8 - 1) <<< 0) = 0#64 := by decide
    have hAll : ∀ t : Fin 6,
        (0#64 ||| ((BitVec.zeroExtend 64 (BitVec.ofNat 8 t.1) &&& BitVec.ofNat 64 (2 ^ 8 - 1)) <<< 0)) =
        BitVec.ofNat 64 t.1 := by decide
    unfold bvInsertBits; dsimp only
    rw [hZeroHi ibByte]
    exact hAll ⟨Pure.ibHdrTag5 remSlack, hTagLt⟩
  have hSlotEndFromStart : slotStart + BitVec.ofNat 64 g.stride + 0xfffffffffffffffc#64 = slotEnd := by
    rw [← hSlotStartEq]; exact hSlotEndEq
  simp only [hIdxZext, hSlotStartEq, hSlotEndFromStart, hTag5Eq, hInsTag5]
  by_cases hRem4 : remSlack ≤ 4
  · have hTagEq : Pure.ibHdrTag5 remSlack = remSlack := by
      unfold Pure.ibHdrTag5; by_cases h0 : remSlack = 0 <;> simp [h0, hRem4]
    have hUle : BitVec.ule (BitVec.ofNat 8 (Pure.ibHdrTag5 remSlack)) 4#8 = true := by
      rw [hTagEq]
      have hAll : ∀ r : Fin 5, BitVec.ule (BitVec.ofNat 8 r.1) 4#8 = true := by decide
      exact hAll ⟨remSlack, by omega⟩
    have hZextR : BitVec.zeroExtend 64 (BitVec.ofNat 8 remSlack) = BitVec.ofNat 64 remSlack := by
      have hAll : ∀ r : Fin 5, BitVec.zeroExtend 64 (BitVec.ofNat 8 r.1) = BitVec.ofNat 64 r.1 := by decide
      exact hAll ⟨remSlack, by omega⟩
    rw [hUle]; simp only [↓reduceIte, hTagEq, hZextR]
    exact hB60
  · have hTag5 : Pure.ibHdrTag5 remSlack = 5 := by
      unfold Pure.ibHdrTag5; simp [beq_false_of_ne (by omega : remSlack ≠ 0), hRem4]
    have hUle : BitVec.ule (BitVec.ofNat 8 (Pure.ibHdrTag5 remSlack)) 4#8 = false := by
      rw [hTag5]; decide
    rw [hUle]; simp only [Bool.false_eq_true, ↓reduceIte, hTag5]
    -- B54: `5#8 == 5#8` -> B56
    wp_erased_steps
    wp_erased_term
    simp only [W.bits, L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte]
    rw [show (BitVec.truncate 8 5#64 == 5#8) = true by decide]
    simp only [↓reduceIte]
    -- B56: load `u32 (slotEnd + -4)` = `remSlack`, check `remSlack > 4` -> B58 -> load `u8 (slotEnd + -5) = 0#8` -> B60
    obtain ⟨Fsuf, hPsufEq⟩ := hSufGe5 (by omega)
    rw [hPsufEq]
    wp_erased_enter_l2
    repeat wp_erased_pure
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (slotEnd + 0xfffffffffffffffc#64) .full (AsmCore.leBytes32 (BitVec.ofNat 32 remSlack)) ∗
           (X86.ptsTo (slotEnd + 0xfffffffffffffffb#64) .full [0#8] ∗
            X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗
            X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes64 flags) ∗
            X86.ptsToU8 slotEnd .full 0#8 ∗ Fsuf ∗ Frest))) ?_
    refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w32)
      (a := slotEnd + 0xfffffffffffffffc#64) (dq := .full)
      (bs := AsmCore.leBytes32 (BitVec.ofNat 32 remSlack))
      (by simp [envGet, List.getD, Option.getD_some, Val.as64]) (by simp [MemW.bytes, AsmCore.leBytes32]) ?_
    simp only [ProofLib.V4.Tactics.val_decodeLE_w32]
    wp_erased_steps
    have hZextRem : BitVec.zeroExtend 64 (BitVec.ofNat 32 remSlack) = BitVec.ofNat 64 remSlack := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt hRemLt32, Nat.mod_eq_of_lt hRemLt64]
    have hUgt4 : BitVec.ult 4#64 (BitVec.ofNat 64 remSlack) = true := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hRemLt64]
      exact decide_eq_true (by omega)
    simp only [hZextRem, hUgt4, ↓reduceIte]
    -- B58: load `u8 (slotEnd + -5) = 0#8` -> B60
    wp_erased_enter_l2
    repeat wp_erased_pure
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (slotEnd + 0xfffffffffffffffb#64) .full [0#8] ∗
           (X86.ptsTo (slotEnd + 0xfffffffffffffffc#64) .full (AsmCore.leBytes32 (BitVec.ofNat 32 remSlack)) ∗
            X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗
            X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes64 flags) ∗
            X86.ptsToU8 slotEnd .full 0#8 ∗ Fsuf ∗ Frest))) ?_
    refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w8)
      (a := slotEnd + 0xfffffffffffffffb#64) (dq := .full) (bs := [0#8])
      (by simp [envGet, List.getD, Option.getD_some, Val.as64]) (by simp [MemW.bytes]) ?_
    simp only [ProofLib.V4.Tactics.val_decodeLE_w8]
    wp_erased_steps
    simp only [beq_self_eq_true, ↓reduceIte]
    refine X86.Entails.trans ?_ hB60
    rw [hPsufEq]; sep_perm

private theorem realloc_b52_stride_wp
    {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64}
    {post : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {g : Pure.GroupDesc} {ptr : BitVec 64} {idx newReq : Nat} {ibByte : BitVec 8}
    {a5 : Val} {F : X86.SepProp}
    (hLast32 : g.lastIdx < 32)
    (hSc48 : g.sc < 48)
    (hNotSingle : g.mapPages = 0 ∨ g.lastIdx ≠ 0)
    (hSym2 : envCtx.symAddr 2 = pl.atomAddr malloc_size_classesAtomId)
    (hToB53 :
      let flags := Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages
      (RODataAtomLoaded malloc_size_classesAtom pl ∗
       X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes64 flags) ∗ F) ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg libc_reallocCert.l2Fn ab post post onExit 53
          [.int .w64 (BitVec.ofNat 64 g.stride), .int .w64 (BitVec.zeroExtend 64 ibByte),
           .int .w64 (BitVec.ofNat 64 idx), .int .w64 g.metaAddr, .int .w64 ptr, a5,
           .int .w64 (BitVec.ofNat 64 newReq)]) :
    let flags := Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages
    (RODataAtomLoaded malloc_size_classesAtom pl ∗
     X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes64 flags) ∗ F) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg libc_reallocCert.l2Fn ab post post onExit 52
        [.int .w64 (BitVec.zeroExtend 64 ibByte), .int .w64 (BitVec.ofNat 64 idx),
         .int .w64 g.metaAddr, .int .w64 ptr, a5, .int .w64 (BitVec.ofNat 64 newReq)] := by
  intro flags
  rw [show libc_reallocCert.l2Fn = L2.raiseFn .erased libc_reallocL1Fn libc_reallocL2Hints from rfl]
  have hStrideEq : g.stride = Pure.sizeClassStride g.sc :=
    Pure.groupStride_multi_slot hSc48 (by rcases hNotSingle with h | h; exact Or.inr h; exact Or.inl h)
  wp_erased_enter_l2
  repeat wp_erased_pure1
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes64 flags) ∗ _)) ?_
  refine realloc_load_u64_lo16 (base := g.metaAddr + 32#64) (dq := .full)
    (v := flags) (by simp [envGet, List.getD, Option.getD_some, Val.as64]) ?_
  repeat wp_erased_pure1
  have hScIns : BitVec.zeroExtend 64
      (BitVec.truncate 32 (bvInsertBits 0 16 (BitVec.zeroExtend 64 (BitVec.truncate 16 flags))
        (BitVec.zeroExtend 64 (BitVec.truncate 16 flags >>> 6))) &&& 63#32) =
      BitVec.ofNat 64 g.sc := by
    have h1 := packMetaFlags_sc_insert16 (lastIdx := g.lastIdx) (freeable := g.freeable)
      (sc := g.sc) (mapPages := g.mapPages) hLast32 (by omega)
    simp only [W.bits] at h1
    dsimp only [flags]; rw [h1]
    have hAll : ∀ s : Fin 48, BitVec.zeroExtend 64 (BitVec.ofNat 32 s.1) = BitVec.ofNat 64 s.1 := by decide
    exact hAll ⟨g.sc, hSc48⟩
  have hScAddr : envCtx.symAddr 2 +
      (BitVec.setWidth 64
        (BitVec.setWidth 32
          (bvInsertBits 0 16 (BitVec.setWidth 64 (BitVec.setWidth 16 flags))
            (BitVec.setWidth 64 (BitVec.setWidth 16 flags) >>> 6))) &&&
        63#64) <<< 1 =
      pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * g.sc) := by
    have h1 : BitVec.setWidth 64
        (BitVec.setWidth 32
          (bvInsertBits 0 16 (BitVec.setWidth 64 (BitVec.setWidth 16 flags))
            (BitVec.setWidth 64 (BitVec.setWidth 16 flags) >>> 6))) &&& 63#64 =
        BitVec.ofNat 64 g.sc := by
      have hZ : BitVec.setWidth 64 (BitVec.setWidth 16 flags) >>> 6 =
          BitVec.zeroExtend 64 (BitVec.truncate 16 flags >>> 6) := by bv_omega
      rw [hZ, show BitVec.setWidth 64 (BitVec.setWidth 16 flags) =
        BitVec.zeroExtend 64 (BitVec.truncate 16 flags) from rfl]
      have hMove : BitVec.setWidth 64 (BitVec.setWidth 32 (bvInsertBits 0 16
          (BitVec.zeroExtend 64 (BitVec.truncate 16 flags))
          (BitVec.zeroExtend 64 (BitVec.truncate 16 flags >>> 6)))) &&& 63#64 =
          BitVec.zeroExtend 64 (BitVec.truncate 32 (bvInsertBits 0 16
            (BitVec.zeroExtend 64 (BitVec.truncate 16 flags))
            (BitVec.zeroExtend 64 (BitVec.truncate 16 flags >>> 6))) &&& 63#32) := by
        generalize bvInsertBits 0 16 (BitVec.zeroExtend 64 (BitVec.truncate 16 flags))
          (BitVec.zeroExtend 64 (BitVec.truncate 16 flags >>> 6)) = x
        apply BitVec.eq_of_toNat_eq
        have hAnd63 : ∀ n : Nat, n &&& 63 = n % 64 := fun n => by
          rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
        simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_and, BitVec.toNat_setWidth,
          show (63#64).toNat = 63 from rfl, show (63#32).toNat = 63 from rfl, hAnd63]
        omega
      rw [hMove, hScIns]
    have hAll : ∀ s : Fin 48, BitVec.ofNat 64 s.1 <<< 1 = BitVec.ofNat 64 (2 * s.1) := by decide
    rw [h1, hSym2, hAll ⟨g.sc, hSc48⟩]
  have hDupSc : RODataAtomLoaded malloc_size_classesAtom pl ⊢
      X86.ptsTo (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * g.sc)) .discarded
        (AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits g.sc))) ∗
      RODataAtomLoaded malloc_size_classesAtom pl :=
    X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup _))
      (X86.sepConj_mono_left _ (rodata_size_classes_u16 pl hSc48))
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (RODataAtomLoaded malloc_size_classesAtom pl ∗ _)) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ hDupSc) ?_
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * g.sc)) .discarded
           (AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits g.sc))) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w16)
    (a := pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * g.sc)) (dq := .discarded)
    (bs := AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits g.sc)))
    (by
      simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64,
        x86V4Arch, x86V4ArchWith, W.bits, BitVec.zeroExtend, BitVec.truncate,
        show BitVec.ofInt 64 (Int.ofNat 0) = 0#64 from rfl, BitVec.add_zero,
        show (6#16).toNat % 16 = 6 from rfl, show (1#64).toNat % 64 = 1 from rfl]
      exact hScAddr)
    (by simp [MemW.bytes, AsmCore.leBytes16]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w16]
  wp_erased_steps
  have hStrShl : BitVec.signExtend 64
      (BitVec.zeroExtend 32 (BitVec.ofNat 16 (Pure.sizeClassUnits g.sc)) <<< 4) =
      BitVec.ofNat 64 g.stride := by
    rw [hStrideEq]; unfold Pure.sizeClassStride Pure.UNIT
    have hAll : ∀ s : Fin 48,
        BitVec.signExtend 64 (BitVec.zeroExtend 32 (BitVec.ofNat 16 (Pure.sizeClassUnits s.1)) <<< 4) =
        BitVec.ofNat 64 (Pure.sizeClassUnits s.1 * 16) := by decide
    exact hAll ⟨g.sc, hSc48⟩
  simp only [hStrShl]
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ ((RODataAtomLoaded malloc_size_classesAtom pl ∗
          X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes64 flags) ∗ F) ∗
         X86.ptsTo (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * g.sc)) .discarded
           (AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits g.sc))))) ?_
  exact X86.Entails.trans (X86.sepConj_elim_left _ _) hToB53

private theorem realloc_b27_stride_wp
    {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64}
    {post : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {st : Pure.MallocngState} {gPos idx oldAid oldReq newReq offUnits ai : Nat}
    {ptr : BitVec 64} {a5 : Val} {F : X86.SepProp}
    (uf : UserAllocFacts st gPos idx oldAid oldReq offUnits ai)
    (hSym2 : envCtx.symAddr 2 = pl.atomAddr malloc_size_classesAtomId)
    (hIbIdx32 : (BitVec.zeroExtend 32 (Pure.ibHdrByte idx (((st.groups[gPos]'uf.hgPos).stride - Pure.IB) - (Pure.UNIT * offUnits + oldReq))) &&& 0x1f#32) = BitVec.ofNat 32 idx)
    (hIdxZext64 : BitVec.zeroExtend 64 (BitVec.ofNat 32 idx) = BitVec.ofNat 64 idx)
    (hToB53 :
      let g := st.groups[gPos]'uf.hgPos
      let remSlack := (g.stride - Pure.IB) - (Pure.UNIT * offUnits + oldReq)
      let flags := Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages
      let ibByte := Pure.ibHdrByte idx remSlack
      (RODataAtomLoaded malloc_size_classesAtom pl ∗
       X86.ptsTo (ptr + 0xfffffffffffffffd#64) .full [ibByte] ∗
       X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes64 flags) ∗ F) ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg libc_reallocCert.l2Fn ab post post onExit 53
          [.int .w64 (BitVec.ofNat 64 g.stride), .int .w64 (BitVec.zeroExtend 64 ibByte),
           .int .w64 (BitVec.ofNat 64 idx), .int .w64 g.metaAddr, .int .w64 ptr, a5,
           .int .w64 (BitVec.ofNat 64 newReq)]) :
    let g := st.groups[gPos]'uf.hgPos
    let remSlack := (g.stride - Pure.IB) - (Pure.UNIT * offUnits + oldReq)
    let totalOff := idx * (g.stride / 16) + offUnits
    let flags := Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages
    let ibByte := Pure.ibHdrByte idx remSlack
    (RODataAtomLoaded malloc_size_classesAtom pl ∗
     X86.ptsTo (ptr + 0xfffffffffffffffd#64) .full [ibByte] ∗
     X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes64 flags) ∗ F) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg libc_reallocCert.l2Fn ab post post onExit 27
        [.int .w64 (BitVec.zeroExtend 64 (BitVec.ofNat 16 totalOff)),
         .int .w64 g.metaAddr, .int .w64 ptr, a5, .int .w64 (BitVec.ofNat 64 newReq)] := by
  intro g remSlack totalOff flags ibByte
  rw [show libc_reallocCert.l2Fn = L2.raiseFn .erased libc_reallocL1Fn libc_reallocL2Hints from rfl]
  have hLast32 := uf.hlast_lt
  have hIdxLe := uf.hidx_le
  have hTotLe := uf.htotalOff_le
  wp_erased_enter_l2
  repeat wp_erased_pure1
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes64 flags) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
    (a := g.metaAddr + 32#64) (dq := .full) (bs := AsmCore.leBytes64 flags)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64]) (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
  repeat wp_erased_pure1
  wp_erased_term
  have hMapBytes : (flags &&& 0xfffffffffffff000#64) = BitVec.ofNat 64 (g.mapPages * 4096) :=
    packMetaFlags_mapBytes
  rw [hMapBytes]
  by_cases hMp0 : g.mapPages = 0
  · have hSc48 : g.sc < 48 := by
      rcases uf.hsc_cases with h | h
      · exact h
      · exfalso; have h2 := (uf.hmmap_shape h).2.1; change 0 < g.mapPages at h2; omega
    simp only [hMp0, Nat.zero_mul, beq_self_eq_true, ↓reduceIte]
    -- B51: load `u8 (ptr + -3)` = `ibByte` -> B52
    wp_erased_enter_l2
    repeat wp_erased_pure1
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (ptr + 0xfffffffffffffffd#64) .full [ibByte] ∗ _)) ?_
    refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w8)
      (a := ptr + 0xfffffffffffffffd#64) (dq := .full) (bs := [ibByte])
      (by simp [envGet, List.getD, Option.getD_some, Val.as64]) (by simp [MemW.bytes]) ?_
    simp only [ProofLib.V4.Tactics.val_decodeLE_w8]
    wp_erased_steps
    rw [hIbIdx32, hIdxZext64]
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (RODataAtomLoaded malloc_size_classesAtom pl ∗
           X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes64 flags) ∗
           (X86.ptsTo (ptr + 0xfffffffffffffffd#64) .full [ibByte] ∗ F))) ?_
    exact realloc_b52_stride_wp hLast32 hSc48 (Or.inl hMp0) hSym2
      (X86.Entails.trans (by sep_perm) hToB53)
  · have hMpPos : 0 < g.mapPages := by omega
    have hMb := uf.hmap_bound hMpPos
    have hMpLt64 : g.mapPages * 4096 < 2 ^ 64 := by
      have hLim : Pure.PURE_USER_VA_LIMIT < 2 ^ 64 := by decide
      have h2 : g.mapPages * 4096 ≤ Pure.PURE_USER_VA_LIMIT := hMb.2
      omega
    have hMpNe0 : (BitVec.ofNat 64 (g.mapPages * 4096) == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro hz
      have := congrArg BitVec.toNat hz
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hMpLt64] at this; omega
    simp only [hMpNe0, Bool.false_eq_true, ↓reduceIte]
    -- B28: check `totalOff ≤ (mapPages * 4096 >>> 4) - 1` (TRUE!) -> B49
    wp_erased_enter_l2
    repeat wp_erased_pure1
    wp_erased_term
    have hMapShr : BitVec.ofNat 64 (g.mapPages * 4096) >>> 4 - 1#64 =
        BitVec.ofNat 64 (g.mapPages * 256 - 1) :=
      bv64_ofNat_shr4_sub_one g.mapPages hMpPos hMpLt64
    have hTotUle : BitVec.ule (BitVec.zeroExtend 64 (BitVec.ofNat 16 totalOff))
        (BitVec.ofNat 64 (g.mapPages * 256 - 1)) = true := by
      have h1 : 16 + (g.lastIdx + 1) * g.stride ≤ g.mapPages * 4096 := hMb.1
      have hIdxLe' : idx ≤ g.lastIdx := hIdxLe
      have hTotLe' : totalOff ≤ 65535 := hTotLe
      have hmul16 : 16 * totalOff < (g.lastIdx + 1) * g.stride := by
        have hmod16 : g.stride % 16 = 0 := uf.hstride_mod16
        have hmul_eq : 16 * (g.stride / 16) = g.stride := by omega
        have htot : 16 * totalOff = idx * g.stride + 16 * offUnits := by
          dsimp only [totalOff]; rw [Nat.mul_add, Nat.mul_left_comm, hmul_eq]
        rw [htot]
        have hfit : 16 * offUnits + oldReq + 4 ≤ g.stride := uf.hfit
        have hle1 : (idx + 1) * g.stride ≤ (g.lastIdx + 1) * g.stride :=
          Nat.mul_le_mul_right g.stride (by omega)
        rw [Nat.add_mul, Nat.one_mul] at hle1; omega
      simp only [BitVec.ule, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : totalOff < 2 ^ 16),
        Nat.mod_eq_of_lt (by omega : totalOff < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : g.mapPages * 256 - 1 < 2 ^ 64)]
      exact decide_eq_true (by omega)
    simp only [W.bits, show (4#64).toNat % 64 = 4 from rfl, hMapBytes, hMapShr, hTotUle, ↓reduceIte]
    -- B49: load `u8 (ptr + -3)` = `ibByte`, load `u8 (g.metaAddr + 32#64)` = `flags.truncate 8`, check `(lastIdx != 0)`
    wp_erased_enter_l2
    repeat wp_erased_pure1
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (ptr + 0xfffffffffffffffd#64) .full [ibByte] ∗ _)) ?_
    refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w8)
      (a := ptr + 0xfffffffffffffffd#64) (dq := .full) (bs := [ibByte])
      (by simp [envGet, List.getD, Option.getD_some, Val.as64]) (by simp [MemW.bytes]) ?_
    simp only [ProofLib.V4.Tactics.val_decodeLE_w8]
    repeat wp_erased_pure1
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes64 flags) ∗ _)) ?_
    refine realloc_load_u64_lo8 (base := g.metaAddr + 32#64) (dq := .full)
      (v := flags) (by simp [envGet, List.getD, Option.getD_some, Val.as64]) ?_
    repeat wp_erased_pure1
    wp_erased_term
    have hLastMask : (BitVec.truncate 8 flags &&& 0x1f#8) = BitVec.ofNat 8 g.lastIdx :=
      packMetaFlags_lastIdx hLast32
    rw [hLastMask, hIbIdx32, hIdxZext64]
    by_cases hLast0 : g.lastIdx = 0
    · simp only [hLast0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      -- B50: `stride = mapPages * 4096 - 16` -> B53
      wp_erased_steps
      have hStrSingle : BitVec.ofNat 64 (g.mapPages * 4096) - 16#64 = BitVec.ofNat 64 g.stride := by
        have hStrEq : g.stride = g.mapPages * 4096 - 16 := by
          unfold Pure.GroupDesc.stride Pure.groupStride
          rcases uf.hsc_cases with h48 | h63
          · simp [hLast0, hMpPos]
          · rw [h63]; exact Pure.groupStride_mmap
        rw [hStrEq]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hMpLt64, Nat.mod_eq_of_lt (by omega : g.mapPages * 4096 - 16 < 2 ^ 64)]
        omega
      rw [hStrSingle]
      exact X86.Entails.trans (by sep_perm) hToB53
    · have hSc48 : g.sc < 48 := by
        rcases uf.hsc_cases with h | h
        · exact h
        · exfalso; exact hLast0 (uf.hmmap_shape h).1
      have hLastNe : ((BitVec.ofNat 8 g.lastIdx != 0#8) : Bool) = true := by
        have hAll : ∀ l : Fin 32, l.1 ≠ 0 → ((BitVec.ofNat 8 l.1 != 0#8) : Bool) = true := by decide
        exact hAll ⟨g.lastIdx, hLast32⟩ hLast0
      simp only [hLastNe, ↓reduceIte]
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (RODataAtomLoaded malloc_size_classesAtom pl ∗
             X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes64 flags) ∗
             (X86.ptsTo (ptr + 0xfffffffffffffffd#64) .full [ibByte] ∗ F))) ?_
      exact realloc_b52_stride_wp hLast32 hSc48 (Or.inr hLast0) hSym2
        (X86.Entails.trans (by sep_perm) hToB53)

/-- `B0..B28` + `B49..B52 -> B53`: verifies `ptr ≠ 0`, `newReq ≤ MAX_MALLOC_REQ`, `get_meta(ptr)`,
    and `get_stride(g)`, delivering the exact `B53` entry arguments with all spatial pieces intact. -/
public theorem realloc_get_meta_b0_wp
    {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64}
    {post : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {st : Pure.MallocngState} {gPos idx oldAid oldReq newReq offUnits ai : Nat}
    {ptr : BitVec 64} {a2 a3 a4 a5 : Val} {Frest : X86.SepProp}
    (uf : UserAllocFacts st gPos idx oldAid oldReq offUnits ai)
    (hPEq : ptr = (st.groups[gPos]'uf.hgPos).slotAddr idx + BitVec.ofNat 64 (Pure.UNIT * offUnits))
    (hPNe0 : ptr ≠ 0#64)
    (hNewLeMax : newReq ≤ Pure.MAX_MALLOC_REQ)
    (hSym1 : envCtx.symAddr 1 = pl.atomAddr malloc_contextAtomId)
    (hSym2 : envCtx.symAddr 2 = pl.atomAddr malloc_size_classesAtomId)
    (hToB53 :
      let g := st.groups[gPos]'uf.hgPos
      let ma := st.metaAreas[ai]'uf.hai
      let remSlack := (g.stride - Pure.IB) - (Pure.UNIT * offUnits + oldReq)
      let totalOff := idx * (g.stride / 16) + offUnits
      let flags := Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages
      let ibByte := Pure.ibHdrByte idx remSlack
      (RODataAtomLoaded malloc_size_classesAtom pl ∗
       X86.ptsTo (ptr + 0xfffffffffffffffd#64) .full [ibByte] ∗
       X86.ptsTo (ptr + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
       X86.ptsTo (ptr + 0xfffffffffffffffc#64) .full [0#8] ∗
       X86.ptsTo g.groupAddr .full (AsmCore.leBytes64 g.metaAddr) ∗
       X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗
       X86.ptsTo (g.metaAddr + 24#64) .full (AsmCore.leBytes32 g.availMask) ∗
       X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 g.freedMask) ∗
       X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes64 flags) ∗
       X86.ptsTo (pl.atomAddr malloc_contextAtomId) .full (AsmCore.leBytes64 st.secret) ∗
       X86.ptsTo ma.base .full (AsmCore.leBytes64 st.secret) ∗
       Frest) ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg libc_reallocCert.l2Fn ab post post onExit 53
          [.int .w64 (BitVec.ofNat 64 g.stride), .int .w64 (BitVec.zeroExtend 64 ibByte),
           .int .w64 (BitVec.ofNat 64 idx), .int .w64 g.metaAddr, .int .w64 ptr, a5,
           .int .w64 (BitVec.ofNat 64 newReq)]) :
    let g := st.groups[gPos]'uf.hgPos
    let ma := st.metaAreas[ai]'uf.hai
    let remSlack := (g.stride - Pure.IB) - (Pure.UNIT * offUnits + oldReq)
    let totalOff := idx * (g.stride / 16) + offUnits
    let flags := Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages
    let ibByte := Pure.ibHdrByte idx remSlack
    (RODataAtomLoaded malloc_size_classesAtom pl ∗
     X86.ptsTo (ptr + 0xfffffffffffffffd#64) .full [ibByte] ∗
     X86.ptsTo (ptr + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
     X86.ptsTo (ptr + 0xfffffffffffffffc#64) .full [0#8] ∗
     X86.ptsTo g.groupAddr .full (AsmCore.leBytes64 g.metaAddr) ∗
     X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗
     X86.ptsTo (g.metaAddr + 24#64) .full (AsmCore.leBytes32 g.availMask) ∗
     X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 g.freedMask) ∗
     X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes64 flags) ∗
     X86.ptsTo (pl.atomAddr malloc_contextAtomId) .full (AsmCore.leBytes64 st.secret) ∗
     X86.ptsTo ma.base .full (AsmCore.leBytes64 st.secret) ∗
     Frest) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg libc_reallocCert.l2Fn ab post post onExit 0
        [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 newReq), a2, a3, a4, a5] := by
  intro g ma remSlack totalOff flags ibByte
  rw [show libc_reallocCert.l2Fn = L2.raiseFn .erased libc_reallocL1Fn libc_reallocL2Hints from rfl]
  have hPAlign := userAllocFacts_ptr_align16 uf
  have hIdx32 := uf.hidx_lt32
  have hLast32 := uf.hlast_lt
  have hIdxLe := uf.hidx_le
  have hTotLe := uf.htotalOff_le
  have hNewLt64 : newReq < 2 ^ 64 := by unfold Pure.MAX_MALLOC_REQ at hNewLeMax; omega
  have hNewNotGt : BitVec.ult 0x7fffffffffffeffe#64 (BitVec.ofNat 64 newReq) = false := by
    unfold Pure.MAX_MALLOC_REQ at hNewLeMax
    simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNewLt64]
    exact decide_eq_false (by omega)
  have hPNe0Bool : (ptr == 0#64) = false := beq_false_of_ne hPNe0
  have hAlignCond : ((BitVec.truncate 8 ptr &&& 0x0f#8) == 0#8) = true := by
    rw [hPEq]; exact trunc8_and15_eq_zero' hPAlign.2
  have hIbIdx32 : (BitVec.zeroExtend 32 ibByte &&& 0x1f#32) = BitVec.ofNat 32 idx := by
    have h := Pure.ibHdrByte_idx (remSlack := remSlack) hIdx32
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have hlt : ibByte.toNat < 2 ^ 32 := Nat.lt_trans ibByte.isLt (by decide)
    rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : idx < 2 ^ 32)]
    exact h
  have hIdxZext64 : BitVec.zeroExtend 64 (BitVec.ofNat 32 idx) = BitVec.ofNat 64 idx := by
    have hAll : ∀ i : Fin 32, BitVec.zeroExtend 64 (BitVec.ofNat 32 i.1) = BitVec.ofNat 64 i.1 := by decide
    exact hAll ⟨idx, hIdx32⟩
  have hBaseRecover0 :
      ptr - BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 16 totalOff) <<< 4) +
        0xfffffffffffffff0#64 = g.groupAddr := by
    rw [show BitVec.setWidth 32 (BitVec.ofNat 16 totalOff) = (BitVec.ofNat 16 totalOff).zeroExtend 32 from rfl,
        shl4_sext64_eq_mul16' hTotLe, ← add_neg16, hPEq]
    exact get_meta_groupAddr_recover uf.hstride_mod16
  have hBaseRecover :
      ptr - BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 16 totalOff)) <<< 4) +
        0xfffffffffffffff0#64 = g.groupAddr := by
    have htr : BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 16 totalOff)) =
        BitVec.setWidth 32 (BitVec.ofNat 16 totalOff) := by
      apply BitVec.eq_of_toNat_eq; simp
    rw [htr]; exact hBaseRecover0
  -- Step B0 -> B1 -> B2 -> B4
  wp_erased_steps
  wp_erased_term
  simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    ↓reduceDIte, BitVec.and_self, hPNe0Bool, Bool.false_eq_true, ↓reduceIte]
  wp_erased_steps
  wp_erased_term
  wp_erased_steps
  wp_erased_term
  -- B4: load `ibByte` (`ptr - 3`), `totalOff` (`ptr - 2`), `0#8` (`ptr - 4`) -> B9
  wp_erased_enter_l2
  repeat wp_erased_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (ptr + 0xfffffffffffffffd#64) .full [ibByte] ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w8)
    (a := ptr + 0xfffffffffffffffd#64) (dq := .full) (bs := [ibByte])
    (by simp [envGet, List.getD, Option.getD_some, Val.as64]) (by simp [MemW.bytes]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w8]
  repeat wp_erased_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (ptr + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w16)
    (a := ptr + 0xfffffffffffffffe#64) (dq := .full) (bs := AsmCore.leBytes16 (BitVec.ofNat 16 totalOff))
    (by simp [envGet, List.getD, Option.getD_some, Val.as64]) (by simp [MemW.bytes, AsmCore.leBytes16]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w16]
  repeat wp_erased_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (ptr + 0xfffffffffffffffc#64) .full [0#8] ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w8)
    (a := ptr + 0xfffffffffffffffc#64) (dq := .full) (bs := [0#8])
    (by simp [envGet, List.getD, Option.getD_some, Val.as64]) (by simp [MemW.bytes]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w8]
  wp_erased_steps
  simp only [beq_self_eq_true, ↓reduceIte, hIbIdx32, hIdxZext64]
  -- B9: recover `g.groupAddr`, load `g.metaAddr` from `g.groupAddr`, load `g.groupAddr` from `g.metaAddr + 16`, check equal -> B11
  run_tac evalReallocEnter
  repeat wp_erased_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo g.groupAddr .full (AsmCore.leBytes64 g.metaAddr) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
    (a := g.groupAddr) (dq := .full) (bs := AsmCore.leBytes64 g.metaAddr)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64, hBaseRecover0]) (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
  repeat wp_erased_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
    (a := g.metaAddr + 16#64) (dq := .full) (bs := AsmCore.leBytes64 g.groupAddr)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64]) (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
  repeat wp_erased_pure
  simp only [
    
    hBaseRecover]
  wp_erased_term
  simp only [beq_self_eq_true, ↓reduceIte]
  -- B11: load `u8 (g.metaAddr + 32)` (`flags.truncate 8`), check `idx ≤ lastIdx` -> B13
  wp_erased_enter_l2
  repeat wp_erased_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes64 flags) ∗ _)) ?_
  refine realloc_load_u64_lo8 (base := g.metaAddr + 32#64) (dq := .full)
    (v := flags) (by simp [envGet, List.getD, Option.getD_some, Val.as64]) ?_
  wp_erased_steps
  have hLastSle : BitVec.sle (BitVec.truncate 32 (BitVec.ofNat 64 idx))
      (BitVec.zeroExtend 32 (BitVec.truncate 8 flags) &&& 0x1f#32) = true := by
    have hL8 : (BitVec.truncate 8 flags &&& 0x1f#8) = BitVec.ofNat 8 g.lastIdx := packMetaFlags_lastIdx hLast32
    have hL32 : (BitVec.zeroExtend 32 (BitVec.truncate 8 flags) &&& 0x1f#32) = BitVec.ofNat 32 g.lastIdx := by
      have hLast32' : g.lastIdx < 32 := hLast32
      apply BitVec.eq_of_toNat_eq
      have h1 := congrArg BitVec.toNat hL8
      simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_and, BitVec.toNat_setWidth,
        show (0x1f#8).toNat = 31 from rfl, show (0x1f#32).toNat = 31 from rfl,
        BitVec.toNat_ofNat] at h1 ⊢
      have hMod8 : flags.toNat % 2 ^ 8 < 2 ^ 32 := Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
      rw [Nat.mod_eq_of_lt hMod8, Nat.mod_eq_of_lt (by omega : g.lastIdx < 2 ^ 32)]
      rw [Nat.mod_eq_of_lt (by omega : g.lastIdx < 2 ^ 8)] at h1
      exact h1
    rw [hL32]
    have hAll : ∀ (i l : Fin 32), i.1 ≤ l.1 →
        BitVec.sle (BitVec.truncate 32 (BitVec.ofNat 64 i.1)) (BitVec.ofNat 32 l.1) = true := by decide
    exact hAll ⟨idx, hIdx32⟩ ⟨g.lastIdx, hLast32⟩ hIdxLe
  simp only [hLastSle, ↓reduceIte]
  -- B13: load `u32 (g.metaAddr + 24)` (`availMask`), check bit `idx` is 0 -> B15
  wp_erased_enter_l2
  repeat wp_erased_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (g.metaAddr + 24#64) .full (AsmCore.leBytes32 g.availMask) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w32)
    (a := g.metaAddr + 24#64) (dq := .full) (bs := AsmCore.leBytes32 g.availMask)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64]) (by simp [MemW.bytes, AsmCore.leBytes32]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w32]
  wp_erased_steps
  have hAv0 : (g.availMask >>> ((BitVec.truncate 32 (BitVec.ofNat 64 idx)).toNat % 32) &&& 1#32) = 0#32 := by
    have hT : BitVec.truncate 32 (BitVec.ofNat 64 idx) = BitVec.ofNat 32 idx := by bv_omega
    rw [hT]; exact bt_w32_false' hIdx32 uf.havail_false
  simp only [hAv0, beq_self_eq_true, ↓reduceIte]
  -- B15: load `u32 (g.metaAddr + 28)` (`freedMask`), check bit `idx` is 0 -> B17
  wp_erased_enter_l2
  repeat wp_erased_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 g.freedMask) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w32)
    (a := g.metaAddr + 28#64) (dq := .full) (bs := AsmCore.leBytes32 g.freedMask)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64]) (by simp [MemW.bytes, AsmCore.leBytes32]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w32]
  wp_erased_steps
  have hFr0 : (g.freedMask >>> ((BitVec.truncate 32 (BitVec.ofNat 64 idx)).toNat % 32) &&& 1#32) = 0#32 := by
    have hT : BitVec.truncate 32 (BitVec.ofNat 64 idx) = BitVec.ofNat 32 idx := by bv_omega
    rw [hT]; exact bt_w32_false' hIdx32 uf.hfreed_false
  simp only [hFr0, beq_self_eq_true, ↓reduceIte]
  -- B17: load `ctx.secret` (`sym 1`) and `ma.base` (`g.metaAddr &&& ~0xfff`), check equal -> B19
  wp_erased_enter_l2
  repeat wp_erased_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId) .full (AsmCore.leBytes64 st.secret) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
    (a := pl.atomAddr malloc_contextAtomId) (dq := .full) (bs := AsmCore.leBytes64 st.secret)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64, x86V4Arch, x86V4ArchWith, hSym1]) (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
  repeat wp_erased_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo ma.base .full (AsmCore.leBytes64 st.secret) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
    (a := ma.base) (dq := .full) (bs := AsmCore.leBytes64 st.secret)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64, show g.metaAddr &&& 0xfffffffffffff000#64 = ma.base from uf.hmeta_mask]) (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
  wp_erased_steps
  simp only [beq_self_eq_true, ↓reduceIte]
  -- B19: load `u16 (g.metaAddr + 32)`, extract `sc`, branch `sc > 0x2f` -> B25 | B20 -> B22 -> B27
  wp_erased_enter_l2
  repeat wp_erased_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes64 flags) ∗ _)) ?_
  refine realloc_load_u64_lo16 (base := g.metaAddr + 32#64) (dq := .full)
    (v := flags) (by simp [envGet, List.getD, Option.getD_some, Val.as64]) ?_
  wp_erased_steps
  have hSc64 : g.sc < 64 := by
    have hsc : g.sc < 48 ∨ g.sc = Pure.MMAP_SC := uf.hsc_cases
    rcases hsc with h | h
    · omega
    · unfold Pure.MMAP_SC at h; omega
  have hScIns32 :
      BitVec.truncate 32 (bvInsertBits 0 16 (BitVec.zeroExtend 64 (BitVec.truncate 16 flags))
        (BitVec.zeroExtend 64 (BitVec.truncate 16 flags >>> 6))) &&& 63#32 =
      BitVec.ofNat 32 g.sc := by
    have h1 := packMetaFlags_sc_insert16 (lastIdx := g.lastIdx) (freeable := g.freeable)
      (sc := g.sc) (mapPages := g.mapPages) hLast32 hSc64
    simp only [W.bits] at h1
    exact h1
  rw [hScIns32]
  rcases uf.hsc_cases with hSc48 | hSc63
  · have hGt47 : BitVec.ult 0x2f#8 (BitVec.truncate 8 (BitVec.ofNat 32 g.sc)) = false := by
      have hAll : ∀ s : Fin 48, BitVec.ult 0x2f#8 (BitVec.truncate 8 (BitVec.ofNat 32 s.1)) = false := by decide
      exact hAll ⟨g.sc, hSc48⟩
    simp only [hGt47, Bool.false_eq_true, ↓reduceIte]
    -- B20: load `size_classes[g.sc]`, check `totalOff ≥ idx * size_classes[g.sc]` -> B22
    wp_erased_enter_l2
    repeat wp_erased_pure
    have hScAddr : envCtx.symAddr 2 +
        ((BitVec.setWidth 64 (BitVec.ofNat 32 g.sc) &&& 63#64) <<< 1) =
        pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * g.sc) := by
      have hAll : ∀ s : Fin 48,
          (BitVec.setWidth 64 (BitVec.ofNat 32 s.1) &&& 63#64) <<< 1 =
          BitVec.ofNat 64 (2 * s.1) := by decide
      rw [hSym2, hAll ⟨g.sc, hSc48⟩]
    have hDupSc : RODataAtomLoaded malloc_size_classesAtom pl ⊢
        X86.ptsTo (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * g.sc)) .discarded
          (AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits g.sc))) ∗
        RODataAtomLoaded malloc_size_classesAtom pl :=
      X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup _))
        (X86.sepConj_mono_left _ (rodata_size_classes_u16 pl hSc48))
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (RODataAtomLoaded malloc_size_classesAtom pl ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ hDupSc) ?_
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * g.sc)) .discarded
             (AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits g.sc))) ∗ _)) ?_
    refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w16)
      (a := pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * g.sc)) (dq := .discarded)
      (bs := AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits g.sc)))
      (by simp [envGet, List.getD, Option.getD_some,
          Val.as64, x86V4Arch, x86V4ArchWith, BitVec.zeroExtend, BitVec.truncate, hScAddr])
      (by simp [MemW.bytes, AsmCore.leBytes16]) ?_
    simp only [ProofLib.V4.Tactics.val_decodeLE_w16]
    wp_erased_steps
    have hScUnitsLt : Pure.sizeClassUnits g.sc ≤ 8192 := by
      have hAll : ∀ s : Fin 48, Pure.sizeClassUnits s.1 ≤ 8192 := by decide
      exact hAll ⟨g.sc, hSc48⟩
    have hIdxLe' : idx ≤ g.lastIdx := hIdxLe
    have hLast32' : g.lastIdx < 32 := hLast32
    have hTotLt16 : totalOff < 2 ^ 16 := Nat.lt_of_le_of_lt hTotLe (by decide)
    have hOffBnds : idx * Pure.sizeClassUnits g.sc ≤ totalOff ∧ totalOff < (idx + 1) * Pure.sizeClassUnits g.sc := by
      have hoff : offUnits < Pure.sizeClassUnits g.sc := uf.hoff_slotted hSc48
      by_cases hidx0 : idx = 0
      · subst hidx0; simp [totalOff]; omega
      · have hne0 : g.lastIdx ≠ 0 := by omega
        have hstr : g.stride = Pure.sizeClassStride g.sc :=
          Pure.groupStride_multi_slot hSc48 (Or.inl hne0)
        have hdiv : g.stride / 16 = Pure.sizeClassUnits g.sc := by
          rw [hstr]; unfold Pure.sizeClassStride Pure.UNIT; omega
        dsimp only [totalOff]; rw [hdiv, Nat.add_mul, Nat.one_mul]; omega
    have hSge : BitVec.sle
        (BitVec.truncate 32 (BitVec.ofNat 64 idx) * BitVec.zeroExtend 32 (BitVec.ofNat 16 (Pure.sizeClassUnits g.sc)))
        (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 16 totalOff))) = true := by
      have h1 : BitVec.truncate 32 (BitVec.ofNat 64 idx) *
          BitVec.zeroExtend 32 (BitVec.ofNat 16 (Pure.sizeClassUnits g.sc)) =
          BitVec.ofNat 32 (idx * Pure.sizeClassUnits g.sc) := by
        have hIdxLt : idx < 32 := hIdx32
        have hU : Pure.sizeClassUnits g.sc < 2 ^ 16 := by omega
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64), Nat.mod_eq_of_lt (by omega : idx < 2 ^ 32),
            Nat.mod_eq_of_lt hU, Nat.mod_eq_of_lt (by omega : Pure.sizeClassUnits g.sc < 2 ^ 32)]
      have h2 : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 16 totalOff)) = BitVec.ofNat 32 totalOff := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt hTotLt16, Nat.mod_eq_of_lt (by omega : totalOff < 2 ^ 64)]
      rw [h1, h2]
      have hB1 : idx * Pure.sizeClassUnits g.sc ≤ totalOff := hOffBnds.1
      have hB2 : totalOff < 2 ^ 31 := by omega
      have hSleNat : ∀ (a b : Nat), a ≤ b → b < 2 ^ 31 → BitVec.sle (BitVec.ofNat 32 a) (BitVec.ofNat 32 b) = true := by
        intro a b hab hb
        simp only [BitVec.sle, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : a < 2 ^ 32), Nat.mod_eq_of_lt (by omega : b < 2 ^ 32),
          show 2 * a < 2 ^ 32 by omega, show 2 * b < 2 ^ 32 by omega, ↓reduceIte]
        rw [decide_eq_true_eq]; exact Int.ofNat_le.mpr hab
      exact hSleNat _ _ hB1 hB2
    simp only [hSge, ↓reduceIte]
    -- B22: check `totalOff < (idx + 1) * size_classes[g.sc]` -> B27
    wp_erased_steps
    wp_erased_term
    have hSlt : BitVec.slt
        (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 16 totalOff)))
        (BitVec.truncate 32 (BitVec.ofNat 64 idx + 1#64) *
         BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 16 (Pure.sizeClassUnits g.sc)))) = true := by
      have h1 : BitVec.truncate 32 (BitVec.ofNat 64 idx + 1#64) *
          BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 16 (Pure.sizeClassUnits g.sc))) =
          BitVec.ofNat 32 ((idx + 1) * Pure.sizeClassUnits g.sc) := by
        have hIdxLt : idx < 32 := hIdx32
        have hU : Pure.sizeClassUnits g.sc < 2 ^ 16 := by omega
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : idx + 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : idx + 1 < 2 ^ 32),
            Nat.mod_eq_of_lt hU, Nat.mod_eq_of_lt (by omega : Pure.sizeClassUnits g.sc < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : Pure.sizeClassUnits g.sc < 2 ^ 32)]
      have h2 : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 16 totalOff)) = BitVec.ofNat 32 totalOff := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt hTotLt16, Nat.mod_eq_of_lt (by omega : totalOff < 2 ^ 64)]
      rw [h1, h2]
      have hB1 : totalOff < (idx + 1) * Pure.sizeClassUnits g.sc := hOffBnds.2
      have hB2 : (idx + 1) * Pure.sizeClassUnits g.sc < 2 ^ 31 := by
        have hIdxLt : idx < 32 := hIdx32
        have hLe : (idx + 1) * Pure.sizeClassUnits g.sc ≤ 32 * 8192 :=
          Nat.mul_le_mul (by omega) hScUnitsLt
        omega
      have hSltNat : ∀ (a b : Nat), a < b → b < 2 ^ 31 → BitVec.slt (BitVec.ofNat 32 a) (BitVec.ofNat 32 b) = true := by
        intro a b hab hb
        simp only [BitVec.slt, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : a < 2 ^ 32), Nat.mod_eq_of_lt (by omega : b < 2 ^ 32),
          show 2 * a < 2 ^ 32 by omega, show 2 * b < 2 ^ 32 by omega, ↓reduceIte]
        rw [decide_eq_true_eq]; exact Int.ofNat_lt.mpr hab
      exact hSltNat _ _ hB1 hB2
    simp only [hSlt, ↓reduceIte]
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((RODataAtomLoaded malloc_size_classesAtom pl ∗
            X86.ptsTo (ptr + 0xfffffffffffffffd#64) .full [ibByte] ∗
            X86.ptsTo (ptr + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
            X86.ptsTo (ptr + 0xfffffffffffffffc#64) .full [0#8] ∗
            X86.ptsTo g.groupAddr .full (AsmCore.leBytes64 g.metaAddr) ∗
            X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗
            X86.ptsTo (g.metaAddr + 24#64) .full (AsmCore.leBytes32 g.availMask) ∗
            X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 g.freedMask) ∗
            X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes64 flags) ∗
            X86.ptsTo (pl.atomAddr malloc_contextAtomId) .full (AsmCore.leBytes64 st.secret) ∗
            X86.ptsTo ma.base .full (AsmCore.leBytes64 st.secret) ∗
            Frest) ∗
           X86.ptsTo (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * g.sc)) .discarded
             (AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits g.sc))))) ?_
    exact X86.Entails.trans (X86.sepConj_elim_left _ _)
      (X86.Entails.trans (by sep_perm)
        (realloc_b27_stride_wp uf hSym2 hIbIdx32 hIdxZext64 (X86.Entails.trans (by sep_perm) hToB53)))
  · have hGt47 : BitVec.ult 0x2f#8 (BitVec.truncate 8 (BitVec.ofNat 32 g.sc)) = true := by
      rw [hSc63]; decide
    simp only [hGt47, ↓reduceIte]
    -- B25: `(flags16 &&& 0x0fc0#16) == 0x0fc0#16` -> B27
    wp_erased_steps
    wp_erased_term
    have hMmapMask : (BitVec.setWidth 16 (BitVec.setWidth 64 (BitVec.truncate 16 flags)) &&& 0x0fc0#16) = 0x0fc0#16 := by
      have hT : BitVec.setWidth 16 (BitVec.setWidth 64 (BitVec.truncate 16 flags)) = BitVec.truncate 16 flags := by
        apply BitVec.eq_of_toNat_eq; simp
      rw [hT]; dsimp only [flags]
      have hScEq : g.sc = 63 := hSc63
      rw [hScEq]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      unfold Pure.packMetaFlags
      simp only [BitVec.truncate, BitVec.getLsbD_and, BitVec.getLsbD_setWidth,
        BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat]
      by_cases hIn : 6 ≤ i ∧ i < 12
      · have h1 : (0x0fc0 : Nat).testBit i = true := by
          have hAll : ∀ j : Fin 6, (0x0fc0 : Nat).testBit (6 + j.1) = true := by decide
          simpa [show 6 + (i - 6) = i by omega] using hAll ⟨i - 6, by omega⟩
        have h2 : (63 : Nat).testBit (i - 6) = true :=
          (by decide : ∀ j : Fin 6, (63 : Nat).testBit j.1 = true) ⟨i - 6, by omega⟩
        simp [hi, show i < 64 by omega, show 6 ≤ i by omega, show i - 6 < 64 by omega, h1, h2]
      · have h1 : (0x0fc0 : Nat).testBit i = false := by
          have hAll : ∀ j : Fin 16, ¬(6 ≤ j.1 ∧ j.1 < 12) → (0x0fc0 : Nat).testBit j.1 = false := by decide
          exact hAll ⟨i, hi⟩ hIn
        simp [hi, h1]
    have hMmapMask' : (BitVec.setWidth 16 (BitVec.setWidth 64 (BitVec.setWidth 16 flags)) &&& 0x0fc0#16) = 0x0fc0#16 := by
      simpa only [BitVec.truncate] using hMmapMask
    have hMmapMask16 : (BitVec.setWidth 16 flags &&& 0x0fc0#16) = 0x0fc0#16 := by
      have hT : BitVec.setWidth 16 (BitVec.setWidth 64 (BitVec.setWidth 16 flags)) = BitVec.setWidth 16 flags := by
        apply BitVec.eq_of_toNat_eq; simp
      rwa [hT] at hMmapMask'
    simp only [W.bits, BitVec.zeroExtend, BitVec.truncate, L2.Fact.resolveAlias, L2.Fact.resolveAliasAux,
      List.length_nil, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      ↓reduceDIte, hMmapMask', beq_self_eq_true, ↓reduceIte]
    exact X86.Entails.trans (by sep_perm)
      (realloc_b27_stride_wp uf hSym2 hIbIdx32 hIdxZext64 (X86.Entails.trans (by sep_perm) hToB53))



end VerifiedLibraries.MallocngX86.Realloc
