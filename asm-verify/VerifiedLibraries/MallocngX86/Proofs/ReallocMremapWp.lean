/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.Program.Tiers
public import VerifiedLibraries.MallocngX86.Proofs.HeapInv
public import VerifiedLibraries.MallocngX86.Proofs.ReallocBase
public import VerifiedLibraries.MallocngX86.Proofs.ReallocMremap
public import VerifiedLibraries.MallocngX86.Generated.X86.LibcReallocCert

meta import Lean
meta import ProofLib.Core.V4.L2.Raise
meta import VerifiedLibraries.MallocngX86.Generated.X86.LibcReallocCert

import ProofLib.X86.ABI.Contract
import ProofLib.X86.Lowering.Cert
import ProofLib.X86.Sep.Tactics
import ProofLib.Core.V4.Tactics.ErasedStep
import VerifiedLibraries.Mallocng.Proofs.Pure.FreePure
import VerifiedLibraries.MallocngX86.Proofs.Spec
import VerifiedLibraries.MallocngX86.Proofs.Deps
import VerifiedLibraries.MallocngX86.Proofs.GetMeta
import VerifiedLibraries.MallocngX86.Proofs.MallocImplEnframe
import VerifiedLibraries.MallocngX86.Proofs.FreeImplDefs
import VerifiedLibraries.MallocngX86.Proofs.HeapOps
import VerifiedLibraries.MallocngX86.Proofs.Leaves
import VerifiedLibraries.MallocngX86.Proofs.V5Helpers

/-!
# `mremap` Grow-Path V5 WP Proofs for x86-64 `__libc_realloc` (`ReallocMremapWp`)

Proves the `sc = 63` `mremap` grow path (`B37..B48 -> B74 | B72`, `realloc_mremap_b37_wp`) in
parallel with `ReallocEntryWp` and `ReallocImpl`.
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

private theorem mremapL1_blocks_eq :
    libc_reallocL1Fn.blocks =
      libc_reallocL1Blocks_0 ++ (libc_reallocL1Blocks_1 ++ libc_reallocL1Blocks_2) := rfl

private theorem mremapL1_getElem?_of_s0 (bid : Nat) (hk : bid < 32) {b : V4Block}
    (h : libc_reallocL1Blocks_0[bid]? = some b) :
    libc_reallocL1Fn.blocks[bid]? = some b := by
  have h0 : libc_reallocL1Blocks_0.length = 32 := by decide +kernel
  rw [mremapL1_blocks_eq, List.getElem?_append_left (by omega)]
  exact h

private theorem mremapL1_getElem?_of_s1 (bid : Nat) (hlo : 32 ≤ bid) (hhi : bid < 64) {b : V4Block}
    (h : libc_reallocL1Blocks_1[bid - 32]? = some b) :
    libc_reallocL1Fn.blocks[bid]? = some b := by
  have h0 : libc_reallocL1Blocks_0.length = 32 := by decide +kernel
  have h1 : libc_reallocL1Blocks_1.length = 32 := by decide +kernel
  rw [mremapL1_blocks_eq, List.getElem?_append_right (by omega), h0,
      List.getElem?_append_left (by omega)]
  exact h

private theorem mremapL1_getElem?_of_s2 (bid : Nat) (hlo : 64 ≤ bid) {b : V4Block}
    (h : libc_reallocL1Blocks_2[bid - 64]? = some b) :
    libc_reallocL1Fn.blocks[bid]? = some b := by
  have h0 : libc_reallocL1Blocks_0.length = 32 := by decide +kernel
  have h1 : libc_reallocL1Blocks_1.length = 32 := by decide +kernel
  rw [mremapL1_blocks_eq, List.getElem?_append_right (by omega), h0,
      List.getElem?_append_right (by omega), h1,
      show bid - 32 - 32 = bid - 64 by omega]
  exact h

private theorem mremap_raiseBlock_getElem? (bid : Nat) {b0 bOut : V4Block}
    (hRo : libc_reallocL2Hints.rodata = [] ∨ L2.fnHasSyscall libc_reallocL1Fn = false)
    (hGet : libc_reallocL1Fn.blocks[bid]? = some b0)
    (hRaise : L2.raiseBlock .erased libc_reallocL2Hints b0 = bOut) :
    (L2.raiseFn .erased libc_reallocL1Fn libc_reallocL2Hints).blocks[bid]? = some bOut :=
  L2.raiseFn_blocks_getElem?_eq_of_raiseBlock .erased libc_reallocL1Fn libc_reallocL2Hints
    bid hRo hGet hRaise

section MremapEnterTactic
open Lean Meta Elab Tactic

private meta def qList (ty : Expr) (xs : List Expr) : Expr :=
  xs.foldr (fun x acc => mkApp3 (mkConst ``List.cons [0]) ty x acc) (mkApp (mkConst ``List.nil [0]) ty)

private meta def qNatList (xs : List Nat) : Expr := qList (mkConst ``Nat) (xs.map mkNatLit)
private meta def qBool (b : Bool) : Expr := if b then mkConst ``Bool.true else mkConst ``Bool.false
private meta def qBoolList (xs : List Bool) : Expr := qList (mkConst ``Bool) (xs.map qBool)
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
  | .int w => mkApp (mkConst ``Ty.int) (qW w) | .v128 => mkConst ``Ty.v128 | .bool => mkConst ``Ty.bool
private meta def qBinOp : BinOp → Expr
  | .add => mkConst ``BinOp.add | .sub => mkConst ``BinOp.sub | .mul => mkConst ``BinOp.mul
  | .mulhU => mkConst ``BinOp.mulhU | .mulhS => mkConst ``BinOp.mulhS | .udiv => mkConst ``BinOp.udiv
  | .sdiv => mkConst ``BinOp.sdiv | .urem => mkConst ``BinOp.urem | .srem => mkConst ``BinOp.srem
  | .and => mkConst ``BinOp.and | .or => mkConst ``BinOp.or | .xor => mkConst ``BinOp.xor
  | .shl => mkConst ``BinOp.shl | .lshr => mkConst ``BinOp.lshr | .ashr => mkConst ``BinOp.ashr
  | .rol => mkConst ``BinOp.rol | .ror => mkConst ``BinOp.ror
private meta def qUnOp : UnOp → Expr
  | .neg => mkConst ``UnOp.neg | .not => mkConst ``UnOp.not | .clz => mkConst ``UnOp.clz
  | .ctz => mkConst ``UnOp.ctz | .popcnt => mkConst ``UnOp.popcnt | .bswap => mkConst ``UnOp.bswap | .rbit => mkConst ``UnOp.rbit
private meta def qCmpPred : CmpPred → Expr
  | .eq => mkConst ``CmpPred.eq | .ne => mkConst ``CmpPred.ne | .ult => mkConst ``CmpPred.ult
  | .ule => mkConst ``CmpPred.ule | .ugt => mkConst ``CmpPred.ugt | .uge => mkConst ``CmpPred.uge
  | .slt => mkConst ``CmpPred.slt | .sle => mkConst ``CmpPred.sle | .sgt => mkConst ``CmpPred.sgt | .sge => mkConst ``CmpPred.sge
private meta def qOvfPred : OvfPred → Expr
  | .addU => mkConst ``OvfPred.addU | .addS => mkConst ``OvfPred.addS | .subU => mkConst ``OvfPred.subU
  | .subS => mkConst ``OvfPred.subS | .mulU => mkConst ``OvfPred.mulU | .mulS => mkConst ``OvfPred.mulS | .negS => mkConst ``OvfPred.negS
private meta def qAtomOrd : AtomOrd → Expr
  | .relaxed => mkConst ``AtomOrd.relaxed | .acquire => mkConst ``AtomOrd.acquire
  | .release => mkConst ``AtomOrd.release | .acqRel => mkConst ``AtomOrd.acqRel | .seqCst => mkConst ``AtomOrd.seqCst
private meta def qRmwOp : RmwOp → Expr
  | .xchg => mkConst ``RmwOp.xchg | .add => mkConst ``RmwOp.add | .sub => mkConst ``RmwOp.sub
  | .and => mkConst ``RmwOp.and | .or => mkConst ``RmwOp.or | .xor => mkConst ``RmwOp.xor
  | .umax => mkConst ``RmwOp.umax | .umin => mkConst ``RmwOp.umin | .smax => mkConst ``RmwOp.smax | .smin => mkConst ``RmwOp.smin
private meta def qCorePureOp : CorePureOp → Expr
  | .const w v => mkApp2 (mkConst ``CorePureOp.const) (qW w) (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit w.bits) (mkNatLit v.toNat))
  | .const128 v => mkApp (mkConst ``CorePureOp.const128) (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 128) (mkNatLit v.toNat))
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
  | .boolNot => mkConst ``CorePureOp.boolNot | .boolAnd => mkConst ``CorePureOp.boolAnd
  | .boolOr => mkConst ``CorePureOp.boolOr | .boolXor => mkConst ``CorePureOp.boolXor
private meta def qOp : Op → Expr
  | .pure pop args => mkApp2 (mkConst ``Op.pure) (qCorePureOp pop) (qNatList args)
  | .undef ty => mkApp (mkConst ``Op.undef) (qTy ty)
  | .assert c => mkApp (mkConst ``Op.assert) (mkNatLit c)
  | .load w a => mkApp2 (mkConst ``Op.load) (qMemW w) (mkNatLit a)
  | .store w a v => mkApp3 (mkConst ``Op.store) (qMemW w) (mkNatLit a) (mkNatLit v)
  | .loadAtm w o a => mkApp3 (mkConst ``Op.loadAtm) (qMemW w) (qAtomOrd o) (mkNatLit a)
  | .storeAtm w o a v => mkApp4 (mkConst ``Op.storeAtm) (qMemW w) (qAtomOrd o) (mkNatLit a) (mkNatLit v)
  | .rmwAtm op w o a v => mkApp5 (mkConst ``Op.rmwAtm) (qRmwOp op) (qMemW w) (qAtomOrd o) (mkNatLit a) (mkNatLit v)
  | .casAtm w os of a e d => mkAppN (mkConst ``Op.casAtm) #[qMemW w, qAtomOrd os, qAtomOrd of, mkNatLit a, mkNatLit e, mkNatLit d]
  | .loadExcl w o a => mkApp3 (mkConst ``Op.loadExcl) (qMemW w) (qAtomOrd o) (mkNatLit a)
  | .storeExcl w o a v => mkApp4 (mkConst ``Op.storeExcl) (qMemW w) (qAtomOrd o) (mkNatLit a) (mkNatLit v)
  | .call s cc args => mkApp3 (mkConst ``Op.call) (mkNatLit s) (mkNatLit cc) (qNatList args)
  | .callInd t cc args => mkApp3 (mkConst ``Op.callInd) (mkNatLit t) (mkNatLit cc) (qNatList args)
  | .syscall nr args => mkApp2 (mkConst ``Op.syscall) (mkNatLit nr) (qNatList args)
  | .isaRaw id args => mkApp2 (mkConst ``Op.isaRaw) (mkNatLit id) (qNatList args)
private meta def qOpList (ops : List Op) : Expr := qList (mkConst ``Op) (ops.map qOp)
private meta def qTargetPair (p : BlockId × List VarId) : Expr :=
  mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``Nat) (mkApp (mkConst ``List [0]) (mkConst ``Nat)) (mkNatLit p.1) (qNatList p.2)
private meta def qTerm : ProofLib.V4.Term → Expr
  | .br t args => mkApp2 (mkConst ``ProofLib.V4.Term.br) (mkNatLit t) (qNatList args)
  | .condBr c tb ta eb ea => mkApp5 (mkConst ``ProofLib.V4.Term.condBr) (mkNatLit c) (mkNatLit tb) (qNatList ta) (mkNatLit eb) (qNatList ea)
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
private meta def mkRefl (ty e : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [1]) ty e
private meta def mkNatLtProof (a b : Nat) : Expr :=
  mkApp3 (mkConst ``of_decide_eq_true)
    (mkApp4 (mkConst ``LT.lt [0]) (mkConst ``Nat) (mkConst ``instLTNat) (mkNatLit a) (mkNatLit b))
    (mkApp2 (mkConst ``Nat.decLt) (mkNatLit a) (mkNatLit b)) (mkRefl (mkConst ``Bool) (mkConst ``Bool.true))
private meta def mkNatLeProof (a b : Nat) : Expr :=
  mkApp3 (mkConst ``of_decide_eq_true)
    (mkApp4 (mkConst ``LE.le [0]) (mkConst ``Nat) (mkConst ``instLENat) (mkNatLit a) (mkNatLit b))
    (mkApp2 (mkConst ``Nat.decLe) (mkNatLit a) (mkNatLit b)) (mkRefl (mkConst ``Bool) (mkConst ``Bool.true))

private meta def buildMremapStoreCoalesceStep (b : V4Block) (bE : Expr) : MetaM (V4Block × Expr × Expr × Bool) := do
  let natTy := mkConst ``Nat; let boolTy := mkConst ``Bool
  let listOpTy := mkApp (mkConst ``List [0]) (mkConst ``Op); let termTy := mkConst ``ProofLib.V4.Term
  let c0 := L2.countStores b.ops
  if c0 == 0 then
    return (b, bE, mkApp2 (mkConst ``L2.storeCoalesceBlockStep_of_countStores_zero) bE (mkRefl natTy (mkNatLit 0)), false)
  let ops1 := L2.hoistPurePastStoresAux b.ops []
  let ops1E := qOpList ops1; let hHoist := mkRefl listOpTy ops1E
  let (ops', term') := L2.storeCoalesceOps [] ops1 b.term
  let ops'E := qOpList ops'; let term'E := qTerm term'
  let pairTy := mkApp2 (mkConst ``Prod [0, 0]) listOpTy termTy
  let hCoal := mkRefl pairTy (mkApp4 (mkConst ``Prod.mk [0, 0]) listOpTy termTy ops'E term'E)
  let c' := L2.countStores ops'; let c0E := mkNatLit c0; let c'E := mkNatLit c'
  let hC0 := mkRefl natTy c0E; let hC' := mkRefl natTy c'E
  if c' < c0 then
    let b' : V4Block := { b with ops := ops', term := term' }
    let b'E := mkApp3 (mkConst ``V4Block.mk) (qList (mkConst ``Ty) (b.params.map qTy)) ops'E term'E
    return (b', b'E, mkAppN (mkConst ``L2.storeCoalesceBlockStep_eq_changed)
      #[bE, ops1E, ops'E, term'E, c0E, c'E, hHoist, hCoal, hC0, hC', mkRefl boolTy (mkConst ``Bool.true)], true)
  else
    return (b, bE, mkAppN (mkConst ``L2.storeCoalesceBlockStep_eq_unchanged)
      #[bE, ops1E, ops'E, term'E, c0E, c'E, hHoist, hCoal, hC0, hC', mkRefl boolTy (mkConst ``Bool.false)], false)

private meta def buildMremapPassStep (p : L2.L2PassKind) (b : V4Block) (bE : Expr) : MetaM (V4Block × Expr × Expr) := do
  let lmE := mkConst ``LeakModel.erased; let hintsE := mkConst ``libc_reallocL2Hints
  let hints := libc_reallocL2Hints; let blkTy := mkConst ``V4Block; let boolTy := mkConst ``Bool; let natTy := mkConst ``Nat
  match p with
  | .rodataConstFold =>
      if hints.rodata.isEmpty then
        let roTy := mkApp (mkConst ``List [0]) (mkConst ``L2.RodataEntry)
        return (b, bE, mkApp4 (mkConst ``L2.runL2PassBlock_rodata_empty) lmE hintsE bE
          (mkRefl roTy (mkApp (mkConst ``List.nil [0]) (mkConst ``L2.RodataEntry))))
      let b' := L2.runL2PassBlock .erased hints p b; let b'E := qV4Block b'
      return (b', b'E, mkRefl blkTy b'E)
  | .explodedFlagCmpFusion =>
      if !L2.blockCanTriggerExplodedFlags .erased b then
        return (b, bE, mkApp4 (mkConst ``L2.runL2PassBlock_explodedFlags_noop) lmE hintsE bE (mkRefl boolTy (mkConst ``Bool.false)))
      let b' := L2.runL2PassBlock .erased hints p b; let b'E := qV4Block b'
      return (b', b'E, mkRefl blkTy b'E)
  | .partialRegInsertFold =>
      if !L2.blockCanTriggerPartialReg b then
        return (b, bE, mkApp4 (mkConst ``L2.runL2PassBlock_partialReg_noop) lmE hintsE bE (mkRefl boolTy (mkConst ``Bool.false)))
      let b' := L2.runL2PassBlock .erased hints p b; let b'E := qV4Block b'
      return (b', b'E, mkRefl blkTy b'E)
  | .algebraicSimplify =>
      let b' := L2.runL2PassBlock .erased hints p b; let b'E := qV4Block b'
      return (b', b'E, mkRefl blkTy b'E)
  | .storeCoalesce =>
      let hEn := mkRefl boolTy (mkConst ``Bool.true)
      if L2.countStores b.ops == 0 then
        return (b, bE, mkApp4 (mkConst ``L2.runL2PassBlock_storeCoalesce_erased_of_countStores_zero) hintsE bE hEn (mkRefl natTy (mkNatLit 0)))
      let (b1, b1E, h1, ch1) ← buildMremapStoreCoalesceStep b bE
      if !ch1 then
        return (b, bE, mkApp5 (mkConst ``L2.runL2PassBlock_storeCoalesce_erased_eq) hintsE bE bE hEn
          (mkApp2 (mkConst ``L2.storeCoalesceBlock_of_step_eq_self) bE h1))
      let (b2, b2E, h2, ch2) ← buildMremapStoreCoalesceStep b1 b1E
      let (_b3, b3E, h3, b4, b4E, h4) ←
        if !ch2 then pure (b1, b1E, h2, b1, b1E, h2)
        else
          let (b3', b3'E, h3', ch3) ← buildMremapStoreCoalesceStep b2 b2E
          if !ch3 then pure (b2, b2E, h3', b2, b2E, h3')
          else
            let (b4', b4'E, h4', _) ← buildMremapStoreCoalesceStep b3' b3'E
            pure (b3', b3'E, h3', b4', b4'E, h4')
      let hAll := mkAppN (mkConst ``L2.storeCoalesceBlock_eq) #[bE, b1E, b2E, b3E, b4E, h1, h2, h3, h4]
      return (b4, b4E, mkApp5 (mkConst ``L2.runL2PassBlock_storeCoalesce_erased_eq) hintsE bE b4E hEn hAll)
  | .deadCodeElim =>
      let rawTable := L2.rawTableLookup hints.rawTable
      let rawTableE := mkApp (mkConst ``L2.rawTableLookup) (mkApp (mkConst ``L2.L2Hints.rawTable) hintsE)
      let plan := L2.computeDcePlan .erased rawTable b
      let listBoolTy := mkApp (mkConst ``List [0]) boolTy; let planE := qBoolList plan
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
                (mkApp2 (mkConst ``Option.some [0]) pairTy (mkApp4 (mkConst ``Prod.mk [0, 0]) listOpTy listBoolTy ops'E maskEndE))
              let hTerm := mkRefl (mkApp (mkConst ``Option [0]) (mkConst ``ProofLib.V4.Term))
                (mkApp2 (mkConst ``Option.some [0]) (mkConst ``ProofLib.V4.Term) term'E)
              let bOut : V4Block := { b with ops := ops', term := term' }
              let bOutE := mkApp3 (mkConst ``V4Block.mk) (qList (mkConst ``Ty) (b.params.map qTy)) ops'E term'E
              let hDce := mkAppN (mkConst ``L2.dceBlock_eq) #[lmE, rawTableE, bE, planE, maskEndE, ops'E, term'E, hPlan, hOps, hTerm]
              return (bOut, bOutE, mkApp5 (mkConst ``L2.runL2PassBlock_dce_eq) lmE hintsE bE bOutE hDce)
          | none => let bOut := L2.runL2PassBlock .erased hints p b; let bOutE := qV4Block bOut; return (bOut, bOutE, mkRefl blkTy bOutE)
      | none => let bOut := L2.runL2PassBlock .erased hints p b; let bOutE := qV4Block bOut; return (bOut, bOutE, mkRefl blkTy bOutE)

private meta def getOrBuildMremapBlk (bid : Nat) : MetaM (Expr × Expr) := do
  let b0Opt :=
    if bid < 32 then libc_reallocL1Blocks_0[bid]?
    else if bid < 64 then libc_reallocL1Blocks_1[bid - 32]?
    else libc_reallocL1Blocks_2[bid - 64]?
  let some b0 := b0Opt | throwError "mremap_enter: block {bid} out of range"
  let b0E := qV4Block b0; let optBlkTy := mkApp (mkConst ``Option [0]) (mkConst ``V4Block)
  let hShardRefl := mkRefl optBlkTy (mkApp2 (mkConst ``Option.some [0]) (mkConst ``V4Block) b0E)
  let hGet : Expr :=
    if bid < 32 then mkApp4 (mkConst ``mremapL1_getElem?_of_s0) (mkNatLit bid) (mkNatLtProof bid 32) b0E hShardRefl
    else if bid < 64 then mkApp5 (mkConst ``mremapL1_getElem?_of_s1) (mkNatLit bid) (mkNatLeProof 32 bid) (mkNatLtProof bid 64) b0E hShardRefl
    else mkApp4 (mkConst ``mremapL1_getElem?_of_s2) (mkNatLit bid) (mkNatLeProof 64 bid) b0E hShardRefl
  let lmE := mkConst ``LeakModel.erased; let hintsE := mkConst ``libc_reallocL2Hints; let fn1E := mkConst ``libc_reallocL1Fn
  let roTy := mkApp (mkConst ``List [0]) (mkConst ``L2.RodataEntry); let nilRo := mkApp (mkConst ``List.nil [0]) (mkConst ``L2.RodataEntry)
  let roProp := mkApp3 (mkConst ``Eq [1]) roTy (mkApp (mkConst ``L2.L2Hints.rodata) hintsE) nilRo
  let noSysProp := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) (mkApp (mkConst ``L2.fnHasSyscall) fn1E) (mkConst ``Bool.false)
  let hRo := if libc_reallocL2Hints.rodata.isEmpty then mkApp3 (mkConst ``Or.inl) roProp noSysProp (mkRefl roTy nilRo)
    else mkApp3 (mkConst ``Or.inr) roProp noSysProp (mkRefl (mkConst ``Bool) (mkConst ``Bool.false))
  let mut cur := b0; let mut curE := b0E; let mut steps : Array (Expr × Expr × Expr × Expr) := #[]
  for p in libc_reallocL2Hints.passes do
    let (next, nextE, hStep) ← buildMremapPassStep p cur curE
    steps := steps.push (qL2PassKind p, curE, nextE, hStep); cur := next; curE := nextE
  let bOutE := curE; let passTy := mkConst ``L2.L2PassKind
  let mut hChain := mkApp3 (mkConst ``L2.foldl_runL2PassBlock_nil) lmE hintsE bOutE
  let mut remPs := mkApp (mkConst ``List.nil [0]) passTy
  for idx in [:steps.size] do
    let (pE, bInE, bNextE, hStep) := steps[steps.size - 1 - idx]!
    hChain := mkAppN (mkConst ``L2.foldl_runL2PassBlock_cons) #[lmE, hintsE, pE, remPs, bInE, bNextE, bOutE, hStep, hChain]
    remPs := mkApp3 (mkConst ``List.cons [0]) passTy pE remPs
  let hRaise := mkAppN (mkConst ``L2.raiseBlock_eq) #[lmE, hintsE, remPs, b0E, bOutE, mkRefl (mkApp (mkConst ``List [0]) passTy) remPs, hChain]
  let hBlk := mkAppN (mkConst ``mremap_raiseBlock_getElem?) #[mkNatLit bid, b0E, bOutE, hRo, hGet, hRaise]
  let fnE := mkApp3 (mkConst ``L2.raiseFn) lmE fn1E hintsE
  let lhsLookup ← mkAppM ``GetElem?.getElem? #[mkApp (mkConst ``V4Fn.blocks) fnE, mkNatLit bid]
  let hBlkTy := mkApp3 (mkConst ``Eq [1]) optBlkTy lhsLookup (mkApp2 (mkConst ``Option.some [0]) (mkConst ``V4Block) bOutE)
  let auxName ← mkAuxDeclName `mremapBlk
  addDecl (.thmDecl { name := auxName, levelParams := [], type := hBlkTy, value := hBlk })
  return (bOutE, mkConst auxName)

private meta partial def unpackValList (e : Expr) (acc : Array Expr := #[]) : Option (Array Expr) :=
  let eC := e.consumeMData
  if eC.isAppOfArity ``List.nil 1 then some acc
  else if eC.isAppOfArity ``List.cons 3 then unpackValList eC.getAppArgs[2]! (acc.push eC.getAppArgs[1]!)
  else none

private meta def evalMremapEnter : TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let gType := (← instantiateMVars (← g.getType)).consumeMData
    let some (lhs, rhs0) :=
      if gType.isAppOfArity ``AtomSep.IPM.IpmLogic.Entails 4 then some (gType.getAppArgs[2]!, gType.getAppArgs[3]!)
      else if gType.isAppOfArity ``X86.Entails 2 then some (gType.getAppArgs[0]!, gType.getAppArgs[1]!)
      else none | throwError "mremap_enter: expected Entails goal"
    let rhs := (← whnfR rhs0.consumeMData).consumeMData
    let args := rhs.getAppArgs
    if rhs.getAppFn.constName? != some ``wpBlockTerm then throwError "mremap_enter: expected wpBlockTerm"
    let arch := args[1]!; let envCtx := args[3]!; let cfg := args[4]!
    let fnExpr := args[5]!; let ab := args[6]!; let post := args[7]!
    let tailPost := args[8]!; let onExit := args[9]!; let blkId := args[10]!; let blkArgs := args[11]!
    let some bid := (← whnfR blkId).nat? | throwError "mremap_enter: block id is not a nat literal: {blkId}"
    let (bOutE, hBlk) ← getOrBuildMremapBlk bid
    let propTy := mkConst ``X86.SepProp; let valTy := mkConst ``Val
    let listValTy := mkApp (mkConst ``List [0]) valTy; let logicE := mkApp2 (mkConst ``V4Arch.logic) propTy (mkConst ``x86V4Arch)
    let revArgs := match unpackValList blkArgs with
      | some elems => qList valTy elems.reverse.toList
      | none => mkApp2 (mkConst ``List.reverse [0]) valTy blkArgs
    let blkOps := bOutE.getAppArgs[1]!; let blkTerm := bOutE.getAppArgs[2]!
    let jumpFn := mkAppN (mkConst ``wpBlockTerm) #[propTy, arch, mkConst ``LeakModel.erased, envCtx, cfg, fnExpr, ab, post, tailPost, onExit]
    let kExpr := Expr.lam `env' listValTy
      (mkAppN (mkConst ``wpTerm) #[propTy, arch, mkConst ``LeakModel.erased, envCtx, blkId, jumpFn, post, tailPost, blkTerm, Expr.bvar 0]) .default
    let bodyWp := mkAppN (mkConst ``wpOps) #[propTy, arch, mkConst ``LeakModel.erased, envCtx, cfg, ab, onExit, blkOps, revArgs, kExpr]
    let mv ← mkFreshExprMVar (mkApp4 (mkConst ``AtomSep.IPM.IpmLogic.Entails) propTy logicE lhs bodyWp)
    let pf := mkAppN (mkConst ``ProofLib.V4.Tactics.wpBlockTerm_enter_erased)
      #[propTy, arch, envCtx, cfg, fnExpr, ab, post, tailPost, onExit, blkId, bOutE, blkArgs, lhs, hBlk, mv]
    g.assign pf; replaceMainGoal [mv.mvarId!]

end MremapEnterTactic

/-! ## 4. `mremap` Grow Path (`B37..B48 -> B74 | B72`) -/

/-- `B46 -> B74` header-byte update kernel for `mremap`. -/
private theorem realloc_set_size_b46_wp
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : ProofLib.X86.V4.X86CallCfg}
    {ab : AllocaId → BitVec 64}
    {post : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect X86.X86DivW) → Prop}
    {newPtr : BitVec 64} {hdrByte newHdrByte : BitVec 8} {hiVal : BitVec 64} {R : X86.SepProp}
    (hByteEq : BitVec.truncate 8 ((BitVec.zeroExtend 32 hdrByte &&& 0x1f#32) + BitVec.truncate 32 hiVal) = newHdrByte)
    (hFin : (X86.ptsTo (newPtr + 0xfffffffffffffffd#64) .full [newHdrByte] ∗ R) ⊢ post [.int .w64 newPtr]) :
    (X86.ptsTo (newPtr + 0xfffffffffffffffd#64) .full [hdrByte] ∗ R) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg libc_reallocCert.l2Fn ab post post onExit 46
        [.int .w64 hiVal, .int .w64 newPtr] := by
  wp_erased_steps
  rw [hByteEq]
  change _ ⊢ wpTerm x86V4Arch .erased envCtx 46
    (wpBlockTerm x86V4Arch .erased envCtx cfg libc_reallocCert.l2Fn ab post post onExit) post post
    (Term.br 74 [11]) _
  wp_erased_term
  wp_erased_steps
  exact hFin

/-- `set_size` slack update kernel for `mremap` (`B44` -> `B48`/`B45` -> `B46` -> `B74`). -/
private theorem realloc_set_size_b44_wp
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : ProofLib.X86.V4.X86CallCfg}
    {ab : AllocaId → BitVec 64}
    {post : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect X86.X86DivW) → Prop}
    {newPtr newSlotEnd : BitVec 64} {newReq rem idx : Nat}
    {hdrByte : BitVec 8} {Rextra : X86.SepProp}
    (hIdx : idx < 32)
    (hLo : (hdrByte &&& 0x1f#8) = BitVec.ofNat 8 idx)
    (hRemPos : 0 < rem)
    (hRemLt : rem < 2 ^ 31)
    (hEndEq : newSlotEnd = newPtr + BitVec.ofNat 64 (newReq + rem))
    (hPost :
      (X86.ptsTo (newPtr + 0xfffffffffffffffd#64) .full [Pure.ibHdrByte idx rem] ∗
       activeSlotSuffixSep (newPtr + BitVec.ofNat 64 newReq) newSlotEnd rem ∗ Rextra) ⊢
        post [.int .w64 newPtr]) :
    (X86.ptsTo (newPtr + 0xfffffffffffffffd#64) .full [hdrByte] ∗
     X86.ptsToUninit (newPtr + BitVec.ofNat 64 newReq) rem ∗
     Rextra) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg libc_reallocCert.l2Fn ab post post onExit 44
        [.int .w64 (BitVec.ofNat 64 rem), .int .w64 newSlotEnd, .int .w64 newPtr] := by
  have hLo8 : BitVec.truncate 8 (BitVec.zeroExtend 32 hdrByte &&& 0x1f#32) = BitVec.ofNat 8 idx := by
    have hAll : ∀ b : BitVec 8, BitVec.truncate 8 (BitVec.zeroExtend 32 b &&& 0x1f#32) = b &&& 0x1f#8 := by
      decide
    rw [hAll, hLo]
  have hTagByte : ∀ (hiVal : BitVec 64) (tag : Nat),
      tag < 8 →
      BitVec.truncate 8 (BitVec.truncate 32 hiVal) = BitVec.ofNat 8 (tag * 32) →
      BitVec.truncate 8 ((BitVec.zeroExtend 32 hdrByte &&& 0x1f#32) + BitVec.truncate 32 hiVal) =
        BitVec.ofNat 8 (idx ||| (tag <<< 5)) := by
    intro hiVal tag hTag hHi
    have hAdd : BitVec.truncate 8 ((BitVec.zeroExtend 32 hdrByte &&& 0x1f#32) + BitVec.truncate 32 hiVal) =
        BitVec.ofNat 8 idx + BitVec.ofNat 8 (tag * 32) := by
      rw [← hLo8, ← hHi]; bv_omega
    rw [hAdd]
    have hOr : idx ||| (tag <<< 5) = idx + tag * 32 := by
      have hAll : ∀ a : Fin 32, ∀ t : Fin 8, (a.1 ||| (t.1 <<< 5)) = a.1 + t.1 * 32 := by decide
      exact hAll ⟨idx, hIdx⟩ ⟨tag, hTag⟩
    rw [hOr, BitVec.ofNat_add]
  have hNegOff :
      newSlotEnd + BitVec.signExtend 64 (0#32 - BitVec.truncate 32 (BitVec.ofNat 64 rem)) =
        newPtr + BitVec.ofNat 64 newReq := by
    have hT : BitVec.truncate 32 (BitVec.ofNat 64 rem) = BitVec.ofNat 32 rem := by bv_omega
    have hSE : BitVec.signExtend 64 (0#32 - BitVec.ofNat 32 rem) = 0#64 - BitVec.ofNat 64 rem := by
      have h1 : (0#32 - BitVec.ofNat 32 rem).toNat = 2 ^ 32 - rem := by
        rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
      have h2 : (BitVec.signExtend 64 (0#32 - BitVec.ofNat 32 rem)).toNat = 2 ^ 64 - rem := by
        rw [BitVec.signExtend, BitVec.toNat_ofInt]
        have hI : (0#32 - BitVec.ofNat 32 rem).toInt = -(rem : Int) := by
          rw [BitVec.toInt_eq_toNat_cond, h1]
          split <;> omega
        rw [hI]; omega
      apply BitVec.eq_of_toNat_eq; rw [h2, BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
    rw [hT, hSE, hEndEq, BitVec.ofNat_add]; bv_omega
  -- Step `B44`: split first byte of `ptsToUninit (newPtr + newReq) rem`, store `0#8`
  have hSplit1 : X86.ptsToUninit (newPtr + BitVec.ofNat 64 newReq) rem =
      (X86.ptsToUninit (newPtr + BitVec.ofNat 64 newReq) 1 ∗
       X86.ptsToUninit (newPtr + BitVec.ofNat 64 newReq + 1#64) (rem - 1)) := by
    conv => lhs; rw [show rem = 1 + (rem - 1) by omega]
    exact X86.ptsToUninit_add (n := 1) (m := rem - 1) (by omega)
  rw [hSplit1]
  wp_erased_enter
  repeat wp_erased_pure
  simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    ↓reduceDIte, W.bits, hNegOff]
  refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsToUninit (newPtr + BitVec.ofNat 64 newReq) 1 ∗
           (X86.ptsTo (newPtr + 0xfffffffffffffffd#64) .full [hdrByte] ∗
            X86.ptsToUninit (newPtr + BitVec.ofNat 64 newReq + 1#64) (rem - 1) ∗ Rextra))) ?_
  refine ProofLib.V4.Tactics.wpOps_store_uninit_erased (A := x86V4Arch) (w := .w8)
      (a := newPtr + BitVec.ofNat 64 newReq) ?_ ?_
  · simp [envGet, List.getD, Val.as64]
  · simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some,
      ProofLib.V4.Tactics.val_encodeLE_w8]
    wp_erased_steps
    wp_erased_term
    have hT32Rem : BitVec.truncate 32 (BitVec.ofNat 64 rem) = BitVec.ofNat 32 rem := by bv_omega
    by_cases hLe4 : rem ≤ 4
    · have hCond : BitVec.sle (BitVec.truncate 32 (BitVec.ofNat 64 rem)) 4#32 = true := by
        rw [hT32Rem, BitVec.sle_iff_toInt_le, BitVec.toInt_eq_toNat_cond, show (4#32).toInt = 4 from rfl]
        simp only [BitVec.toNat_ofNat]; split <;> omega
      simp only [show BitVec.truncate 32 4#64 = 4#32 from rfl, hCond, ↓reduceIte]
      -- Step `B48` -> `B46`
      wp_erased_steps
      wp_erased_term
      have hByteEq :
          BitVec.truncate 8
            ((BitVec.zeroExtend 32 hdrByte &&& 0x1f#32) +
             BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 rem) <<< 5#32))) =
          Pure.ibHdrByte idx rem := by
        unfold Pure.ibHdrByte Pure.ibHdrTag5
        simp only [hLe4, show (rem == 0) = false from beq_false_of_ne (by omega), Bool.false_eq_true, ↓reduceIte,
          Nat.mod_eq_of_lt hIdx]
        refine hTagByte (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 rem) <<< 5#32)) rem (by omega) ?_
        have hAll : ∀ r : Fin 5,
            BitVec.truncate 8 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 r.1) <<< 5#32))) =
            BitVec.ofNat 8 (r.1 * 32) := by decide
        exact hAll ⟨rem, by omega⟩
      refine X86.Entails.trans ?_
        (realloc_set_size_b46_wp hByteEq (R := activeSlotSuffixSep (newPtr + BitVec.ofNat 64 newReq) newSlotEnd rem ∗ Rextra) hPost)
      refine X86.Entails.of_eq ?_
      have hNe0 : (rem == 0) = false := beq_false_of_ne (by omega)
      unfold activeSlotSuffixSep
      simp only [hNe0, Bool.false_eq_true, ↓reduceIte, hLe4]
      change _ = (X86.ptsTo (newPtr + 0xfffffffffffffffd#64) .full [hdrByte] ∗
        ((X86.ptsTo (newPtr + BitVec.ofNat 64 newReq) .full [0#8] ∗
          X86.ptsToUninit (newPtr + BitVec.ofNat 64 newReq + 1#64) (rem - 1)) ∗ Rextra))
      sep_perm
    · have hCond : BitVec.sle (BitVec.truncate 32 (BitVec.ofNat 64 rem)) 4#32 = false := by
        rw [hT32Rem, Bool.eq_false_iff]; intro h
        rw [BitVec.sle_iff_toInt_le, BitVec.toInt_eq_toNat_cond, show (4#32).toInt = 4 from rfl] at h
        simp only [BitVec.toNat_ofNat] at h; split at h <;> omega
      simp only [show BitVec.truncate 32 4#64 = 4#32 from rfl, hCond, Bool.false_eq_true, ↓reduceIte]
      have hByteEq5 :
          BitVec.truncate 8 ((BitVec.zeroExtend 32 hdrByte &&& 0x1f#32) + BitVec.truncate 32 0xffffffa0#64) =
          Pure.ibHdrByte idx rem := by
        unfold Pure.ibHdrByte Pure.ibHdrTag5
        simp only [hLe4, show (rem == 0) = false from beq_false_of_ne (by omega), Bool.false_eq_true, ↓reduceIte,
          Nat.mod_eq_of_lt hIdx]
        exact hTagByte 0xffffffa0#64 5 (by omega) (by decide)
      by_cases hEq5 : rem = 5
      · subst hEq5
        have hEnd4 : newSlotEnd + 0xfffffffffffffffc#64 = newPtr + BitVec.ofNat 64 newReq + 1#64 := by
          rw [hEndEq, BitVec.ofNat_add]; bv_omega
        have hEnd5 : newSlotEnd + 0xfffffffffffffffb#64 = newPtr + BitVec.ofNat 64 newReq := by
          rw [hEndEq, BitVec.ofNat_add]; bv_omega
        wp_erased_enter
        repeat wp_erased_pure
        refine X86.Entails.trans (by sep_perm :
            _ ⊢ (X86.ptsToUninit (newPtr + BitVec.ofNat 64 newReq + 1#64) 4 ∗
                 (X86.ptsTo (newPtr + 0xfffffffffffffffd#64) .full [hdrByte] ∗
                  X86.ptsTo (newPtr + BitVec.ofNat 64 newReq) .full [0#8] ∗ Rextra))) ?_
        refine ProofLib.V4.Tactics.wpOps_store_uninit_erased (A := x86V4Arch) (w := .w32)
            (a := newPtr + BitVec.ofNat 64 newReq + 1#64) ?_ ?_
        · simp [envGet, List.getD, Val.as64, hEnd4]
        · simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some,
            ProofLib.V4.Tactics.val_encodeLE_w32]
          rw [← hEnd5]
          repeat wp_erased_pure
          refine X86.Entails.trans (by sep_perm :
              _ ⊢ (X86.ptsTo (newSlotEnd + 0xfffffffffffffffb#64) .full [0#8] ∗
                   (X86.ptsTo (newSlotEnd + 0xfffffffffffffffb#64 + 1#64) .full (AsmCore.leBytes32 (BitVec.truncate 32 5#64)) ∗
                    X86.ptsTo (newPtr + 0xfffffffffffffffd#64) .full [hdrByte] ∗ Rextra))) ?_
          refine ProofLib.V4.Tactics.wpOps_store_full_pulled_erased (A := x86V4Arch) (w := .w8)
            (a := newSlotEnd + 0xfffffffffffffffb#64) (oldBs := [0#8])
            rfl rfl (by simp [envGet, List.getD, Val.as64]) rfl ?_
          simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some,
            ProofLib.V4.Tactics.val_encodeLE_w8]
          wp_erased_steps
          wp_erased_term
          have hJoin5 :
              (X86.ptsTo (newSlotEnd - 5#64) .full [0#8] ∗
               X86.ptsTo (newSlotEnd - 4#64) .full (AsmCore.leBytes32 5#32)) =
              X86.ptsTo (newSlotEnd - 5#64) .full ([0#8] ++ AsmCore.leBytes32 5#32) := by
            rw [X86.ptsTo_append (by decide),
              show BitVec.ofNat 64 ([0#8] : List (BitVec 8)).length = 1#64 from rfl]
            have ha : newSlotEnd - 5#64 + 1#64 = newSlotEnd - 4#64 := by bv_omega
            rw [ha]
          have hE5 : newSlotEnd + 0xfffffffffffffffb#64 = newSlotEnd - 5#64 := by bv_omega
          have hE4 : newSlotEnd + 0xfffffffffffffffb#64 + 1#64 = newSlotEnd - 4#64 := by bv_omega
          refine X86.Entails.trans ?_
            (realloc_set_size_b46_wp hByteEq5 (R := activeSlotSuffixSep (newPtr + BitVec.ofNat 64 newReq) newSlotEnd 5 ∗ Rextra) hPost)
          refine X86.Entails.of_eq ?_
          unfold activeSlotSuffixSep
          simp only [show (5 == 0) = false from rfl, Bool.false_eq_true, show ¬(5 ≤ 4) by omega,
            show (5 == 5) = true from rfl, ↓reduceIte]
          rw [← hJoin5, hE4, hE5]
          have hT : BitVec.truncate 32 (BitVec.ofNat 64 5) = 5#32 := rfl
          rw [hT]; sep_perm
      · -- `rem ≥ 6`
        have hGe6 : 6 ≤ rem := by omega
        have hSplit :
            X86.ptsToUninit (newPtr + BitVec.ofNat 64 newReq + 1#64) (rem - 1) =
            (X86.ptsToUninit (newPtr + BitVec.ofNat 64 newReq + 1#64) (rem - 6) ∗
             X86.ptsToUninit (newSlotEnd + 0xfffffffffffffffb#64) 1 ∗
             X86.ptsToUninit (newSlotEnd + 0xfffffffffffffffc#64) 4) := by
          conv => lhs; rw [show rem - 1 = (rem - 6) + (1 + 4) by omega]
          rw [X86.ptsToUninit_add (n := rem - 6) (m := 1 + 4) (by omega),
              X86.ptsToUninit_add (n := 1) (m := 4) (by omega)]
          have ha5 : newPtr + BitVec.ofNat 64 newReq + 1#64 + BitVec.ofNat 64 (rem - 6) =
              newSlotEnd + 0xfffffffffffffffb#64 := by
            rw [hEndEq, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
              show newReq + rem = (newReq + (1 + (rem - 6))) + 5 by omega,
              BitVec.add_assoc newPtr, BitVec.ofNat_add (newReq + (1 + (rem - 6))) 5,
              BitVec.add_assoc (BitVec.ofNat 64 _), show (5#64 + 0xfffffffffffffffb#64) = 0#64 from rfl,
              BitVec.add_zero]
          have ha4 : newSlotEnd + 0xfffffffffffffffb#64 + 1#64 = newSlotEnd + 0xfffffffffffffffc#64 := by
            rw [BitVec.add_assoc]; rfl
          rw [ha5, ha4]
        rw [hSplit]
        wp_erased_enter
        repeat wp_erased_pure
        refine X86.Entails.trans (by sep_perm :
            _ ⊢ (X86.ptsToUninit (newSlotEnd + 0xfffffffffffffffc#64) 4 ∗
                 (X86.ptsToUninit (newSlotEnd + 0xfffffffffffffffb#64) 1 ∗
                  X86.ptsTo (newPtr + BitVec.ofNat 64 newReq) .full [0#8] ∗
                  X86.ptsToUninit (newPtr + BitVec.ofNat 64 newReq + 1#64) (rem - 6) ∗
                  X86.ptsTo (newPtr + 0xfffffffffffffffd#64) .full [hdrByte] ∗ Rextra))) ?_
        refine ProofLib.V4.Tactics.wpOps_store_uninit_erased (A := x86V4Arch) (w := .w32)
            (a := newSlotEnd + 0xfffffffffffffffc#64) ?_ ?_
        · simp [envGet, List.getD, Val.as64]
        · simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some,
            ProofLib.V4.Tactics.val_encodeLE_w32, hT32Rem]
          repeat wp_erased_pure
          refine X86.Entails.trans (by sep_perm :
              _ ⊢ (X86.ptsToUninit (newSlotEnd + 0xfffffffffffffffb#64) 1 ∗
                   (X86.ptsTo (newSlotEnd + 0xfffffffffffffffc#64) .full (AsmCore.leBytes32 (BitVec.ofNat 32 rem)) ∗
                    X86.ptsTo (newPtr + BitVec.ofNat 64 newReq) .full [0#8] ∗
                    X86.ptsToUninit (newPtr + BitVec.ofNat 64 newReq + 1#64) (rem - 6) ∗
                    X86.ptsTo (newPtr + 0xfffffffffffffffd#64) .full [hdrByte] ∗ Rextra))) ?_
          refine ProofLib.V4.Tactics.wpOps_store_uninit_erased (A := x86V4Arch) (w := .w8)
              (a := newSlotEnd + 0xfffffffffffffffb#64) ?_ ?_
          · simp [envGet, List.getD, Val.as64]
          · simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some,
              ProofLib.V4.Tactics.val_encodeLE_w8]
            wp_erased_steps
            wp_erased_term
            refine X86.Entails.trans (by sep_perm :
              _ ⊢ (X86.ptsTo (newPtr + 0xfffffffffffffffd#64) .full [hdrByte] ∗
                   (X86.ptsTo (newPtr + BitVec.ofNat 64 newReq) .full [0#8] ∗
                    X86.ptsToUninit (newPtr + BitVec.ofNat 64 newReq + 1#64) (rem - 6) ∗
                    (X86.ptsTo (newSlotEnd + 0xfffffffffffffffb#64) .full [0#8] ∗
                     X86.ptsTo (newSlotEnd + 0xfffffffffffffffc#64) .full (AsmCore.leBytes32 (BitVec.ofNat 32 rem))) ∗
                    Rextra))) ?_
            refine realloc_set_size_b46_wp hByteEq5 ?_
            rw [enframe_pack_footer5]
            refine X86.Entails.trans (X86.Entails.of_eq ?_) hPost
            have hNe0 : (rem == 0) = false := beq_false_of_ne (by omega)
            have hNe5 : (rem == 5) = false := beq_false_of_ne hEq5
            unfold activeSlotSuffixSep
            simp only [hNe0, hNe5, Bool.false_eq_true, ↓reduceIte, hLe4]
            sep_perm



private theorem realloc_mremap_b43_wp
    {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : ProofLib.X86.V4.X86CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect X86.X86DivW) → Prop}
    {tp : BitVec 64} {bs bsTail : List (BitVec 8)}
    {oldReq newReq physAvail slotsAvail : Nat} {st : Pure.MallocngState}
    {gPos oldAid offUnits : Nat}
    {newBase : BitVec 64} {pad3 offPad sufMid : List (BitVec 8)}
    {physMid : Nat} {FAlloca FAllocaOut : X86.SepProp}
    {postRes : List Val → X86.SepProp}
    (hgPos : gPos < st.groups.length)
    (hInv : Pure.MallocngStateInv st)
    (hVa : X86VaBounds st)
    (hidx : 0 < (st.groups[gPos]'hgPos).slots.length)
    (hSl : (st.groups[gPos]'hgPos).slots[0]'hidx = .userAlloc oldAid oldReq offUnits)
    (hBsLen : bs.length ≤ oldReq)
    (hTailLen : bsTail.length = oldReq - bs.length)
    (hGrow : oldReq ≤ newReq)
    (hNewLt64 : newReq < 2 ^ 64)
    (hSc63 : (st.groups[gPos]'hgPos).sc = Pure.MMAP_SC)
    (hLast0 : (st.groups[gPos]'hgPos).lastIdx = 0)
    (hMpPos : 0 < (st.groups[gPos]'hgPos).mapPages)
    (hFitOld : 16 * offUnits + oldReq + 4 ≤ (st.groups[gPos]'hgPos).stride)
    (hOldLeNew : (st.groups[gPos]'hgPos).mapPages * 4096 ≤ Pure.mmapAllocPageBytes newReq (16 * offUnits))
    (hNewLe36 : Pure.mmapAllocPageBytes newReq (16 * offUnits) ≤ 2 ^ 36)
    (hDiffLePhys : Pure.mmapAllocPageBytes newReq (16 * offUnits) - (st.groups[gPos]'hgPos).mapPages * 4096 ≤ physAvail)
    (hCap : 4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail ≤ X86_MAX_HEAP_PHYS_INIT ∧
      (0 < st.availMetaAreas → st.availMetaAreaBrk.toNat + 4096 * st.availMetaAreas ≤ X86_USER_VA_LIMIT.toNat) ∧
      st.brkStart.toNat + 16384 + X86_MAX_HEAP_PHYS_INIT ≤ X86_USER_VA_LIMIT.toNat)
    (hVaG : (st.groups[gPos]'hgPos).groupAddr.toNat + (st.groups[gPos]'hgPos).mapPages * 4096 ≤ X86_USER_VA_LIMIT.toNat)
    (hNewLenMask : (BitVec.ofNat 64 (16 * offUnits + newReq + 0x1013) &&& 0xfffffffffffff000#64) =
      BitVec.ofNat 64 (Pure.mmapAllocPageBytes newReq (16 * offUnits)))
    (hNMin : AsmCore.MMAP_MIN_ADDR ≤ newBase.toNat)
    (hNAlign : newBase.toNat % 4096 = 0)
    (hNVa : newBase.toNat + Pure.mmapAllocPageBytes newReq (16 * offUnits) ≤ X86_USER_VA_LIMIT.toNat)
    (hPhysMidEq : physMid = physAvail - (Pure.mmapAllocPageBytes newReq (16 * offUnits) - (st.groups[gPos]'hgPos).mapPages * 4096))
    (hPad3 : pad3.length = 3)
    (hOffPad : offPad.length = (if offUnits == 0 then 0 else Pure.UNIT * offUnits - 4))
    (hSufMid : sufMid.length =
      (let g := st.groups[gPos]'hgPos
       let r := (g.stride - Pure.IB) - (Pure.UNIT * offUnits + oldReq)
       if r == 0 then 0 else if r ≤ 4 then r - 1 else if r == 5 then 0 else r - 6))
    (hFAlloca : FAlloca ⊢ |==> FAllocaOut)
    (hPost :
      let newLen := Pure.mmapAllocPageBytes newReq (16 * offUnits)
      let newPages := newLen / 4096
      let st' := Pure.mremapResizeState st gPos newBase newPages oldAid newReq offUnits
      let newPtr := newBase + BitVec.ofNat 64 (16 + 16 * offUnits)
      ∀ (hgPos' : gPos < st'.groups.length),
        Pure.MallocngStateInv st' →
        X86VaBounds st' →
        newPtr ≠ 0#64 →
        newPtr.toNat % 16 = 0 →
        newPtr.toNat + newReq ≤ X86_USER_VA_LIMIT.toNat →
        newPtr.toNat + newReq ≤ 2 ^ 64 →
        newPtr = (st'.groups[gPos]'hgPos').slotAddr 0 + BitVec.ofNat 64 (Pure.UNIT * offUnits) →
        ∀ (hIdx' : 0 < (st'.groups[gPos]'hgPos').slots.length),
          (st'.groups[gPos]'hgPos').slots[0]'hIdx' = .userAlloc oldAid newReq offUnits →
          (st'.allocTable = fun k =>
            if k = oldAid then
              some (Pure.encodeBlockInfo
                { ptr := newPtr, reqSize := newReq,
                  groupId := (st'.groups[gPos]'hgPos').groupId,
                  slotIdx := 0, offUnits := offUnits,
                  sc := (st'.groups[gPos]'hgPos').sc,
                  mapPages := (st'.groups[gPos]'hgPos').mapPages })
            else st.allocTable k) →
          newPages * 4096 = newLen →
          (FAllocaOut ∗
           X86.ptsTo newPtr .full bs ∗
           X86.ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
           MallocngHeapInv x86VmResources vg pl physMid slotsAvail st' ∗
           AllocatorExtraInv physMid st' ∗
           ErrnoOwn tp) ⊢ |==> postRes [.int .w64 newPtr]) :
    let g := st.groups[gPos]'hgPos
    let newLen := Pure.mmapAllocPageBytes newReq (16 * offUnits)
    let fullBs := mmap63ContigBytes g oldReq offUnits pad3 offPad sufMid bs bsTail
    let post := fun rets => |==> postRes rets
    (FAlloca ∗
     X86.ptsToU64 (g.metaAddr + 0#64) .full g.prevMeta ∗
     X86.ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
     X86.ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
     X86.ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
     X86.ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
     X86.ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
     X86.ptsTo newBase .full (fullBs.take newLen) ∗
     X86.ptsToUninit (newBase + BitVec.ofNat 64 (min fullBs.length newLen))
       (newLen - min fullBs.length newLen) ∗
     x86VmResources.anonRange newBase newLen ∗
     X86.vmaTokenAt vg newBase newLen ∗
     mmap63RestHeap vg pl st gPos ∗
     SlabPool x86VmResources vg physMid slotsAvail ∗
     ErrnoOwn tp) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg libc_reallocCert.l2Fn ab post post onExit 43
        [.int .w64 (BitVec.ofNat 64 newLen), .int .w64 g.metaAddr, .int .w64 newBase,
         .int .w64 (BitVec.ofNat 64 newReq),
         .int .w64 (BitVec.ofNat 64 (16 * offUnits + newReq + 0x1013)),
         .int .w64 (BitVec.ofNat 64 (16 * offUnits))] := by
  intro g newLen _ post
  let restHeap := mmap63RestHeap vg pl st gPos
  let newPages := newLen / 4096
  have hSc63' : g.sc = 63 := hSc63
  have hNewLenDiv : newLen % 4096 = 0 := by
    dsimp only [newLen]; unfold Pure.mmapAllocPageBytes Arm64.Process.pageAlignUp Arm64.Obj.pageSize; omega
  have hNewPagesMul : newPages * 4096 = newLen := by dsimp only [newPages]; omega
  have hNewPagesPos : 0 < newPages := by
    have hGe := Pure.mmapAllocPageBytes_ge newReq (16 * offUnits)
    dsimp only [newPages, newLen] at hGe ⊢; omega
  have hNewFit : 16 + 16 * offUnits + newReq + 4 ≤ newPages * 4096 := by
    have hGe := Pure.mmapAllocPageBytes_ge newReq (16 * offUnits)
    rw [hNewPagesMul]; dsimp only [newLen]; omega
  have hOffLe : offUnits ≤ 255 := by
    have hgw := hInv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g (List.getElem_mem hgPos)
    exact (Pure.reallocSlotFacts_of_userAlloc hgw hidx hSl).off_ok.1 hSc63
  let fullBs := mmap63ContigBytes g oldReq offUnits pad3 offPad sufMid bs bsTail
  let g' := Pure.mremapResizeGroup g newBase newPages oldAid newReq offUnits
  let st' := Pure.mremapResizeState st gPos newBase newPages oldAid newReq offUnits
  let newPtr := newBase + BitVec.ofNat 64 (16 + 16 * offUnits)
  let newSlotEnd := newBase + BitVec.ofNat 64 (newLen - 4)
  let newStride := newLen - 16
  let newRem := (newStride - Pure.IB) - (Pure.UNIT * offUnits + newReq)
  let oldRem := (g.stride - Pure.IB) - (Pure.UNIT * offUnits + oldReq)
  have hNewFlagsEq :
      ((BitVec.ofNat 64 (16 * offUnits + newReq + 0x1013) &&& 0xfffffffffffff000#64) |||
       BitVec.zeroExtend 64 (BitVec.truncate 32 (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) &&& 0xfff#32)) =
      Pure.packMetaFlags g'.lastIdx g'.freeable g'.sc g'.mapPages := by
    have hVaLim : X86_USER_VA_LIMIT.toNat = 0x7ffffffff000 := rfl
    have hOldLt : g.mapPages * 4096 + 4096 < 2 ^ 64 := by
      have h1 : g.groupAddr.toNat + g.mapPages * 4096 ≤ 0x7ffffffff000 := hVaLim ▸ hVaG
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_trans (Nat.le_add_left _ _) h1) 4096) (by decide)
    have hNewLt : newPages * 4096 + 4096 < 2 ^ 64 := by
      have h1 : newBase.toNat + newLen ≤ 0x7ffffffff000 := hVaLim ▸ hNVa
      rw [hNewPagesMul]
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_trans (Nat.le_add_left _ _) h1) 4096) (by decide)
    have hNpm : newPages * 4096 = Pure.mmapAllocPageBytes newReq (16 * offUnits) := hNewPagesMul
    rw [hNewLenMask, ← hNpm]
    dsimp only [g', Pure.mremapResizeGroup]
    rw [hLast0, hSc63']
    exact packMetaFlags_mmap_update g.freeable g.mapPages newPages hOldLt hNewLt
  -- Step `B43` ops 0..24 (loads/stores on `MetaSlot`, then pure ops up to `store w8 newSlotEnd 0#8`)
  rw [show libc_reallocCert.l2Fn = L2.raiseFn .erased libc_reallocL1Fn libc_reallocL2Hints from rfl]
  run_tac evalMremapEnter
  repeat wp_erased_pure1
  wp_erased_load
  repeat wp_erased_pure
  wp_erased_store
  repeat wp_erased_pure
  wp_erased_store
  repeat wp_erased_pure
  -- Now at `op 25`: `store w8 newSlotEnd 0#8`! Use `wpOps_store_bupd_erased` to apply `mmap63_post_mremap_split`!
  have hNewPtrEq : newBase + 0x10#64 + BitVec.ofNat 64 (16 * offUnits) = newPtr := by
    dsimp only [newPtr]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hNewEndEq : newBase + 0x10#64 + (BitVec.ofNat 64 newLen - 0x14#64) = newSlotEnd := by
    dsimp only [newSlotEnd]; bv_omega
  have hAvailEq : (BitVec.ofNat 64 newLen - 0x14#64) - BitVec.ofNat 64 (16 * offUnits) =
      BitVec.ofNat 64 (newReq + newRem) := by
    dsimp only [newRem, newStride, Pure.IB, Pure.UNIT]
    have : newLen - 20 - 16 * offUnits = newReq + (newLen - 16 - 4 - (16 * offUnits + newReq)) := by omega
    bv_omega
  have hStrOld : g.stride = g.mapPages * 4096 - 16 := by
    unfold Pure.GroupDesc.stride; rw [hSc63]; exact Pure.groupStride_mmap
  have hSplitPost := mmap63_post_mremap_split g oldReq newReq offUnits newPages newBase
    pad3 offPad sufMid bs bsTail hFitOld hGrow (by rw [hStrOld, hNewPagesMul]; dsimp only [g, newLen] at hOldLeNew ⊢; omega)
    hNewFit (by rw [hNewPagesMul]; exact hNVa)
    hBsLen hTailLen hPad3 hOffPad hSufMid
  dsimp only at hSplitPost
  rw [hNewPagesMul] at hSplitPost
  refine ProofLib.V4.Tactics.wpOps_store_bupd_erased (A := x86V4Arch) (w := .w8)
    (a := newSlotEnd)
    (F := FAlloca ∗
          X86.ptsToU64 (g.metaAddr + 0#64) .full g.prevMeta ∗
          X86.ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
          X86.ptsToU64 (g.metaAddr + 16#64) .full newBase ∗
          X86.ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
          X86.ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
          X86.ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g'.lastIdx g'.freeable g'.sc g'.mapPages) ∗
          X86.ptsToU64 newBase .full g.metaAddr ∗
          X86.ptsToU8 (newBase + 8#64) .full (BitVec.ofNat 8 g.activeIdx) ∗
          X86.ptsTo (newBase + 9#64) .full pad3 ∗
          (if (offUnits == 0) = true then
             X86.ptsTo (newBase + 12#64) .full (Pure.ibHeaderBytes 0 oldRem offUnits)
           else
             X86.ptsTo (newBase + 12#64) .full ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ∗
             X86.ptsTo (newBase + 16#64) .full offPad ∗
             X86.ptsTo (newPtr - 4#64) .full (Pure.ibHeaderBytes 0 oldRem offUnits)) ∗
          X86.ptsTo newPtr .full bs ∗
          X86.ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
          X86.ptsToUninit (newPtr + BitVec.ofNat 64 newReq) newRem ∗
          X86.ptsToUninit (newSlotEnd + 1#64) 3 ∗
          x86VmResources.anonRange newBase newLen ∗
          X86.vmaTokenAt vg newBase newLen ∗
          restHeap ∗
          SlabPool x86VmResources vg physMid slotsAvail ∗
          ErrnoOwn tp) ?_ ?_ ?_
  · simp [envGet, List.getD, Val.as64, hNewEndEq]
  · rw [hNewFlagsEq]
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.ptsTo newBase .full (fullBs.take newLen) ∗
            X86.ptsToUninit (newBase + BitVec.ofNat 64 (min fullBs.length newLen))
              (newLen - min fullBs.length newLen)) ∗
           (FAlloca ∗
            X86.ptsToU64 (g.metaAddr + 0#64) .full g.prevMeta ∗
            X86.ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
            X86.ptsToU64 (g.metaAddr + 16#64) .full newBase ∗
            X86.ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
            X86.ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
            X86.ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g'.lastIdx g'.freeable g'.sc g'.mapPages) ∗
            x86VmResources.anonRange newBase newLen ∗
            X86.vmaTokenAt vg newBase newLen ∗
            restHeap ∗
            SlabPool x86VmResources vg physMid slotsAvail ∗
            ErrnoOwn tp))) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ hSplitPost) ?_
    refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
    change _ ⊢ (X86.ptsToUninit _ 1 ∗ _)
    dsimp only [newPtr, newSlotEnd, newRem, newStride, oldRem]
    exact X86.Entails.of_eq (by sep_perm)
  · -- Post-store of `0#8` at `newSlotEnd`! Now step the remaining pure ops of `B43` and branch on `newRem == 0`
    simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some,
      ProofLib.V4.Tactics.val_encodeLE_w8]
    wp_erased_steps_l2
    have hNewRemLt : newRem < 4096 := by
      have hGe := Pure.mmapAllocPageBytes_ge newReq (16 * offUnits)
      have hLe := Pure.mmapAllocPageBytes_slack_lt_page newReq (16 * offUnits)
      dsimp only [newRem, newStride, newLen, Pure.IB, Pure.UNIT] at hGe hLe ⊢; omega
    have hSub32 : BitVec.truncate 32 ((BitVec.ofNat 64 newLen - 0x14#64) - BitVec.ofNat 64 (16 * offUnits)) -
        BitVec.truncate 32 (BitVec.ofNat 64 newReq) = BitVec.ofNat 32 newRem := by
      rw [hAvailEq]; bv_omega
    -- Split `newPtr - 3#64` byte from `ibHeaderBytes 0 oldRem offUnits`
    have hHdrAddr : (if (offUnits == 0) = true then newBase + 12#64 else newPtr - 4#64) = newPtr - 4#64 := by
      by_cases h : offUnits = 0
      · subst h; simp only [beq_self_eq_true, ↓reduceIte, newPtr]; bv_omega
      · simp [beq_false_of_ne h]
    have hHdrSplit : ∀ (remV : Nat),
        X86.ptsTo (newPtr - 4#64) .full (Pure.ibHeaderBytes 0 remV offUnits) =
        (X86.ptsTo (newPtr - 4#64) .full [0#8] ∗
         X86.ptsTo (newPtr + 0xfffffffffffffffd#64) .full [Pure.ibHdrByte 0 remV] ∗
         X86.ptsTo (newPtr - 2#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 offUnits))) :=
      fun remV => ibHeaderBytes_split3 newPtr remV offUnits
    -- Common post-update closing lemma: once `newPtr[-3] = Pure.ibHdrByte 0 newRem` and `activeSlotSuffixSep`
    -- are produced, reassemble `GroupAt g'`, `MetaSlot g'`, `MallocngHeapInv st'`, `AllocatorExtraInv`, `midAllocaRes`!
    have hFinish :
        (X86.ptsTo (newPtr + 0xfffffffffffffffd#64) .full [Pure.ibHdrByte 0 newRem] ∗
         activeSlotSuffixSep (newPtr + BitVec.ofNat 64 newReq) newSlotEnd newRem ∗
         FAlloca ∗
         X86.ptsToU64 (g.metaAddr + 0#64) .full g.prevMeta ∗
         X86.ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
         X86.ptsToU64 (g.metaAddr + 16#64) .full newBase ∗
         X86.ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
         X86.ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
         X86.ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g'.lastIdx g'.freeable g'.sc g'.mapPages) ∗
         X86.ptsToU64 newBase .full g.metaAddr ∗
         X86.ptsToU8 (newBase + 8#64) .full (BitVec.ofNat 8 g.activeIdx) ∗
         X86.ptsTo (newBase + 9#64) .full pad3 ∗
         (if (offUnits == 0) = true then X86.emp
          else X86.ptsTo (newBase + 12#64) .full ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ∗
               X86.ptsTo (newBase + 16#64) .full offPad) ∗
         X86.ptsTo (newPtr - 4#64) .full [0#8] ∗
         X86.ptsTo (newPtr - 2#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ∗
         X86.ptsTo newPtr .full bs ∗
         X86.ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
         X86.ptsTo newSlotEnd .full [0#8] ∗
         X86.ptsToUninit (newSlotEnd + 1#64) 3 ∗
         x86VmResources.anonRange newBase newLen ∗
         X86.vmaTokenAt vg newBase newLen ∗
         restHeap ∗
         SlabPool x86VmResources vg physMid slotsAvail ∗
         ErrnoOwn tp) ⊢ post [.int .w64 newPtr] := by
      have hCapNew : 4096 * st.metaAreas.length +
          ((st.groups.map Pure.GroupDesc.physBytes).sum + newPages * 4096 -
            g.mapPages * 4096) ≤ Pure.MAX_HEAP_PHYS_INIT := by
        have hCap1 := hCap.1
        have hD := hDiffLePhys
        have hLePure := x86MaxHeapPhysInit_le_pure
        rw [hNewPagesMul]; dsimp only [g, newLen] at *; omega
      have hPureVaLim : X86_USER_VA_LIMIT.toNat ≤ Pure.PURE_USER_VA_LIMIT := by decide
      have hMR := Pure.mremapResize_inv hInv hgPos hidx hSl hSc63 hNewPagesMul
        hNMin hNAlign (by rw [hNewPagesMul]; omega) hCapNew
      obtain ⟨hInv', hTbl', hMaLen', hPhysSum'⟩ := hMR
      have hgPos' : gPos < st'.groups.length := by
        dsimp only [st', Pure.mremapResizeState]; rw [List.getElem?_eq_getElem hgPos]; simp [hgPos]
      have hSt'Eq : st' = { st with groups := st.groups.set gPos g' } := by
        dsimp only [st', Pure.mremapResizeState]; rw [List.getElem?_eq_getElem hgPos]
      have hG'At : st'.groups[gPos]'hgPos' = g' := by
        simp only [hSt'Eq, List.getElem_set_self]
      have hIdx' : 0 < g'.slots.length := by simp [g', Pure.mremapResizeGroup]
      have hSl' : g'.slots[0]'hIdx' = .userAlloc oldAid newReq offUnits := rfl
      have hNewPtrSlot : newPtr = g'.slotAddr 0 + BitVec.ofNat 64 (Pure.UNIT * offUnits) := by
        dsimp only [newPtr, g', Pure.mremapResizeGroup, Pure.GroupDesc.slotAddr, Pure.UNIT]
        simp only [Nat.zero_mul, Nat.add_zero, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hNewPtrNz : newPtr ≠ 0#64 := by
        intro hz
        have h1 : newPtr.toNat = newBase.toNat + 16 + 16 * offUnits := by
          dsimp only [newPtr]
          have hVaLt : X86_USER_VA_LIMIT.toNat < 2 ^ 64 := by decide
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [hz] at h1; simp at h1; unfold AsmCore.MMAP_MIN_ADDR at hNMin; omega
      have hNewPtrAl16 : newPtr.toNat % 16 = 0 := by
        have hVaLt : X86_USER_VA_LIMIT.toNat < 2 ^ 64 := by decide
        dsimp only [newPtr]; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have hNewPtrVa : newPtr.toNat + newReq ≤ X86_USER_VA_LIMIT.toNat := by
        have hVaLt : X86_USER_VA_LIMIT.toNat < 2 ^ 64 := by decide
        dsimp only [newPtr]; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have hNewPtr64 : newPtr.toNat + newReq ≤ 2 ^ 64 := by
        have hLt : X86_USER_VA_LIMIT.toNat < 2 ^ 64 := by decide
        exact Nat.le_trans hNewPtrVa (Nat.le_of_lt hLt)
      have hVa' : X86VaBounds st' :=
        mremapResize_vaBounds hVa hgPos (by rw [hNewPagesMul]; exact hNVa) hNewPagesPos
      -- Reassemble `GroupAt x86VmResources vg g'`
      have hGrp' :
          (X86.ptsToU64 newBase .full g.metaAddr ∗
           X86.ptsToU8 (newBase + 8#64) .full (BitVec.ofNat 8 g.activeIdx) ∗
           X86.ptsTo (newBase + 9#64) .full pad3 ∗
           (if (offUnits == 0) = true then X86.emp
            else X86.ptsTo (newBase + 12#64) .full ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ∗
                 X86.ptsTo (newBase + 16#64) .full offPad) ∗
           X86.ptsTo (newPtr - 4#64) .full [0#8] ∗
           X86.ptsTo (newPtr + 0xfffffffffffffffd#64) .full [Pure.ibHdrByte 0 newRem] ∗
           X86.ptsTo (newPtr - 2#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ∗
           activeSlotSuffixSep (newPtr + BitVec.ofNat 64 newReq) newSlotEnd newRem ∗
           X86.ptsTo newSlotEnd .full [0#8] ∗
           X86.ptsToUninit (newSlotEnd + 1#64) 3 ∗
           x86VmResources.anonRange newBase newLen ∗
           X86.vmaTokenAt vg newBase newLen) ⊢
            |==> GroupAt x86VmResources vg g' := by
        -- Convert `pad3` and `offPad` back to `ptsToUninit` via `bupd`!
        have hPadU : X86.ptsTo (newBase + 9#64) .full pad3 ⊢ |==> X86.ptsToUninit (newBase + 9#64) 3 := by
          rw [← hPad3]; exact X86.ptsTo_to_uninit _ _
        have hPfxU :
            ((if (offUnits == 0) = true then X86.emp
              else X86.ptsTo (newBase + 12#64) .full ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ∗
                   X86.ptsTo (newBase + 16#64) .full offPad) ∗
             X86.ptsTo (newPtr - 4#64) .full [0#8] ∗
             X86.ptsTo (newPtr + 0xfffffffffffffffd#64) .full [Pure.ibHdrByte 0 newRem] ∗
             X86.ptsTo (newPtr - 2#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 offUnits))) ⊢
              |==> activeSlotPrefixSep (g'.slotAddr 0) 0 newRem 0 offUnits := by
          have hR : (X86.ptsTo (newPtr - 4#64) .full [0#8] ∗
                     X86.ptsTo (newPtr + 0xfffffffffffffffd#64) .full [Pure.ibHdrByte 0 newRem] ∗
                     X86.ptsTo (newPtr - 2#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 offUnits))) =
                    X86.ptsTo (newPtr - 4#64) .full (Pure.ibHeaderBytes 0 newRem offUnits) :=
            (hHdrSplit newRem).symm
          rw [hR]
          have hS0' : g'.slotAddr 0 = newBase + 16#64 := by
            dsimp only [g', Pure.mremapResizeGroup, Pure.GroupDesc.slotAddr]; simp
          have hS0Sub4' : g'.slotAddr 0 - 4#64 = newBase + 12#64 := by rw [hS0']; bv_omega
          unfold activeSlotPrefixSep
          simp only [Nat.zero_add]
          by_cases h : offUnits = 0
          · subst h
            simp only [beq_self_eq_true, ↓reduceIte, X86.emp_sepConj, hNewPtrSlot,
              Pure.UNIT, Nat.mul_zero, BitVec.add_zero]
            exact X86.bupd_intro _
          · simp only [beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte] at hOffPad ⊢
            rw [← hNewPtrSlot, hS0Sub4', hS0']
            refine X86.Entails.trans (by sep_perm :
              _ ⊢ (X86.ptsTo (newBase + 16#64) .full offPad ∗
                   (X86.ptsTo (newBase + 12#64) .full ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ∗
                    X86.ptsTo (newPtr - 4#64) .full (Pure.ibHeaderBytes 0 newRem offUnits)))) ?_
            refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.ptsTo_to_uninit _ _)) ?_
            rw [hOffPad]
            refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono (X86.Entails.of_eq (by sep_perm)))
        refine X86.Entails.trans (X86.Entails.of_eq (by sep_perm :
          _ = (X86.ptsTo (newBase + 9#64) .full pad3 ∗
               ((if (offUnits == 0) = true then X86.emp
                 else X86.ptsTo (newBase + 12#64) .full ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ∗
                      X86.ptsTo (newBase + 16#64) .full offPad) ∗
                X86.ptsTo (newPtr - 4#64) .full [0#8] ∗
                X86.ptsTo (newPtr + 0xfffffffffffffffd#64) .full [Pure.ibHdrByte 0 newRem] ∗
                X86.ptsTo (newPtr - 2#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 offUnits))) ∗
               (X86.ptsToU64 newBase .full g.metaAddr ∗
                X86.ptsToU8 (newBase + 8#64) .full (BitVec.ofNat 8 g.activeIdx) ∗
                activeSlotSuffixSep (newPtr + BitVec.ofNat 64 newReq) newSlotEnd newRem ∗
                X86.ptsTo newSlotEnd .full [0#8] ∗
                X86.ptsToUninit (newSlotEnd + 1#64) 3 ∗
                x86VmResources.anonRange newBase newLen ∗
                X86.vmaTokenAt vg newBase newLen)))) ?_
        refine X86.Entails.trans (X86.sepConj_mono hPadU (X86.sepConj_mono_left _ hPfxU)) ?_
        refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.bupd_frame_r _ _)) ?_
        refine X86.Entails.trans (X86.bupd_sepConj _ _) (X86.bupd_mono ?_)
        unfold GroupAt GroupActiveIdxAt SlotAt
        have hG'Fields : g'.groupAddr = newBase ∧ g'.metaAddr = g.metaAddr ∧
            g'.activeIdx = g.activeIdx ∧ g'.lastIdx = 0 ∧ g'.mapPages = newPages ∧
            g'.slots = [.userAlloc oldAid newReq offUnits] ∧ g'.stride = newStride := by
          refine ⟨rfl, rfl, rfl, hLast0, rfl, rfl, ?_⟩
          unfold Pure.GroupDesc.stride; dsimp only [g', Pure.mremapResizeGroup]; rw [hSc63, Pure.groupStride_mmap, hNewPagesMul]
        have hG'Phys : g'.physBytes = newLen := by
          unfold Pure.GroupDesc.physBytes; rw [hG'Fields.2.2.2.2.1, hNewPagesMul]
        rw [hG'Fields.2.2.2.2.2.1]
        simp only [List.zipIdx_cons, List.zipIdx_nil, Nat.zero_add,
          sepList_cons, sepList_nil, X86.sepConj_emp, Nat.zero_mul]
        rw [hG'Fields.1, hG'Fields.2.1, hG'Fields.2.2.1, hG'Fields.2.2.2.1, hG'Fields.2.2.2.2.1,
          hG'Phys, Nat.one_mul, hG'Fields.2.2.2.2.2.2]
        simp only [hNewPagesPos, ↓reduceIte]
        have hEnd0' : g'.slotEndAddr 0 = newSlotEnd := by
          unfold Pure.GroupDesc.slotEndAddr
          rw [hG'Fields.1, hG'Fields.2.2.2.2.2.2]; dsimp only [newSlotEnd, newStride]
          exact congrArg (newBase + ·) (congrArg (BitVec.ofNat 64) (by omega))
        have hTrailAddr : newBase + BitVec.ofNat 64 (13 + newStride) = newSlotEnd + 1#64 := by
          dsimp only [newSlotEnd, newStride]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          exact congrArg (newBase + ·) (congrArg (BitVec.ofNat 64) (by omega))
        have hTrailLen : newLen - (13 + newStride) = 3 := by dsimp only [newStride]; omega
        have hPEnd0' : g'.slotAddr 0 + BitVec.ofNat 64 (Pure.UNIT * offUnits + newReq) =
            newPtr + BitVec.ofNat 64 newReq := by
          rw [hNewPtrSlot, BitVec.add_assoc, ← BitVec.ofNat_add]
        rw [hEnd0', hTrailAddr, hTrailLen, hPEnd0']
        change _ ⊢ (_ ∗ _ ∗ _ ∗ (_ ∗ _) ∗ X86.ptsToU8 newSlotEnd .full 0#8 ∗ (_ ∗ x86VmResources.anonRange newBase newLen ∗ X86.vmaTokenAt vg newBase newLen))
        unfold X86.ptsToU8; exact X86.Entails.of_eq (by sep_perm)
      -- Combine `FAlloca`, `GroupAt g'`, `MetaSlot g'`, `SlabPool`, `restHeap`, `AllocatorExtraInv`
      dsimp only [post]
      refine X86.Entails.trans (X86.Entails.of_eq (by sep_perm :
        _ = (FAlloca ∗
             (X86.ptsToU64 newBase .full g.metaAddr ∗
              X86.ptsToU8 (newBase + 8#64) .full (BitVec.ofNat 8 g.activeIdx) ∗
              X86.ptsTo (newBase + 9#64) .full pad3 ∗
              (if (offUnits == 0) = true then X86.emp
               else X86.ptsTo (newBase + 12#64) .full ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ∗
                    X86.ptsTo (newBase + 16#64) .full offPad) ∗
              X86.ptsTo (newPtr - 4#64) .full [0#8] ∗
              X86.ptsTo (newPtr + 0xfffffffffffffffd#64) .full [Pure.ibHdrByte 0 newRem] ∗
              X86.ptsTo (newPtr - 2#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ∗
              activeSlotSuffixSep (newPtr + BitVec.ofNat 64 newReq) newSlotEnd newRem ∗
              X86.ptsTo newSlotEnd .full [0#8] ∗
              X86.ptsToUninit (newSlotEnd + 1#64) 3 ∗
              x86VmResources.anonRange newBase newLen ∗
              X86.vmaTokenAt vg newBase newLen) ∗
             (X86.ptsToU64 (g.metaAddr + 0#64) .full g.prevMeta ∗
              X86.ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
              X86.ptsToU64 (g.metaAddr + 16#64) .full newBase ∗
              X86.ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
              X86.ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
              X86.ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g'.lastIdx g'.freeable g'.sc g'.mapPages) ∗
              restHeap ∗
              SlabPool x86VmResources vg physMid slotsAvail ∗
              X86.ptsTo newPtr .full bs ∗
              X86.ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
              ErrnoOwn tp)))) ?_
      refine X86.Entails.trans (X86.sepConj_mono hFAlloca (X86.sepConj_mono_left _ hGrp')) ?_
      refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.bupd_frame_r _ _)) ?_
      refine X86.Entails.trans (X86.bupd_sepConj _ _) ?_
      refine X86.Entails.trans (X86.bupd_mono ?_) (X86.bupd_idemp _)
      have hTblPost : st'.allocTable = fun k =>
          if k = oldAid then
            some (Pure.encodeBlockInfo
              { ptr := newPtr, reqSize := newReq,
                groupId := (st'.groups[gPos]'hgPos').groupId,
                slotIdx := 0, offUnits := offUnits,
                sc := (st'.groups[gPos]'hgPos').sc,
                mapPages := (st'.groups[gPos]'hgPos').mapPages })
          else st.allocTable k := by
        rw [hTbl']; funext k
        by_cases hk : k = oldAid
        · subst k; simp only [↓reduceIte, hG'At]
          congr 1
          have hPtrEq : (Pure.mremapResizeGroup (st.groups[gPos]'hgPos) newBase newPages oldAid newReq offUnits).slotAddr 0 +
              BitVec.ofNat 64 (16 * offUnits) = newPtr := hNewPtrSlot.symm
          rw [hPtrEq]; dsimp only [g', Pure.mremapResizeGroup]; rw [hSc63]
        · simp [hk]
      have hIdxSt' : 0 < (st'.groups[gPos]'hgPos').slots.length := by rw [hG'At]; exact hIdx'
      have hSlSt' : (st'.groups[gPos]'hgPos').slots[0]'hIdxSt' = .userAlloc oldAid newReq offUnits := by
        have hS : (st'.groups[gPos]'hgPos').slots = g'.slots := by rw [hG'At]
        simp only [hS]; exact hSl'
      refine X86.Entails.trans ?_
        (hPost hgPos' hInv' hVa' hNewPtrNz hNewPtrAl16 hNewPtrVa hNewPtr64
          (by rw [hG'At]; exact hNewPtrSlot) hIdxSt' hSlSt' hTblPost hNewPagesMul)
      -- Assemble `MallocngHeapInv st'` + `AllocatorExtraInv` at exact `(physMid, slotsAvail)`
      have hCtxEq : AllocCtx (pl.atomAddr malloc_contextAtomId) st =
          AllocCtx (pl.atomAddr malloc_contextAtomId) st' :=
        (allocCtx_mremapResize_eq (pl.atomAddr malloc_contextAtomId) st gPos oldAid newReq offUnits newPages newBase hgPos hInv hSc63).symm
      have hMetaSlotG' :
          (X86.ptsToU64 (g.metaAddr + 0#64) .full g.prevMeta ∗
           X86.ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
           X86.ptsToU64 (g.metaAddr + 16#64) .full newBase ∗
           X86.ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
           X86.ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
           X86.ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g'.lastIdx g'.freeable g'.sc g'.mapPages)) =
          MetaSlot g' := by
        unfold MetaSlot
        simp only [Pure.META_OFF_PREV, Pure.META_OFF_NEXT, Pure.META_OFF_MEM,
          Pure.META_OFF_AVAIL_MASK, Pure.META_OFF_FREED_MASK, Pure.META_OFF_FLAGS]
        rfl
      have hMetaBack :
          (MetaSlot g' ∗ sepList MetaSlot (st.groups.take gPos ++ st.groups.drop (gPos + 1))) =
          sepList MetaSlot st'.groups := by
        rw [hSt'Eq]; exact sepList_set MetaSlot st.groups gPos hgPos g'
      have hGrpBack :
          (GroupAt x86VmResources vg g' ∗
           sepList (GroupAt x86VmResources vg) (st.groups.take gPos ++ st.groups.drop (gPos + 1))) =
          sepList (GroupAt x86VmResources vg) st'.groups := by
        rw [hSt'Eq]; exact sepList_set (GroupAt x86VmResources vg) st.groups gPos hgPos g'
      have hCap' : 4096 * st.metaAreas.length +
          (st'.groups.map Pure.GroupDesc.physBytes).sum + physMid ≤
          X86_MAX_HEAP_PHYS_INIT := by
        have hCap1 := hCap.1
        have hPS : (st'.groups.map Pure.GroupDesc.physBytes).sum + (st.groups[gPos]'hgPos).mapPages * 4096 =
            (st.groups.map Pure.GroupDesc.physBytes).sum + Pure.mmapAllocPageBytes newReq (16 * offUnits) := by
          have h1 := hPhysSum'
          rw [hNewPagesMul] at h1
          exact h1
        have hD := hDiffLePhys
        omega
      unfold MallocngHeapInv AllocatorExtraInv
      have hStFields : st'.metaAreas = st.metaAreas ∧ st'.secret = st.secret ∧
          st'.freeMetaRing = st.freeMetaRing ∧ st'.brkStart = st.brkStart ∧ st'.brkCur = st.brkCur ∧
          st'.availMetaAreas = st.availMetaAreas ∧ st'.availMetaAreaBrk = st.availMetaAreaBrk := by
        rw [hSt'Eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      rw [hStFields.1, hStFields.2.1, hStFields.2.2.1, hStFields.2.2.2.1, hStFields.2.2.2.2.1,
        hStFields.2.2.2.2.2.1, hStFields.2.2.2.2.2.2]
      dsimp only [restHeap, mmap63RestHeap]
      have hReassoc :
          (FAllocaOut ∗
           (GroupAt x86VmResources vg g' ∗
            (X86.ptsToU64 (g.metaAddr + 0#64) .full g.prevMeta ∗
             X86.ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
             X86.ptsToU64 (g.metaAddr + 16#64) .full newBase ∗
             X86.ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
             X86.ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
             X86.ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g'.lastIdx g'.freeable g'.sc g'.mapPages) ∗
             (AllocCtx (pl.atomAddr malloc_contextAtomId) st ∗
              X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
              sepList MetaSlot (st.groups.take gPos ++ st.groups.drop (gPos + 1)) ∗
              sepList (GroupAt x86VmResources vg) (st.groups.take gPos ++ st.groups.drop (gPos + 1)) ∗
              sepList (MetaAreaAt x86VmResources vg st.secret) st.metaAreas ∗
              FreeMetaRingSep st.freeMetaRing ∗
              X86.brkOwn st.brkStart st.brkCur ∗
              (if 0 < st.availMetaAreas then X86.protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) else X86.emp)) ∗
             SlabPool x86VmResources vg physMid slotsAvail ∗
             X86.ptsTo newPtr .full bs ∗
             X86.ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
             ErrnoOwn tp))) =
          (FAllocaOut ∗
           X86.ptsTo newPtr .full bs ∗
           X86.ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
           AllocCtx (pl.atomAddr malloc_contextAtomId) st' ∗
           X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
           sepList MetaSlot st'.groups ∗
           sepList (GroupAt x86VmResources vg) st'.groups ∗
           sepList (MetaAreaAt x86VmResources vg st.secret) st.metaAreas ∗
           FreeMetaRingSep st.freeMetaRing ∗
           X86.brkOwn st.brkStart st.brkCur ∗
           SlabPool x86VmResources vg physMid slotsAvail ∗
           (if 0 < st.availMetaAreas then X86.protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) else X86.emp) ∗
           ErrnoOwn tp) := by
        rw [hCtxEq, ← hMetaBack, ← hGrpBack, ← hMetaSlotG']
        sep_perm
      refine X86.Entails.trans (X86.Entails.of_eq hReassoc) ?_
      have hP1 : Pure.MallocngStateInv st' ∧ X86VaBounds st' := ⟨hInv', hVa'⟩
      have hP2 : 4096 * st.metaAreas.length + (st'.groups.map Pure.GroupDesc.physBytes).sum +
          physMid ≤ X86_MAX_HEAP_PHYS_INIT ∧
          (0 < st.availMetaAreas → st.availMetaAreaBrk.toNat + 4096 * st.availMetaAreas ≤ X86_USER_VA_LIMIT.toNat) ∧
          st.brkStart.toNat + 16384 + X86_MAX_HEAP_PHYS_INIT ≤ X86_USER_VA_LIMIT.toNat :=
        ⟨hCap', hCap.2.1, hCap.2.2⟩
      refine X86.Entails.trans
        (X86.pure_sepConj_intro_left hP1
          (X86.pure_sepConj_intro_left hP2 X86.Entails.rfl)) ?_
      exact X86.Entails.of_eq (by sep_perm)
    -- Branch on `newRem == 0` -> `B46` vs `B44`
    rw [hNewPtrEq, hNewEndEq]
    have hPfxSplit :
        (if (offUnits == 0) = true then
           X86.ptsTo (newBase + 12#64) .full (Pure.ibHeaderBytes 0 oldRem offUnits)
         else
           X86.ptsTo (newBase + 12#64) .full ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ∗
           X86.ptsTo (newBase + 16#64) .full offPad ∗
           X86.ptsTo (newPtr - 4#64) .full (Pure.ibHeaderBytes 0 oldRem offUnits)) =
        ((if (offUnits == 0) = true then X86.emp
          else X86.ptsTo (newBase + 12#64) .full ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ∗
               X86.ptsTo (newBase + 16#64) .full offPad) ∗
         X86.ptsTo (newPtr - 4#64) .full [0#8] ∗
         X86.ptsTo (newPtr + 0xfffffffffffffffd#64) .full [Pure.ibHdrByte 0 oldRem] ∗
         X86.ptsTo (newPtr - 2#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 offUnits))) := by
      by_cases h : offUnits = 0
      · subst h; simp only [beq_self_eq_true, ↓reduceIte, X86.emp_sepConj]
        rw [show newBase + 12#64 = newPtr - 4#64 by dsimp only [newPtr]; bv_omega, hHdrSplit oldRem]
      · simp only [beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte, hHdrSplit oldRem]; sep_perm
    rw [hPfxSplit]
    have hHdrLo : (Pure.ibHdrByte 0 oldRem &&& 0x1f#8) = BitVec.ofNat 8 0 :=
      ibHdrByte_lo_zero oldRem
    by_cases hRem0 : newRem = 0
    · have hCond0 : (BitVec.truncate 32 ((BitVec.ofNat 64 newLen - 0x14#64) - BitVec.ofNat 64 (16 * offUnits)) ==
          BitVec.truncate 32 (BitVec.ofNat 64 newReq)) = true := by
        rw [hAvailEq, hRem0, Nat.add_zero]; simp
      simp only [hCond0, ↓reduceIte]
      have hByteEq0 :
          BitVec.truncate 8 ((BitVec.zeroExtend 32 (Pure.ibHdrByte 0 oldRem) &&& 0x1f#32) +
            BitVec.truncate 32 0#64) = Pure.ibHdrByte 0 newRem := by
        rw [hRem0]; exact ibHdrByte_clear_hi oldRem
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.ptsTo (newPtr + 0xfffffffffffffffd#64) .full [Pure.ibHdrByte 0 oldRem] ∗
             (X86.ptsToUninit (newPtr + BitVec.ofNat 64 newReq) newRem ∗
              FAlloca ∗
              X86.ptsToU64 (g.metaAddr + 0#64) .full g.prevMeta ∗
              X86.ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
              X86.ptsToU64 (g.metaAddr + 16#64) .full newBase ∗
              X86.ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
              X86.ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
              X86.ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g'.lastIdx g'.freeable g'.sc g'.mapPages) ∗
              X86.ptsToU64 newBase .full g.metaAddr ∗
              X86.ptsToU8 (newBase + 8#64) .full (BitVec.ofNat 8 g.activeIdx) ∗
              X86.ptsTo (newBase + 9#64) .full pad3 ∗
              (if (offUnits == 0) = true then X86.emp
               else X86.ptsTo (newBase + 12#64) .full ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ∗
                    X86.ptsTo (newBase + 16#64) .full offPad) ∗
              X86.ptsTo (newPtr - 4#64) .full [0#8] ∗
              X86.ptsTo (newPtr - 2#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ∗
              X86.ptsTo newPtr .full bs ∗
              X86.ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
              X86.ptsTo newSlotEnd .full [0#8] ∗
              X86.ptsToUninit (newSlotEnd + 1#64) 3 ∗
              x86VmResources.anonRange newBase newLen ∗
              X86.vmaTokenAt vg newBase newLen ∗
              restHeap ∗
              SlabPool x86VmResources vg physMid slotsAvail ∗
              ErrnoOwn tp)))
        (realloc_set_size_b46_wp hByteEq0 ?_)
      refine X86.Entails.trans (X86.Entails.of_eq ?_) hFinish
      have hSuf0 : activeSlotSuffixSep (newPtr + BitVec.ofNat 64 newReq) newSlotEnd newRem = X86.emp := by
        rw [hRem0]; unfold activeSlotSuffixSep; simp
      rw [hSuf0, hRem0, X86.ptsToUninit_zero]
    · have hCond0 : (BitVec.truncate 32 ((BitVec.ofNat 64 newLen - 0x14#64) - BitVec.ofNat 64 (16 * offUnits)) ==
          BitVec.truncate 32 (BitVec.ofNat 64 newReq)) = false := by
        rw [hAvailEq, beq_eq_false_iff_ne]; intro h
        have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
        omega
      simp only [hCond0, Bool.false_eq_true, ↓reduceIte]
      rw [hSub32, show BitVec.zeroExtend 64 (BitVec.ofNat 32 newRem) = BitVec.ofNat 64 newRem by bv_omega]
      have hEndEq44 : newSlotEnd = newPtr + BitVec.ofNat 64 (newReq + newRem) := by
        dsimp only [newSlotEnd, newPtr, newRem, newStride, Pure.IB, Pure.UNIT]
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact congrArg (newBase + ·) (congrArg (BitVec.ofNat 64) (by omega))
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.ptsTo (newPtr + 0xfffffffffffffffd#64) .full [Pure.ibHdrByte 0 oldRem] ∗
             X86.ptsToUninit (newPtr + BitVec.ofNat 64 newReq) newRem ∗
             (FAlloca ∗
              X86.ptsToU64 (g.metaAddr + 0#64) .full g.prevMeta ∗
              X86.ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
              X86.ptsToU64 (g.metaAddr + 16#64) .full newBase ∗
              X86.ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
              X86.ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
              X86.ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g'.lastIdx g'.freeable g'.sc g'.mapPages) ∗
              X86.ptsToU64 newBase .full g.metaAddr ∗
              X86.ptsToU8 (newBase + 8#64) .full (BitVec.ofNat 8 g.activeIdx) ∗
              X86.ptsTo (newBase + 9#64) .full pad3 ∗
              (if (offUnits == 0) = true then X86.emp
               else X86.ptsTo (newBase + 12#64) .full ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ∗
                    X86.ptsTo (newBase + 16#64) .full offPad) ∗
              X86.ptsTo (newPtr - 4#64) .full [0#8] ∗
              X86.ptsTo (newPtr - 2#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ∗
              X86.ptsTo newPtr .full bs ∗
              X86.ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
              X86.ptsTo newSlotEnd .full [0#8] ∗
              X86.ptsToUninit (newSlotEnd + 1#64) 3 ∗
              x86VmResources.anonRange newBase newLen ∗
              X86.vmaTokenAt vg newBase newLen ∗
              restHeap ∗
              SlabPool x86VmResources vg physMid slotsAvail ∗
              ErrnoOwn tp)))
        (realloc_set_size_b44_wp (idx := 0) (by omega) hHdrLo (by omega) (by omega) hEndEq44 ?_)
      exact X86.Entails.trans (X86.Entails.of_eq (by sep_perm)) hFinish


/-- Pure `B42` step when `base ≠ -1#64`: branches directly to `B43`. -/
private theorem realloc_mremap_b42_ok
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : ProofLib.X86.V4.X86CallCfg}
    {ab : AllocaId → BitVec 64}
    {post retPost : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect X86.X86DivW) → Prop}
    {P : X86.SepProp}
    {x0 x1 x2 x3 x4 x6 x7 x8 x9 x10 x11 : Val} {base : BitVec 64}
    (hNotNeg1 : (base == 0xffffffffffffffff#64) = false)
    (h43 : P ⊢ wpBlockTerm x86V4Arch .erased envCtx cfg libc_reallocCert.l2Fn ab post retPost onExit 43
      [x1, x2, .int .w64 base, x8, x10, x11]) :
    P ⊢ wpBlockTerm x86V4Arch .erased envCtx cfg libc_reallocCert.l2Fn ab post retPost onExit 42
      [x0, x1, x2, x3, x4, .int .w64 base, x6, x7, x8, x9, x10, x11] := by
  wp_erased_steps
  wp_erased_term
  exact h43

/-- Pure `B42` step when `base = -1#64` (`MAP_FAILED`): branches directly to `B72`. -/
private theorem realloc_mremap_b42_fail
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : ProofLib.X86.V4.X86CallCfg}
    {ab : AllocaId → BitVec 64}
    {post retPost : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect X86.X86DivW) → Prop}
    {P : X86.SepProp}
    {x0 x1 x2 x3 x4 x6 x7 x8 x9 x10 x11 : Val} {base : BitVec 64}
    (hIsNeg1 : (base == 0xffffffffffffffff#64) = true)
    (h72 : P ⊢ wpBlockTerm x86V4Arch .erased envCtx cfg libc_reallocCert.l2Fn ab post retPost onExit 72
      [x0, x1, x3, x4, x6, x7, x8, x9]) :
    P ⊢ wpBlockTerm x86V4Arch .erased envCtx cfg libc_reallocCert.l2Fn ab post retPost onExit 42
      [x0, x1, x2, x3, x4, .int .w64 base, x6, x7, x8, x9, x10, x11] := by
  wp_erased_steps
  wp_erased_term
  exact h72

/-- Raw `B47` step: spills `newLen` to `ab 0 + 8#64`, calls `__mremap`, reloads `newLen`,
    and dispatches to `hOk` (entering `B42` with `newBase`) or `hFail` (entering `B42` with `-1#64`),
    carrying an opaque frame `Frest` untouched. -/
private theorem realloc_mremap_b47_raw
    {vg : VaGranularity}
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : ProofLib.X86.V4.X86CallCfg}
    {ab : AllocaId → BitVec 64}
    {post retPost : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect X86.X86DivW) → Prop}
    {tp groupAddr metaAddr ptr slot0 : BitVec 64} {fullBs : List (BitVec 8)}
    {oldLen newLen newReq oldReq rawNew offBytes : Nat} {v2 : Val} {Frest : X86.SepProp}
    (hOldAlEq : AsmCore.pageAlignUp oldLen = oldLen)
    (hNewAlEq : AsmCore.pageAlignUp newLen = newLen)
    (hOldAlign : groupAddr.toNat % 4096 = 0)
    (hOldPos : 0 < oldLen)
    (hNewPos : 0 < newLen)
    (_hOldLeNew : oldLen ≤ newLen)
    (hOldLt64 : oldLen < 2 ^ 64)
    (hNewLt64 : newLen < 2 ^ 64)
    (hNewLenLtMax : newLen ≤ vg.maxVmaBytes)
    (hVaG : groupAddr.toNat + oldLen ≤ X86_USER_VA_LIMIT.toNat)
    (hFullLenLe : fullBs.length ≤ oldLen)
    (hCallMremap : envCtx.calls 5 ccSysv6 (mremapMaymoveVmaFnSpecAt vg tp groupAddr oldLen newLen fullBs).spec)
    (hOk : ∀ (newBase : BitVec 64) (u0 u1 u2 u3 : Val),
      AsmCore.MMAP_MIN_ADDR ≤ newBase.toNat →
      newBase.toNat % 4096 = 0 →
      newBase.toNat + newLen ≤ X86_USER_VA_LIMIT.toNat →
      (X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 newLen)) ∗
       X86.ptsTo newBase .full (fullBs.take newLen) ∗
       X86.ptsToUninit (newBase + BitVec.ofNat 64 (min fullBs.length newLen))
         (newLen - min fullBs.length newLen) ∗
       x86VmResources.anonRange newBase newLen ∗
       X86.vmaTokenAt vg newBase newLen ∗
       X86.vaSlotsAt vg 2 ∗
       X86.physMemOwn (oldLen - newLen) ∗
       ErrnoOwn tp ∗
       Frest) ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg libc_reallocCert.l2Fn ab post retPost onExit 42
          [u0, .int .w64 (BitVec.ofNat 64 newLen), .int .w64 metaAddr, .int .w64 ptr,
           u1, .int .w64 newBase, u2, u3,
           .int .w64 (BitVec.ofNat 64 newReq), .int .w64 (ptr + BitVec.ofNat 64 oldReq),
           .int .w64 (BitVec.ofNat 64 rawNew), .int .w64 (BitVec.ofNat 64 offBytes)])
    (hFail : ∀ (u0 u1 u2 u3 : Val),
      (X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 newLen)) ∗
       X86.ptsTo groupAddr .full fullBs ∗
       X86.ptsToUninit (groupAddr + BitVec.ofNat 64 fullBs.length) (oldLen - fullBs.length) ∗
       x86VmResources.anonRange groupAddr oldLen ∗
       X86.vmaTokenAt vg groupAddr oldLen ∗
       X86.vaSlotsAt vg 2 ∗
       X86.physMemOwn (newLen - oldLen) ∗
       ErrnoOwn tp ∗
       Frest) ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg libc_reallocCert.l2Fn ab post retPost onExit 42
          [u0, .int .w64 (BitVec.ofNat 64 newLen), .int .w64 metaAddr, .int .w64 ptr,
           u1, .int .w64 0xffffffffffffffff#64, u2, u3,
           .int .w64 (BitVec.ofNat 64 newReq), .int .w64 (ptr + BitVec.ofNat 64 oldReq),
           .int .w64 (BitVec.ofNat 64 rawNew), .int .w64 (BitVec.ofNat 64 offBytes)]) :
    (X86.ptsToUninit (ab 0 + 8#64) 8 ∗
     X86.ptsTo groupAddr .full fullBs ∗
     X86.ptsToUninit (groupAddr + BitVec.ofNat 64 fullBs.length) (oldLen - fullBs.length) ∗
     x86VmResources.anonRange groupAddr oldLen ∗
     X86.vmaTokenAt vg groupAddr oldLen ∗
     X86.physMemOwn (newLen - oldLen) ∗
     X86.vaSlotsAt vg 2 ∗
     ErrnoOwn tp ∗
     Frest) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg libc_reallocCert.l2Fn ab post retPost onExit 47
        [.int .w64 (BitVec.ofNat 64 newLen), .int .w64 metaAddr, .int .w64 ptr,
         .int .w64 (BitVec.ofNat 64 oldLen), .int .w64 groupAddr, .int .w64 slot0,
         v2, .int .w64 (BitVec.ofNat 64 newReq), .int .w64 (ptr + BitVec.ofNat 64 oldReq),
         .int .w64 (BitVec.ofNat 64 rawNew), .int .w64 (BitVec.ofNat 64 offBytes)] := by
  rw [show libc_reallocCert.l2Fn = L2.raiseFn .erased libc_reallocL1Fn libc_reallocL2Hints from rfl]
  wp_erased_enter_l2
  repeat wp_erased_pure1
  refine ProofLib.V4.Tactics.wpOps_store_uninit_erased (A := x86V4Arch) (w := .w64)
      (a := ab 0 + 8#64) ?_ ?_
  · simp [envGet, List.getD, Val.as64]
  · simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, ProofLib.V4.Tactics.val_encodeLE_w64]
    refine ProofLib.V4.Tactics.wpOps_call_erased_rule x86V4Arch envCtx cfg ab onExit
      hCallMremap
      (F := X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 newLen)) ∗ Frest) ?_ ?_
    · change (X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 newLen)) ∗ _) ⊢ (_ ∗ _)
      conv =>
        arg 2; arg 1
        simp only [mremapMaymoveVmaFnSpecAt, envGetList, envGet, List.map,
          L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
          List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
          List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
          hOldAlEq, hNewAlEq]
      refine X86.Entails.trans (X86.Entails.of_eq (by dsimp only [x86VmResources]; sep_perm))
        (X86.sepConj_mono_left _ (X86.pure_sepConj_intro_left ?_ X86.Entails.rfl))
      refine ⟨trivial, ?_, ?_, by decide, hOldAlign, hOldPos, hNewPos, hNewLenLtMax, hVaG, hFullLenLe⟩
      · simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hOldLt64]
      · simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNewLt64]
    · intro retsMr
      change (_ ∗ _) ⊢ _
      conv =>
        arg 1; arg 1
        simp only [mremapMaymoveVmaFnSpecAt, hOldAlEq, hNewAlEq]
      refine X86.Entails.trans (X86.Entails.of_eq (X86.sepOr_sepConj_left _ _ _)) ?_
      refine X86.sepOr_elim ?_ ?_
      · refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) (X86.sepExists_elim fun newBase => ?_)
        refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
        refine X86.pure_sepConj_elim_left fun ⟨hRetsEq, hNMin, hNAlign, hNVa⟩ => ?_
        subst hRetsEq
        repeat wp_erased_pure
        wp_erased_load
        refine ProofLib.V4.Tactics.wpOps_undef_erased (A := x86V4Arch) fun u0 _ => ?_
        refine ProofLib.V4.Tactics.wpOps_undef_erased (A := x86V4Arch) fun u1 _ => ?_
        refine ProofLib.V4.Tactics.wpOps_undef_erased (A := x86V4Arch) fun u2 _ => ?_
        refine ProofLib.V4.Tactics.wpOps_undef_erased (A := x86V4Arch) fun u3 _ => ?_
        wp_erased_steps_l2
        exact X86.Entails.trans (X86.Entails.of_eq (by dsimp only [x86VmResources]; sep_perm)) (hOk newBase u0 u1 u2 u3 hNMin hNAlign hNVa)
      · refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
        refine X86.pure_sepConj_elim_left fun hRetsEq => ?_
        subst hRetsEq
        repeat wp_erased_pure1
        wp_erased_load
        refine ProofLib.V4.Tactics.wpOps_undef_erased (A := x86V4Arch) fun u0 _ => ?_
        refine ProofLib.V4.Tactics.wpOps_undef_erased (A := x86V4Arch) fun u1 _ => ?_
        refine ProofLib.V4.Tactics.wpOps_undef_erased (A := x86V4Arch) fun u2 _ => ?_
        refine ProofLib.V4.Tactics.wpOps_undef_erased (A := x86V4Arch) fun u3 _ => ?_
        wp_erased_steps_l2
        exact X86.Entails.trans (X86.Entails.of_eq (by dsimp only [x86VmResources]; sep_perm)) (hFail u0 u1 u2 u3)

/-- `B47`: connects `realloc_mremap_b47_raw` to `realloc_mremap_b43_wp` (on `__mremap` success)
    and `mmap63_restore_heap` + `hFb` (on `MAP_FAILED`). -/
private theorem realloc_mremap_b47_wp
    {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : ProofLib.X86.V4.X86CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect X86.X86DivW) → Prop}
    {tp ptr : BitVec 64} {bs bsTail pad3 offPad sufMid : List (BitVec 8)}
    {oldReq newReq physAvail slotsAvail : Nat} {st : Pure.MallocngState}
    {gPos oldAid offUnits : Nat} {v2 : Val}
    {Fuser : X86.SepProp} {postRes : List Val → X86.SepProp}
    (hgPos : gPos < st.groups.length)
    (hInv : Pure.MallocngStateInv st)
    (hVa : X86VaBounds st)
    (hPEq : ptr = (st.groups[gPos]'hgPos).slotAddr 0 + BitVec.ofNat 64 (Pure.UNIT * offUnits))
    (hidx : 0 < (st.groups[gPos]'hgPos).slots.length)
    (hSl : (st.groups[gPos]'hgPos).slots[0]'hidx = .userAlloc oldAid oldReq offUnits)
    (hSlLen : (st.groups[gPos]'hgPos).slots.length = 1)
    (hSlEq : (st.groups[gPos]'hgPos).slots = [.userAlloc oldAid oldReq offUnits])
    (hBsLen : bs.length ≤ oldReq)
    (hTailLen : bsTail.length = oldReq - bs.length)
    (hGrow : oldReq ≤ newReq)
    (hPhys : Pure.reallocPhysCost newReq ≤ physAvail)
    (_hSlots : Pure.reallocSlotsCost newReq ≤ slotsAvail)
    (hNewLt64 : newReq < 2 ^ 64)
    (hSc63 : (st.groups[gPos]'hgPos).sc = Pure.MMAP_SC)
    (hLast0 : (st.groups[gPos]'hgPos).lastIdx = 0)
    (hMpPos : 0 < (st.groups[gPos]'hgPos).mapPages)
    (hFitOld : 16 * offUnits + oldReq + 4 ≤ (st.groups[gPos]'hgPos).stride)
    (hOldStrideLe : 16 + (st.groups[gPos]'hgPos).stride ≤ (st.groups[gPos]'hgPos).mapPages * 4096)
    (hOldAlign : (st.groups[gPos]'hgPos).groupAddr.toNat % 4096 = 0)
    (hOldLeNew : (st.groups[gPos]'hgPos).mapPages * 4096 ≤ Pure.mmapAllocPageBytes newReq (16 * offUnits))
    (hNewLe36 : Pure.mmapAllocPageBytes newReq (16 * offUnits) ≤ 2 ^ 36)
    (hNewLenLtMax : Pure.mmapAllocPageBytes newReq (16 * offUnits) ≤ vg.maxVmaBytes)
    (hDiffPhysLe : Pure.mmapAllocPageBytes newReq (16 * offUnits) - (st.groups[gPos]'hgPos).mapPages * 4096 + Pure.freePhysRefund oldReq ≤ Pure.reallocPhysCost newReq)
    (hSlotsGe2 : 2 ≤ slotsAvail)
    (hCap : 4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail ≤ X86_MAX_HEAP_PHYS_INIT ∧
      (0 < st.availMetaAreas → st.availMetaAreaBrk.toNat + 4096 * st.availMetaAreas ≤ X86_USER_VA_LIMIT.toNat) ∧
      st.brkStart.toNat + 16384 + X86_MAX_HEAP_PHYS_INIT ≤ X86_USER_VA_LIMIT.toNat)
    (hVaG : (st.groups[gPos]'hgPos).groupAddr.toNat + (st.groups[gPos]'hgPos).mapPages * 4096 ≤ X86_USER_VA_LIMIT.toNat)
    (hNewLenMask :
      (BitVec.ofNat 64 (16 * offUnits + newReq + 0x1013) &&& 0xfffffffffffff000#64) =
      BitVec.ofNat 64 (Pure.mmapAllocPageBytes newReq (16 * offUnits)))
    (hP3 : pad3.length = 3)
    (hOP : offPad.length = (if offUnits == 0 then 0 else Pure.UNIT * offUnits - 4))
    (hSM : sufMid.length = (let oldRem := ((st.groups[gPos]'hgPos).stride - Pure.IB) - (Pure.UNIT * offUnits + oldReq);
      if oldRem == 0 then 0 else if oldRem ≤ 4 then oldRem - 1 else if oldRem == 5 then 0 else oldRem - 6))
    (hCallMremap : ∀ oldAddr oldSize newSize (mbs : List (BitVec 8)),
      envCtx.calls 5 ccSysv6 (mremapMaymoveVmaFnSpecAt vg tp oldAddr oldSize newSize mbs).spec)
    (hB43Post : ∀ (newBase : BitVec 64),
      AsmCore.MMAP_MIN_ADDR ≤ newBase.toNat →
      newBase.toNat % 4096 = 0 →
      newBase.toNat + Pure.mmapAllocPageBytes newReq (16 * offUnits) ≤ X86_USER_VA_LIMIT.toNat →
      let newLen := Pure.mmapAllocPageBytes newReq (16 * offUnits)
      let newPages := newLen / 4096
      let physMid := physAvail - (newLen - (st.groups[gPos]'hgPos).mapPages * 4096)
      let st' := Pure.mremapResizeState st gPos newBase newPages oldAid newReq offUnits
      let newPtr := newBase + BitVec.ofNat 64 (16 + 16 * offUnits)
      ∀ (hgPos' : gPos < st'.groups.length),
        Pure.MallocngStateInv st' →
        X86VaBounds st' →
        newPtr ≠ 0#64 →
        newPtr.toNat % 16 = 0 →
        newPtr.toNat + newReq ≤ X86_USER_VA_LIMIT.toNat →
        newPtr.toNat + newReq ≤ 2 ^ 64 →
        newPtr = (st'.groups[gPos]'hgPos').slotAddr 0 + BitVec.ofNat 64 (Pure.UNIT * offUnits) →
        ∀ (hIdx' : 0 < (st'.groups[gPos]'hgPos').slots.length),
          (st'.groups[gPos]'hgPos').slots[0]'hIdx' = .userAlloc oldAid newReq offUnits →
          (st'.allocTable = fun k =>
            if k = oldAid then
              some (Pure.encodeBlockInfo
                { ptr := newPtr, reqSize := newReq,
                  groupId := (st'.groups[gPos]'hgPos').groupId,
                  slotIdx := 0, offUnits := offUnits,
                  sc := (st'.groups[gPos]'hgPos').sc,
                  mapPages := (st'.groups[gPos]'hgPos').mapPages })
            else st.allocTable k) →
          newPages * 4096 = newLen →
          ((midAllocaRes x86V4Arch.logic libc_reallocCert.l2Fn.allocas ab ∗ Fuser) ∗
           X86.ptsTo newPtr .full bs ∗
           X86.ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
           MallocngHeapInv x86VmResources vg pl physMid slotsAvail st' ∗
           AllocatorExtraInv physMid st' ∗
           ErrnoOwn tp) ⊢ |==> postRes [.int .w64 newPtr])
    (hFb : ∀ (v0' v1' v3' v4' v5' : Val) (F Pheap : X86.SepProp),
      (F ⊢ |==> midAllocaRes x86V4Arch.logic libc_reallocCert.l2Fn.allocas ab) →
      (Pheap ⊢ |==> MallocngHeapInv x86VmResources vg pl physAvail slotsAvail st) →
      (F ∗ Fuser ∗ X86.ptsTo ptr .full bs ∗ X86.ptsTo (ptr + BitVec.ofNat 64 bs.length) .full bsTail ∗
       Pheap ∗ AllocatorExtraInv physAvail st ∗ ErrnoOwn tp) ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg libc_reallocCert.l2Fn ab
          (fun rets => |==> postRes rets) (fun rets => |==> postRes rets)
          onExit 72
          [v0', v1', .int .w64 ptr, v3', v4', v5', .int .w64 (BitVec.ofNat 64 newReq),
           .int .w64 (ptr + BitVec.ofNat 64 oldReq)]) :
    let g := st.groups[gPos]'hgPos
    let oldLen := g.mapPages * 4096
    let newLen := Pure.mmapAllocPageBytes newReq (16 * offUnits)
    let fullBs := mmap63ContigBytes g oldReq offUnits pad3 offPad sufMid bs bsTail
    let post := fun rets => |==> postRes rets
    (Fuser ∗
     midAllocaRes x86V4Arch.logic libc_reallocCert.l2Fn.allocas ab ∗
     X86.ptsTo g.groupAddr .full fullBs ∗
     X86.ptsToUninit (g.groupAddr + BitVec.ofNat 64 (13 + g.stride)) (oldLen - (13 + g.stride)) ∗
     x86VmResources.anonRange g.groupAddr oldLen ∗
     X86.vmaTokenAt vg g.groupAddr oldLen ∗
     X86.ptsToU64 (g.metaAddr + 0#64) .full g.prevMeta ∗
     X86.ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
     X86.ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
     X86.ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
     X86.ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
     X86.ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
     mmap63RestHeap vg pl st gPos ∗
     SlabPool x86VmResources vg physAvail slotsAvail ∗
     ErrnoOwn tp) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg libc_reallocCert.l2Fn ab post post onExit 47
        [.int .w64 (BitVec.ofNat 64 newLen), .int .w64 g.metaAddr, .int .w64 ptr,
         .int .w64 (BitVec.ofNat 64 oldLen), .int .w64 g.groupAddr, .int .w64 (g.slotAddr 0),
         v2, .int .w64 (BitVec.ofNat 64 newReq), .int .w64 (ptr + BitVec.ofNat 64 oldReq),
         .int .w64 (BitVec.ofNat 64 (16 * offUnits + newReq + 0x1013)),
         .int .w64 (BitVec.ofNat 64 (16 * offUnits))] := by
  intro g oldLen newLen fullBs post
  have hAllocasEq : midAllocaRes x86V4Arch.logic libc_reallocCert.l2Fn.allocas ab =
      (⌜(ab 0).toNat + 24 ≤ 2 ^ 64⌝ ∗ X86.ptsToUninit (ab 0) 24) := by
    have hL : libc_reallocCert.l2Fn.allocas = [{ size := 24, align := 8 }] := rfl
    rw [hL, ProofLib.Core.V5.midAllocaRes_singleton]
    change (⌜(ab 0).toNat + 24 ≤ 2 ^ 64⌝ ∗ X86.ptsToUninit (ab 0) 24 ∗ X86.emp) = _
    rw [X86.sepConj_emp]
  have hFullLen : fullBs.length = 13 + g.stride :=
    mmap63ContigBytes_len g oldReq offUnits pad3 offPad sufMid bs bsTail
      hFitOld hBsLen hTailLen hP3 hOP hSM
  have hDiffLePhys : newLen - oldLen ≤ physAvail := by
    dsimp only [newLen, oldLen, g]; omega
  have hOldLt64 : oldLen < 2 ^ 64 := by
    have : X86_USER_VA_LIMIT.toNat < 2 ^ 64 := by decide
    dsimp only [oldLen, g]; omega
  have hNewLt64' : newLen < 2 ^ 64 := by
    have h2 : (2 : Nat) ^ 36 < 2 ^ 64 := by decide
    dsimp only [newLen] at hNewLe36 ⊢; omega
  have hNewLenDiv : newLen % 4096 = 0 := by
    dsimp only [newLen]; unfold Pure.mmapAllocPageBytes Arm64.Process.pageAlignUp Arm64.Obj.pageSize; omega
  let newPages := newLen / 4096
  have hNewPagesMul : newPages * 4096 = newLen := by dsimp only [newPages]; omega
  have hOldAlEq : AsmCore.pageAlignUp oldLen = oldLen := pageAlignUp_mul4096 g.mapPages
  have hNewAlEq : AsmCore.pageAlignUp newLen = newLen := by
    rw [← hNewPagesMul]; exact pageAlignUp_mul4096 newPages
  let restHeap : X86.SepProp := mmap63RestHeap vg pl st gPos
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (midAllocaRes x86V4Arch.logic libc_reallocCert.l2Fn.allocas ab ∗
         (Fuser ∗
          X86.ptsTo g.groupAddr .full fullBs ∗
          X86.ptsToUninit (g.groupAddr + BitVec.ofNat 64 (13 + g.stride)) (oldLen - (13 + g.stride)) ∗
          x86VmResources.anonRange g.groupAddr oldLen ∗
          X86.vmaTokenAt vg g.groupAddr oldLen ∗
          X86.ptsToU64 (g.metaAddr + 0#64) .full g.prevMeta ∗
          X86.ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
          X86.ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
          X86.ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
          X86.ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
          X86.ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
          restHeap ∗
          SlabPool x86VmResources vg physAvail slotsAvail ∗
          ErrnoOwn tp))) ?_
  rw [hAllocasEq, X86.sepConj_assoc]
  refine X86.pure_sepConj_elim_left fun hAbBnd => ?_
  have hAbSplit : X86.ptsToUninit (ab 0) 24 =
      (X86.ptsToUninit (ab 0) 8 ∗ X86.ptsToUninit (ab 0 + 8#64) 8 ∗ X86.ptsToUninit (ab 0 + 16#64) 8) := by
    conv => lhs; rw [show (24 : Nat) = 8 + (8 + 8) from rfl]
    rw [X86.ptsToUninit_add (n := 8) (m := 8 + 8) (by omega),
        X86.ptsToUninit_add (n := 8) (m := 8) (by omega)]
    have ha16 : ab 0 + 8#64 + 8#64 = ab 0 + 16#64 := by bv_omega
    rw [ha16]
  rw [hAbSplit]
  have hSlabSplit :
      SlabPool x86VmResources vg physAvail slotsAvail ⊢
      (SlabPool x86VmResources vg (physAvail - (newLen - oldLen)) (slotsAvail - 2) ∗
       X86.physMemOwn (newLen - oldLen) ∗
       X86.vaSlotsAt vg 2) := by
    have hP : physAvail = (physAvail - (newLen - oldLen)) + (newLen - oldLen) := by omega
    have hS : slotsAvail = (slotsAvail - 2) + 2 := by omega
    conv => lhs; rw [hP, hS]
    refine X86.Entails.trans (slabPool_split_phys (vm := x86VmResources) (vg := vg)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_right _ (slabPool_split_slots (vm := x86VmResources) (vg := vg))) ?_
    unfold VaSlots x86VmResources
    exact X86.Entails.of_eq (by sep_perm)
  refine X86.Entails.trans (by sep_perm :
      _ ⊢ (SlabPool x86VmResources vg physAvail slotsAvail ∗ _)) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ hSlabSplit) ?_
  let Frest : X86.SepProp :=
    Fuser ∗
    X86.ptsToUninit (ab 0) 8 ∗
    X86.ptsToUninit (ab 0 + 16#64) 8 ∗
    X86.ptsToU64 (g.metaAddr + 0#64) .full g.prevMeta ∗
    X86.ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
    X86.ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
    X86.ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
    X86.ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
    X86.ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
    restHeap ∗
    SlabPool x86VmResources vg (physAvail - (newLen - oldLen)) (slotsAvail - 2)
  let FAlloca :=
    X86.ptsToUninit (ab 0) 8 ∗
    X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 newLen)) ∗
    X86.ptsToUninit (ab 0 + 16#64) 8
  have hFAllocaBack : FAlloca ⊢ |==> midAllocaRes x86V4Arch.logic libc_reallocCert.l2Fn.allocas ab := by
    dsimp only [FAlloca]
    rw [hAllocasEq, hAbSplit]
    refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ (X86.ptsTo_to_uninit _ _))) ?_
    refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.bupd_frame_r _ _)) ?_
    refine X86.Entails.trans (X86.bupd_frame_l _ _) (X86.bupd_mono ?_)
    exact X86.pure_sepConj_intro_left hAbBnd X86.Entails.rfl
  refine X86.Entails.trans (X86.Entails.of_eq (by dsimp only [Frest]; rw [hFullLen]; sep_perm))
    (realloc_mremap_b47_raw (vg := vg) (envCtx := envCtx) (cfg := cfg) (ab := ab)
      (post := post) (retPost := post) (onExit := onExit)
      (tp := tp) (groupAddr := g.groupAddr) (metaAddr := g.metaAddr) (ptr := ptr)
      (slot0 := g.slotAddr 0) (fullBs := fullBs)
      (oldLen := oldLen) (newLen := newLen) (newReq := newReq) (oldReq := oldReq)
      (rawNew := 16 * offUnits + newReq + 0x1013) (offBytes := 16 * offUnits)
      (v2 := v2) (Frest := Frest)
      hOldAlEq hNewAlEq hOldAlign (by dsimp only [oldLen, g]; omega) (by dsimp only [newLen, oldLen, g]; omega)
      hOldLeNew hOldLt64 hNewLt64' hNewLenLtMax hVaG (by rw [hFullLen]; dsimp only [oldLen, g]; omega)
      (hCallMremap g.groupAddr oldLen newLen fullBs) ?_ ?_)
  · intro newBase u0 u1 u2 u3 hNMin hNAlign hNVa
    have hNotNeg1 : (newBase == 0xffffffffffffffff#64) = false := by
      rw [beq_eq_false_iff_ne]; intro hz
      have hVaLt : X86_USER_VA_LIMIT.toNat < 2 ^ 64 - 1 := by decide
      rw [hz] at hNVa; simp at hNVa; omega
    refine realloc_mremap_b42_ok hNotNeg1 ?_
    have hSlabMerge :
        (SlabPool x86VmResources vg (physAvail - (newLen - oldLen)) (slotsAvail - 2) ∗
         X86.vaSlotsAt vg 2 ∗ X86.physMemOwn (oldLen - newLen)) ⊢
        SlabPool x86VmResources vg (physAvail - (newLen - oldLen)) slotsAvail := by
      have hS : (slotsAvail - 2) + 2 = slotsAvail := by omega
      have hZ : oldLen - newLen = 0 := by dsimp only [newLen, oldLen, g]; omega
      rw [hZ, X86.physMemOwn_zero]
      conv => rhs; rw [← hS]
      refine X86.Entails.trans (by unfold VaSlots x86VmResources; sep_perm :
        _ ⊢ (VaSlots x86VmResources vg 2 ∗ SlabPool x86VmResources vg (physAvail - (newLen - oldLen)) (slotsAvail - 2))) ?_
      exact slabPool_credit_slots
    refine X86.Entails.trans (by dsimp only [Frest, FAlloca]; sep_perm :
      _ ⊢ ((SlabPool x86VmResources vg (physAvail - (newLen - oldLen)) (slotsAvail - 2) ∗
            X86.vaSlotsAt vg 2 ∗ X86.physMemOwn (oldLen - newLen)) ∗
           (X86.ptsTo newBase .full (fullBs.take newLen) ∗
            X86.ptsToUninit (newBase + BitVec.ofNat 64 (min fullBs.length newLen))
              (newLen - min fullBs.length newLen) ∗
            x86VmResources.anonRange newBase newLen ∗
            X86.vmaTokenAt vg newBase newLen ∗
            ErrnoOwn tp ∗
            (FAlloca ∗ Fuser) ∗
            X86.ptsToU64 (g.metaAddr + 0#64) .full g.prevMeta ∗
            X86.ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
            X86.ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
            X86.ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
            X86.ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
            X86.ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
            restHeap))) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ hSlabMerge) ?_
    refine X86.Entails.trans (X86.Entails.of_eq (by sep_perm))
      (realloc_mremap_b43_wp (vg := vg) (pl := pl) (envCtx := envCtx) (cfg := cfg) (ab := ab)
        (onExit := onExit) (tp := tp) (bs := bs) (bsTail := bsTail)
        (oldReq := oldReq) (newReq := newReq) (physAvail := physAvail) (slotsAvail := slotsAvail)
        (st := st) (gPos := gPos) (oldAid := oldAid) (offUnits := offUnits)
        (newBase := newBase) (pad3 := pad3) (offPad := offPad) (sufMid := sufMid)
        (physMid := physAvail - (newLen - oldLen))
        (FAlloca := FAlloca ∗ Fuser)
        (FAllocaOut := midAllocaRes x86V4Arch.logic libc_reallocCert.l2Fn.allocas ab ∗ Fuser)
        (postRes := postRes)
        hgPos hInv hVa hidx hSl hBsLen hTailLen hGrow hNewLt64 hSc63 hLast0 hMpPos
        hFitOld hOldLeNew hNewLe36 hDiffLePhys hCap hVaG hNewLenMask
        hNMin hNAlign hNVa rfl hP3 hOP hSM
        (X86.Entails.trans (X86.sepConj_mono_left _ hFAllocaBack) (X86.bupd_frame_r _ _))
        (hB43Post newBase hNMin hNAlign hNVa))
  · intro u0 u1 u2 u3
    refine realloc_mremap_b42_fail (base := 0xffffffffffffffff#64) (by decide) ?_
    have hUnpack := mmap63_pack_unpack_eq vg g oldAid oldReq offUnits ptr pad3 offPad sufMid bs bsTail
      hLast0 hMpPos hSlLen hSl hPEq hFitOld hOldStrideLe hVaG hBsLen hTailLen hP3 hOP hSM
    dsimp only at hUnpack
    rw [hFullLen]
    refine X86.Entails.trans (by dsimp only [Frest, FAlloca]; sep_perm :
      _ ⊢ ((X86.ptsTo g.groupAddr .full fullBs ∗
            X86.ptsToUninit (g.groupAddr + BitVec.ofNat 64 (13 + g.stride)) (oldLen - (13 + g.stride)) ∗
            x86VmResources.anonRange g.groupAddr oldLen ∗
            X86.vmaTokenAt vg g.groupAddr oldLen) ∗
           (X86.vaSlotsAt vg 2 ∗ X86.physMemOwn (newLen - oldLen) ∗ ErrnoOwn tp ∗
            FAlloca ∗ Fuser ∗
            X86.ptsToU64 (g.metaAddr + 0#64) .full g.prevMeta ∗
            X86.ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
            X86.ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
            X86.ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
            X86.ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
            X86.ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
            restHeap ∗
            SlabPool x86VmResources vg (physAvail - (newLen - oldLen)) (slotsAvail - 2)))) ?_
    have hUnpack' :
        (X86.ptsTo g.groupAddr .full fullBs ∗
         X86.ptsToUninit (g.groupAddr + BitVec.ofNat 64 (13 + g.stride)) (oldLen - (13 + g.stride)) ∗
         x86VmResources.anonRange g.groupAddr oldLen ∗
         X86.vmaTokenAt vg g.groupAddr oldLen) = _ := hUnpack
    rw [hUnpack']
    have hRestoreHeap := mmap63_restore_heap (vg := vg) (pl := pl) (ptr := ptr)
      (oldReq := oldReq) (newReq := newReq) (physAvail := physAvail) (slotsAvail := slotsAvail)
      (st := st) (gPos := gPos) (oldAid := oldAid) (offUnits := offUnits)
      (pad3 := pad3) (offPad := offPad) (sufMid := sufMid)
      hgPos hInv hVa hPEq hLast0 hMpPos hSlEq hOldLeNew hDiffLePhys hSlotsGe2 hP3 hOP hSM
    dsimp only [restHeap, mmap63RestHeap]
    refine X86.Entails.trans ?_ (hFb _ _ _ _ _ FAlloca _ hFAllocaBack hRestoreHeap)
    unfold AllocatorExtraInv
    refine X86.Entails.trans (X86.pure_sepConj_intro_left hCap X86.Entails.rfl) ?_
    exact X86.Entails.of_eq (by dsimp only [FAlloca]; sep_perm)

/-- `B37..B43 + B47`: handles `newReq > min(availSize, 0x1ffeb)`.
    If `newReq ≤ 0x1ffeb` or `g.sc ≤ 47`, jumps to `B72` (`realloc_fallback_b72_wp`).
    If `g.sc = 63` and `newReq > 0x1ffeb`, resizes in-place (if `oldLen = newLen`) or via
    `__mremap` (`B47`, falling back to `B72` on `MAP_FAILED`), then updates `meta.mem`,
    `meta.flags`, sentinel `0#8`, and slack (`B44`/`B46` -> `B74`). -/
public theorem realloc_mremap_b37_wp
    {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : ProofLib.X86.V4.X86CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect X86.X86DivW) → Prop}
    {tp ptr : BitVec 64} {bs bsTail : List (BitVec 8)}
    {oldReq newReq physAvail slotsAvail : Nat} {st : Pure.MallocngState}
    {gPos idx oldAid offUnits : Nat}
    {v9 v2 : Val} {Pgroup Fuser : X86.SepProp} {postRes : List Val → X86.SepProp}
    (hgPos : gPos < st.groups.length)
    (hInv : Pure.MallocngStateInv st)
    (hVa : X86VaBounds st)
    (hPEq : ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (Pure.UNIT * offUnits))
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hSl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc oldAid oldReq offUnits)
    (hBsLen : bs.length ≤ oldReq)
    (hTailLen : bsTail.length = oldReq - bs.length)
    (hGrow : oldReq ≤ newReq)
    (hPos : 1 ≤ newReq)
    (hNewLeMax : newReq ≤ Pure.MAX_MALLOC_REQ)
    (hPhys : Pure.reallocPhysCost newReq ≤ physAvail)
    (hSlots : Pure.reallocSlotsCost newReq ≤ slotsAvail)
    (_hPtrBound : ptr.toNat + oldReq ≤ 2 ^ 64)
    (hNewVma : Pure.mmapAllocPageBytes newReq 4080 ≤ vg.maxVmaBytes)
    (hToGroup : Pgroup ⊢ |==> GroupAt x86VmResources vg (st.groups[gPos]'hgPos))
    (hToMat : (st.groups[gPos]'hgPos).sc = Pure.MMAP_SC →
      let g := st.groups[gPos]'hgPos
      let oldRem := (g.stride - Pure.IB) - (Pure.UNIT * offUnits + oldReq)
      (Pgroup ∗ X86.ptsTo ptr .full bs ∗ X86.ptsTo (ptr + BitVec.ofNat 64 bs.length) .full bsTail) ⊢
        ∃ₛ (pad3 offPad sufMid : List (BitVec 8)),
          ⌜pad3.length = 3 ∧
           offPad.length = (if offUnits == 0 then 0 else Pure.UNIT * offUnits - 4) ∧
           sufMid.length = (if oldRem == 0 then 0 else if oldRem ≤ 4 then oldRem - 1 else if oldRem == 5 then 0 else oldRem - 6)⌝ ∗
          X86.ptsTo g.groupAddr .full (mmap63ContigBytes g oldReq offUnits pad3 offPad sufMid bs bsTail) ∗
          X86.ptsToUninit (g.groupAddr + BitVec.ofNat 64 (13 + g.stride)) (g.mapPages * 4096 - (13 + g.stride)) ∗
          x86VmResources.anonRange g.groupAddr (g.mapPages * 4096) ∗
          X86.vmaTokenAt vg g.groupAddr (g.mapPages * 4096))
    (hCallMremap : ∀ oldAddr oldSize newSize (mbs : List (BitVec 8)),
      envCtx.calls 5 ccSysv6 (mremapMaymoveVmaFnSpecAt vg tp oldAddr oldSize newSize mbs).spec)
    (hB43Post :
      (st.groups[gPos]'hgPos).sc = Pure.MMAP_SC →
      idx = 0 →
      Pure.MMAP_THRESHOLD ≤ newReq →
      offUnits ≤ 255 →
      (st.groups[gPos]'hgPos).mapPages * 4096 ≤ Pure.mmapAllocPageBytes newReq (16 * offUnits) →
      Pure.mmapAllocPageBytes newReq (16 * offUnits) - (st.groups[gPos]'hgPos).mapPages * 4096 + Pure.freePhysRefund oldReq ≤ Pure.reallocPhysCost newReq →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail ≤ X86_MAX_HEAP_PHYS_INIT →
      ∀ (newBase : BitVec 64),
        AsmCore.MMAP_MIN_ADDR ≤ newBase.toNat →
        newBase.toNat % 4096 = 0 →
        newBase.toNat + Pure.mmapAllocPageBytes newReq (16 * offUnits) ≤ X86_USER_VA_LIMIT.toNat →
        let newLen := Pure.mmapAllocPageBytes newReq (16 * offUnits)
        let newPages := newLen / 4096
        let physMid := physAvail - (newLen - (st.groups[gPos]'hgPos).mapPages * 4096)
        let st' := Pure.mremapResizeState st gPos newBase newPages oldAid newReq offUnits
        let newPtr := newBase + BitVec.ofNat 64 (16 + 16 * offUnits)
        ∀ (hgPos' : gPos < st'.groups.length),
          Pure.MallocngStateInv st' →
          X86VaBounds st' →
          newPtr ≠ 0#64 →
          newPtr.toNat % 16 = 0 →
          newPtr.toNat + newReq ≤ X86_USER_VA_LIMIT.toNat →
          newPtr.toNat + newReq ≤ 2 ^ 64 →
          newPtr = (st'.groups[gPos]'hgPos').slotAddr 0 + BitVec.ofNat 64 (Pure.UNIT * offUnits) →
          ∀ (hIdx' : 0 < (st'.groups[gPos]'hgPos').slots.length),
            (st'.groups[gPos]'hgPos').slots[0]'hIdx' = .userAlloc oldAid newReq offUnits →
            (st'.allocTable = fun k =>
              if k = oldAid then
                some (Pure.encodeBlockInfo
                  { ptr := newPtr, reqSize := newReq,
                    groupId := (st'.groups[gPos]'hgPos').groupId,
                    slotIdx := 0, offUnits := offUnits,
                    sc := (st'.groups[gPos]'hgPos').sc,
                    mapPages := (st'.groups[gPos]'hgPos').mapPages })
              else st.allocTable k) →
            newPages * 4096 = newLen →
            ((midAllocaRes x86V4Arch.logic libc_reallocCert.l2Fn.allocas ab ∗ Fuser) ∗
           X86.ptsTo newPtr .full bs ∗
           X86.ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
           MallocngHeapInv x86VmResources vg pl physMid slotsAvail st' ∗
           AllocatorExtraInv physMid st' ∗
           ErrnoOwn tp) ⊢ |==> postRes [.int .w64 newPtr])
    (hFb : ∀ (v0' v1' v3' v4' v5' : Val) (F Pheap : X86.SepProp),
      (F ⊢ |==> midAllocaRes x86V4Arch.logic libc_reallocCert.l2Fn.allocas ab) →
      (Pheap ⊢ |==> MallocngHeapInv x86VmResources vg pl physAvail slotsAvail st) →
      (F ∗ Fuser ∗ X86.ptsTo ptr .full bs ∗ X86.ptsTo (ptr + BitVec.ofNat 64 bs.length) .full bsTail ∗
       Pheap ∗ AllocatorExtraInv physAvail st ∗ ErrnoOwn tp) ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg libc_reallocCert.l2Fn ab
          (fun rets => |==> postRes rets) (fun rets => |==> postRes rets)
          onExit 72
          [v0', v1', .int .w64 ptr, v3', v4', v5', .int .w64 (BitVec.ofNat 64 newReq),
           .int .w64 (ptr + BitVec.ofNat 64 oldReq)]) :
    let g := st.groups[gPos]'hgPos
    let availSize := (g.stride - Pure.IB) - Pure.UNIT * offUnits
    let flags16 := BitVec.zeroExtend 64 (BitVec.truncate 16 (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages))
    let post := fun rets => |==> postRes rets
    (Fuser ∗
     midAllocaRes x86V4Arch.logic libc_reallocCert.l2Fn.allocas ab ∗
     X86.ptsTo ptr .full bs ∗
     X86.ptsTo (ptr + BitVec.ofNat 64 bs.length) .full bsTail ∗
     Pgroup ∗
     AllocCtx (pl.atomAddr malloc_contextAtomId) st ∗
     X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
     sepList MetaSlot st.groups ∗
     sepList (GroupAt x86VmResources vg) (st.groups.take gPos ++ st.groups.drop (gPos + 1)) ∗
     sepList (MetaAreaAt x86VmResources vg st.secret) st.metaAreas ∗
     FreeMetaRingSep st.freeMetaRing ∗
     X86.brkOwn st.brkStart st.brkCur ∗
     SlabPool x86VmResources vg physAvail slotsAvail ∗
     AllocatorExtraInv physAvail st ∗
     ErrnoOwn tp) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg libc_reallocCert.l2Fn ab post post onExit 37
        [.int .w64 flags16, v9, .int .w64 (g.slotEndAddr idx), .int .w64 g.metaAddr,
         .int .w64 ptr, .int .w64 (BitVec.ofNat 64 availSize),
         .int .w64 (BitVec.ofNat 64 g.sc), .int .w64 (g.slotAddr idx),
         v2, .int .w64 (BitVec.ofNat 64 newReq), .int .w64 (ptr + BitVec.ofNat 64 oldReq)] := by
  intro g availSize flags16 post
  have hAllocasEq : midAllocaRes x86V4Arch.logic libc_reallocCert.l2Fn.allocas ab =
      (⌜(ab 0).toNat + 24 ≤ 2 ^ 64⌝ ∗ X86.ptsToUninit (ab 0) 24) := by
    have hL : libc_reallocCert.l2Fn.allocas = [{ size := 24, align := 8 }] := rfl
    rw [hL, ProofLib.Core.V5.midAllocaRes_singleton]
    change (⌜(ab 0).toNat + 24 ≤ 2 ^ 64⌝ ∗ X86.ptsToUninit (ab 0) 24 ∗ X86.emp) = _
    rw [X86.sepConj_emp]
  have hNewLt64 : newReq < 2 ^ 64 := by unfold Pure.MAX_MALLOC_REQ at hNewLeMax; omega
  have hGrpSplit := sepList_extract (GroupAt x86VmResources vg) st.groups gPos hgPos
  have hToHeap :
      (Pgroup ∗
       AllocCtx (pl.atomAddr malloc_contextAtomId) st ∗
       X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
       sepList MetaSlot st.groups ∗
       sepList (GroupAt x86VmResources vg) (st.groups.take gPos ++ st.groups.drop (gPos + 1)) ∗
       sepList (MetaAreaAt x86VmResources vg st.secret) st.metaAreas ∗
       FreeMetaRingSep st.freeMetaRing ∗
       X86.brkOwn st.brkStart st.brkCur ∗
       SlabPool x86VmResources vg physAvail slotsAvail) ⊢
      |==> MallocngHeapInv x86VmResources vg pl physAvail slotsAvail st := by
    refine X86.Entails.trans (X86.sepConj_mono_left _ hToGroup) ?_
    refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
    unfold MallocngHeapInv
    rw [hGrpSplit]
    exact X86.pure_sepConj_intro_left ⟨hInv, hVa⟩ (X86.Entails.of_eq (by sep_perm))
  -- Step `B37`: `newReq ≤ 0x1ffeb` -> `B72`, else -> `B38`
  rw [show libc_reallocCert.l2Fn = L2.raiseFn .erased libc_reallocL1Fn libc_reallocL2Hints from rfl]
  wp_erased_steps_l2
  by_cases hSmall : newReq ≤ 0x1ffeb
  · have hCond : BitVec.ule (BitVec.ofNat 64 newReq) 0x000000000001ffeb#64 = true := by
      simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNewLt64]
      exact decide_eq_true (by omega)
    simp only [hCond, ↓reduceIte]
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (midAllocaRes x86V4Arch.logic libc_reallocCert.l2Fn.allocas ab ∗ Fuser ∗
           X86.ptsTo ptr .full bs ∗ X86.ptsTo (ptr + BitVec.ofNat 64 bs.length) .full bsTail ∗
           (Pgroup ∗ AllocCtx (pl.atomAddr malloc_contextAtomId) st ∗
            X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
            sepList MetaSlot st.groups ∗
            sepList (GroupAt x86VmResources vg) (st.groups.take gPos ++ st.groups.drop (gPos + 1)) ∗
            sepList (MetaAreaAt x86VmResources vg st.secret) st.metaAreas ∗
            FreeMetaRingSep st.freeMetaRing ∗
            X86.brkOwn st.brkStart st.brkCur ∗
            SlabPool x86VmResources vg physAvail slotsAvail) ∗
           AllocatorExtraInv physAvail st ∗ ErrnoOwn tp)) ?_
    exact hFb _ _ _ _ _ _ _ (X86.bupd_intro _) hToHeap
  · have hCond : BitVec.ule (BitVec.ofNat 64 newReq) 0x000000000001ffeb#64 = false := by
      simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNewLt64]
      exact decide_eq_false (by omega)
    simp only [hCond, Bool.false_eq_true, ↓reduceIte]
    -- Step `B38`: `g.sc ≤ 0x2f` -> `B72`, else (`g.sc = 63`) -> `B39`
    have hgw : Pure.GroupWf st g := hInv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g (List.getElem_mem hgPos)
    have hScOr : g.sc < 48 ∨ g.sc = Pure.MMAP_SC := hgw.2.2.2.2.2.2.2.2.1
    wp_erased_steps_l2
    rcases hScOr with hSc48 | hSc63
    · have hCondSc : BitVec.ule (BitVec.truncate 8 (BitVec.ofNat 64 g.sc)) 0x2f#8 = true := by
        have hAll : ∀ i : Fin 48, BitVec.ule (BitVec.truncate 8 (BitVec.ofNat 64 i.1)) 0x2f#8 = true := by decide
        exact hAll ⟨g.sc, hSc48⟩
      simp only [hCondSc, ↓reduceIte]
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (midAllocaRes x86V4Arch.logic libc_reallocCert.l2Fn.allocas ab ∗ Fuser ∗
             X86.ptsTo ptr .full bs ∗ X86.ptsTo (ptr + BitVec.ofNat 64 bs.length) .full bsTail ∗
             (Pgroup ∗ AllocCtx (pl.atomAddr malloc_contextAtomId) st ∗
              X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
              sepList MetaSlot st.groups ∗
              sepList (GroupAt x86VmResources vg) (st.groups.take gPos ++ st.groups.drop (gPos + 1)) ∗
              sepList (MetaAreaAt x86VmResources vg st.secret) st.metaAreas ∗
              FreeMetaRingSep st.freeMetaRing ∗
              X86.brkOwn st.brkStart st.brkCur ∗
              SlabPool x86VmResources vg physAvail slotsAvail) ∗
             AllocatorExtraInv physAvail st ∗ ErrnoOwn tp)) ?_
      exact hFb _ _ _ _ _ _ _ (X86.bupd_intro _) hToHeap
    · have hCondSc : BitVec.ule (BitVec.truncate 8 (BitVec.ofNat 64 g.sc)) 0x2f#8 = false := by
        rw [hSc63]; decide
      simp only [hCondSc, Bool.false_eq_true, ↓reduceIte]
      -- Step `B39`: `(flags16 & 0xfc0) == 0xfc0` (TRUE since `g.sc = 63`!) -> `B41`
      have hSc63' : g.sc = 63 := hSc63
      have hLast0 : g.lastIdx = 0 := (hgw.2.2.2.2.2.2.2.2.2.1 hSc63).1
      have hMpPos : 0 < g.mapPages := (hgw.2.2.2.2.2.2.2.2.2.1 hSc63).2.1
      have hSlLen : g.slots.length = 1 := by have := hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
      have hIdx0 : idx = 0 := by dsimp only [g] at hSlLen; omega
      subst hIdx0
      have hMetaFlagsVal :
          Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages =
          BitVec.ofNat 64 ((if g.freeable then 32 else 0) + 63 * 64 + g.mapPages * 4096) := by
        rw [hLast0, hSc63']; exact packMetaFlags_mmap_val g.freeable g.mapPages
      have hFlagsCond : ((BitVec.truncate 16 flags16 &&& 0x0fc0#16) == 0x0fc0#16) = true := by
        dsimp only [flags16]; rw [hMetaFlagsVal]
        have hT16 : BitVec.truncate 16 (BitVec.zeroExtend 64
            (BitVec.truncate 16 (BitVec.ofNat 64 ((if g.freeable then 32 else 0) + 63 * 64 + g.mapPages * 4096)))) =
            BitVec.ofNat 16 ((if g.freeable then 32 else 0) + 63 * 64 + (g.mapPages % 16) * 4096) := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
          omega
        rw [hT16]
        have hAll : ∀ (fb : Bool) (hi : Fin 16),
            ((BitVec.ofNat 16 ((if fb then 32 else 0) + 63 * 64 + hi.1 * 4096) &&& 0x0fc0#16) == 0x0fc0#16) = true := by
          decide
        exact hAll g.freeable ⟨g.mapPages % 16, Nat.mod_lt _ (by decide)⟩
      wp_erased_steps
      wp_erased_term
      -- Open `MallocngHeapInv` + `AllocatorExtraInv` to inspect `MetaSlot g` and `GroupAt g`
      have hSf := Pure.reallocSlotFacts_of_userAlloc hgw hidx hSl
      have hOffLe : offUnits ≤ 255 := hSf.off_ok.1 hSc63
      have hFitOld : 16 * offUnits + oldReq + 4 ≤ g.stride := hSf.fit_stride
      have hStrOld : g.stride = g.mapPages * 4096 - 16 := by
        unfold Pure.GroupDesc.stride; rw [hSc63]; exact Pure.groupStride_mmap
      have hOldFitPages : 16 * offUnits + oldReq + 20 ≤ g.mapPages * 4096 := by omega
      have hOldTight : g.mapPages * 4096 < 4096 + oldReq + 16 * offUnits + 20 := by
        have hSw := hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 0 hidx
        rw [hSl] at hSw
        have := hSw.2.2.2.2.2 hSc63
        omega
      have hNewThr : Pure.MMAP_THRESHOLD ≤ newReq := by unfold Pure.MMAP_THRESHOLD; omega
      have hMremapBnds := Pure.realloc_mremap_budget_bounds hGrow (by omega) hNewThr hOffLe hOldFitPages hOldTight
      obtain ⟨hOldLeNew, hNewLe36, hFreeRefLeOld, hNewPhysLe, hDiffPhysLe, hSlotsGe2⟩ := hMremapBnds
      let oldLen := g.mapPages * 4096
      let newLen := Pure.mmapAllocPageBytes newReq (16 * offUnits)
      let newPages := newLen / 4096
      have hNewLenDiv : newLen % 4096 = 0 := by
        dsimp only [newLen]; unfold Pure.mmapAllocPageBytes Arm64.Process.pageAlignUp Arm64.Obj.pageSize; omega
      have hNewPagesMul : newPages * 4096 = newLen := by dsimp only [newPages]; omega
      have hNewPagesPos : 0 < newPages := by
        have hGe := Pure.mmapAllocPageBytes_ge newReq (16 * offUnits)
        dsimp only [newPages, newLen] at hGe ⊢; omega
      have hNewFit : 16 + 16 * offUnits + newReq + 4 ≤ newPages * 4096 := by
        have hGe := Pure.mmapAllocPageBytes_ge newReq (16 * offUnits)
        rw [hNewPagesMul]; dsimp only [newLen]; omega
      have hNewLenLtMax : newLen ≤ vg.maxVmaBytes :=
        Nat.le_trans (mmapAllocPageBytes_mono (Nat.le_refl _) (by omega)) hNewVma
      have hOldAddrInfo := hgw.2.2.2.2.2.2.2.2.2.2.2.1 hMpPos
      have hOldMin : AsmCore.MMAP_MIN_ADDR ≤ g.groupAddr.toNat := hOldAddrInfo.2.1
      have hOldAlign : g.groupAddr.toNat % 4096 = 0 := hOldAddrInfo.2.2.1
      have hOldStrideLe : 16 + g.stride ≤ oldLen := by omega
      -- Unpack `AllocatorExtraInv` and split `MetaSlot g`
      refine X86.Entails.trans (by sep_perm : _ ⊢
        (AllocatorExtraInv physAvail st ∗ _)) ?_
      unfold AllocatorExtraInv
      refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.of_eq (X86.sepConj_comm _ _))) ?_
      rw [X86.sepConj_assoc]
      refine X86.pure_sepConj_elim_left fun hCap => ?_
      have hMetaSplit := sepList_extract MetaSlot st.groups gPos hgPos
      let restHeap : X86.SepProp := mmap63RestHeap vg pl st gPos
      have hVaG : g.groupAddr.toNat + oldLen ≤ X86_USER_VA_LIMIT.toNat := by
        have := (hVa.2.1 g (List.getElem_mem hgPos)).2
        dsimp only [Pure.GroupDesc.physBytes] at this
        simp only [hMpPos, ↓reduceIte] at this; exact this
      have hMetaFlagsMask :
          (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages &&& 0xfffffffffffff000#64) =
          BitVec.ofNat 64 oldLen := by
        have hMpLt : g.mapPages * 4096 + 4096 < 2 ^ 64 := by
          have hVaLim : X86_USER_VA_LIMIT.toNat = 0x7ffffffff000 := rfl
          have h1 : g.groupAddr.toNat + g.mapPages * 4096 ≤ 0x7ffffffff000 := hVaLim ▸ hVaG
          exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_trans (Nat.le_add_left _ _) h1) 4096) (by decide)
        rw [hLast0, hSc63']; exact packMetaFlags_mmap_and_f000 g.freeable g.mapPages hMpLt
      have hOffSub : ptr - g.slotAddr 0 = BitVec.ofNat 64 (16 * offUnits) := by
        rw [hPEq]; unfold Pure.UNIT; rw [BitVec.add_comm, BitVec.add_sub_cancel]
      have hRawNew :
          BitVec.ofNat 64 (16 * offUnits) + BitVec.ofNat 64 newReq + 0x1013#64 =
          BitVec.ofNat 64 (16 * offUnits + newReq + 0x1013) := by
        rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]
      have hNewLenMask :
          (BitVec.ofNat 64 (16 * offUnits + newReq + 0x1013) &&& 0xfffffffffffff000#64) =
          BitVec.ofNat 64 newLen :=
        mmap_rawNew_and_f000 offUnits newReq (by omega)
      -- Now open `sepList MetaSlot` at `gPos` and fold `restHeap`, then step `B41` (`load64 (meta+32)` and `load64 (meta+16)`)
      rw [hMetaSplit]
      unfold MetaSlot
      simp only [Pure.META_OFF_PREV, Pure.META_OFF_NEXT, Pure.META_OFF_MEM,
        Pure.META_OFF_AVAIL_MASK, Pure.META_OFF_FREED_MASK, Pure.META_OFF_FLAGS]
      refine X86.Entails.trans (by
        dsimp only [restHeap, mmap63RestHeap, g]
        sep_perm :
        _ ⊢ (X86.ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
             X86.ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
             X86.ptsToU64 (g.metaAddr + 0#64) .full g.prevMeta ∗
             X86.ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
             X86.ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
             X86.ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
             Pgroup ∗
             X86.ptsTo ptr .full bs ∗
             X86.ptsTo (ptr + BitVec.ofNat 64 bs.length) .full bsTail ∗
             Fuser ∗
             midAllocaRes x86V4Arch.logic libc_reallocCert.l2Fn.allocas ab ∗
             restHeap ∗
             SlabPool x86VmResources vg physAvail slotsAvail ∗
             ErrnoOwn tp)) ?_
      -- Step `B41`
      run_tac evalMremapEnter
      repeat wp_erased_pure1
      wp_erased_load
      repeat wp_erased_pure1
      wp_erased_load
      repeat wp_erased_pure1
      wp_erased_term
      rw [hMetaFlagsMask, hOffSub, hRawNew, hNewLenMask]
      let hB43 := fun (newBase : BitVec 64) (pad3 offPad sufMid : List (BitVec 8))
          (physMid : Nat) (FAlloca : X86.SepProp) hNMin hNAlign hNVa
          (hPhysMidEq : physMid = physAvail - (Pure.mmapAllocPageBytes newReq (16 * offUnits) - (st.groups[gPos]'hgPos).mapPages * 4096))
          hPad3 hOffPad hSufMid hFAlloca =>
        realloc_mremap_b43_wp (vg := vg) (pl := pl) (envCtx := envCtx) (cfg := cfg) (ab := ab)
          (onExit := onExit) (tp := tp) (bs := bs) (bsTail := bsTail)
          (oldReq := oldReq) (newReq := newReq) (physAvail := physAvail) (slotsAvail := slotsAvail)
          (st := st) (gPos := gPos) (oldAid := oldAid) (offUnits := offUnits)
          (newBase := newBase) (pad3 := pad3) (offPad := offPad) (sufMid := sufMid)
          (physMid := physMid) (FAlloca := FAlloca)
          (FAllocaOut := midAllocaRes x86V4Arch.logic libc_reallocCert.l2Fn.allocas ab ∗ Fuser)
          (postRes := postRes)
          hgPos hInv hVa hidx hSl hBsLen hTailLen hGrow hNewLt64 hSc63 hLast0 hMpPos
          hFitOld hOldLeNew hNewLe36 (by omega) hCap hVaG hNewLenMask
          hNMin hNAlign hNVa hPhysMidEq hPad3 hOffPad hSufMid hFAlloca
          (by
            subst hPhysMidEq
            exact hB43Post hSc63 rfl hNewThr hOffLe hOldLeNew hDiffPhysLe hCap.1 newBase hNMin hNAlign hNVa)
      -- Apply caller-supplied materialized group packing (`hToMat hSc63`)!
      let oldRem := (g.stride - Pure.IB) - (Pure.UNIT * offUnits + oldReq)
      have hSlEq : g.slots = [.userAlloc oldAid oldReq offUnits] := by
        cases hL : g.slots with
        | nil => simp [hL] at hSlLen
        | cons x xs =>
          cases xs with
          | nil =>
            have h0 : g.slots[0]'hidx = x := by simp [hL]
            rw [hSl] at h0; subst h0; rfl
          | cons _ _ => simp [hL] at hSlLen
      refine X86.Entails.trans (X86.Entails.of_eq (by sep_perm :
        _ = ((Pgroup ∗ X86.ptsTo ptr .full bs ∗ X86.ptsTo (ptr + BitVec.ofNat 64 bs.length) .full bsTail) ∗ _))) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ (hToMat hSc63)) ?_
      refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) (X86.sepExists_elim fun pad3 => ?_)
      refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) (X86.sepExists_elim fun offPad => ?_)
      refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) (X86.sepExists_elim fun sufMid => ?_)
      refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
      refine X86.pure_sepConj_elim_left fun ⟨hP3, hOP, hSM⟩ => ?_
      let fullBs := mmap63ContigBytes g oldReq offUnits pad3 offPad sufMid bs bsTail
      have hFullLen : fullBs.length = 13 + g.stride :=
        mmap63ContigBytes_len g oldReq offUnits pad3 offPad sufMid bs bsTail
          hFitOld hBsLen hTailLen hP3 hOP hSM
      -- Branch on `oldLen ≠ newLen` at `B41`!
      by_cases hLenEq : oldLen = newLen
      · have hCondNe : ((BitVec.ofNat 64 oldLen != BitVec.ofNat 64 newLen) : Bool) = false := by
          rw [hLenEq]; simp
        simp only [hCondNe, Bool.false_eq_true, ↓reduceIte]
        -- Step `B42`: `g.groupAddr == -1#64` is FALSE -> `B43`!
        have hNotNeg1 : (g.groupAddr == 0xffffffffffffffff#64) = false := by
          rw [beq_eq_false_iff_ne]; intro hz
          have hVaLt : X86_USER_VA_LIMIT.toNat < 2 ^ 64 - 1 := by decide
          rw [hz] at hVaG; simp at hVaG; omega
        wp_erased_steps_l2
        have hPhysMidSame : physAvail = physAvail - (Pure.mmapAllocPageBytes newReq (16 * offUnits) - g.mapPages * 4096) := by
          have h1 : g.mapPages * 4096 = Pure.mmapAllocPageBytes newReq (16 * offUnits) := hLenEq
          omega
        have hTakeEq : fullBs.take newLen = fullBs := List.take_of_length_le (by rw [hFullLen]; omega)
        have hMinEq : min fullBs.length newLen = 13 + g.stride := by rw [hFullLen]; omega
        have hNVaSame : g.groupAddr.toNat + Pure.mmapAllocPageBytes newReq (16 * offUnits) ≤ X86_USER_VA_LIMIT.toNat := by
          have h1 : g.mapPages * 4096 = Pure.mmapAllocPageBytes newReq (16 * offUnits) := hLenEq
          rw [← h1]; exact hVaG
        refine X86.Entails.trans (X86.Entails.of_eq ?_)
          (hB43 g.groupAddr pad3 offPad sufMid physAvail
            (midAllocaRes x86V4Arch.logic libc_reallocCert.l2Fn.allocas ab ∗ Fuser)
            hOldMin hOldAlign hNVaSame hPhysMidSame hP3 hOP hSM (X86.bupd_intro _))
        have h1 : g.mapPages * 4096 = Pure.mmapAllocPageBytes newReq (16 * offUnits) := hLenEq
        dsimp only [g, fullBs, oldLen, newLen] at hTakeEq hMinEq ⊢
        rw [hTakeEq, hMinEq, ← h1]
        sep_perm
      · have hOldLt64 : oldLen < 2 ^ 64 := by
          have : X86_USER_VA_LIMIT.toNat < 2 ^ 64 := by decide
          omega
        have hNewLt64' : newLen < 2 ^ 64 := by omega
        have hCondNe : ((BitVec.ofNat 64 oldLen != BitVec.ofNat 64 newLen) : Bool) = true := by
          simp only [bne_iff_ne, ne_eq]
          intro h; have := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hOldLt64, Nat.mod_eq_of_lt hNewLt64'] at this
          exact hLenEq this
        simp only [hCondNe, ↓reduceIte]
        -- Delegate `B47` (`__mremap` + `B42` -> `B43` or `B72`) to `realloc_mremap_b47_wp`
        refine X86.Entails.trans (X86.Entails.of_eq (by dsimp only [g, fullBs, oldLen, newLen, restHeap]; sep_perm))
          (realloc_mremap_b47_wp (vg := vg) (pl := pl) (envCtx := envCtx) (cfg := cfg) (ab := ab)
            (onExit := onExit) (tp := tp) (ptr := ptr) (bs := bs) (bsTail := bsTail)
            (pad3 := pad3) (offPad := offPad) (sufMid := sufMid)
            (oldReq := oldReq) (newReq := newReq) (physAvail := physAvail) (slotsAvail := slotsAvail)
            (st := st) (gPos := gPos) (oldAid := oldAid) (offUnits := offUnits)
            (v2 := v2) (Fuser := Fuser) (postRes := postRes)
            hgPos hInv hVa hPEq hidx hSl hSlLen hSlEq hBsLen hTailLen hGrow hPhys hSlots hNewLt64
            hSc63 hLast0 hMpPos hFitOld hOldStrideLe hOldAlign hOldLeNew hNewLe36 hNewLenLtMax
            hDiffPhysLe (by omega) hCap hVaG hNewLenMask hP3 hOP hSM hCallMremap
            (hB43Post hSc63 rfl hNewThr hOffLe hOldLeNew hDiffPhysLe hCap.1) hFb)



end VerifiedLibraries.MallocngX86.Realloc
