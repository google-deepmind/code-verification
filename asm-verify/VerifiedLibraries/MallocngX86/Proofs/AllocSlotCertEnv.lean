/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public meta import ProofLib.Core.V4.L2.Raise
public meta import VerifiedLibraries.MallocngX86.Generated.X86.AllocSlotCert
public import ProofLib.X86.Lowering.Cert
public import ProofLib.Core.V5.MidProg.Rules
public import VerifiedLibraries.MallocngX86.Proofs.AllocSlotSpecs
public import VerifiedLibraries.MallocngX86.Generated.X86.AllocSlotCert

import ProofLib.X86.Sep.Tactics
import ProofLib.Core.V4.Tactics.ErasedStep
import VerifiedLibraries.Mallocng.Proofs.Pure.AllocSlotPure
import VerifiedLibraries.MallocngX86.Proofs.CertShards
import VerifiedLibraries.MallocngX86.Proofs.HeapOps
import VerifiedLibraries.MallocngX86.Proofs.GetMeta
import VerifiedLibraries.MallocngX86.Proofs.V5Helpers
import VerifiedLibraries.MallocngX86.Proofs.AllocSlotBase

/-!
# Certificate Environment & Shared Return/Finalize Steppers for x86-64 `alloc_slot` (`AllocSlotCertEnv`)

Shared `alloc_slotCert` metadata, `AllocSlotSymEnv`, `AllocSlotROData`, alloca helpers,
return path (`B34..B36`), and unified finalize path (`B83..B87, B116 -> B36`) enabling
parallel compilation of the `try_avail`, root-`mmap`, and nested-group WP modules.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MallocngX86.AllocSlot

open _root_.X86 (X86_USER_VA_LIMIT)
open _root_.X86.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open AtomSep (Dfrac VaGranularity)
open ProofLib.V4 ProofLib.Core.V5 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.Mallocng
open VerifiedLibraries.MallocngX86
open VerifiedLibraries.MallocngX86.AllocMetaSlow
open VerifiedLibraries.MallocngX86.Generated.X86.AllocSlotCert
open scoped X86.SepNotation

/-! ## 1. Certificate Metadata, Alloca Helpers, & Return Block (`B34..B36`) -/

public theorem allocSlotCert_ccId :
    x86CertCallConvTable.lookup alloc_slotCert.ccId = some sysv6Ret2Cc := rfl

public theorem allocSlotCert_atom_id :
    alloc_slotCert.atom.id = alloc_slotAtomId := rfl

public theorem allocSlotCert_stackNeed :
    alloc_slotCert.stackNeed = 80 := by
  decide +kernel

public theorem allocSlotCert_frameSize :
    alloc_slotCert.frameSize = 72 := by
  decide +kernel

public theorem allocSlotCert_entry :
    alloc_slotCert.l2Fn.entry = 0 := by
  decide +kernel

public theorem allocSlotCert_allocas :
    alloc_slotCert.l2Fn.allocas = [{ size := 24, align := 8 }] := by
  decide +kernel

public theorem allocSlotCert_mach_len :
    alloc_slotCert.machCfg.blocks.length = 27 + 17 + 33 + 13 + 12 + 16 := by
  decide +kernel

public theorem allocSlotCert_l1_len :
    alloc_slotCert.l1Fn.blocks.length = 27 + 17 + 33 + 13 + 12 + 16 := by
  decide +kernel

public theorem allocSlotCert_no_callInd :
    alloc_slotCert.hasCallInd = false := by
  decide +kernel

public abbrev allocSlotFn : V4Fn :=
  L2.raiseFn .erased alloc_slotCert.l1Fn alloc_slotCert.l2Hints

public theorem allocSlotCert_l2Fn_eq :
    alloc_slotCert.l2Fn = allocSlotFn := rfl

private theorem allocSlotL1_getElem?_s0 (k : Nat) (hk : k < 32) :
    alloc_slotCert.l1Fn.blocks[k]? = alloc_slotL1Blocks_0[k]? := by
  have h0 : alloc_slotL1Blocks_0.length = 32 := by decide +kernel
  have h1 : alloc_slotL1Blocks_1.length = 32 := by decide +kernel
  change ((alloc_slotL1Blocks_0 ++ alloc_slotL1Blocks_1) ++ (alloc_slotL1Blocks_2 ++ alloc_slotL1Blocks_3))[k]? = _
  rw [List.getElem?_append_left (by simp [h0, h1]; omega),
      List.getElem?_append_left (by omega)]

private theorem allocSlotL1_getElem?_s1 (k : Nat) (hk : k < 32) :
    alloc_slotCert.l1Fn.blocks[32 + k]? = alloc_slotL1Blocks_1[k]? := by
  have h0 : alloc_slotL1Blocks_0.length = 32 := by decide +kernel
  have h1 : alloc_slotL1Blocks_1.length = 32 := by decide +kernel
  change ((alloc_slotL1Blocks_0 ++ alloc_slotL1Blocks_1) ++ (alloc_slotL1Blocks_2 ++ alloc_slotL1Blocks_3))[32 + k]? = _
  rw [List.getElem?_append_left (by simp [h0, h1]; omega),
      List.getElem?_append_right (by omega)]
  simp [h0]

private theorem allocSlotL1_getElem?_s2 (k : Nat) (hk : k < 32) :
    alloc_slotCert.l1Fn.blocks[64 + k]? = alloc_slotL1Blocks_2[k]? := by
  have h0 : alloc_slotL1Blocks_0.length = 32 := by decide +kernel
  have h1 : alloc_slotL1Blocks_1.length = 32 := by decide +kernel
  have h2 : alloc_slotL1Blocks_2.length = 32 := by decide +kernel
  change ((alloc_slotL1Blocks_0 ++ alloc_slotL1Blocks_1) ++ (alloc_slotL1Blocks_2 ++ alloc_slotL1Blocks_3))[64 + k]? = _
  rw [List.getElem?_append_right (by simp [h0, h1])]
  simp only [List.length_append, h0, h1]
  rw [show 64 + k - (32 + 32) = k by omega, List.getElem?_append_left (by omega)]

private theorem allocSlotL1_getElem?_s3 (k : Nat) :
    alloc_slotCert.l1Fn.blocks[96 + k]? = alloc_slotL1Blocks_3[k]? := by
  have h0 : alloc_slotL1Blocks_0.length = 32 := by decide +kernel
  have h1 : alloc_slotL1Blocks_1.length = 32 := by decide +kernel
  have h2 : alloc_slotL1Blocks_2.length = 32 := by decide +kernel
  change ((alloc_slotL1Blocks_0 ++ alloc_slotL1Blocks_1) ++ (alloc_slotL1Blocks_2 ++ alloc_slotL1Blocks_3))[96 + k]? = _
  rw [List.getElem?_append_right (by simp [h0, h1]; omega)]
  simp only [List.length_append, h0, h1]
  rw [show 96 + k - (32 + 32) = 32 + k by omega, List.getElem?_append_right (by omega)]
  simp [h2]

public theorem allocSlotL1_getElem?_of_s0 (k : Nat) (hk : k < 32) {b : V4Block}
    (h : alloc_slotL1Blocks_0[k]? = some b) :
    alloc_slotCert.l1Fn.blocks[k]? = some b :=
  (allocSlotL1_getElem?_s0 k hk).trans h

public theorem allocSlotL1_getElem?_of_s1 (k : Nat) (hk : k < 32) {b : V4Block}
    (h : alloc_slotL1Blocks_1[k]? = some b) :
    alloc_slotCert.l1Fn.blocks[32 + k]? = some b :=
  (allocSlotL1_getElem?_s1 k hk).trans h

public theorem allocSlotL1_getElem?_of_s2 (k : Nat) (hk : k < 32) {b : V4Block}
    (h : alloc_slotL1Blocks_2[k]? = some b) :
    alloc_slotCert.l1Fn.blocks[64 + k]? = some b :=
  (allocSlotL1_getElem?_s2 k hk).trans h

public theorem allocSlotL1_getElem?_of_s3 (k : Nat) {b : V4Block}
    (h : alloc_slotL1Blocks_3[k]? = some b) :
    alloc_slotCert.l1Fn.blocks[96 + k]? = some b :=
  (allocSlotL1_getElem?_s3 k).trans h

public theorem allocSlot_raiseBlock_getElem? (bid : Nat) {b0 bOut : V4Block}
    (hGet : alloc_slotCert.l1Fn.blocks[bid]? = some b0)
    (hRaise : L2.raiseBlock .erased alloc_slotL2Hints b0 = bOut) :
    allocSlotFn.blocks[bid]? = some bOut :=
  L2.raiseFn_blocks_getElem?_eq_of_raiseBlock .erased alloc_slotCert.l1Fn alloc_slotL2Hints
    bid (Or.inl rfl) hGet hRaise

public theorem allocSlot_raiseEntry {b0 bOut : V4Block}
    (hGet : alloc_slotCert.l1Fn.blocks[0]? = some b0)
    (hRaise : L2.raiseBlock .erased alloc_slotL2Hints b0 = bOut) :
    allocSlotFn.blocks[allocSlotFn.entry]? = some bOut :=
  L2.raiseFn_entry_block_eq_of_raiseBlock .erased alloc_slotCert.l1Fn alloc_slotL2Hints
    (Or.inl rfl) hGet hRaise

section AllocSlotEnterTactic
open Lean Meta Elab Tactic

private meta def quoteList (ty : Expr) (xs : List Expr) : Expr :=
  xs.foldr (fun x acc => mkApp3 (mkConst ``List.cons [0]) ty x acc) (mkApp (mkConst ``List.nil [0]) ty)

private meta def quoteNatList (xs : List Nat) : Expr :=
  quoteList (mkConst ``Nat) (xs.map mkNatLit)

private meta def quoteBool (b : Bool) : Expr :=
  if b then mkConst ``Bool.true else mkConst ``Bool.false

private meta def quoteBoolList (xs : List Bool) : Expr :=
  quoteList (mkConst ``Bool) (xs.map quoteBool)

private meta def quoteInt (i : Int) : Expr :=
  if i ≥ 0 then mkApp (mkConst ``Int.ofNat) (mkNatLit i.toNat)
  else mkApp (mkConst ``Int.negSucc) (mkNatLit ((-i - 1).toNat))

private meta def quoteW : W → Expr
  | .w8 => mkConst ``W.w8 | .w16 => mkConst ``W.w16
  | .w32 => mkConst ``W.w32 | .w64 => mkConst ``W.w64

private meta def quoteMemW : MemW → Expr
  | .w8 => mkConst ``MemW.w8 | .w16 => mkConst ``MemW.w16
  | .w32 => mkConst ``MemW.w32 | .w64 => mkConst ``MemW.w64
  | .w128 => mkConst ``MemW.w128

private meta def quoteTy : Ty → Expr
  | .int w => mkApp (mkConst ``Ty.int) (quoteW w)
  | .v128 => mkConst ``Ty.v128
  | .bool => mkConst ``Ty.bool

private meta def quoteBinOp : BinOp → Expr
  | .add => mkConst ``BinOp.add | .sub => mkConst ``BinOp.sub
  | .mul => mkConst ``BinOp.mul | .mulhU => mkConst ``BinOp.mulhU
  | .mulhS => mkConst ``BinOp.mulhS | .udiv => mkConst ``BinOp.udiv
  | .sdiv => mkConst ``BinOp.sdiv | .urem => mkConst ``BinOp.urem
  | .srem => mkConst ``BinOp.srem | .and => mkConst ``BinOp.and
  | .or => mkConst ``BinOp.or | .xor => mkConst ``BinOp.xor
  | .shl => mkConst ``BinOp.shl | .lshr => mkConst ``BinOp.lshr
  | .ashr => mkConst ``BinOp.ashr | .rol => mkConst ``BinOp.rol
  | .ror => mkConst ``BinOp.ror

private meta def quoteUnOp : UnOp → Expr
  | .neg => mkConst ``UnOp.neg | .not => mkConst ``UnOp.not
  | .clz => mkConst ``UnOp.clz | .ctz => mkConst ``UnOp.ctz
  | .popcnt => mkConst ``UnOp.popcnt | .bswap => mkConst ``UnOp.bswap
  | .rbit => mkConst ``UnOp.rbit

private meta def quoteCmpPred : CmpPred → Expr
  | .eq => mkConst ``CmpPred.eq | .ne => mkConst ``CmpPred.ne
  | .ult => mkConst ``CmpPred.ult | .ule => mkConst ``CmpPred.ule
  | .ugt => mkConst ``CmpPred.ugt | .uge => mkConst ``CmpPred.uge
  | .slt => mkConst ``CmpPred.slt | .sle => mkConst ``CmpPred.sle
  | .sgt => mkConst ``CmpPred.sgt | .sge => mkConst ``CmpPred.sge

private meta def quoteOvfPred : OvfPred → Expr
  | .addU => mkConst ``OvfPred.addU | .addS => mkConst ``OvfPred.addS
  | .subU => mkConst ``OvfPred.subU | .subS => mkConst ``OvfPred.subS
  | .mulU => mkConst ``OvfPred.mulU | .mulS => mkConst ``OvfPred.mulS
  | .negS => mkConst ``OvfPred.negS

private meta def quoteAtomOrd : AtomOrd → Expr
  | .relaxed => mkConst ``AtomOrd.relaxed | .acquire => mkConst ``AtomOrd.acquire
  | .release => mkConst ``AtomOrd.release | .acqRel => mkConst ``AtomOrd.acqRel
  | .seqCst => mkConst ``AtomOrd.seqCst

private meta def quoteRmwOp : RmwOp → Expr
  | .xchg => mkConst ``RmwOp.xchg | .add => mkConst ``RmwOp.add
  | .sub => mkConst ``RmwOp.sub | .and => mkConst ``RmwOp.and
  | .or => mkConst ``RmwOp.or | .xor => mkConst ``RmwOp.xor
  | .umax => mkConst ``RmwOp.umax | .umin => mkConst ``RmwOp.umin
  | .smax => mkConst ``RmwOp.smax | .smin => mkConst ``RmwOp.smin

private meta def quoteCorePureOp : CorePureOp → Expr
  | .const w v => mkApp2 (mkConst ``CorePureOp.const) (quoteW w)
      (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit w.bits) (mkNatLit v.toNat))
  | .const128 v => mkApp (mkConst ``CorePureOp.const128)
      (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 128) (mkNatLit v.toNat))
  | .constBool b => mkApp (mkConst ``CorePureOp.constBool) (quoteBool b)
  | .symAddr sym off => mkApp2 (mkConst ``CorePureOp.symAddr) (mkNatLit sym) (quoteInt off)
  | .allocaAddr slot off => mkApp2 (mkConst ``CorePureOp.allocaAddr) (mkNatLit slot) (quoteInt off)
  | .tlsBase => mkConst ``CorePureOp.tlsBase
  | .bin op w => mkApp2 (mkConst ``CorePureOp.bin) (quoteBinOp op) (quoteW w)
  | .un op w => mkApp2 (mkConst ``CorePureOp.un) (quoteUnOp op) (quoteW w)
  | .adc w => mkApp (mkConst ``CorePureOp.adc) (quoteW w)
  | .adcCarry w => mkApp (mkConst ``CorePureOp.adcCarry) (quoteW w)
  | .adcOvf w => mkApp (mkConst ``CorePureOp.adcOvf) (quoteW w)
  | .sbb w => mkApp (mkConst ``CorePureOp.sbb) (quoteW w)
  | .sbbBorrow w => mkApp (mkConst ``CorePureOp.sbbBorrow) (quoteW w)
  | .sbbOvf w => mkApp (mkConst ``CorePureOp.sbbOvf) (quoteW w)
  | .cmp p w => mkApp2 (mkConst ``CorePureOp.cmp) (quoteCmpPred p) (quoteW w)
  | .ovf p w => mkApp2 (mkConst ``CorePureOp.ovf) (quoteOvfPred p) (quoteW w)
  | .zext s d => mkApp2 (mkConst ``CorePureOp.zext) (quoteW s) (quoteW d)
  | .sext s d => mkApp2 (mkConst ``CorePureOp.sext) (quoteW s) (quoteW d)
  | .trunc s d => mkApp2 (mkConst ``CorePureOp.trunc) (quoteW s) (quoteW d)
  | .insertBits w lo wd => mkApp3 (mkConst ``CorePureOp.insertBits) (quoteW w) (mkNatLit lo) (mkNatLit wd)
  | .insertLane128 lo wd => mkApp2 (mkConst ``CorePureOp.insertLane128) (mkNatLit lo) (mkNatLit wd)
  | .parity8 => mkConst ``CorePureOp.parity8
  | .select ty => mkApp (mkConst ``CorePureOp.select) (quoteTy ty)
  | .boolNot => mkConst ``CorePureOp.boolNot
  | .boolAnd => mkConst ``CorePureOp.boolAnd
  | .boolOr => mkConst ``CorePureOp.boolOr
  | .boolXor => mkConst ``CorePureOp.boolXor

private meta def quoteOp : Op → Expr
  | .pure pop args => mkApp2 (mkConst ``Op.pure) (quoteCorePureOp pop) (quoteNatList args)
  | .undef ty => mkApp (mkConst ``Op.undef) (quoteTy ty)
  | .assert c => mkApp (mkConst ``Op.assert) (mkNatLit c)
  | .load w a => mkApp2 (mkConst ``Op.load) (quoteMemW w) (mkNatLit a)
  | .store w a v => mkApp3 (mkConst ``Op.store) (quoteMemW w) (mkNatLit a) (mkNatLit v)
  | .loadAtm w o a => mkApp3 (mkConst ``Op.loadAtm) (quoteMemW w) (quoteAtomOrd o) (mkNatLit a)
  | .storeAtm w o a v => mkApp4 (mkConst ``Op.storeAtm) (quoteMemW w) (quoteAtomOrd o) (mkNatLit a) (mkNatLit v)
  | .rmwAtm op w o a v => mkApp5 (mkConst ``Op.rmwAtm) (quoteRmwOp op) (quoteMemW w) (quoteAtomOrd o) (mkNatLit a) (mkNatLit v)
  | .casAtm w os of a e d => mkAppN (mkConst ``Op.casAtm)
      #[quoteMemW w, quoteAtomOrd os, quoteAtomOrd of, mkNatLit a, mkNatLit e, mkNatLit d]
  | .loadExcl w o a => mkApp3 (mkConst ``Op.loadExcl) (quoteMemW w) (quoteAtomOrd o) (mkNatLit a)
  | .storeExcl w o a v => mkApp4 (mkConst ``Op.storeExcl) (quoteMemW w) (quoteAtomOrd o) (mkNatLit a) (mkNatLit v)
  | .call s cc args => mkApp3 (mkConst ``Op.call) (mkNatLit s) (mkNatLit cc) (quoteNatList args)
  | .callInd t cc args => mkApp3 (mkConst ``Op.callInd) (mkNatLit t) (mkNatLit cc) (quoteNatList args)
  | .syscall nr args => mkApp2 (mkConst ``Op.syscall) (mkNatLit nr) (quoteNatList args)
  | .isaRaw id args => mkApp2 (mkConst ``Op.isaRaw) (mkNatLit id) (quoteNatList args)

private meta def quoteOpList (ops : List Op) : Expr :=
  quoteList (mkConst ``Op) (ops.map quoteOp)

private meta def quoteTargetPair (p : BlockId × List VarId) : Expr :=
  mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``Nat) (mkApp (mkConst ``List [0]) (mkConst ``Nat))
    (mkNatLit p.1) (quoteNatList p.2)

private meta def quoteTerm : ProofLib.V4.Term → Expr
  | .br t args => mkApp2 (mkConst ``ProofLib.V4.Term.br) (mkNatLit t) (quoteNatList args)
  | .condBr c tb ta eb ea => mkApp5 (mkConst ``ProofLib.V4.Term.condBr)
      (mkNatLit c) (mkNatLit tb) (quoteNatList ta) (mkNatLit eb) (quoteNatList ea)
  | .switch s arms defTgt =>
      let pairTy := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Nat) (mkApp (mkConst ``List [0]) (mkConst ``Nat))
      let defE := match defTgt with
        | none => mkApp (mkConst ``Option.none [0]) pairTy
        | some p => mkApp2 (mkConst ``Option.some [0]) pairTy (quoteTargetPair p)
      mkApp3 (mkConst ``ProofLib.V4.Term.switch) (mkNatLit s) (quoteList pairTy (arms.map quoteTargetPair)) defE
  | .ret vs => mkApp (mkConst ``ProofLib.V4.Term.ret) (quoteNatList vs)
  | .tailCall s cc args => mkApp3 (mkConst ``ProofLib.V4.Term.tailCall) (mkNatLit s) (mkNatLit cc) (quoteNatList args)
  | .tailCallInd t cc args => mkApp3 (mkConst ``ProofLib.V4.Term.tailCallInd) (mkNatLit t) (mkNatLit cc) (quoteNatList args)
  | .unreachable => mkConst ``ProofLib.V4.Term.unreachable

private meta def quoteV4Block (b : V4Block) : Expr :=
  mkApp3 (mkConst ``V4Block.mk)
    (quoteList (mkConst ``Ty) (b.params.map quoteTy))
    (quoteOpList b.ops)
    (quoteTerm b.term)

private meta def quoteL2PassKind : L2.L2PassKind → Expr
  | .explodedFlagCmpFusion => mkConst ``L2.L2PassKind.explodedFlagCmpFusion
  | .partialRegInsertFold => mkConst ``L2.L2PassKind.partialRegInsertFold
  | .rodataConstFold => mkConst ``L2.L2PassKind.rodataConstFold
  | .algebraicSimplify => mkConst ``L2.L2PassKind.algebraicSimplify
  | .storeCoalesce => mkConst ``L2.L2PassKind.storeCoalesce
  | .deadCodeElim => mkConst ``L2.L2PassKind.deadCodeElim

private meta def mkRefl0 (ty e : Expr) : Expr :=
  mkApp2 (mkConst ``Eq.refl [1]) ty e

private meta def buildStoreCoalesceStep (b : V4Block) (bE : Expr) : MetaM (V4Block × Expr × Expr × Bool) := do
  let natTy := mkConst ``Nat
  let boolTy := mkConst ``Bool
  let c0 := L2.countStores b.ops
  if c0 == 0 then
    let hZero := mkRefl0 natTy (mkNatLit 0)
    return (b, bE, mkApp2 (mkConst ``L2.storeCoalesceBlockStep_of_countStores_zero) bE hZero, false)
  let ops1 := L2.hoistPurePastStoresAux b.ops []
  let ops1E := quoteOpList ops1
  let listOpTy := mkApp (mkConst ``List [0]) (mkConst ``Op)
  let hHoist := mkRefl0 listOpTy ops1E
  let (ops', term') := L2.storeCoalesceOps [] ops1 b.term
  let ops'E := quoteOpList ops'
  let term'E := quoteTerm term'
  let termTy := mkConst ``ProofLib.V4.Term
  let prodTy := mkApp2 (mkConst ``Prod [0, 0]) listOpTy termTy
  let hCoal := mkRefl0 prodTy (mkApp4 (mkConst ``Prod.mk [0, 0]) listOpTy termTy ops'E term'E)
  let c' := L2.countStores ops'
  let c0E := mkNatLit c0; let c'E := mkNatLit c'
  let hC0 := mkRefl0 natTy c0E; let hC' := mkRefl0 natTy c'E
  if c' < c0 then
    let b' : V4Block := { b with ops := ops', term := term' }
    let b'E := mkApp3 (mkConst ``V4Block.mk) (quoteList (mkConst ``Ty) (b.params.map quoteTy)) ops'E term'E
    let hLt := mkRefl0 boolTy (mkConst ``Bool.true)
    return (b', b'E, mkAppN (mkConst ``L2.storeCoalesceBlockStep_eq_changed)
      #[bE, ops1E, ops'E, term'E, c0E, c'E, hHoist, hCoal, hC0, hC', hLt], true)
  else
    let hGe := mkRefl0 boolTy (mkConst ``Bool.false)
    return (b, bE, mkAppN (mkConst ``L2.storeCoalesceBlockStep_eq_unchanged)
      #[bE, ops1E, ops'E, term'E, c0E, c'E, hHoist, hCoal, hC0, hC', hGe], false)

private meta def buildPassStep (p : L2.L2PassKind) (b : V4Block) (bE : Expr) : MetaM (V4Block × Expr × Expr) := do
  let lmE := mkConst ``LeakModel.erased
  let hintsE := mkConst ``alloc_slotL2Hints
  let hints := alloc_slotL2Hints
  let boolTy := mkConst ``Bool
  let natTy := mkConst ``Nat
  let blkTy := mkConst ``V4Block
  match p with
  | .rodataConstFold =>
      let roListTy := mkApp (mkConst ``List [0]) (mkConst ``L2.RodataEntry)
      let nilRo := mkApp (mkConst ``List.nil [0]) (mkConst ``L2.RodataEntry)
      return (b, bE, mkApp4 (mkConst ``L2.runL2PassBlock_rodata_empty) lmE hintsE bE (mkRefl0 roListTy nilRo))
  | .explodedFlagCmpFusion =>
      if !L2.blockCanTriggerExplodedFlags .erased b then
        return (b, bE, mkApp4 (mkConst ``L2.runL2PassBlock_explodedFlags_noop)
          lmE hintsE bE (mkRefl0 boolTy (mkConst ``Bool.false)))
      let b' := L2.runL2PassBlock .erased hints p b
      let b'E := quoteV4Block b'
      return (b', b'E, mkRefl0 blkTy b'E)
  | .partialRegInsertFold =>
      if !L2.blockCanTriggerPartialReg b then
        return (b, bE, mkApp4 (mkConst ``L2.runL2PassBlock_partialReg_noop)
          lmE hintsE bE (mkRefl0 boolTy (mkConst ``Bool.false)))
      let b' := L2.runL2PassBlock .erased hints p b
      let b'E := quoteV4Block b'
      return (b', b'E, mkRefl0 blkTy b'E)
  | .algebraicSimplify =>
      let b' := L2.runL2PassBlock .erased hints p b
      let b'E := quoteV4Block b'
      return (b', b'E, mkRefl0 blkTy b'E)
  | .storeCoalesce =>
      let hEn := mkRefl0 boolTy (mkConst ``Bool.true)
      if L2.countStores b.ops == 0 then
        return (b, bE, mkApp4 (mkConst ``L2.runL2PassBlock_storeCoalesce_erased_of_countStores_zero)
          hintsE bE hEn (mkRefl0 natTy (mkNatLit 0)))
      let (b1, b1E, h1, ch1) ← buildStoreCoalesceStep b bE
      if !ch1 then
        let h4 := mkApp2 (mkConst ``L2.storeCoalesceBlock_of_step_eq_self) bE h1
        return (b, bE, mkApp5 (mkConst ``L2.runL2PassBlock_storeCoalesce_erased_eq) hintsE bE bE hEn h4)
      let (b2, b2E, h2, ch2) ← buildStoreCoalesceStep b1 b1E
      let (_b3, b3E, h3, b4, b4E, h4) ←
        if !ch2 then pure (b1, b1E, h2, b1, b1E, h2)
        else
          let (b3', b3'E, h3', ch3) ← buildStoreCoalesceStep b2 b2E
          if !ch3 then pure (b2, b2E, h3', b2, b2E, h3')
          else
            let (b4', b4'E, h4', _) ← buildStoreCoalesceStep b3' b3'E
            pure (b3', b3'E, h3', b4', b4'E, h4')
      let hAll := mkAppN (mkConst ``L2.storeCoalesceBlock_eq)
        #[bE, b1E, b2E, b3E, b4E, h1, h2, h3, h4]
      return (b4, b4E, mkApp5 (mkConst ``L2.runL2PassBlock_storeCoalesce_erased_eq) hintsE bE b4E hEn hAll)
  | .deadCodeElim =>
      let rawTable := L2.rawTableLookup hints.rawTable
      let rawTableE := mkApp (mkConst ``L2.rawTableLookup)
        (mkApp (mkConst ``L2.L2Hints.rawTable) hintsE)
      let listBoolTy := mkApp (mkConst ``List [0]) boolTy
      let plan := L2.computeDcePlan .erased rawTable b
      let planE := quoteBoolList plan
      let hPlan := mkRefl0 listBoolTy planE
      if plan.all id then
        let hAll := mkRefl0 boolTy (mkConst ``Bool.true)
        let hLen := mkRefl0 natTy (mkNatLit plan.length)
        let hDce := mkAppN (mkConst ``L2.dceBlock_of_plan_all_true)
          #[lmE, rawTableE, bE, planE, hPlan, hAll, hLen]
        return (b, bE, mkApp5 (mkConst ``L2.runL2PassBlock_dce_eq) lmE hintsE bE bE hDce)
      match L2.applyDceOps .erased rawTable [] plan b.ops with
      | some (ops', maskEnd) =>
          match L2.termRemapVarsM (L2.remapVar maskEnd) b.term with
          | some term' =>
              let ops'E := quoteOpList ops'
              let maskEndE := quoteBoolList maskEnd
              let term'E := quoteTerm term'
              let listOpTy := mkApp (mkConst ``List [0]) (mkConst ``Op)
              let pairTy := mkApp2 (mkConst ``Prod [0, 0]) listOpTy listBoolTy
              let pairVal := mkApp4 (mkConst ``Prod.mk [0, 0]) listOpTy listBoolTy ops'E maskEndE
              let hOps := mkRefl0 (mkApp (mkConst ``Option [0]) pairTy)
                (mkApp2 (mkConst ``Option.some [0]) pairTy pairVal)
              let hTerm := mkRefl0 (mkApp (mkConst ``Option [0]) (mkConst ``ProofLib.V4.Term))
                (mkApp2 (mkConst ``Option.some [0]) (mkConst ``ProofLib.V4.Term) term'E)
              let bOut : V4Block := { b with ops := ops', term := term' }
              let bOutE := mkApp3 (mkConst ``V4Block.mk)
                (quoteList (mkConst ``Ty) (b.params.map quoteTy)) ops'E term'E
              let hDce := mkAppN (mkConst ``L2.dceBlock_eq)
                #[lmE, rawTableE, bE, planE, maskEndE, ops'E, term'E, hPlan, hOps, hTerm]
              return (bOut, bOutE, mkApp5 (mkConst ``L2.runL2PassBlock_dce_eq) lmE hintsE bE bOutE hDce)
          | none =>
              let bOut := L2.runL2PassBlock .erased hints p b
              let bOutE := quoteV4Block bOut
              return (bOut, bOutE, mkRefl0 blkTy bOutE)
      | none =>
          let bOut := L2.runL2PassBlock .erased hints p b
          let bOutE := quoteV4Block bOut
          return (bOut, bOutE, mkRefl0 blkTy bOutE)

private meta def getOrBuildAllocSlotBlk (bid : Nat) (isEntry : Bool) : MetaM (Expr × Expr) := do
  let b0Opt :=
    if bid < 32 then alloc_slotL1Blocks_0[bid]?
    else if bid < 64 then alloc_slotL1Blocks_1[bid - 32]?
    else if bid < 96 then alloc_slotL1Blocks_2[bid - 64]?
    else alloc_slotL1Blocks_3[bid - 96]?
  let some b0 := b0Opt
    | throwError "alloc_slot_enter: block {bid} out of range"
  let b0E := quoteV4Block b0
  let optBlkTy := mkApp (mkConst ``Option [0]) (mkConst ``V4Block)
  let someB0E := mkApp2 (mkConst ``Option.some [0]) (mkConst ``V4Block) b0E
  let hShardRefl := mkRefl0 optBlkTy someB0E
  let hGet : Expr :=
    if bid < 32 then
      mkApp4 (mkConst ``allocSlotL1_getElem?_of_s0) (mkNatLit bid)
        (mkApp3 (mkConst ``of_decide_eq_true)
          (mkApp4 (mkConst ``LT.lt [0]) (mkConst ``Nat) (mkConst ``instLTNat) (mkNatLit bid) (mkNatLit 32))
          (mkApp2 (mkConst ``Nat.decLt) (mkNatLit bid) (mkNatLit 32))
          (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)))
        b0E hShardRefl
    else if bid < 64 then
      let k := bid - 32
      mkApp4 (mkConst ``allocSlotL1_getElem?_of_s1) (mkNatLit k)
        (mkApp3 (mkConst ``of_decide_eq_true)
          (mkApp4 (mkConst ``LT.lt [0]) (mkConst ``Nat) (mkConst ``instLTNat) (mkNatLit k) (mkNatLit 32))
          (mkApp2 (mkConst ``Nat.decLt) (mkNatLit k) (mkNatLit 32))
          (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)))
        b0E hShardRefl
    else if bid < 96 then
      let k := bid - 64
      mkApp4 (mkConst ``allocSlotL1_getElem?_of_s2) (mkNatLit k)
        (mkApp3 (mkConst ``of_decide_eq_true)
          (mkApp4 (mkConst ``LT.lt [0]) (mkConst ``Nat) (mkConst ``instLTNat) (mkNatLit k) (mkNatLit 32))
          (mkApp2 (mkConst ``Nat.decLt) (mkNatLit k) (mkNatLit 32))
          (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)))
        b0E hShardRefl
    else
      mkApp3 (mkConst ``allocSlotL1_getElem?_of_s3) (mkNatLit (bid - 96)) b0E hShardRefl
  let lmE := mkConst ``LeakModel.erased
  let hintsE := mkConst ``alloc_slotL2Hints
  let passes := alloc_slotL2Hints.passes
  let mut cur := b0
  let mut curE := b0E
  let mut steps : Array (Expr × Expr × Expr × Expr) := #[]
  for p in passes do
    let (next, nextE, hStep) ← buildPassStep p cur curE
    steps := steps.push (quoteL2PassKind p, curE, nextE, hStep)
    cur := next
    curE := nextE
  let bOutE := curE
  let passTy := mkConst ``L2.L2PassKind
  let mut hChain := mkApp3 (mkConst ``L2.foldl_runL2PassBlock_nil) lmE hintsE bOutE
  let mut remPs := mkApp (mkConst ``List.nil [0]) passTy
  for idx in [:steps.size] do
    let (pE, bInE, bNextE, hStep) := steps[steps.size - 1 - idx]!
    hChain := mkAppN (mkConst ``L2.foldl_runL2PassBlock_cons)
      #[lmE, hintsE, pE, remPs, bInE, bNextE, bOutE, hStep, hChain]
    remPs := mkApp3 (mkConst ``List.cons [0]) passTy pE remPs
  let hPasses := mkRefl0 (mkApp (mkConst ``List [0]) passTy) remPs
  let hRaise := mkAppN (mkConst ``L2.raiseBlock_eq)
    #[lmE, hintsE, remPs, b0E, bOutE, hPasses, hChain]
  let hBlk :=
    if isEntry then
      mkApp4 (mkConst ``allocSlot_raiseEntry) b0E bOutE hGet hRaise
    else
      mkApp5 (mkConst ``allocSlot_raiseBlock_getElem?) (mkNatLit bid) b0E bOutE hGet hRaise
  let fnE := mkConst ``allocSlotFn
  let idxE := if isEntry then mkApp (mkConst ``V4Fn.entry) fnE else mkNatLit bid
  let lhsLookup ← mkAppM ``GetElem?.getElem? #[mkApp (mkConst ``V4Fn.blocks) fnE, idxE]
  let rhsSome := mkApp2 (mkConst ``Option.some [0]) (mkConst ``V4Block) bOutE
  let hBlkTy := mkApp3 (mkConst ``Eq [1]) optBlkTy lhsLookup rhsSome
  let auxName ← mkAuxDeclName `allocSlotBlk
  addDecl <| .thmDecl {
    name := auxName
    levelParams := []
    type := hBlkTy
    value := hBlk
  }
  return (bOutE, mkConst auxName)

private meta partial def unpackValList (e : Expr) (acc : Array Expr := #[]) : Option (Array Expr) :=
  let eC := e.consumeMData
  if eC.isAppOfArity ``List.nil 1 then some acc
  else if eC.isAppOfArity ``List.cons 3 then
    unpackValList eC.getAppArgs[2]! (acc.push eC.getAppArgs[1]!)
  else none

syntax (name := allocSlotEnterStx) "alloc_slot_enter" : tactic

@[tactic allocSlotEnterStx]
public meta def evalAllocSlotEnter : Tactic := fun _ => do
  let g ← getMainGoal
  g.withContext do
    let gType := (← instantiateMVars (← g.getType)).consumeMData
    let some (lhs, rhs0) :=
      if gType.isAppOfArity ``AtomSep.IPM.IpmLogic.Entails 4 then
        some (gType.getAppArgs[2]!, gType.getAppArgs[3]!)
      else if gType.isAppOfArity ``X86.Entails 2 then
        some (gType.getAppArgs[0]!, gType.getAppArgs[1]!)
      else none
      | throwError "alloc_slot_enter: expected Entails goal"
    let rhs := (← whnfR rhs0.consumeMData).consumeMData
    let fnName := rhs.getAppFn.constName?
    let args := rhs.getAppArgs
    let propTy := mkConst ``X86.SepProp
    let valTy := mkConst ``Val
    let listValTy := mkApp (mkConst ``List [0]) valTy
    let logicE := mkApp2 (mkConst ``V4Arch.logic) propTy (mkConst ``x86V4Arch)
    let reverseArgs (e : Expr) : Expr :=
      match unpackValList e with
      | some elems => quoteList valTy elems.reverse.toList
      | none => mkApp2 (mkConst ``List.reverse [0]) valTy e
    match fnName with
    | some ``wpBlockTerm =>
        let arch := args[1]!; let envCtx := args[3]!; let cfg := args[4]!
        let fnExpr := args[5]!; let ab := args[6]!; let post := args[7]!
        let tailPost := args[8]!; let onExit := args[9]!; let blkId := args[10]!; let blkArgs := args[11]!
        let some bid := (← whnfR blkId).nat?
          | throwError "alloc_slot_enter: block id is not a nat literal: {blkId}"
        let (bOutE, hBlk) ← getOrBuildAllocSlotBlk bid false
        let blkOps := bOutE.getAppArgs[1]!
        let blkTerm := bOutE.getAppArgs[2]!
        let jumpFn := mkAppN (mkConst ``wpBlockTerm)
          #[propTy, arch, mkConst ``LeakModel.erased, envCtx, cfg, fnExpr, ab, post, tailPost, onExit]
        let kExpr := Expr.lam `env' listValTy
          (mkAppN (mkConst ``wpTerm)
            #[propTy, arch, mkConst ``LeakModel.erased, envCtx, blkId, jumpFn, post, tailPost, blkTerm, Expr.bvar 0])
          .default
        let bodyWp := mkAppN (mkConst ``wpOps)
          #[propTy, arch, mkConst ``LeakModel.erased, envCtx, cfg, ab, onExit, blkOps, reverseArgs blkArgs, kExpr]
        let mv ← mkFreshExprMVar (mkApp4 (mkConst ``AtomSep.IPM.IpmLogic.Entails) propTy logicE lhs bodyWp)
        let pf := mkAppN (mkConst ``ProofLib.V4.Tactics.wpBlockTerm_enter_erased)
          #[propTy, arch, envCtx, cfg, fnExpr, ab, post, tailPost, onExit, blkId, bOutE, blkArgs, lhs, hBlk, mv]
        g.assign pf
        replaceMainGoal [mv.mvarId!]
    | some ``wpFnTerm =>
        let arch := args[1]!; let envCtx := args[3]!; let cfg := args[4]!
        let fnExpr := args[5]!; let ab := args[6]!; let post := args[7]!
        let tailPost := args[8]!; let onExit := args[9]!; let entryArgs := args[10]!
        let entryId := mkApp (mkConst ``V4Fn.entry) fnExpr
        let (bOutE, hBlk) ← getOrBuildAllocSlotBlk 0 true
        let blkOps := bOutE.getAppArgs[1]!
        let blkTerm := bOutE.getAppArgs[2]!
        let jumpFn := mkAppN (mkConst ``wpBlockTerm)
          #[propTy, arch, mkConst ``LeakModel.erased, envCtx, cfg, fnExpr, ab, post, tailPost, onExit]
        let kExpr := Expr.lam `env' listValTy
          (mkAppN (mkConst ``wpTerm)
            #[propTy, arch, mkConst ``LeakModel.erased, envCtx, entryId, jumpFn, post, tailPost, blkTerm, Expr.bvar 0])
          .default
        let bodyWp := mkAppN (mkConst ``wpOps)
          #[propTy, arch, mkConst ``LeakModel.erased, envCtx, cfg, ab, onExit, blkOps, reverseArgs entryArgs, kExpr]
        let mv ← mkFreshExprMVar (mkApp4 (mkConst ``AtomSep.IPM.IpmLogic.Entails) propTy logicE lhs bodyWp)
        let pf := mkAppN (mkConst ``ProofLib.V4.Tactics.wpFnTerm_enter_erased)
          #[propTy, arch, envCtx, cfg, fnExpr, ab, post, tailPost, onExit, bOutE, entryArgs, lhs, hBlk, mv]
        g.assign pf
        replaceMainGoal [mv.mvarId!]
    | _ => throwError "alloc_slot_enter: expected wpBlockTerm or wpFnTerm"

end AllocSlotEnterTactic

public theorem allocSlotCert_no_switches :
    alloc_slotCert.switchSites = [] := by
  decide +kernel

public theorem allocSlotCert_callees_mem :
    ∀ c ∈ alloc_slotCert.callees,
      c.isGot = false ∧ c.isTail = false ∧
      c.addend + ((c.nextOff : Int) - (c.relocOff : Int)) = 0 ∧
      ((c.symId = 3 ∧ c.ccId = ccSysv6 ∧ c.target = .sym "__malloc_alloc_meta" false) ∨
       (c.symId = 9 ∧ c.ccId = ccSysv6 ∧ c.target = .sym "__mmap" false) ∨
       (c.symId = 11 ∧ c.ccId = ccSysv6Ret2 ∧ c.target = .atom alloc_slotAtomId 0)) := by
  have hAll :
      (alloc_slotCert.callees.all fun c =>
        !c.isGot && !c.isTail &&
        (c.addend + ((c.nextOff : Int) - (c.relocOff : Int)) == 0) &&
        ((c.symId == 3 && c.ccId == ccSysv6 && c.target == .sym "__malloc_alloc_meta" false) ||
         (c.symId == 9 && c.ccId == ccSysv6 && c.target == .sym "__mmap" false) ||
         (c.symId == 11 && c.ccId == ccSysv6Ret2 && c.target == .atom alloc_slotAtomId 0))) = true := by
    decide +kernel
  intro c hc
  have h := List.all_eq_true.mp hAll c hc
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  rcases h with ⟨⟨⟨hGot, hTail⟩, hOff0⟩, hCases⟩
  refine ⟨hGot, hTail, hOff0, ?_⟩
  rcases hCases with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
  · exact Or.inl ⟨h1.1, h1.2, h2⟩
  · exact Or.inr (Or.inl ⟨h1.1, h1.2, h2⟩)
  · exact Or.inr (Or.inr ⟨h1.1, h1.2, h2⟩)

public theorem allocSlotCert_dataRefs_mem :
    ∀ d ∈ alloc_slotCert.dataRefs,
      d.isGot = false ∧
      ((d.symId = 1 ∧ d.target = .sym "__malloc_context" false ∧ d.effAddend = 0) ∨
       (d.symId = 2 ∧ d.target = .sym "__malloc_size_classes" false ∧ d.effAddend = 0) ∨
       (d.symId = 4 ∧ d.target = .atom small_cnt_tabAtomId 0 ∧ d.effAddend = 0) ∨
       (d.symId = 5 ∧ d.target = .atom debruijn32_3108AtomId 0 ∧ d.effAddend = 0) ∨
       (d.symId = 6 ∧ d.target = .atom med_cnt_tabAtomId 0 ∧ d.effAddend = 0) ∨
       (d.symId = 7 ∧ d.target = .sym "__malloc_context" false ∧ d.effAddend = 912) ∨
       (d.symId = 8 ∧ d.target = .sym "__malloc_context" false ∧ d.effAddend = 848) ∨
       (d.symId = 10 ∧ d.target = .sym "__malloc_context" false ∧ d.effAddend = 12) ∨
       (d.symId = 12 ∧ d.target = .sym "__malloc_context" false ∧ d.effAddend = 16)) := by
  have hAll :
      (alloc_slotCert.dataRefs.all fun d =>
        !d.isGot &&
        ((d.symId == 1 && d.target == .sym "__malloc_context" false && d.effAddend == 0) ||
         (d.symId == 2 && d.target == .sym "__malloc_size_classes" false && d.effAddend == 0) ||
         (d.symId == 4 && d.target == .atom small_cnt_tabAtomId 0 && d.effAddend == 0) ||
         (d.symId == 5 && d.target == .atom debruijn32_3108AtomId 0 && d.effAddend == 0) ||
         (d.symId == 6 && d.target == .atom med_cnt_tabAtomId 0 && d.effAddend == 0) ||
         (d.symId == 7 && d.target == .sym "__malloc_context" false && d.effAddend == 912) ||
         (d.symId == 8 && d.target == .sym "__malloc_context" false && d.effAddend == 848) ||
         (d.symId == 10 && d.target == .sym "__malloc_context" false && d.effAddend == 12) ||
         (d.symId == 12 && d.target == .sym "__malloc_context" false && d.effAddend == 16))) = true := by
    decide +kernel
  intro d hd
  have h := List.all_eq_true.mp hAll d hd
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  rcases h with ⟨hGot, hCases⟩
  refine ⟨hGot, ?_⟩
  rcases hCases with (((((((⟨⟨a, b⟩, c⟩ | ⟨⟨a, b⟩, c⟩) | ⟨⟨a, b⟩, c⟩) | ⟨⟨a, b⟩, c⟩) | ⟨⟨a, b⟩, c⟩) | ⟨⟨a, b⟩, c⟩) | ⟨⟨a, b⟩, c⟩) | ⟨⟨a, b⟩, c⟩) | ⟨⟨a, b⟩, c⟩
  · exact Or.inl ⟨a, b, c⟩
  · exact Or.inr (Or.inl ⟨a, b, c⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨a, b, c⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, c⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, c⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, c⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, c⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, c⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a, b, c⟩)))))))

/-- Bundled symbol-address equations for `alloc_slot`'s `envCtx`. -/
public structure AllocSlotSymEnv (pl : LinkPlacement) (envCtx : x86V4Arch.EnvCtx) : Prop where
  sym1 : x86V4Arch.symAddr envCtx 1 = pl.atomAddr malloc_contextAtomId
  sym2 : x86V4Arch.symAddr envCtx 2 = pl.atomAddr malloc_size_classesAtomId
  sym4 : x86V4Arch.symAddr envCtx 4 = pl.atomAddr small_cnt_tabAtomId
  sym5 : x86V4Arch.symAddr envCtx 5 = pl.atomAddr debruijn32_3108AtomId
  sym6 : x86V4Arch.symAddr envCtx 6 = pl.atomAddr med_cnt_tabAtomId
  sym7 : x86V4Arch.symAddr envCtx 7 = pl.atomAddr malloc_contextAtomId + 912#64
  sym8 : x86V4Arch.symAddr envCtx 8 = pl.atomAddr malloc_contextAtomId + 848#64
  sym10 : x86V4Arch.symAddr envCtx 10 = pl.atomAddr malloc_contextAtomId + 12#64
  sym12 : x86V4Arch.symAddr envCtx 12 = pl.atomAddr malloc_contextAtomId + 16#64

/-- Persistent read-only tables needed by `alloc_slot`. -/
public abbrev AllocSlotROData (pl : LinkPlacement) : X86.SepProp :=
  RODataAtomLoaded malloc_size_classesAtom pl ∗
  RODataAtomLoaded debruijn32_3108Atom pl ∗
  RODataAtomLoaded small_cnt_tabAtom pl ∗
  RODataAtomLoaded med_cnt_tabAtom pl

public instance allocSlotROData_pers (pl : LinkPlacement) :
    X86.SepPersistent (AllocSlotROData pl) := by
  unfold AllocSlotROData; infer_instance

public theorem rodata_dup_sc (pl : LinkPlacement) {s : Nat} (hs : s < 48) :
    AllocSlotROData pl ⊢
      (AllocSlotROData pl ∗
       X86.ptsTo (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * s)) .discarded
         (AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits s)))) :=
  X86.Entails.trans
    (X86.extract_pers (X86.Entails.trans (X86.sepConj_elim_left _ _) (rodata_size_classes_u16 pl hs)))
    (X86.Entails.of_eq (by unfold X86.ptsToU16; exact X86.sepConj_comm _ _))

public theorem rodata_dup_db (pl : LinkPlacement) {i : Nat} (hi : i < 32) :
    AllocSlotROData pl ⊢
      (AllocSlotROData pl ∗
       X86.ptsTo (pl.atomAddr debruijn32_3108AtomId + BitVec.ofNat 64 i) .discarded
         [Pure.debruijn32Bytes.getD i 0#8]) :=
  X86.Entails.trans
    (X86.extract_pers (X86.Entails.trans (X86.sepConj_elim_right _ _)
      (X86.Entails.trans (X86.sepConj_elim_left _ _) (rodata_debruijn32_3108_u8 pl hi))))
    (X86.Entails.of_eq (X86.sepConj_comm _ _))

public theorem rodata_dup_small (pl : LinkPlacement) {i : Nat} (hi : i < 27) :
    AllocSlotROData pl ⊢
      (AllocSlotROData pl ∗
       X86.ptsTo (pl.atomAddr small_cnt_tabAtomId + BitVec.ofNat 64 i) .discarded
         [Pure.smallCntTabBytes.getD i 0#8]) :=
  X86.Entails.trans
    (X86.extract_pers (X86.Entails.trans (X86.sepConj_elim_right _ _)
      (X86.Entails.trans (X86.sepConj_elim_right _ _)
        (X86.Entails.trans (X86.sepConj_elim_left _ _) (rodata_small_cnt_tab_u8 pl hi)))))
    (X86.Entails.of_eq (X86.sepConj_comm _ _))

public theorem rodata_dup_med (pl : LinkPlacement) {i : Nat} (hi : i < 4) :
    AllocSlotROData pl ⊢
      (AllocSlotROData pl ∗
       X86.ptsTo (pl.atomAddr med_cnt_tabAtomId + BitVec.ofNat 64 i) .discarded
         [Pure.medCntTabBytes.getD i 0#8]) :=
  X86.Entails.trans
    (X86.extract_pers (X86.Entails.trans (X86.sepConj_elim_right _ _)
      (X86.Entails.trans (X86.sepConj_elim_right _ _)
        (X86.Entails.trans (X86.sepConj_elim_right _ _) (rodata_med_cnt_tab_u8 pl hi)))))
    (X86.Entails.of_eq (X86.sepConj_comm _ _))

/-- Return postcondition passed to `wpBlockTerm` across all `alloc_slot` blocks. -/
public abbrev AllocSlotRetPost (vg : VaGranularity) (pl : LinkPlacement)
    (ab : AllocaId → BitVec 64) (mode : AllocSlotMode) (sc req physAvail slotsAvail : Nat)
    (st0 : Pure.MallocngState) : List Val → X86.SepProp :=
  fun rets =>
    |==> (midAllocaRes x86V4Arch.logic alloc_slotCert.l2Fn.allocas ab ∗
          AllocSlotModeStrongPost vg pl mode sc req physAvail slotsAvail st0 rets)

public theorem midAllocaRes_allocSlot_to_uninit24 (ab : AllocaId → BitVec 64) :
    midAllocaRes x86V4Arch.logic alloc_slotCert.l2Fn.allocas ab ⊢ X86.ptsToUninit (ab 0) 24 := by
  rw [allocSlotCert_allocas, ProofLib.Core.V5.midAllocaRes_singleton]
  exact X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.sepConj_elim_left _ _)

public theorem midAllocaRes_allocSlot_of_uninit24 (ab : AllocaId → BitVec 64) :
    X86.ptsToUninit (ab 0) 24 ⊢ midAllocaRes x86V4Arch.logic alloc_slotCert.l2Fn.allocas ab := by
  rw [allocSlotCert_allocas, ProofLib.Core.V5.midAllocaRes_singleton]
  refine X86.Entails.trans
    (X86.extract_pers (X86.ptsToUninit_va_bound (by decide : 0 < 24))) ?_
  refine X86.pure_sepConj_elim_left fun hVa => ?_
  have hU64 : (ab 0).toNat + 24 ≤ 2 ^ 64 := by
    have hLim : X86_USER_VA_LIMIT.toNat ≤ 2 ^ 64 := Nat.le_of_lt X86_USER_VA_LIMIT.isLt
    omega
  refine X86.Entails.trans (X86.pure_sepConj_intro_left hU64 X86.Entails.rfl) ?_
  exact X86.sepConj_mono_right _ (X86.Entails.of_eq (X86.sepConj_emp _).symm)

public theorem alloca24_split (ab : AllocaId → BitVec 64) :
    X86.ptsToUninit (ab 0) 24 =
      (X86.ptsToUninit (ab 0) 8 ∗ X86.ptsToUninit (ab 0 + 8#64) 8 ∗ X86.ptsToUninit (ab 0 + 16#64) 8) := by
  have h1 := X86.ptsToUninit_add (addr := ab 0) (n := 8) (m := 16) (by decide)
  have h2 := X86.ptsToUninit_add (addr := ab 0 + 8#64) (n := 8) (m := 8) (by decide)
  have ha : ab 0 + 8#64 + 8#64 = ab 0 + 16#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha] at h2
  rw [show (24 : Nat) = 8 + 16 from rfl, h1, show (16 : Nat) = 8 + 8 from rfl, h2]

public theorem alloca8_split_4_4 (a : BitVec 64) :
    X86.ptsToUninit a 8 = (X86.ptsToUninit a 4 ∗ X86.ptsToUninit (a + 4#64) 4) := by
  have h := X86.ptsToUninit_add (addr := a) (n := 4) (m := 4) (by decide)
  exact h

public theorem alloca_reclaim_u64_uninit (ab : AllocaId → BitVec 64) (v0 : BitVec 64) :
    (X86.ptsTo (ab 0) .full (AsmCore.leBytes64 v0) ∗
     X86.ptsToUninit (ab 0 + 8#64) 8 ∗
     X86.ptsToUninit (ab 0 + 16#64) 8) ⊢
      |==> midAllocaRes x86V4Arch.logic alloc_slotCert.l2Fn.allocas ab := by
  refine X86.Entails.trans ?_ (X86.bupd_mono (midAllocaRes_allocSlot_of_uninit24 ab))
  rw [alloca24_split]
  have h0 : X86.ptsTo (ab 0) .full (AsmCore.leBytes64 v0) ⊢ |==> X86.ptsToUninit (ab 0) 8 := by
    simpa [AsmCore.leBytes64] using X86.ptsTo_to_uninit (ab 0) (AsmCore.leBytes64 v0)
  exact X86.Entails.trans (X86.sepConj_mono_left _ h0) (X86.bupd_frame_r _ _)

public theorem alloca_reclaim_u32_u64 (ab : AllocaId → BitVec 64) (v0 : BitVec 32) (v1 : BitVec 64) :
    (X86.ptsTo (ab 0) .full (AsmCore.leBytes32 v0) ∗
     X86.ptsToUninit (ab 0 + 4#64) 4 ∗
     X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 v1) ∗
     X86.ptsToUninit (ab 0 + 16#64) 8) ⊢
      |==> midAllocaRes x86V4Arch.logic alloc_slotCert.l2Fn.allocas ab := by
  refine X86.Entails.trans ?_ (X86.bupd_mono (midAllocaRes_allocSlot_of_uninit24 ab))
  rw [alloca24_split, alloca8_split_4_4 (ab 0)]
  have h0 : X86.ptsTo (ab 0) .full (AsmCore.leBytes32 v0) ⊢ |==> X86.ptsToUninit (ab 0) 4 := by
    simpa [AsmCore.leBytes32] using X86.ptsTo_to_uninit (ab 0) (AsmCore.leBytes32 v0)
  have h1 : X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 v1) ⊢ |==> X86.ptsToUninit (ab 0 + 8#64) 8 := by
    simpa [AsmCore.leBytes64] using X86.ptsTo_to_uninit (ab 0 + 8#64) (AsmCore.leBytes64 v1)
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ ((X86.ptsTo (ab 0) .full (AsmCore.leBytes32 v0) ∗
          X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 v1)) ∗
         (X86.ptsToUninit (ab 0 + 4#64) 4 ∗ X86.ptsToUninit (ab 0 + 16#64) 8))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _
    (X86.Entails.trans (X86.sepConj_mono h0 h1) (X86.bupd_sepConj _ _))) ?_
  exact X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono (by sep_perm))

public theorem alloca_reclaim_u64_u64 (ab : AllocaId → BitVec 64) (v0 v1 : BitVec 64) :
    (X86.ptsTo (ab 0) .full (AsmCore.leBytes64 v0) ∗
     X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 v1) ∗
     X86.ptsToUninit (ab 0 + 16#64) 8) ⊢
      |==> midAllocaRes x86V4Arch.logic alloc_slotCert.l2Fn.allocas ab := by
  refine X86.Entails.trans ?_ (X86.bupd_mono (midAllocaRes_allocSlot_of_uninit24 ab))
  rw [alloca24_split]
  have h0 : X86.ptsTo (ab 0) .full (AsmCore.leBytes64 v0) ⊢ |==> X86.ptsToUninit (ab 0) 8 := by
    simpa [AsmCore.leBytes64] using X86.ptsTo_to_uninit (ab 0) (AsmCore.leBytes64 v0)
  have h1 : X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 v1) ⊢ |==> X86.ptsToUninit (ab 0 + 8#64) 8 := by
    simpa [AsmCore.leBytes64] using X86.ptsTo_to_uninit (ab 0 + 8#64) (AsmCore.leBytes64 v1)
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ ((X86.ptsTo (ab 0) .full (AsmCore.leBytes64 v0) ∗
          X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 v1)) ∗
         X86.ptsToUninit (ab 0 + 16#64) 8)) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _
    (X86.Entails.trans (X86.sepConj_mono h0 h1) (X86.bupd_sepConj _ _))) ?_
  exact X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono (by sep_perm))

/-- Shared `B36` (`ret [p0, p1]`) closure. -/
public theorem as_b36_wp {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {mode : AllocSlotMode} {sc req physAvail slotsAvail : Nat} {st0 : Pure.MallocngState}
    {rIdx vUnused : BitVec 64} {A P : X86.SepProp}
    (hA : A ⊢ |==> midAllocaRes x86V4Arch.logic alloc_slotCert.l2Fn.allocas ab)
    (hP : P ⊢ AllocSlotModeStrongPost vg pl mode sc req physAvail slotsAvail st0
      [.int .w64 rIdx, .int .w64 vUnused]) :
    (A ∗ P) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg allocSlotFn ab
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        onExit 36 [.int .w64 rIdx, .int .w64 vUnused] := by
  alloc_slot_enter
  wp_erased_term
  exact X86.Entails.trans (X86.sepConj_mono hA hP) (X86.bupd_frame_r _ _)

public theorem ptsToU64_split_lo16 (a v : BitVec 64) :
    X86.ptsToU64 a .full v =
      (X86.ptsTo a .full (AsmCore.leBytes16 (v.truncate 16)) ∗
       X86.ptsTo (a + 2#64) .full ((AsmCore.leBytes64 v).drop 2)) := by
  unfold X86.ptsToU64
  have hEq : AsmCore.leBytes64 v =
      AsmCore.leBytes16 (v.truncate 16) ++ (AsmCore.leBytes64 v).drop 2 := by
    simp only [AsmCore.leBytes64, AsmCore.leBytes16, List.drop_succ_cons, List.drop_zero,
      List.cons_append, List.nil_append]
    congr 1
    · apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
    · congr 1
      apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]; omega
  conv => lhs; rw [hEq]
  rw [X86.ptsTo_append (by simp [AsmCore.leBytes16, AsmCore.leBytes64])]
  simp [AsmCore.leBytes16]

public theorem ptsToU64_split_lo8 (a v : BitVec 64) :
    X86.ptsToU64 a .full v =
      (X86.ptsTo a .full [v.truncate 8] ∗
       X86.ptsTo (a + 1#64) .full ((AsmCore.leBytes64 v).drop 1)) := by
  unfold X86.ptsToU64
  have hEq : AsmCore.leBytes64 v = [v.truncate 8] ++ (AsmCore.leBytes64 v).drop 1 := by
    simp only [AsmCore.leBytes64, List.drop_succ_cons, List.drop_zero,
      List.cons_append, List.nil_append]
    rfl
  conv => lhs; rw [hEq]
  rw [X86.ptsTo_append (by simp [AsmCore.leBytes64])]
  simp

public theorem ptsToU64_update_lo16 (a v : BitVec 64) (lo' : BitVec 16) :
    (X86.ptsTo a .full (AsmCore.leBytes16 lo') ∗
     X86.ptsTo (a + 2#64) .full ((AsmCore.leBytes64 v).drop 2)) =
      X86.ptsToU64 a .full ((v &&& 0xffffffffffff0000#64) ||| lo'.zeroExtend 64) := by
  rw [ptsToU64_split_lo16]
  have hMaskLo : ∀ j : Nat, j < 16 → (0xffffffffffff0000#64 : BitVec 64).getLsbD j = false :=
    fun j hj => (by decide : ∀ k : Fin 16, (0xffffffffffff0000#64 : BitVec 64).getLsbD k.val = false) ⟨j, hj⟩
  have hMaskHi : ∀ j : Nat, 16 ≤ j → j < 64 → (0xffffffffffff0000#64 : BitVec 64).getLsbD j = true :=
    fun j h1 h2 =>
      (by decide : ∀ k : Fin 64, 16 ≤ k.val → (0xffffffffffff0000#64 : BitVec 64).getLsbD k.val = true) ⟨j, h2⟩ h1
  have hLo : (((v &&& 0xffffffffffff0000#64) ||| lo'.zeroExtend 64).truncate 16) = lo' := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.truncate_eq_setWidth, 
      hi]
  have hByteHi : ∀ k : Nat, 16 ≤ k → k + 8 ≤ 64 →
      BitVec.extractLsb' k 8 ((v &&& 0xffffffffffff0000#64) ||| lo'.zeroExtend 64) =
        BitVec.extractLsb' k 8 v := by
    intro k hk1 hk2
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hLo0 : lo'.getLsbD (k + i) = false := by
      simp only [BitVec.getLsbD]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le lo'.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [BitVec.getLsbD_or, BitVec.getLsbD_and,
      BitVec.getLsbD_setWidth, hi,
      hMaskHi (k + i) (by omega) (by omega), hLo0]
  have hDrop : (AsmCore.leBytes64 ((v &&& 0xffffffffffff0000#64) ||| lo'.zeroExtend 64)).drop 2 =
      (AsmCore.leBytes64 v).drop 2 := by
    simp only [AsmCore.leBytes64, List.drop_succ_cons, List.drop_zero,
      hByteHi 16 (by decide) (by decide), hByteHi 24 (by decide) (by decide),
      hByteHi 32 (by decide) (by decide), hByteHi 40 (by decide) (by decide),
      hByteHi 48 (by decide) (by decide), hByteHi 56 (by decide) (by decide)]
  rw [hLo, hDrop]

public theorem packMetaFlags_lo16_sc {lastIdx : Nat} {freeable : Bool} {sc mapPages : Nat}
    (hLast : lastIdx < 32) (hsc : sc < 48) :
    let flags := Pure.packMetaFlags lastIdx freeable sc mapPages
    let u16 := flags.truncate 16
    ((((bvInsertBits 0 16 (BitVec.zeroExtend 64 u16)
        (BitVec.zeroExtend 64 (u16 >>> 6))).truncate 32) &&& 0x3f#32) : BitVec 32) =
      BitVec.ofNat 32 sc := by
  dsimp only [Pure.packMetaFlags]
  have hStep : ∀ (u16 : BitVec 16),
      (((bvInsertBits 0 16 (BitVec.zeroExtend 64 u16)
          (BitVec.zeroExtend 64 (u16 >>> 6))).truncate 32) &&& 0x3f#32) =
      ((u16 >>> 6).zeroExtend 32 &&& 0x3f#32) := by
    intro u16
    have hIns : (bvInsertBits 0 16 (BitVec.zeroExtend 64 u16)
        (BitVec.zeroExtend 64 (u16 >>> 6))).truncate 16 = u16 >>> 6 :=
      ProofLib.V4.trunc_w16_insertBits_low16 _ _
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases hk : i < 6
    · have h1 : ((bvInsertBits 0 16 (BitVec.zeroExtend 64 u16)
          (BitVec.zeroExtend 64 (u16 >>> 6))).truncate 32).getLsbD i =
          (u16 >>> 6).getLsbD i := by
        have h := congrArg (fun x : BitVec 16 => x.getLsbD i) hIns
        simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
          show i < 16 by omega, hi, decide_true, Bool.true_and] at h ⊢
        exact h
      rw [BitVec.getLsbD_and, BitVec.getLsbD_and, h1]
      simp only [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    · have h0 : (0x3f#32 : BitVec 32).getLsbD i = false :=
        (by decide : ∀ j : Fin 32, 6 ≤ j.val → (0x3f#32 : BitVec 32).getLsbD j.val = false) ⟨i, hi⟩ (by dsimp; omega)
      simp [BitVec.getLsbD_and, h0]
  rw [hStep, Nat.mod_eq_of_lt hLast, Nat.mod_eq_of_lt (by omega : sc < 64)]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases hk : i < 6
  · have hMask : (0x3f#32 : BitVec 32).getLsbD i = true :=
      (by decide : ∀ j : Fin 6, (0x3f#32 : BitVec 32).getLsbD j.val = true) ⟨i, hk⟩
    have hmp0 : ((BitVec.ofNat 64 mapPages <<< 12) : BitVec 64).getLsbD (6 + i) = false := by
      simp [BitVec.getLsbD_shiftLeft, show ¬ (12 ≤ 6 + i) by omega]
    have hfr0 : ((if freeable then 32#64 else 0#64) : BitVec 64).getLsbD (6 + i) = false := by
      cases freeable
      · simp
      · exact (by decide : ∀ j : Fin 6, (32#64 : BitVec 64).getLsbD (6 + j.val) = false) ⟨i, hk⟩
    have hl0 : (BitVec.ofNat 64 lastIdx).getLsbD (6 + i) = false := by
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : lastIdx < 2 ^ 64)]
      have hPow : 32 ≤ 2 ^ (6 + i) :=
        Nat.le_trans (by decide : 32 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by omega) (by omega))
      exact Nat.testBit_lt_two_pow (by omega)
    simp only [BitVec.getLsbD_and, hMask, Bool.and_true, BitVec.zeroExtend_eq_setWidth,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      hi, decide_true, Bool.true_and, 
      show 6 + i < 16 by omega, BitVec.getLsbD_or,
      hmp0, hfr0, hl0, Bool.false_or, Bool.or_false]
    exact (by decide +kernel : ∀ (s : Fin 48) (j : Fin 6),
      (BitVec.ofNat 64 s.val <<< 6).getLsbD (6 + j.val) = (BitVec.ofNat 32 s.val).getLsbD j.val) ⟨sc, hsc⟩ ⟨i, hk⟩
  · have hMask : (0x3f#32 : BitVec 32).getLsbD i = false :=
      (by decide : ∀ j : Fin 32, 6 ≤ j.val → (0x3f#32 : BitVec 32).getLsbD j.val = false) ⟨i, hi⟩ (by dsimp; omega)
    have hs0 : (BitVec.ofNat 32 sc).getLsbD i = false := by
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : sc < 2 ^ 32)]
      have hPow : 64 ≤ 2 ^ i :=
        Nat.le_trans (by decide : 64 ≤ 2 ^ 6) (Nat.pow_le_pow_right (by omega) (by omega))
      exact Nat.testBit_lt_two_pow (by omega)
    simp [BitVec.getLsbD_and, hMask, hs0]

public theorem packMetaFlags_lo8_parts {lastIdx : Nat} {freeable : Bool} {sc mapPages : Nat}
    (hLast : lastIdx < 32) :
    let flags := Pure.packMetaFlags lastIdx freeable sc mapPages
    let b0 := flags.truncate 8
    ((b0.zeroExtend 32 &&& 0x1f#32) = BitVec.ofNat 32 lastIdx) ∧
    ((2#32 <<< ((b0.zeroExtend 32).toNat % 32)) - 1#32 = Pure.fullSlotMask32 lastIdx) ∧
    (((b0.zeroExtend 64).truncate 32 &&& 0x20#32 == 0#32) = !freeable) := by
  have hb0 : (Pure.packMetaFlags lastIdx freeable sc mapPages).truncate 8 =
      BitVec.ofNat 8 lastIdx ||| (if freeable then 32#8 else 0#8) ||| (BitVec.ofNat 8 (sc % 4) <<< 6) := by
    unfold Pure.packMetaFlags
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hmp : ((BitVec.ofNat 64 mapPages <<< 12) : BitVec 64).getLsbD i = false := by
      simp [BitVec.getLsbD_shiftLeft, show ¬ (12 ≤ i) by omega]
    have hfr : ((if freeable then 32#64 else 0#64) : BitVec 64).getLsbD i =
        ((if freeable then 32#8 else 0#8) : BitVec 8).getLsbD i := by
      cases freeable
      · simp
      · exact (by decide : ∀ k : Fin 8, (32#64 : BitVec 64).getLsbD k.val = (32#8 : BitVec 8).getLsbD k.val) ⟨i, hi⟩
    have hscB : ((BitVec.ofNat 64 (sc % 64) <<< 6) : BitVec 64).getLsbD i =
        ((BitVec.ofNat 8 (sc % 4) <<< 6) : BitVec 8).getLsbD i := by
      simp only [BitVec.getLsbD_shiftLeft, show i < 64 by omega, hi, decide_true, Bool.true_and]
      by_cases h6 : i < 6
      · simp [h6]
      · simp only [h6, BitVec.getLsbD, BitVec.toNat_ofNat,
          Nat.testBit_mod_two_pow, show i - 6 < 64 by omega, show i - 6 < 8 by omega,
          decide_true, Bool.true_and]
        have h64 : (64 : Nat) = 2 ^ 6 := rfl
        have h4 : (4 : Nat) = 2 ^ 2 := rfl
        rw [h64, h4, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
        simp [show i - 6 < 6 by omega, show i - 6 < 2 by omega]
    have hlB : (BitVec.ofNat 64 (lastIdx % 32)).getLsbD i = (BitVec.ofNat 8 lastIdx).getLsbD i := by
      rw [Nat.mod_eq_of_lt hLast]
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat,
        Nat.testBit_mod_two_pow, show i < 64 by omega, hi, decide_true, Bool.true_and]
    simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
      hi, decide_true, Bool.true_and, hmp, hfr, hscB, hlB, Bool.or_false]
  have hfin : ∀ (l : Fin 32) (fr : Bool) (s2 : Fin 4),
      let b0 := BitVec.ofNat 8 l.val ||| (if fr then 32#8 else 0#8) ||| (BitVec.ofNat 8 s2.val <<< 6)
      ((b0.zeroExtend 32 &&& 0x1f#32) = BitVec.ofNat 32 l.val) ∧
      ((2#32 <<< ((b0.zeroExtend 32).toNat % 32)) - 1#32 = Pure.fullSlotMask32 l.val) ∧
      (((b0.zeroExtend 64).truncate 32 &&& 0x20#32 == 0#32) = !fr) := by
    decide +kernel
  dsimp only
  rw [hb0]
  exact hfin ⟨lastIdx, hLast⟩ freeable ⟨sc % 4, Nat.mod_lt _ (by decide)⟩

public theorem bv32_toInt_ofNat {n : Nat} (h : n < 2 ^ 31) :
    (BitVec.ofNat 32 n).toInt = (n : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]
  have hn : (BitVec.ofNat 32 n).toNat = n := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [hn]
  simp only [show 2 * n < 2 ^ 32 by omega, ↓reduceIte]


/-! ## 3. Shared Finalize Path (`B83 -> B85 -> B87 -> B116 -> B36`) -/

/-- Absorb a `|==>` update right before any `.store` op in `wpOps x86V4Arch .erased`. -/
public theorem as_wpOps_bupd_store {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {w : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → X86.SepProp} {P Q : X86.SepProp}
    (hUpd : P ⊢ |==> Q)
    (hCont : Q ⊢ wpOps x86V4Arch .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k) :
    P ⊢ wpOps x86V4Arch .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k := by
  simp only [wpOps] at hCont ⊢
  refine X86.Entails.trans hUpd ?_
  refine X86.Entails.trans (X86.bupd_mono hCont) ?_
  rw [wpOp_store_erased_eq (A := x86V4Arch) envCtx cfg ab onExit w addrVar valVar env _]
  exact X86.bupd_idemp _

/-- `fullSlotMask32 activeIdx - 1#32 = Pure.popLowestBit32 (fullSlotMask32 activeIdx)` since bit 0 is set. -/
public theorem fullSlotMask32_sub_one_eq_pop {activeIdx : Nat} (hAct : activeIdx < 32) :
    Pure.fullSlotMask32 activeIdx - 1#32 = Pure.popLowestBit32 (Pure.fullSlotMask32 activeIdx) := by
  have hfin : ∀ a : Fin 32,
      Pure.fullSlotMask32 a.val - 1#32 = Pure.popLowestBit32 (Pure.fullSlotMask32 a.val) := by decide +kernel
  exact hfin ⟨activeIdx, hAct⟩

public abbrev as_optU8 (a : BitVec 64) (v : Option (BitVec 8)) : X86.SepProp :=
  match v with
  | none => X86.ptsToUninit a 1
  | some b => X86.ptsTo a .full [b]

public abbrev as_optU16 (a : BitVec 64) (v : Option (BitVec 16)) : X86.SepProp :=
  match v with
  | none => X86.ptsToUninit a 2
  | some w => X86.ptsTo a .full (AsmCore.leBytes16 w)

public theorem as_wpOps_load_optU8 {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → X86.SepProp}
    {a : BitVec 64} {old : Option (BitVec 8)} {F : X86.SepProp}
    (hAddr : (envGet env addrVar).as64 = a)
    (hCont : ∀ b : BitVec 8, (∀ b0, old = some b0 → b = b0) → (X86.ptsTo a .full [b] ∗ F) ⊢
      wpOps x86V4Arch .erased envCtx cfg ab onExit rest (.int .w8 b :: env) k) :
    (as_optU8 a old ∗ F) ⊢
      wpOps x86V4Arch .erased envCtx cfg ab onExit (.load .w8 addrVar :: rest) env k := by
  cases old with
  | none =>
    refine ProofLib.Core.V5.wpOps_load_uninit_erased (A := x86V4Arch) (w := .w8) hAddr fun bs hLen => ?_
    rcases bs with _ | ⟨b, _ | _⟩ <;> simp [MemW.bytes] at hLen
    rw [ProofLib.V4.Tactics.val_decodeLE_w8]
    exact hCont b (fun _ h => by cases h)
  | some b =>
    refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w8)
      (a := a) (dq := .full) (bs := [b]) hAddr (by simp [MemW.bytes]) ?_
    rw [ProofLib.V4.Tactics.val_decodeLE_w8]
    exact hCont b (fun _ h => by cases h; rfl)

public theorem as_leBytes16_of_pair (b0 b1 : BitVec 8) :
    let v : BitVec 16 := b0.zeroExtend 16 ||| (b1.zeroExtend 16 <<< 8)
    AsmCore.leBytes16 v = [b0, b1] ∧ Val.decodeLE .w16 [b0, b1] = .int .w16 v := by
  intro v
  have h1 : AsmCore.leBytes16 v = [b0, b1] := by
    simp only [AsmCore.leBytes16, List.cons.injEq, and_true]
    constructor
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [v, hi, show i < 16 by omega]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [v, hi, show 8 + i < 16 by omega, show ¬(8 + i < 8) by omega]
  refine ⟨h1, ?_⟩
  rw [← h1, ProofLib.V4.Tactics.val_decodeLE_w16]

public theorem as_wpOps_load_optU16 {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → X86.SepProp}
    {a : BitVec 64} {old : Option (BitVec 16)} {F : X86.SepProp}
    (hAddr : (envGet env addrVar).as64 = a)
    (hCont : ∀ v : BitVec 16, (X86.ptsTo a .full (AsmCore.leBytes16 v) ∗ F) ⊢
      wpOps x86V4Arch .erased envCtx cfg ab onExit rest (.int .w16 v :: env) k) :
    (as_optU16 a old ∗ F) ⊢
      wpOps x86V4Arch .erased envCtx cfg ab onExit (.load .w16 addrVar :: rest) env k := by
  cases old with
  | none =>
    refine ProofLib.Core.V5.wpOps_load_uninit_erased (A := x86V4Arch) (w := .w16) hAddr fun bs hLen => ?_
    rcases bs with _ | ⟨b0, _ | ⟨b1, _ | _⟩⟩ <;> simp [MemW.bytes] at hLen
    have ⟨hLe, hDec⟩ := as_leBytes16_of_pair b0 b1
    rw [hDec, ← hLe]
    exact hCont _
  | some v =>
    refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w16)
      (a := a) (dq := .full) (bs := AsmCore.leBytes16 v) hAddr (by simp [MemW.bytes, AsmCore.leBytes16]) ?_
    rw [ProofLib.V4.Tactics.val_decodeLE_w16]
    exact hCont v

public theorem as_wpOps_store_optU8 {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → X86.SepProp}
    {a : BitVec 64} {old : Option (BitVec 8)} {b : BitVec 8} {F : X86.SepProp}
    (hAddr : (envGet env addrVar).as64 = a)
    (hVal : Val.encodeLE .w8 (envGet env valVar) = [b])
    (hCont : (X86.ptsTo a .full [b] ∗ F) ⊢
      wpOps x86V4Arch .erased envCtx cfg ab onExit rest env k) :
    (as_optU8 a old ∗ F) ⊢
      wpOps x86V4Arch .erased envCtx cfg ab onExit (.store .w8 addrVar valVar :: rest) env k := by
  cases old with
  | none =>
    refine ProofLib.V4.Tactics.wpOps_store_uninit_erased (A := x86V4Arch) (w := .w8) hAddr ?_
    rw [hVal]; exact hCont
  | some oldB =>
    refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w8)
      (a := a) (oldBs := [oldB]) hAddr (by simp [MemW.bytes]) ?_
    rw [hVal]; exact hCont

public theorem as_wpOps_store_optU16 {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → X86.SepProp}
    {a : BitVec 64} {old : Option (BitVec 16)} {w : BitVec 16} {F : X86.SepProp}
    (hAddr : (envGet env addrVar).as64 = a)
    (hVal : Val.encodeLE .w16 (envGet env valVar) = AsmCore.leBytes16 w)
    (hCont : (X86.ptsTo a .full (AsmCore.leBytes16 w) ∗ F) ⊢
      wpOps x86V4Arch .erased envCtx cfg ab onExit rest env k) :
    (as_optU16 a old ∗ F) ⊢
      wpOps x86V4Arch .erased envCtx cfg ab onExit (.store .w16 addrVar valVar :: rest) env k := by
  cases old with
  | none =>
    refine ProofLib.V4.Tactics.wpOps_store_uninit_erased (A := x86V4Arch) (w := .w16) hAddr ?_
    rw [hVal]; exact hCont
  | some oldW =>
    refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w16)
      (a := a) (oldBs := AsmCore.leBytes16 oldW) hAddr (by simp [MemW.bytes, AsmCore.leBytes16]) ?_
    rw [hVal]; exact hCont

public theorem as_slot_free_split (g : Pure.GroupDesc) (idx : Nat)
    (hdr3 : Option (BitVec 8 × BitVec 16))
    (hStrGe4 : 4 ≤ g.stride) (hStrLt : g.stride < 2 ^ 64) :
    SlotAt g idx (.free hdr3) =
      (X86.ptsTo (g.slotAddr idx + 0xfffffffffffffffc#64) .full [0#8] ∗
       as_optU8 (g.slotAddr idx + 0xfffffffffffffffd#64) (hdr3.map Prod.fst) ∗
       as_optU16 (g.slotAddr idx + 0xfffffffffffffffe#64) (hdr3.map Prod.snd) ∗
       X86.ptsToUninit (g.slotAddr idx) (g.stride - 4)) := by
  unfold SlotAt as_optU8 as_optU16
  have ha4 : g.slotAddr idx - 4#64 = g.slotAddr idx + 0xfffffffffffffffc#64 := by rw [BitVec.sub_eq_add_neg]; rfl
  have ha3 : g.slotAddr idx - 3#64 = g.slotAddr idx + 0xfffffffffffffffd#64 := by rw [BitVec.sub_eq_add_neg]; rfl
  have ha2 : g.slotAddr idx - 2#64 = g.slotAddr idx + 0xfffffffffffffffe#64 := by rw [BitVec.sub_eq_add_neg]; rfl
  cases hdr3 with
  | none =>
    simp only [Option.map_none, X86.ptsToU8, ha4, ha3]
    have hS : 1 + (2 + (g.stride - 4)) = g.stride - 1 := by omega
    have h0 := X86.ptsToUninit_add (addr := g.slotAddr idx + 0xfffffffffffffffd#64)
      (n := 1) (m := 2 + (g.stride - 4)) (by omega)
    rw [hS] at h0
    rw [h0, show g.slotAddr idx + 0xfffffffffffffffd#64 + BitVec.ofNat 64 1 =
        g.slotAddr idx + 0xfffffffffffffffe#64 by rw [BitVec.add_assoc]; rfl,
        X86.ptsToUninit_add (by omega),
        show g.slotAddr idx + 0xfffffffffffffffe#64 + BitVec.ofNat 64 2 = g.slotAddr idx by
          rw [BitVec.add_assoc, show (0xfffffffffffffffe#64 : BitVec 64) + BitVec.ofNat 64 2 = 0#64 from rfl, BitVec.add_zero]]
  | some pair =>
    rcases pair with ⟨b3, off16⟩
    simp only [Option.map_some, ← ha4, ← ha3, ← ha2]
    have hCons : ([0#8, b3] ++ AsmCore.leBytes16 off16) = [0#8] ++ ([b3] ++ AsmCore.leBytes16 off16) := rfl
    rw [hCons, X86.ptsTo_append (by simp [AsmCore.leBytes16]),
        X86.ptsTo_append (by simp [AsmCore.leBytes16])]
    have h1 : (g.slotAddr idx - 4#64) + BitVec.ofNat 64 ([0#8] : List (BitVec 8)).length =
        g.slotAddr idx - 3#64 := by
      simp only [List.length_cons, List.length_nil, Nat.zero_add, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
    have h2 : (g.slotAddr idx - 3#64) + BitVec.ofNat 64 ([b3] : List (BitVec 8)).length =
        g.slotAddr idx - 2#64 := by
      simp only [List.length_cons, List.length_nil, Nat.zero_add, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
    rw [h1, h2, X86.sepConj_assoc, X86.sepConj_assoc]

/-- Unified finalize stepper `B83 -> B85 -> B87 -> B116 -> B36` shared by both root-`mmap`
    (`0 < newG.mapPages`, `oldActOpt = some 0#8`) and nested-group (`newG.mapPages = 0`, `none`) paths. -/
public theorem as_b83_wp {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {mode : AllocSlotMode} {sc req physAvail slotsAvail activeIdx lastIdx : Nat}
    {st0 : Pure.MallocngState} {newG : Pure.GroupDesc}
    {oldUsage flagsIn : BitVec 64} {oldActOpt : Option (BitVec 8)} {A F : X86.SepProp}
    (hsc : sc < 48) (hLast : lastIdx < 32) (hActLe : activeIdx ≤ lastIdx)
    (hNewFields : newG.sc = sc ∧ newG.lastIdx = lastIdx ∧ newG.activeIdx = activeIdx ∧
      newG.freeable = true ∧ newG.prevMeta = newG.metaAddr ∧ newG.nextMeta = newG.metaAddr ∧
      newG.availMask = Pure.fullSlotMask32 activeIdx ∧
      newG.freedMask = (Pure.fullSlotMask32 lastIdx &&& ~~~Pure.fullSlotMask32 activeIdx))
    (hFlagsFinal :
      let lo16 := (((BitVec.ofNat 32 sc &&& 0x3f#32) <<< 6#32) |||
          ((BitVec.ofNat 32 lastIdx &&& 0x1f#32) ||| 0x20#32) |||
          ((flagsIn.truncate 16 &&& 0xf000#16).zeroExtend 32)).truncate 16
      (flagsIn &&& 0xffffffffffff0000#64) ||| lo16.zeroExtend 64 =
        Pure.packMetaFlags lastIdx true sc newG.mapPages)
    (hOldActMp : 0 < newG.mapPages → oldActOpt = some 0#8)
    (hA : A ⊢ |==> midAllocaRes x86V4Arch.logic alloc_slotCert.l2Fn.allocas ab)
    (hPack :
      let poppedNewG := { newG with availMask := Pure.popLowestBit32 newG.availMask }
      (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 464#64 + BitVec.ofNat 64 (8 * sc)) .full
          (AsmCore.leBytes64 (oldUsage + BitVec.ofNat 64 (lastIdx + 1))) ∗
       X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) .full
          (AsmCore.leBytes64 newG.metaAddr) ∗
       MetaSlot poppedNewG ∗
       X86.ptsToU64 newG.groupAddr .full newG.metaAddr ∗
       GroupActiveIdxAt newG ∗
       F) ⊢ AllocSlotModeStrongPost vg pl mode sc req physAvail slotsAvail st0
              [.int .w64 0#64, .int .w64 newG.groupAddr]) :
    (A ∗
     X86.ptsTo (pl.atomAddr malloc_contextAtomId + 464#64 + BitVec.ofNat 64 (8 * sc)) .full
        (AsmCore.leBytes64 oldUsage) ∗
     X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) .full
        (AsmCore.leBytes64 0#64) ∗
     X86.ptsToU64 newG.metaAddr .full 0#64 ∗
     X86.ptsToU64 (newG.metaAddr + 8#64) .full 0#64 ∗
     X86.ptsToUninit (newG.metaAddr + 16#64) 8 ∗
     X86.ptsToUninit (newG.metaAddr + 24#64) 4 ∗
     X86.ptsToUninit (newG.metaAddr + 28#64) 4 ∗
     X86.ptsToU64 (newG.metaAddr + 32#64) .full flagsIn ∗
     X86.ptsToUninit newG.groupAddr 8 ∗
     as_optU8 (newG.groupAddr + 8#64) oldActOpt ∗
     F) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg allocSlotFn ab
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        onExit 83
        [.int .w64 (BitVec.ofNat 64 activeIdx),
         .int .w64 (BitVec.ofNat 64 (lastIdx + 1)),
         .int .w64 (BitVec.ofNat 64 (lastIdx + 1)),
         .int .w64 newG.metaAddr, .int .w64 newG.groupAddr,
         .int .w64 (BitVec.ofNat 64 lastIdx),
         .int .w64 (BitVec.ofNat 64 sc), .int .w64 (BitVec.ofNat 64 sc),
         .int .w64 (pl.atomAddr malloc_contextAtomId)] := by
  have hActLt : activeIdx < 32 := by omega
  have hUsageAddr : pl.atomAddr malloc_contextAtomId +
      (BitVec.ofNat 64 sc <<< 3) + 0x1d0#64 =
      pl.atomAddr malloc_contextAtomId + 464#64 + BitVec.ofNat 64 (8 * sc) := by
    have hSh : (BitVec.ofNat 64 sc <<< 3) = BitVec.ofNat 64 (8 * sc) := by
      apply BitVec.eq_of_toNat_eq
      simp [Nat.mod_eq_of_lt (by omega : sc < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 8 * sc < 2 ^ 64)]; omega
    rw [hSh, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 (8 * sc)) 0x1d0#64, ← BitVec.add_assoc]
  have hActAddr10 : pl.atomAddr malloc_contextAtomId +
      ((BitVec.ofNat 64 sc + 10#64) <<< 3) =
      pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc) := by
    have hSh : ((BitVec.ofNat 64 sc + 10#64) <<< 3) =
        BitVec.ofNat 64 (80 + 8 * sc) := by
      apply BitVec.eq_of_toNat_eq
      simp [Nat.mod_eq_of_lt (by omega : sc < 2 ^ 64),
        
        Nat.mod_eq_of_lt (by omega : 80 + 8 * sc < 2 ^ 64)]; omega
    rw [hSh, BitVec.ofNat_add, BitVec.add_assoc]
  have hTrAct : BitVec.truncate 32 (BitVec.ofNat 64 activeIdx) = BitVec.ofNat 32 activeIdx := by
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (by omega : activeIdx < 2 ^ 32)]
  have hTrLast : BitVec.truncate 32 (BitVec.ofNat 64 lastIdx) = BitVec.ofNat 32 lastIdx := by
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (by omega : lastIdx < 2 ^ 32)]
  have hTrCnt : BitVec.truncate 32 (BitVec.ofNat 64 (lastIdx + 1)) - 1#32 = BitVec.ofNat 32 lastIdx := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by simp [
      Nat.mod_eq_of_lt (by omega : lastIdx + 1 < 2 ^ 32)])]
    simp [
      Nat.mod_eq_of_lt (by omega : lastIdx + 1 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : lastIdx < 2 ^ 32)]
  have hTrSc : BitVec.truncate 32 (BitVec.ofNat 64 sc) = BitVec.ofNat 32 sc := by
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (by omega : sc < 2 ^ 32)]
  have hAvMaskEq : (2#32 <<< ((BitVec.ofNat 32 activeIdx).toNat % 32)) - 1#32 =
      Pure.fullSlotMask32 activeIdx := by
    have hfin : ∀ a : Fin 32, (2#32 <<< ((BitVec.ofNat 32 a.val).toNat % 32)) - 1#32 =
        Pure.fullSlotMask32 a.val := by decide +kernel
    exact hfin ⟨activeIdx, hActLt⟩
  have hFmMaskEq : (2#32 <<< ((BitVec.ofNat 32 lastIdx).toNat % 32)) + ~~~Pure.fullSlotMask32 activeIdx =
      Pure.fullSlotMask32 lastIdx &&& ~~~Pure.fullSlotMask32 activeIdx := by
    have hSh : (2#32 <<< ((BitVec.ofNat 32 lastIdx).toNat % 32)) = 2#32 <<< BitVec.ofNat 32 lastIdx := by
      have hfin : ∀ a : Fin 32, (2#32 <<< ((BitVec.ofNat 32 a.val).toNat % 32)) = 2#32 <<< BitVec.ofNat 32 a.val := by decide +kernel
      exact hfin ⟨lastIdx, hLast⟩
    rw [hSh]; exact (Pure.newGroupMask_props hActLe hLast).1
  -- `B83`: atomic add `usage_by_class[sc]`, initialize `m` & `g`, pop slot 0 -> `B85`
  alloc_slot_enter
  repeat wp_erased_pure
  -- 1. `RMW.add.w64` on `ctx.usage_by_class[sc]`
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 464#64 + BitVec.ofNat 64 (8 * sc)) .full
           (AsmCore.leBytes64 oldUsage) ∗ _)) ?_
  refine as_rmw_add64 (a := pl.atomAddr malloc_contextAtomId + 464#64 + BitVec.ofNat 64 (8 * sc))
    (oldV := oldUsage) (deltaV := BitVec.ofNat 64 (lastIdx + 1))
    (by simp [envGet, List.getD, Option.getD_some, Val.as64, hUsageAddr])
    (by simp [envGet, List.getD, Option.getD_some]) ?_
  repeat wp_erased_pure
  -- 2. `ST.w64 [m + 16] := groupAddr`
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsToUninit (newG.metaAddr + 16#64) 8 ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_store_uninit_erased (A := x86V4Arch) (w := .w64)
    (a := newG.metaAddr + 16#64)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64]) ?_
  simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, 
    ProofLib.V4.Tactics.val_encodeLE_w64]
  repeat wp_erased_pure
  -- 3. `ST.w32 [m + 24] := fullSlotMask32 activeIdx`
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsToUninit (newG.metaAddr + 24#64) 4 ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_store_uninit_erased (A := x86V4Arch) (w := .w32)
    (a := newG.metaAddr + 24#64)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64]) ?_
  simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, 
    ProofLib.V4.Tactics.val_encodeLE_w32, BitVec.truncate, hTrAct, hAvMaskEq]
  repeat wp_erased_pure
  -- 4. `LD.w32 [m + 24]` (`= fullSlotMask32 activeIdx`)
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w32)
    (a := newG.metaAddr + 24#64) (dq := .full) (bs := AsmCore.leBytes32 (Pure.fullSlotMask32 activeIdx))
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes32]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w32]
  repeat wp_erased_pure
  -- 5. `ST.w32 [m + 28] := fullSlotMask32 lastIdx &&& ~~~fullSlotMask32 activeIdx`
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsToUninit (newG.metaAddr + 28#64) 4 ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_store_uninit_erased (A := x86V4Arch) (w := .w32)
    (a := newG.metaAddr + 28#64)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64]) ?_
  simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, 
    ProofLib.V4.Tactics.val_encodeLE_w32, BitVec.truncate, hTrLast, hFmMaskEq]
  repeat wp_erased_pure
  -- 6. `ST.w64 [groupAddr] := newG.metaAddr`
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsToUninit newG.groupAddr 8 ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_store_uninit_erased (A := x86V4Arch) (w := .w64)
    (a := newG.groupAddr)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64]) ?_
  simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, 
    ProofLib.V4.Tactics.val_encodeLE_w64]
  repeat wp_erased_pure
  -- 7. `LD.w64 [m + 16]` (`= groupAddr`)
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (newG.metaAddr + 16#64) .full (AsmCore.leBytes64 newG.groupAddr) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
    (a := newG.metaAddr + 16#64) (dq := .full) (bs := AsmCore.leBytes64 newG.groupAddr)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
  repeat wp_erased_pure
  -- 8. `LD.w8 [groupAddr + 8]` (`oldActOpt` -> `oldActByte`)
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (as_optU8 (newG.groupAddr + 8#64) oldActOpt ∗ _)) ?_
  refine as_wpOps_load_optU8 (a := newG.groupAddr + 8#64) (old := oldActOpt)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64]) fun oldActByte hOldActEq => ?_
  have hOldActMp' : 0 < newG.mapPages → oldActByte &&& 0xe0#8 = 0#8 := fun hPos => by
    rw [hOldActEq 0#8 (hOldActMp hPos)]; rfl
  repeat wp_erased_pure
  -- 9. `ST.w8 [groupAddr + 8]` (5-bit RMW -> `GroupActiveIdxAt newG`)
  refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w8)
    (a := newG.groupAddr + 8#64)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes]) ?_
  simp only [envGet, List.getD, List.getElem?_cons_zero, 
    Option.getD_some, 
    ProofLib.V4.Tactics.val_encodeLE_w8, BitVec.truncate]
  repeat wp_erased_pure
  -- 10. `LD.w16 [m + 32]` (split `ptsToU64 (m + 32) .full flagsIn`)
  refine X86.Entails.trans (by
    rw [ptsToU64_split_lo16 (newG.metaAddr + 32#64) flagsIn]; sep_perm :
    _ ⊢ (X86.ptsTo (newG.metaAddr + 32#64) .full (AsmCore.leBytes16 (flagsIn.truncate 16)) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w16)
    (a := newG.metaAddr + 32#64) (dq := .full) (bs := AsmCore.leBytes16 (flagsIn.truncate 16))
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes16]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w16]
  repeat wp_erased_pure
  -- 11. `LD.w32 [m + 24]` (`= fullSlotMask32 activeIdx`)
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (newG.metaAddr + 24#64) .full (AsmCore.leBytes32 (Pure.fullSlotMask32 activeIdx)) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w32)
    (a := newG.metaAddr + 24#64) (dq := .full) (bs := AsmCore.leBytes32 (Pure.fullSlotMask32 activeIdx))
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes32]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w32]
  repeat wp_erased_pure
  -- 12. `LD.w64 [m + 8]` (`= 0#64`)
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (newG.metaAddr + 8#64) .full (AsmCore.leBytes64 0#64) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
    (a := newG.metaAddr + 8#64) (dq := .full) (bs := AsmCore.leBytes64 0#64)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
  repeat wp_erased_pure
  -- 13. `ST.w16 [m + 32]` (flags low 16 bits)
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (newG.metaAddr + 32#64) .full (AsmCore.leBytes16 (flagsIn.truncate 16)) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w16)
    (a := newG.metaAddr + 32#64)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes16]) ?_
  simp only [envGet, List.getD, List.getElem?_cons_zero, 
    Option.getD_some, 
    ProofLib.V4.Tactics.val_encodeLE_w16]
  repeat wp_erased_pure
  -- 14. `ST.w32 [m + 24] := fullSlotMask32 activeIdx - 1`
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (newG.metaAddr + 24#64) .full (AsmCore.leBytes32 (Pure.fullSlotMask32 activeIdx)) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w32)
    (a := newG.metaAddr + 24#64)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes32]) ?_
  simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, 
    ProofLib.V4.Tactics.val_encodeLE_w32, fullSlotMask32_sub_one_eq_pop hActLt]
  repeat wp_erased_pure
  wp_erased_term
  simp only [beq_self_eq_true, ↓reduceIte]
  -- `B85`: `LD.w64 [m + 0]` (`= 0#64`) -> `B87`
  alloc_slot_enter
  repeat wp_erased_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (newG.metaAddr + 0#64) .full (AsmCore.leBytes64 0#64) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
    (a := newG.metaAddr + 0#64) (dq := .full) (bs := AsmCore.leBytes64 0#64)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
  repeat wp_erased_pure
  wp_erased_term
  simp only [beq_self_eq_true, ↓reduceIte]
  -- `B87`: `LD.w64 [ctx.active[sc]]` (`= 0#64`) -> `B116`
  alloc_slot_enter
  repeat wp_erased_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) .full
           (AsmCore.leBytes64 0#64) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
    (a := pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) (dq := .full)
    (bs := AsmCore.leBytes64 0#64)
    (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, Val.as64]; exact hActAddr10)
    (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
  repeat wp_erased_pure
  wp_erased_term
  simp only [beq_self_eq_true, ↓reduceIte]
  -- `B116`: `ST.w64 [m + 8] := m`, `ST.w64 [m + 0] := m`, `ST.w64 [ctx.active[sc]] := m` -> `B36`
  alloc_slot_enter
  repeat wp_erased_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (newG.metaAddr + 8#64) .full (AsmCore.leBytes64 0#64) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w64)
    (a := newG.metaAddr + 8#64)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, 
    ProofLib.V4.Tactics.val_encodeLE_w64]
  repeat wp_erased_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (newG.metaAddr + 0#64) .full (AsmCore.leBytes64 0#64) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w64)
    (a := newG.metaAddr + 0#64)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, 
    ProofLib.V4.Tactics.val_encodeLE_w64]
  repeat wp_erased_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) .full
           (AsmCore.leBytes64 0#64) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w64)
    (a := pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc))
    (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, Val.as64]; exact hActAddr10)
    (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, 
    ProofLib.V4.Tactics.val_encodeLE_w64]
  repeat wp_erased_pure
  wp_erased_term
  -- Repack `MetaSlot poppedNewG` and `GroupActiveIdxAt newG`, then finish via `as_b36_wp`
  have hLo16Eq :
      ((((BitVec.truncate 32 (BitVec.ofNat 64 sc) &&& 0x3f#32) <<< 6) |||
        (((BitVec.truncate 32 (BitVec.ofNat 64 (lastIdx + 1)) - 1#32) &&& 0x1f#32) ||| 0x20#32)) |||
       (bvInsertBits 0 16 (BitVec.zeroExtend 64 (flagsIn.truncate 16))
          (BitVec.zeroExtend 64 (flagsIn.truncate 16 &&& 0xf000#16))).truncate 32).truncate 16 =
      (((BitVec.ofNat 32 sc &&& 0x3f#32) <<< 6#32) |||
        ((BitVec.ofNat 32 lastIdx &&& 0x1f#32) ||| 0x20#32) |||
        ((flagsIn.truncate 16 &&& 0xf000#16).zeroExtend 32)).truncate 16 := by
    rw [hTrSc, hTrCnt]
    have hIns16 : (bvInsertBits 0 16 (BitVec.zeroExtend 64 (flagsIn.truncate 16))
        (BitVec.zeroExtend 64 (flagsIn.truncate 16 &&& 0xf000#16))).truncate 16 =
        flagsIn.truncate 16 &&& 0xf000#16 :=
      ProofLib.V4.trunc_w16_insertBits_low16 _ _
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hBitIns : ((bvInsertBits 0 16 (BitVec.zeroExtend 64 (flagsIn.truncate 16))
        (BitVec.zeroExtend 64 (flagsIn.truncate 16 &&& 0xf000#16))).truncate 32).getLsbD i =
        ((flagsIn.truncate 16 &&& 0xf000#16).zeroExtend 32).getLsbD i := by
      have h := congrArg (fun x : BitVec 16 => x.getLsbD i) hIns16
      rw [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth] at h
      rw [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
      simp only [hi, show i < 32 by omega, decide_true, Bool.true_and] at h ⊢
      exact h
    have hSh6 : (BitVec.ofNat 32 sc &&& 0x3f#32) <<< 6#32 = (BitVec.ofNat 32 sc &&& 0x3f#32) <<< 6 := rfl
    simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
      hi, decide_true, Bool.true_and, hBitIns, hSh6]
  have hFlagsClose :
      (X86.ptsTo (newG.metaAddr + 32#64) .full
         (AsmCore.leBytes16
           (BitVec.truncate 16
             ((((BitVec.truncate 32 (BitVec.ofNat 64 sc) &&& 0x3f#32) <<< 6) |||
               (((BitVec.truncate 32 (BitVec.ofNat 64 (lastIdx + 1)) - 1#32) &&& 0x1f#32) ||| 0x20#32)) |||
              (bvInsertBits 0 16 (BitVec.zeroExtend 64 (flagsIn.truncate 16))
                 (BitVec.zeroExtend 64 (flagsIn.truncate 16 &&& 0xf000#16))).truncate 32))) ∗
       X86.ptsTo (newG.metaAddr + 32#64 + 2#64) .full ((AsmCore.leBytes64 flagsIn).drop 2)) =
      X86.ptsToU64 (newG.metaAddr + 32#64) .full (Pure.packMetaFlags lastIdx true sc newG.mapPages) := by
    rw [hLo16Eq, ptsToU64_update_lo16, hFlagsFinal]
  have hMetaClose :
      (X86.ptsTo (newG.metaAddr + 0#64) .full (AsmCore.leBytes64 newG.metaAddr) ∗
       X86.ptsTo (newG.metaAddr + 8#64) .full (AsmCore.leBytes64 newG.metaAddr) ∗
       X86.ptsTo (newG.metaAddr + 16#64) .full (AsmCore.leBytes64 newG.groupAddr) ∗
       X86.ptsTo (newG.metaAddr + 24#64) .full (AsmCore.leBytes32 (Pure.popLowestBit32 (Pure.fullSlotMask32 activeIdx))) ∗
       X86.ptsTo (newG.metaAddr + 28#64) .full (AsmCore.leBytes32 (Pure.fullSlotMask32 lastIdx &&& ~~~Pure.fullSlotMask32 activeIdx)) ∗
       X86.ptsToU64 (newG.metaAddr + 32#64) .full (Pure.packMetaFlags lastIdx true sc newG.mapPages)) =
      MetaSlot { newG with availMask := Pure.popLowestBit32 newG.availMask } := by
    rcases hNewFields with ⟨hScG, hLastG, _, hFrG, hPrevG, hNextG, hAvG, hFmG⟩
    unfold MetaSlot X86.ptsToU64 X86.ptsToU32
    rw [hScG, hLastG, hFrG, hPrevG, hNextG, hAvG, hFmG]
    change _ = (X86.ptsTo (newG.metaAddr + 0#64) .full _ ∗ X86.ptsTo (newG.metaAddr + 8#64) .full _ ∗
      X86.ptsTo (newG.metaAddr + 16#64) .full _ ∗ X86.ptsTo (newG.metaAddr + 24#64) .full _ ∗
      X86.ptsTo (newG.metaAddr + 28#64) .full _ ∗ X86.ptsTo (newG.metaAddr + 32#64) .full _)
    sep_perm
  have hActPack :
      X86.ptsTo (newG.groupAddr + 8#64) .full
        [((BitVec.ofNat 32 activeIdx &&& 0x1f#32) ||| (oldActByte.zeroExtend 32 &&& 0xffffffe0#32)).truncate 8] ⊢
      GroupActiveIdxAt newG := by
    have hId : ({ newG with activeIdx := activeIdx } : Pure.GroupDesc) = newG := by
      cases newG; simp_all
    rw [← hId]
    exact groupActiveIdxAt_of_rmw newG hActLt hOldActMp'
  refine X86.Entails.trans (by
    sep_perm :
    _ ⊢ (X86.ptsTo (newG.groupAddr + 8#64) .full
           [((BitVec.ofNat 32 activeIdx &&& 0x1f#32) ||| (oldActByte.zeroExtend 32 &&& 0xffffffe0#32)).truncate 8] ∗ _)) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ hActPack) ?_
  refine X86.Entails.trans (by
    sep_perm :
    _ ⊢ ((X86.ptsTo (newG.metaAddr + 32#64) .full
           (AsmCore.leBytes16
             (BitVec.truncate 16
               ((((BitVec.truncate 32 (BitVec.ofNat 64 sc) &&& 0x3f#32) <<< 6) |||
                 (((BitVec.truncate 32 (BitVec.ofNat 64 (lastIdx + 1)) - 1#32) &&& 0x1f#32) ||| 0x20#32)) |||
                (bvInsertBits 0 16 (BitVec.zeroExtend 64 (flagsIn.truncate 16))
                   (BitVec.zeroExtend 64 (flagsIn.truncate 16 &&& 0xf000#16))).truncate 32))) ∗
          X86.ptsTo (newG.metaAddr + 32#64 + 2#64) .full ((AsmCore.leBytes64 flagsIn).drop 2)) ∗ _)) ?_
  rw [hFlagsClose]
  refine X86.Entails.trans (by
    rw [← hMetaClose]
    sep_perm :
    _ ⊢ (A ∗
         (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 464#64 + BitVec.ofNat 64 (8 * sc)) .full
            (AsmCore.leBytes64 (oldUsage + BitVec.ofNat 64 (lastIdx + 1))) ∗
          X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) .full
            (AsmCore.leBytes64 newG.metaAddr) ∗
          MetaSlot { newG with availMask := Pure.popLowestBit32 newG.availMask } ∗
          X86.ptsToU64 newG.groupAddr .full newG.metaAddr ∗
          GroupActiveIdxAt newG ∗ F))) ?_
  exact as_b36_wp hA hPack



/-- Family-preservation predicate for recursive `alloc_slot` calls: `.legacy _` stays in `.legacy`,
    while `.openStep fastSmall` stays at the exact same `fastSmall`. -/
@[expose] public def AllocSlotMode.sameFamily (m1 m2 : AllocSlotMode) : Prop :=
  match m1, m2 with
  | .legacy _, .legacy _ => True
  | .openStep fs1, .openStep fs2 => fs2 = fs1
  | _, _ => False

/-- Bundled mode-polymorphic nested-recursion transition constructed once at `B20`. -/
public abbrev NestedModeStepFn (vg : VaGranularity) (mode : AllocSlotMode)
    (sc req physAvail slotsAvail phys1 slots1 : Nat)
    (st0 st1 : Pure.MallocngState) (m : BitVec 64) : Prop :=
  ∀ (cnt : Nat), 2 ≤ cnt →
    cnt = Pure.exactAllocSlotCnt sc (st0.usageByClass.getD sc 0#64).toNat →
    cnt * Pure.sizeClassStride sc + 16 ≤ 2048 →
    let preq := cnt * Pure.sizeClassStride sc + 12
    let pSc := Pure.sizeToClass preq
    ∃ mode' : AllocSlotMode,
      AllocSlotMode.sameFamily mode mode' ∧
      AllocSlotModePre vg mode' pSc preq phys1 slots1 st1 ∧
      ∀ (st3 : Pure.MallocngState) (pPos physRem slotsRem : Nat)
        (hpPos : pPos < st3.groups.length),
        Pure.MallocngStateInv st3 →
        Pure.AllocSlotPostOk pSc preq st3 pPos →
        st3.activeRings[sc]? = some [] →
        AllocSlotModePost mode' pSc preq phys1 slots1 physRem slotsRem pPos st1 st3 →
        let pg := st3.groups[pPos]'hpPos
        let pIdx := Pure.ctz32Pure pg.availMask
        let parentReq := Pure.sizeClassStride pSc - 4
        let st3u := { st3 with
          usageByClass := st3.usageByClass.set sc
            (st3.usageByClass.getD sc 0#64 + BitVec.ofNat 64 cnt) }
        let pg' : Pure.GroupDesc := { pg with
          availMask := Pure.popLowestBit32 pg.availMask
          slots := pg.slots.set pIdx (.nestedGroup st3u.nextGroupId parentReq 0) }
        let childG := Pure.mkNestedChildGroup st3u pg pIdx 0 m sc (cnt - 1) parentReq
        AllocSlotModePost mode sc req physAvail slotsAvail physRem slotsRem st3u.groups.length st0
          (Pure.insertNestedGroupState st3u pPos pg' sc childG)



public theorem u64ArrayAt_focus_update (base : BitVec 64) (xs : List (BitVec 64))
    {i : Nat} (hi : i < xs.length) :
    ∃ F : X86.SepProp,
      u64ArrayAt base xs = (X86.ptsToU64 (base + BitVec.ofNat 64 (8 * i)) .full (xs[i]'hi) ∗ F) ∧
      ∀ v : BitVec 64,
        (X86.ptsToU64 (base + BitVec.ofNat 64 (8 * i)) .full v ∗ F) =
          u64ArrayAt base (xs.set i v) := by
  unfold u64ArrayAt
  have hzi : i < xs.zipIdx.length := by simpa using hi
  refine ⟨sepList (fun (p : BitVec 64 × Nat) =>
      X86.ptsToU64 (base + BitVec.ofNat 64 (8 * p.2)) .full p.1)
      (xs.zipIdx.take i ++ xs.zipIdx.drop (i + 1)), ?_, fun v => ?_⟩
  · have h := sepList_extract (fun (p : BitVec 64 × Nat) =>
      X86.ptsToU64 (base + BitVec.ofNat 64 (8 * p.2)) .full p.1) xs.zipIdx i hzi
    simpa [List.getElem_zipIdx] using h
  · have hEq : (xs.set i v).zipIdx = xs.zipIdx.set i (v, i) := by
      apply List.ext_getElem (by simp)
      intro k hk1 _
      by_cases hki : k = i
      · subst hki; simp [List.getElem_zipIdx]
      · simp [List.getElem_zipIdx, List.getElem_set_ne (Ne.symm hki)]
    rw [hEq, ← sepList_set _ xs.zipIdx i hzi (v, i)]

public theorem allocCtx_focus_usage (ctxAddr : BitVec 64) (st : Pure.MallocngState)
    {sc : Nat} (hInv : Pure.MallocngStateInv st) (hsc : sc < 48) :
    let oldUsage := st.usageByClass.getD sc 0#64
    ∃ F : X86.SepProp,
      AllocCtx ctxAddr st =
        (X86.ptsTo (ctxAddr + 464#64 + BitVec.ofNat 64 (8 * sc)) .full (AsmCore.leBytes64 oldUsage) ∗ F) ∧
      ∀ v : BitVec 64,
        (X86.ptsTo (ctxAddr + 464#64 + BitVec.ofNat 64 (8 * sc)) .full (AsmCore.leBytes64 v) ∗ F) =
          AllocCtx ctxAddr { st with usageByClass := st.usageByClass.set sc v } := by
  intro oldUsage
  have hULen : st.usageByClass.length = 48 := hInv.2.2.2.2.1
  have hscU : sc < st.usageByClass.length := by omega
  have hGetEq : st.usageByClass[sc]'hscU = oldUsage := by
    dsimp only [oldUsage]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hscU, Option.getD_some]
  obtain ⟨Fu, hUOld, hUNew⟩ := u64ArrayAt_focus_update
    (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_USAGE_BY_CLASS) st.usageByClass hscU
  have h464 : ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_USAGE_BY_CLASS = ctxAddr + 464#64 := rfl
  rw [h464, hGetEq] at hUOld
  rw [h464] at hUNew
  unfold AllocCtx
  refine ⟨X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SECRET) .full st.secret ∗
      X86.ptsToU32 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_INIT_DONE) .full (BitVec.ofNat 32 st.initDone) ∗
      X86.ptsToU32 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_MMAP_COUNTER) .full (BitVec.ofNat 32 st.mmapCounter) ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_FREE_META_HEAD) .full (freeMetaHead st) ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META) .full st.availMeta ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_COUNT) .full (BitVec.ofNat 64 st.availMetaCount) ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREAS) .full (BitVec.ofNat 64 st.availMetaAreas) ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_ALLOC_SHIFT) .full (BitVec.ofNat 64 st.metaAllocShift) ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_HEAD) .full st.metaAreaHead ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_TAIL) .full st.metaAreaTail ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREA_BRK) .full st.availMetaAreaBrk ∗
      u64ArrayAt (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_ACTIVE)
        ((List.range Pure.NUM_SIZE_CLASSES).map (activeRingHead st)) ∗
      Fu ∗
      X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_UNMAP_SEQ) .full st.unmapSeq ∗
      X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BOUNCES) .full st.bounces ∗
      X86.ptsToU8 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SEQ) .full st.seq ∗
      X86.ptsToUninit (ctxAddr + BitVec.ofNat 64 (Pure.CTX_OFF_SEQ + 1)) 7 ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BRK) .full st.ctxBrk, ?_, fun v => ?_⟩
  · rw [h464, hUOld]; unfold X86.ptsToU64; sep_perm
  · have hHeadEq : ∀ k, activeRingHead { st with usageByClass := st.usageByClass.set sc v } k =
        activeRingHead st k := fun _ => rfl
    have hMapEq : ((List.range Pure.NUM_SIZE_CLASSES).map
        (activeRingHead { st with usageByClass := st.usageByClass.set sc v })) =
        ((List.range Pure.NUM_SIZE_CLASSES).map (activeRingHead st)) := by
      congr 1
    rw [h464, hMapEq, ← hUNew v]; unfold X86.ptsToU64; sep_perm

public theorem allocCtx_focus_mmapCounter (ctxAddr : BitVec 64) (st : Pure.MallocngState) :
    ∃ F : X86.SepProp,
      AllocCtx ctxAddr st =
        (X86.ptsTo (ctxAddr + 12#64) .full (AsmCore.leBytes32 (BitVec.ofNat 32 st.mmapCounter)) ∗ F) ∧
      ∀ n : Nat,
        (X86.ptsTo (ctxAddr + 12#64) .full (AsmCore.leBytes32 (BitVec.ofNat 32 n)) ∗ F) =
          AllocCtx ctxAddr { st with mmapCounter := n } := by
  unfold AllocCtx
  have h12 : ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_MMAP_COUNTER = ctxAddr + 12#64 := rfl
  refine ⟨X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SECRET) .full st.secret ∗
      X86.ptsToU32 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_INIT_DONE) .full (BitVec.ofNat 32 st.initDone) ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_FREE_META_HEAD) .full (freeMetaHead st) ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META) .full st.availMeta ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_COUNT) .full (BitVec.ofNat 64 st.availMetaCount) ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREAS) .full (BitVec.ofNat 64 st.availMetaAreas) ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_ALLOC_SHIFT) .full (BitVec.ofNat 64 st.metaAllocShift) ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_HEAD) .full st.metaAreaHead ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_TAIL) .full st.metaAreaTail ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREA_BRK) .full st.availMetaAreaBrk ∗
      u64ArrayAt (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_ACTIVE)
        ((List.range Pure.NUM_SIZE_CLASSES).map (activeRingHead st)) ∗
      u64ArrayAt (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_USAGE_BY_CLASS) st.usageByClass ∗
      X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_UNMAP_SEQ) .full st.unmapSeq ∗
      X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BOUNCES) .full st.bounces ∗
      X86.ptsToU8 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SEQ) .full st.seq ∗
      X86.ptsToUninit (ctxAddr + BitVec.ofNat 64 (Pure.CTX_OFF_SEQ + 1)) 7 ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BRK) .full st.ctxBrk, ?_, fun n => ?_⟩
  · rw [h12]; unfold X86.ptsToU32; sep_perm
  · rw [h12]; unfold X86.ptsToU32; sep_perm

public theorem updateUsageMmap_preserves {st : Pure.MallocngState}
    (hInv : Pure.MallocngStateInv st) (hVa : X86VaBounds st)
    (n : Nat) (hn : n < 2 ^ 32) (sc : Nat) (v : BitVec 64) :
    let st' : Pure.MallocngState :=
      { st with mmapCounter := n, usageByClass := st.usageByClass.set sc v }
    Pure.MallocngStateInv st' ∧ X86VaBounds st' ∧
    (∀ k, activeRingHead st' k = activeRingHead st k) := by
  intro st'
  rcases hInv with ⟨h1, _h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
    h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32⟩
  refine ⟨⟨h1, hn, h3, h4, by simpa [st'] using h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
    h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32⟩,
    hVa, fun _ => rfl⟩


end VerifiedLibraries.MallocngX86.AllocSlot
