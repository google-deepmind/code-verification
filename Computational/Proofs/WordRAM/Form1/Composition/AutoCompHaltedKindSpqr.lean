/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`SpqrRecvKCOKStmt`, `SpqrQryOK`, `bLen`, `drIe`, `drOO`, `liftDrC` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSpqrRecvKCOK
-- proof-setup: allow-public-import (`spqrSendComp` in exported `spqrSend_kcok_of` signature)
public import Computational.Proofs.E2E.Dsl.SpqrSimSend
import Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter
import Computational.Proofs.E2E.Dsl.SpqrSimChain
import Computational.Proofs.E2E.Dsl.SpqrSimHist
import Computational.Proofs.E2E.Dsl.SpqrSimRecv
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompCompileOpsOn
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindCore
import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindKOK
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKiQueryOkKEOKRo
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Native.DesComb
import Computational.Proofs.WordRAM.Native.DesI
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLay
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.OuterDFSimHooks
import Computational.Proofs.WordRAM.Session.SessLiftSOK

/-!
# Unified SPQR V1 Send & Receive `KCOK` Engine (`AutoCompHaltedKindSpqr`)

Untrusted, proofs only (`0` `sorry`, `std3` axioms).

Consolidates the entire SPQR V1 receive (`spqrRecvKCOK : SpqrRecvKCOKStmt`) and send
(`spqrSend_kcok_of`) `KCOK` proof stacks using `AutoCompHaltedKindKOK` (`PureBnd.ofStatic`,
`PureBnd.foldrB_inv`, `PureBnd.bytesEq_nil`, `KEOK.spqrTabledLay`):

* **§1. Invariants & `layEnc`/`io` algebra:** `spqrVnWorkShpK`, `ChainK`, `ChainJoinK`, `PartsK`,
  `entriesIo`, `dirIo`, `LinkListOK`, `partsKOfSplit`, `spqrStateParts_io_le_join`, and
  list/chain `io` & `layEnc` lemmas shared across both send and receive paths.
* **§2. Query wire-length bounds:** unified serialization bounds for all 6 SPQR tabled ops.
* **§3. Pure list & SPQR helper `PureBnd`s:** `listDropExpr`, `listGetExpr`, `listSetExpr`,
  `spqrEpochIdxExpr`, `linksClearSendPrefixExpr`, `spqrListRevExpr`, `spqrPrevGetExpr`,
  `spqrPrevGcExpr`, `bytesLen 32`, `spqrAssembleMsg`.
* **§4. Shared chain sub-certificates:** `spqrResolveChain_kcok`, `spqrAddEpochOpt_kcok`,
  `nextKey_keok`.
* **§5. Receive stack & `spqrRecvKCOK`:** `keyAdvance_kcok`, `dirKeyFwd_kcok`, `dirKey_kcok`,
  `chainRecvKey_kcok`, `recvPrepState_kcok`, `runRecvChain_kcok`, `greater_kcok`, `v1Body_kcok`,
  and `spqrRecvKCOK`.
* **§6. Send stack & `spqrSend_kcok_of`:** `spqrChainSendKey_kcok`, `spqrRunSendChain_kcok`,
  and `spqrSend_kcok_of`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindSpqr

open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.SignalPqxdh (Setup)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (AtomicPureOp AtomicSort AtomicSpqrKemOp B BV256 BV512 Comp Env Expr
  Ty U8 U32 U64 atomicE2EOps atomicPureOps atomicSig spqrChainT spqrDirT spqrEpochLinkT
  spqrParamsT spqrPrevEntryT spqrStatePartsT spqrVnT)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (castExprTy liftE2ECoinComp liftE2EExpr liftE2EOp)
open Computational.Proofs.E2E.Dsl.SpqrSimChain (clearLinkSendNext clearLinkSendNextExpr
  clearSendPrefixV eval_clearLinkSendNextExpr eval_linksClearSendPrefixExpr eval_listDropExpr
  eval_listGetExpr eval_listSetExpr linksClearSendPrefixExpr listDropExpr listGetExpr listSetExpr
  spqrAddEpochOptComp spqrBraidRecvC spqrBraidSendC spqrChainAddEpochC spqrChainFromVnC
  spqrChainNextKeyC spqrChainSendKeyComp spqrEpochIdxExpr spqrNegotiateInitC
  spqrResolveChainComp)
open Computational.Proofs.E2E.Dsl.SpqrSimHist (spqrChainRecvKeyComp spqrDirKeyComp
  spqrDirKeyFwdComp spqrKeyAdvanceComp spqrKeyAdvanceFuelComp spqrKeyAdvanceStep
  spqrListRevExpr spqrPrevGcExpr spqrPrevGcFuelExpr spqrPrevGetExpr spqrPrevGetFuelExpr)
open Computational.Proofs.E2E.Dsl.SpqrSimRecv (spqrRecvComp spqrRecvGreaterComp
  spqrRecvPrepStateComp spqrRecvV1BodyComp spqrRunRecvChainComp)
open Computational.Proofs.E2E.Dsl.SpqrSimSend (spqrRunSendChainComp spqrSendComp)
open Computational.Proofs.E2E.Dsl.TablesHonest (e2ePureOp)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftTy liftVar)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (ExprOps.mono)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compSz)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW ValFitsW exprFitsW gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat Shp)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindCore (bits_le_of_le_pow
  fits_of_lt64)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindKOK (PureBnd
  KEOK.ofStatic KEOK.ofStatic_true KEOK.spqrTabled KEOK.spqrTabledLay foldr_inv_len)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (e2eOpGuardCap e2eOpSer_bits
  noTblSer_bits sessOpTagBits_len_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (KCOK.bind KCOK.conseq
  KCOK.iter_pure KCOK.ret KEOK.conseq KEOK.spqrParsePreamble KEOK.spqrStateJoin
  KEOK.spqrStateSplit spqrChainT_io_le_layEnc)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKiQueryOkKEOKRo (KEOK.struct
  isStruct isStruct_noOps)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (KindOK lowerKindE_pure
  pureifyExpr pureifyExpr_eval rkPureOpW rkPureOpW_le_1600)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KCOK KCOK.caseOpt
  KCOK.ite KEOK KEOK.pair)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSpqrRecvKCOK (SpqrQryOK
  SpqrRecvKCOKStmt SpqrRecvQry bLen drIe drOO liftDrC spqrAOp spqrAOp_tabled spqrKTag
  spqrRecvAddA spqrRecvBudget spqrRecvConstK spqrRecvCrkA spqrRecvGlueK spqrRecvJoinK
  spqrRecvPrepA spqrRecvResA spqrRecvSlope)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindBij compKindIface
  e2eKeyIndTargetIfaceR e2eKeyIndWireBijR hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsPureE2EOp)
open Computational.Proofs.WordRAM.Native.DesComb (layEnc_opt_none layEnc_opt_some layEnc_prod)
open Computational.Proofs.WordRAM.Native.DesI (layEnc_base layEnc_bool)
open Computational.Proofs.WordRAM.Native.Layout (layEnc layEncList)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl)
open Computational.Proofs.WordRAM.Native.SessLay (sLay sLay_layEnc)
open Computational.Proofs.WordRAM.Native.SessQuerySer (prefixedFlatSer_bits
  regQ_ge13 sessDomTy sessDom_noTbl sessDom_tyFlat sessOpFlat sessOpTagBits)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.WordRAM.Session.OuterDFSimHooks (spqrStatePartsConstShp)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length)

private abbrev AE {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    (Γ : List (Ty (atomicSig ℓ Pt))) (t : Ty (atomicSig ℓ Pt)) :=
  Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t

/-! ## §1. Shared SPQR Invariants & `layEnc`/`io` Algebra -/

private abbrev spqrVnWorkShpK (ℓ : ℕ) (Pt : Type) : Shp (spqrVnT (ℓ := ℓ) (Pt := Pt)) :=
  ((2, 577), ((1, 32), ((1, 32), ((1, 32), (1, 32)))))

private def ChainK (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (ch : (spqrChainT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (spqrChainT (ℓ := ℓ) (Pt := Pt)) (adm_noTbl _ rfl)) ch).length ≤
    6000000

private def ChainJoinK (ℓ : ℕ) (Pt : Type)
    (ch : (spqrChainT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  (spqrChainT (ℓ := ℓ) (Pt := Pt)).io ch ≤ 6250000

private def PartsK (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (p : (spqrStatePartsT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  (∀ b, p.1 = some b → bLen ℓ Pt b ≤ 2 ^ 20) ∧
  Sat (aEnc ℓ Pt) (.opt spqrVnT) (spqrVnWorkShpK ℓ Pt) p.2.1 ∧
  (∀ ch, p.2.2 = some ch → ChainK ℓ Pt ch)

private abbrev entriesIo (ℓ : ℕ) (Pt : Type)
    (es : (Ty.list (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt))).denote) : ℕ :=
  (Ty.list (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt))).io es

private abbrev dirIo (ℓ : ℕ) (Pt : Type)
    (d : (spqrDirT (ℓ := ℓ) (Pt := Pt)).denote) : ℕ :=
  (spqrDirT (ℓ := ℓ) (Pt := Pt)).io d

private def LinkListOK (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (orig lks : List (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  (Ty.list (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt))).io lks ≤
    (Ty.list (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt))).io orig ∧
  ∀ lk ∈ lks, ∀ d, lk.1 = some d → bLen ℓ Pt d.2.1 ≤ 6000000

private theorem io_list_cons {S₀ : _root_.ReductionDsl.Sig} {t : Ty S₀} (x : t.denote)
    (xs : List t.denote) :
    (Ty.list t).io (x :: xs) = t.io x + (Ty.list t).io xs := by
  simp only [Ty.io, List.map_cons, List.sum_cons]; omega

private theorem io_list_nil_le {S₀ : _root_.ReductionDsl.Sig} {t : Ty S₀} :
    ∀ xs : List t.denote, (Ty.list t).io [] ≤ (Ty.list t).io xs
  | [] => le_rfl
  | x :: xs => by have := io_list_nil_le (t := t) xs; rw [io_list_cons]; omega

private theorem io_list_mem_le {S₀ : _root_.ReductionDsl.Sig} {t : Ty S₀} :
    ∀ (l : List t.denote) (a : t.denote), a ∈ l → t.io a ≤ (Ty.list t).io l
  | [], _, h => nomatch h
  | y :: ys, a, h => by
      rw [io_list_cons]
      rcases List.mem_cons.1 h with rfl | hm
      · omega
      · have := io_list_mem_le ys a hm; omega

private theorem list_io_take {S₀ : _root_.ReductionDsl.Sig} {t : Ty S₀} :
    ∀ (l : List t.denote) (n : ℕ), (Ty.list t).io (l.take n) ≤ (Ty.list t).io l
  | [], _ => by simp
  | x :: xs, 0 => by have := io_list_nil_le (t := t) xs; simp only [List.take_zero]; rw [io_list_cons]; omega
  | x :: xs, n + 1 => by
      have := list_io_take xs n
      simp only [List.take_succ_cons]; rw [io_list_cons, io_list_cons]; omega

private theorem list_io_drop {S₀ : _root_.ReductionDsl.Sig} {t : Ty S₀} :
    ∀ (l : List t.denote) (n : ℕ), (Ty.list t).io (l.drop n) ≤ (Ty.list t).io l
  | [], _ => by simp
  | x :: xs, 0 => le_rfl
  | x :: xs, n + 1 => by
      have := list_io_drop xs n
      simp only [List.drop_succ_cons]; rw [io_list_cons]; omega

private theorem list_io_set {S₀ : _root_.ReductionDsl.Sig} {t : Ty S₀} (k : ℕ) (a x : t.denote)
    (hx : t.io x ≤ t.io a + k) :
    ∀ (l : List t.denote) (i : ℕ), l[i]? = some a →
      (Ty.list t).io (l.set i x) ≤ (Ty.list t).io l + k
  | [], _, h => by simp at h
  | y :: ys, 0, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
      simp only [List.set_cons_zero]; rw [io_list_cons, io_list_cons]; omega
  | y :: ys, i + 1, h => by
      simp only [List.getElem?_cons_succ] at h
      have := list_io_set k a x hx ys i h
      simp only [List.set_cons_succ]; rw [io_list_cons, io_list_cons]; omega

private theorem entriesIo_eq_len (ℓ : ℕ) (Pt : Type) :
    ∀ es : List (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt)).denote,
      entriesIo ℓ Pt es = 1 + 3 * es.length
  | [] => rfl
  | x :: xs => by
      have ih := entriesIo_eq_len ℓ Pt xs
      have hx : (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt)).io x = 3 := rfl
      unfold entriesIo at ih ⊢
      rw [io_list_cons, hx, ih, List.length_cons]; omega

private theorem dirIo_eq (ℓ : ℕ) (Pt : Type) (d : (spqrDirT (ℓ := ℓ) (Pt := Pt)).denote) :
    dirIo ℓ Pt d =
      1 + 1 + (1 + ((d.2.1.length + 31) / 32 + 1) +
        (1 + entriesIo ℓ Pt d.2.2.1 + ((d.2.2.2.length + 31) / 32 + 1))) := rfl

private theorem layEnc_list_nil' {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {t : Ty (atomicSig ℓ Pt)} (h : (Ty.list t).NoTbl) :
    (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.list t) h) ([] : List t.denote)).length = 1 := by
  simp only [sLay, layEnc, layEncList, List.length_singleton]

private theorem layEnc_list_cons' {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {t : Ty (atomicSig ℓ Pt)} (h : (Ty.list t).NoTbl) (ht : t.NoTbl)
    (a : t.denote) (l : List t.denote) :
    (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.list t) h) (a :: l)).length =
      1 + (layEnc (aEnc ℓ Pt) (sLay ℓ Pt t ht) a).length +
        (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.list t) h) l).length := by
  have hp : h = ht := Subsingleton.elim _ _; subst hp
  simp only [sLay, layEnc, layEncList, List.length_cons, List.length_append]; omega

private theorem layEnc_opt_some' {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {t : Ty (atomicSig ℓ Pt)} (h : (Ty.opt t).NoTbl) (ht : t.NoTbl) (a : t.denote) :
    (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.opt t) h) (some a)).length =
      1 + (layEnc (aEnc ℓ Pt) (sLay ℓ Pt t ht) a).length := by
  have hp : h = ht := Subsingleton.elim _ _; subst hp
  simp only [sLay, layEnc, List.length_cons]; omega

private theorem layEnc_opt_none' {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {t : Ty (atomicSig ℓ Pt)} (h : (Ty.opt t).NoTbl) :
    (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.opt t) h) (none : Option t.denote)).length = 1 := by
  simp only [sLay, layEnc, List.length_singleton]

private theorem layEnc_prod' {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {t u : Ty (atomicSig ℓ Pt)} (h : (Ty.prod t u).NoTbl) (ht : t.NoTbl) (hu : u.NoTbl)
    (a : t.denote) (b : u.denote) :
    (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.prod t u) h) (a, b)).length =
      (layEnc (aEnc ℓ Pt) (sLay ℓ Pt t ht) a).length +
        (layEnc (aEnc ℓ Pt) (sLay ℓ Pt u hu) b).length := by
  simp only [sLay, layEnc, List.length_append]

private theorem layEnc_base' {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (b : AtomicSort) (hb : (Ty.base (S := atomicSig ℓ Pt) b).NoTbl) (v : (atomicSig ℓ Pt).den b) :
    (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.base b) hb) v).length = (aEnc ℓ Pt b v).length := by
  simp only [sLay, layEnc]

private theorem layEnc_prevEntries_len {ℓ : ℕ} {Pt : Type} [BitCodec Pt] :
    ∀ es : List (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt)).denote,
      (layEnc (aEnc ℓ Pt)
        (sLay ℓ Pt (.list (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt))) (adm_noTbl _ rfl)) es).length =
        1 + 289 * es.length
  | [] => by rw [layEnc_list_nil']; simp
  | (u, k) :: rest => by
      have ih := layEnc_prevEntries_len rest
      have hu : (aEnc ℓ Pt .u32 u).length = 32 := encode_bv_length _
      have hk : (aEnc ℓ Pt .bv256 k).length = 256 := encode_bv_length _
      rw [layEnc_list_cons' _ (adm_noTbl _ rfl), layEnc_prod' _ (adm_noTbl _ rfl) (adm_noTbl _ rfl),
        layEnc_base', layEnc_base', List.length_cons]; omega

private abbrev constDirShp (ℓ : ℕ) (Pt : Type) : Shp (spqrDirT (ℓ := ℓ) (Pt := Pt)) :=
  ((1, 32), ((2, 577), ((2201, ((1, 32), (1, 256))), (1, 316))))

private theorem layEnc_spqrDirOpt_len_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (d? : Option (spqrDirT (ℓ := ℓ) (Pt := Pt)).denote)
    (hs : Sat (aEnc ℓ Pt) (.opt (spqrDirT (ℓ := ℓ) (Pt := Pt))) (constDirShp ℓ Pt) d?) :
    (layEnc (aEnc ℓ Pt)
      (sLay ℓ Pt (.opt (spqrDirT (ℓ := ℓ) (Pt := Pt))) (adm_noTbl _ rfl)) d?).length ≤ 637016 := by
  cases d? with
  | none => rw [layEnc_opt_none']; omega
  | some d =>
      rcases d with ⟨ctr, next, es, tail⟩
      have hc : (aEnc ℓ Pt .u32 ctr).length = 32 := encode_bv_length _
      have hn : (aEnc ℓ Pt (.bytes 32) next).length ≤ 577 := hs.2.1.2
      have hesLen : es.length ≤ 2201 := hs.2.2.1.1
      have hes := layEnc_prevEntries_len (ℓ := ℓ) (Pt := Pt) es
      have ht : (aEnc ℓ Pt (.bytes 35) tail).length ≤ 316 := hs.2.2.2.2
      rw [layEnc_opt_some' _ (adm_noTbl _ rfl), layEnc_prod' _ (adm_noTbl _ rfl) (adm_noTbl _ rfl),
        layEnc_base', layEnc_prod' _ (adm_noTbl _ rfl) (adm_noTbl _ rfl), layEnc_base',
        layEnc_prod' _ (adm_noTbl _ rfl) (adm_noTbl _ rfl), layEnc_base']; omega

private theorem layEnc_spqrLinks_len_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] :
    ∀ lks : List (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).denote,
      (∀ lk ∈ lks, Sat (aEnc ℓ Pt) (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt))
        (constDirShp ℓ Pt, constDirShp ℓ Pt) lk) →
      (layEnc (aEnc ℓ Pt)
        (sLay ℓ Pt (.list (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt))) (adm_noTbl _ rfl)) lks).length ≤
        1 + 1274033 * lks.length
  | [], _ => by rw [layEnc_list_nil']; omega
  | (s?, r?) :: rest, h => by
      have h0 := h (s?, r?) List.mem_cons_self
      have hs := layEnc_spqrDirOpt_len_le s? h0.1
      have hr := layEnc_spqrDirOpt_len_le r? h0.2
      have ih := layEnc_spqrLinks_len_le rest (fun x hx => h x (List.mem_cons_of_mem _ hx))
      rw [layEnc_list_cons' _ (adm_noTbl _ rfl), layEnc_prod' _ (adm_noTbl _ rfl) (adm_noTbl _ rfl),
        List.length_cons]; omega

private theorem chainK_of_constShp {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ch : (spqrChainT (ℓ := ℓ) (Pt := Pt)).denote}
    (h : Sat (aEnc ℓ Pt) spqrChainT spqrStatePartsConstShp.2.2 ch) :
    ChainK ℓ Pt ch := by
  rcases ch with ⟨dir, curEp, lks, nextRoot, sendEp, params?⟩
  have hd : (aEnc ℓ Pt .u32 dir).length = 32 := encode_bv_length _
  have hc : (aEnc ℓ Pt .u64 curEp).length = 64 := encode_bv_length _
  have hlL : lks.length ≤ 4 := h.2.2.1.1
  have hl := layEnc_spqrLinks_len_le lks h.2.2.1.2
  have hnr : (aEnc ℓ Pt (.bytes 32) nextRoot).length ≤ 577 := h.2.2.2.1.2
  have hse : (aEnc ℓ Pt .u64 sendEp).length = 64 := encode_bv_length _
  have hpr : (layEnc (aEnc ℓ Pt)
      (sLay ℓ Pt (.opt (spqrParamsT (ℓ := ℓ) (Pt := Pt))) (adm_noTbl _ rfl)) params?).length ≤ 65 := by
    cases params? with
    | none => rw [layEnc_opt_none']; omega
    | some pr =>
        rcases pr with ⟨p1, p2⟩
        have hp1 : (aEnc ℓ Pt .u32 p1).length = 32 := encode_bv_length _
        have hp2 : (aEnc ℓ Pt .u32 p2).length = 32 := encode_bv_length _
        rw [layEnc_opt_some' _ (adm_noTbl _ rfl), layEnc_prod' _ (adm_noTbl _ rfl) (adm_noTbl _ rfl),
          layEnc_base', layEnc_base']; omega
  unfold ChainK
  rw [layEnc_prod' _ (adm_noTbl _ rfl) (adm_noTbl _ rfl), layEnc_base',
    layEnc_prod' _ (adm_noTbl _ rfl) (adm_noTbl _ rfl), layEnc_base',
    layEnc_prod' _ (adm_noTbl _ rfl) (adm_noTbl _ rfl),
    layEnc_prod' _ (adm_noTbl _ rfl) (adm_noTbl _ rfl), layEnc_base',
    layEnc_prod' _ (adm_noTbl _ rfl) (adm_noTbl _ rfl), layEnc_base']; omega

private theorem partsKOfSplit {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {p : (spqrStatePartsT (ℓ := ℓ) (Pt := Pt)).denote}
    (hp : Sat (aEnc ℓ Pt) spqrStatePartsT spqrStatePartsConstShp p) :
    PartsK ℓ Pt p := by
  refine ⟨fun b hb => ?_, hp.2.1, fun ch hch => ?_⟩
  · have h1 := hp.1; rw [hb] at h1; exact h1.2.trans (by show (576001 : ℕ) ≤ 1048576; omega)
  · have h2 := hp.2.2; rw [hch] at h2; exact chainK_of_constShp h2

private theorem spqrStateParts_io_le_join (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (p : (spqrStatePartsT (ℓ := ℓ) (Pt := Pt)).denote)
    (h1 : ∀ b, p.1 = some b → bLen ℓ Pt b ≤ 2 ^ 20)
    (h2 : Sat (aEnc ℓ Pt) (.opt spqrVnT) (spqrVnWorkShpK ℓ Pt) p.2.1)
    (h3 : ∀ ch, p.2.2 = some ch → ChainJoinK ℓ Pt ch) :
    (spqrStatePartsT (ℓ := ℓ) (Pt := Pt)).io p ≤ 6300000 := by
  rcases p with ⟨v1?, vn?, ch?⟩
  have hv1 : (Ty.opt (B (ℓ := ℓ) (Pt := Pt) 32)).io v1? ≤ 3643 := by
    cases v1? with
    | none => change 1 ≤ 3643; omega
    | some v1 =>
        have hb : 9 * v1.length + 1 ≤ 2 ^ 20 := aEnc_bytes_length ℓ Pt 32 v1 ▸ h1 v1 rfl
        dsimp only [B, Ty.io, AtomicSort.io]; omega
  have hvn : (Ty.opt (spqrVnT (ℓ := ℓ) (Pt := Pt))).io vn? ≤ 20 := by
    cases vn? with
    | none => change 1 ≤ 20; omega
    | some vn =>
        rcases vn with ⟨ak, u1, u2, pr?⟩
        have hak : (ak.length + 31) / 32 ≤ 2 := h2.1.1
        have hpr : (Ty.opt (spqrParamsT (ℓ := ℓ) (Pt := Pt))).io pr? ≤ 4 := by
          cases pr? <;> [change 1 ≤ 4; change 1 + (1 + 1 + 1) ≤ 4] <;> omega
        have hio : (Ty.opt (spqrVnT (ℓ := ℓ) (Pt := Pt))).io (some (ak, (u1, (u2, pr?)))) =
            6 + ((ak.length + 31) / 32 + 1) +
              (Ty.opt (spqrParamsT (ℓ := ℓ) (Pt := Pt))).io pr? := by
          dsimp only [spqrVnT, U32, B, Ty.io]
          have hb : AtomicSort.io ℓ Pt (.bytes 32) ak = (ak.length + 31) / 32 + 1 := rfl
          have h1 : AtomicSort.io ℓ Pt .u32 u1 = 1 := rfl
          have h2 : AtomicSort.io ℓ Pt .u32 u2 = 1 := rfl
          rw [hb, h1, h2]; omega
        omega
  have hch : (Ty.opt (spqrChainT (ℓ := ℓ) (Pt := Pt))).io ch? ≤ 6250001 := by
    cases ch? with
    | none => change 1 ≤ 6250001; omega
    | some ch =>
        have hc : (spqrChainT (ℓ := ℓ) (Pt := Pt)).io ch ≤ 6250000 := h3 ch rfl
        change 1 + (spqrChainT (ℓ := ℓ) (Pt := Pt)).io ch ≤ 6250001; omega
  have htot : (spqrStatePartsT (ℓ := ℓ) (Pt := Pt)).io (v1?, (vn?, ch?)) =
      2 + (Ty.opt (B (ℓ := ℓ) (Pt := Pt) 32)).io v1? +
        (Ty.opt (spqrVnT (ℓ := ℓ) (Pt := Pt))).io vn? +
        (Ty.opt (spqrChainT (ℓ := ℓ) (Pt := Pt))).io ch? := by
    dsimp only [spqrStatePartsT, Ty.io]; omega
  omega

private theorem links_mem_layEnc_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] :
    ∀ (lks : List (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).denote)
      (lk : (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).denote), lk ∈ lks →
      (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)) (adm_noTbl _ rfl)) lk).length ≤
      (layEnc (aEnc ℓ Pt)
        (sLay ℓ Pt (.list (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt))) (adm_noTbl _ rfl)) lks).length
  | [], _, h => by simp at h
  | y :: ys, lk, h => by
      rw [layEnc_list_cons' _ (adm_noTbl _ rfl)]
      rcases List.mem_cons.1 h with rfl | h
      · omega
      · have := links_mem_layEnc_le ys lk h; omega

private theorem chain_links_layEnc_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (ch : (spqrChainT (ℓ := ℓ) (Pt := Pt)).denote) :
    (layEnc (aEnc ℓ Pt)
      (sLay ℓ Pt (.list (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt))) (adm_noTbl _ rfl)) ch.2.2.1).length ≤
      (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (spqrChainT (ℓ := ℓ) (Pt := Pt)) (adm_noTbl _ rfl)) ch).length := by
  rcases ch with ⟨dir, curEp, lks, nextRoot, sendEp, params?⟩
  simp only [spqrChainT, sLay, layEnc, List.length_append]; omega

private theorem link_dir_next_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (lk : (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).denote) (d : (spqrDirT (ℓ := ℓ) (Pt := Pt)).denote)
    (hd : lk.1 = some d ∨ lk.2 = some d) :
    bLen ℓ Pt d.2.1 ≤
      (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)) (adm_noTbl _ rfl)) lk).length ∧
    (aEnc ℓ Pt (.bytes 35) d.2.2.2).length ≤
      (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)) (adm_noTbl _ rfl)) lk).length := by
  rcases lk with ⟨s?, r?⟩
  rw [layEnc_prod' _ (adm_noTbl _ rfl) (adm_noTbl _ rfl)]
  rcases hd with h1 | h2
  · dsimp only at h1; subst h1; rcases d with ⟨ctr, next, es, tail⟩
    rw [layEnc_opt_some' _ (adm_noTbl _ rfl), layEnc_prod' _ (adm_noTbl _ rfl) (adm_noTbl _ rfl),
      layEnc_prod' _ (adm_noTbl _ rfl) (adm_noTbl _ rfl), layEnc_prod' _ (adm_noTbl _ rfl) (adm_noTbl _ rfl),
      layEnc_base' (.bytes 32), layEnc_base' (.bytes 35)]
    dsimp only [bLen]; omega
  · dsimp only at h2; subst h2; rcases d with ⟨ctr, next, es, tail⟩
    rw [layEnc_opt_some' _ (adm_noTbl _ rfl), layEnc_prod' _ (adm_noTbl _ rfl) (adm_noTbl _ rfl),
      layEnc_prod' _ (adm_noTbl _ rfl) (adm_noTbl _ rfl), layEnc_prod' _ (adm_noTbl _ rfl) (adm_noTbl _ rfl),
      layEnc_base' (.bytes 32), layEnc_base' (.bytes 35)]
    dsimp only [bLen]; omega

private theorem chain_link_next_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (ch : (spqrChainT (ℓ := ℓ) (Pt := Pt)).denote) (hch : ChainK ℓ Pt ch)
    (lk : (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).denote) (hmem : lk ∈ ch.2.2.1)
    (d : (spqrDirT (ℓ := ℓ) (Pt := Pt)).denote) (hd : lk.1 = some d ∨ lk.2 = some d) :
    bLen ℓ Pt d.2.1 ≤ 6000000 := by
  have h1 := (link_dir_next_le lk d hd).1
  have h2 := links_mem_layEnc_le ch.2.2.1 lk hmem
  have h3 := chain_links_layEnc_le ch
  unfold ChainK at hch; omega

private theorem chain_link_tail_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (ch : (spqrChainT (ℓ := ℓ) (Pt := Pt)).denote) (hch : ChainK ℓ Pt ch)
    (lk : (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).denote) (hmem : lk ∈ ch.2.2.1)
    (d : (spqrDirT (ℓ := ℓ) (Pt := Pt)).denote) (hd : lk.1 = some d ∨ lk.2 = some d) :
    d.2.2.2.length ≤ 2 ^ 20 := by
  have h1 := (link_dir_next_le lk d hd).2
  have h2 := links_mem_layEnc_le ch.2.2.1 lk hmem
  have h3 := chain_links_layEnc_le ch
  rw [aEnc_bytes_length] at h1
  unfold ChainK at hch
  have h20 : (2 : ℕ) ^ 20 = 1048576 := by norm_num
  omega

private theorem chainK_to_joinK {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (ch : (spqrChainT (ℓ := ℓ) (Pt := Pt)).denote) (hch : ChainK ℓ Pt ch) :
    ChainJoinK ℓ Pt ch := by
  have h0 := spqrChainT_io_le_layEnc (ℓ := ℓ) (Pt := Pt) ch
  unfold ChainK at hch; unfold ChainJoinK; omega

private theorem chain_replace_links_joinK {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (ch : (spqrChainT (ℓ := ℓ) (Pt := Pt)).denote) (hch : ChainK ℓ Pt ch)
    (lks' : List (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).denote)
    (hlks : (Ty.list (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt))).io lks' ≤
      (Ty.list (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt))).io ch.2.2.1 + 30000) :
    ChainJoinK ℓ Pt (ch.1, (ch.2.1, (lks', ch.2.2.2))) := by
  have h0 := spqrChainT_io_le_layEnc (ℓ := ℓ) (Pt := Pt) ch
  unfold ChainK at hch; unfold ChainJoinK
  rcases ch with ⟨a, b, L, c⟩
  dsimp only at hlks h0 ⊢
  let cT : Ty (atomicSig ℓ Pt) := .prod (B 32) (.prod U64 (.opt spqrParamsT))
  change 1 + (U32 (ℓ := ℓ) (Pt := Pt)).io a + (1 + (U64 (ℓ := ℓ) (Pt := Pt)).io b +
    (1 + (Ty.list (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt))).io lks' + cT.io c)) ≤ 6250000
  change 1 + (U32 (ℓ := ℓ) (Pt := Pt)).io a + (1 + (U64 (ℓ := ℓ) (Pt := Pt)).io b +
    (1 + (Ty.list (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt))).io L + cT.io c)) ≤ _ at h0
  omega

private theorem chain_set_recv_joinK {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (ch : (spqrChainT (ℓ := ℓ) (Pt := Pt)).denote) (hch : ChainK ℓ Pt ch) (i : ℕ)
    (lk : (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).denote)
    (hlk : (ch.2.2.1.take 4)[i]? = some lk)
    (d d' : (spqrDirT (ℓ := ℓ) (Pt := Pt)).denote) (hd : lk.2 = some d)
    (hd' : dirIo ℓ Pt d' ≤ dirIo ℓ Pt d + 30000) :
    ChainJoinK ℓ Pt (ch.1, (ch.2.1, ((ch.2.2.1.take 4).set i (lk.1, some d'), ch.2.2.2))) := by
  have hx : (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).io (lk.1, some d') ≤
      (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).io lk + 30000 := by
    rcases lk with ⟨s, r⟩; dsimp only at hd ⊢; subst hd
    change 1 + (Ty.opt (spqrDirT (ℓ := ℓ) (Pt := Pt))).io s + (1 + dirIo ℓ Pt d') ≤
      1 + (Ty.opt (spqrDirT (ℓ := ℓ) (Pt := Pt))).io s + (1 + dirIo ℓ Pt d) + 30000
    omega
  have hset := list_io_set 30000 lk (lk.1, some d') hx (ch.2.2.1.take 4) i hlk
  have htake := list_io_take ch.2.2.1 4
  exact chain_replace_links_joinK ch hch _ (by omega)

private theorem chain_set_send_joinK {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (ch : (spqrChainT (ℓ := ℓ) (Pt := Pt)).denote) (hch : ChainK ℓ Pt ch)
    (lks : List (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).denote)
    (hlks : LinkListOK ℓ Pt ch.2.2.1 lks) (i : ℕ)
    (lk : (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).denote)
    (hlk : (lks.take 4)[i]? = some lk)
    (d : (spqrDirT (ℓ := ℓ) (Pt := Pt)).denote) (hd : lk.1 = some d)
    (ctr' : BitVec 32) (nk : (B (ℓ := ℓ) (Pt := Pt) 32).denote) (hnk : bLen ℓ Pt nk ≤ 1024)
    (sendEp' : BitVec 64) :
    ChainJoinK ℓ Pt
      (ch.1, (ch.2.1,
        ((lks.take 4).set i (some (ctr', (nk, d.2.2)), lk.2),
         (ch.2.2.2.1, (sendEp', ch.2.2.2.2.2))))) := by
  have hnk_len : 9 * nk.length + 1 ≤ 1024 := aEnc_bytes_length ℓ Pt 32 nk ▸ hnk
  have hd' : dirIo ℓ Pt (ctr', (nk, d.2.2)) ≤ dirIo ℓ Pt d + 30000 := by
    rw [dirIo_eq, dirIo_eq]; dsimp only; omega
  have hx : (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).io (some (ctr', (nk, d.2.2)), lk.2) ≤
      (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).io lk + 30000 := by
    rcases lk with ⟨s, r⟩; dsimp only at hd ⊢; subst hd
    change 1 + (1 + dirIo ℓ Pt (ctr', (nk, d.2.2))) + (Ty.opt (spqrDirT (ℓ := ℓ) (Pt := Pt))).io r ≤
      1 + (1 + dirIo ℓ Pt d) + (Ty.opt (spqrDirT (ℓ := ℓ) (Pt := Pt))).io r + 30000
    omega
  have hset := list_io_set 30000 lk _ hx (lks.take 4) i hlk
  have htake := list_io_take lks 4
  have hio_eq : (spqrChainT (ℓ := ℓ) (Pt := Pt)).io
      (ch.1, (ch.2.1, ((lks.take 4).set i (some (ctr', (nk, d.2.2)), lk.2),
        (ch.2.2.2.1, (sendEp', ch.2.2.2.2.2))))) =
      (spqrChainT (ℓ := ℓ) (Pt := Pt)).io
      (ch.1, (ch.2.1, ((lks.take 4).set i (some (ctr', (nk, d.2.2)), lk.2), ch.2.2.2))) := by
    rcases ch with ⟨a, b, L, nr, se, pr⟩; rfl
  unfold ChainJoinK; rw [hio_eq]
  exact chain_replace_links_joinK ch hch _ (by have := hlks.1; omega)

private theorem linkListOK_of_chainK {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (ch : (spqrChainT (ℓ := ℓ) (Pt := Pt)).denote) (hch : ChainK ℓ Pt ch) :
    LinkListOK ℓ Pt ch.2.2.1 ch.2.2.1 :=
  ⟨le_rfl, fun lk hmem d hd => chain_link_next_le ch hch lk hmem d (Or.inl hd)⟩

private theorem linkListOK_drop {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {orig lks : List (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).denote}
    (h : LinkListOK ℓ Pt orig lks) (n : ℕ) :
    LinkListOK ℓ Pt orig (lks.drop n) :=
  ⟨(list_io_drop lks n).trans h.1, fun lk hm => h.2 lk (List.mem_of_mem_drop hm)⟩

private theorem linkListOK_clearSendPrefix {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (orig : List (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).denote) :
    ∀ (n : ℕ) (lks : List (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).denote),
      LinkListOK ℓ Pt orig lks → LinkListOK ℓ Pt orig (clearSendPrefixV (ℓ := ℓ) n lks)
  | 0, _, h => h
  | _ + 1, [], h => h
  | n + 1, lk :: rest, h => by
      have hrest : LinkListOK ℓ Pt orig rest := by
        refine ⟨?_, fun x hx => h.2 x (List.mem_cons_of_mem _ hx)⟩
        have := h.1; rw [io_list_cons] at this; omega
      have ih := linkListOK_clearSendPrefix orig n rest hrest
      have hclr_io : ∀ x : (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).denote,
          (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).io (clearLinkSendNext (ℓ := ℓ) x) ≤
          (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).io x := fun x => by
        rcases x with ⟨s?, r?⟩
        cases s? with
        | none => exact le_rfl
        | some s =>
            change 1 + (1 + dirIo ℓ Pt (s.1, ([], s.2.2))) + (Ty.opt (spqrDirT (ℓ := ℓ) (Pt := Pt))).io r? ≤
              1 + (1 + dirIo ℓ Pt s) + (Ty.opt (spqrDirT (ℓ := ℓ) (Pt := Pt))).io r?
            rw [dirIo_eq, dirIo_eq]; dsimp only
            have : (([] : List (BitVec 8)).length + 31) / 32 + 1 = 1 := rfl
            rw [this]; omega
      have hsub : (Ty.list (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt))).io (clearSendPrefixV (ℓ := ℓ) n rest) ≤
          (Ty.list (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt))).io rest := by
        clear h hrest ih orig
        induction n generalizing rest with
        | zero => exact le_rfl
        | succ m ihm =>
            cases rest with
            | nil => exact le_rfl
            | cons x xs =>
                simp only [clearSendPrefixV]; rw [io_list_cons, io_list_cons]
                have h1 := hclr_io x; have h2 := ihm xs; omega
      refine ⟨?_, ?_⟩
      · simp only [clearSendPrefixV]; rw [io_list_cons]
        have h1 := hclr_io lk; have h2 := h.1; rw [io_list_cons] at h2; omega
      · intro x hx d hd
        simp only [clearSendPrefixV, List.mem_cons] at hx
        rcases hx with rfl | hx
        · rcases lk with ⟨s?, r?⟩
          cases s? with
          | none => simp [clearLinkSendNext] at hd
          | some s =>
              simp only [clearLinkSendNext, Option.map_some, Option.some.injEq] at hd
              subst hd; unfold bLen; rw [aEnc_bytes_length, List.length_nil]; norm_num
        · exact ih.2 x hx d hd

private theorem chain_link_dirIo_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (ch : (spqrChainT (ℓ := ℓ) (Pt := Pt)).denote) (hch : ChainK ℓ Pt ch) (i : ℕ)
    (lk : (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).denote)
    (hlk : (ch.2.2.1.take 4)[i]? = some lk)
    (d : (spqrDirT (ℓ := ℓ) (Pt := Pt)).denote) (hd : lk.2 = some d) :
    dirIo ℓ Pt d ≤ 6000020 := by
  have hmem : lk ∈ ch.2.2.1 := List.mem_of_mem_take (List.mem_of_getElem? hlk)
  have h1 : dirIo ℓ Pt d ≤ (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).io lk := by
    rcases lk with ⟨s?, r?⟩; dsimp only at hd; subst hd
    show dirIo ℓ Pt d ≤ 1 + (Ty.opt _).io s? + (1 + dirIo ℓ Pt d); omega
  have h2 := io_list_mem_le ch.2.2.1 lk hmem
  have h3 : (Ty.list (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt))).io ch.2.2.1 ≤
      (spqrChainT (ℓ := ℓ) (Pt := Pt)).io ch := by
    rcases ch with ⟨a, b, L, c⟩
    show (Ty.list _).io L ≤
      1 + (Ty.base _).io a + (1 + (Ty.base _).io b + (1 + (Ty.list _).io L + (Ty.prod _ _).io c))
    omega
  have h4 := spqrChainT_io_le_layEnc (ℓ := ℓ) (Pt := Pt) ch
  unfold ChainK at hch; omega

private theorem sat_opt_bv256 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (k : BitVec 256) :
    Sat (aEnc ℓ Pt) (.opt BV256) (1, 256) (some k) := by
  have hlen : (aEnc ℓ Pt .bv256 k).length = 256 := encode_bv_length k
  dsimp only [Sat, BV256, atomicSig, AtomicSort.blocks]; rw [hlen]; exact ⟨le_rfl, le_rfl⟩

/-! ## §2. Shared SPQR Query Wire-Length Bounds -/

private theorem spqrTagPre_len_le (o : AtomicSpqrKemOp) :
    ([false, true] ++ sessOpTagBits (.spqr o)).length ≤ 22 := by
  have ht := sessOpTagBits_len_le (.spqr o) rfl
  rw [List.length_append]
  change 2 + (sessOpTagBits (.spqr o)).length ≤ 22
  generalize (sessOpTagBits (.spqr o)).length = tlen at ht ⊢; omega

private theorem spqrFlat_toQ_len {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    (op : AtomicSpqrKemOp) (hflat : sessOpFlat (.spqr op) = true)
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom (spqrKTag S ℓ Pt MP w hWin op)).denote) :
    (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (spqrKTag S ℓ Pt MP w hWin op) x)).length ≤
      22 + (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (sessDomTy ℓ Pt (.spqr op)) (sessDom_noTbl _)) x).length := by
  have hb := congrArg List.length (e2eOpSer_bits MP
    (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) (e2eKeyIndWireBijR S ℓ Pt w (hwPos hWin)) w
    (spqrAOp ℓ MP op) (spqrAOp_tabled S ℓ Pt MP op) rfl x)
  have hpre := spqrTagPre_len_le op
  have hsl := congrArg List.length
    (sLay_layEnc (ℓ := ℓ) (Pt := Pt) (sessDomTy ℓ Pt (.spqr op)) (sessDom_noTbl _) x)
  have hser : ((CompQuerySer.e2eOpSer MP (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) w
      (spqrAOp ℓ MP op) (spqrAOp_tabled S ℓ Pt MP op) rfl).snd.bits x).length =
      ([false, true] ++ sessOpTagBits (.spqr op) ++
        ((sessDomTy ℓ Pt (.spqr op)).bitCodec (sessDom_noTbl _)).encode x).length := by
    cases op <;> first
      | exact absurd hflat (by decide)
      | exact congrArg List.length (prefixedFlatSer_bits (S := atomicSig ℓ Pt) (w := w) regQ_ge13
          ([false, true] ++ sessOpTagBits (.spqr _)) (sessDomTy ℓ Pt (.spqr _))
          (sessDom_tyFlat _ hflat) x)
  refine (le_of_eq hb.symm).trans ((le_of_eq hser).trans ?_)
  rw [List.length_append, hsl]
  exact Nat.add_le_add_right hpre _

private theorem layEnc_vn_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (x : (spqrVnT (ℓ := ℓ) (Pt := Pt)).denote)
    (hx : Sat (aEnc ℓ Pt) (spqrVnT (ℓ := ℓ) (Pt := Pt)) (spqrVnWorkShpK ℓ Pt) x) :
    (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (spqrVnT (ℓ := ℓ) (Pt := Pt)) (adm_noTbl _ rfl)) x).length ≤ 706 := by
  rcases x with ⟨ak, u1, u2, pr?⟩
  have hak : (aEnc ℓ Pt (.bytes 32) ak).length ≤ 577 := hx.1.2
  have hu1 : (aEnc ℓ Pt .u32 u1).length = 32 := encode_bv_length _
  have hu2 : (aEnc ℓ Pt .u32 u2).length = 32 := encode_bv_length _
  have hpr : (layEnc (aEnc ℓ Pt)
      (sLay ℓ Pt (.opt (spqrParamsT (ℓ := ℓ) (Pt := Pt))) (adm_noTbl _ rfl)) pr?).length ≤ 65 := by
    cases pr? with
    | none => rw [layEnc_opt_none']; omega
    | some p =>
        rcases p with ⟨p1, p2⟩
        have h1 : (aEnc ℓ Pt .u32 p1).length = 32 := encode_bv_length _
        have h2 : (aEnc ℓ Pt .u32 p2).length = 32 := encode_bv_length _
        rw [layEnc_opt_some' _ (adm_noTbl _ rfl), layEnc_prod' _ (adm_noTbl _ rfl) (adm_noTbl _ rfl),
          layEnc_base', layEnc_base']; omega
  rw [layEnc_prod' _ (adm_noTbl _ rfl) (adm_noTbl _ rfl), layEnc_base',
    layEnc_prod' _ (adm_noTbl _ rfl) (adm_noTbl _ rfl), layEnc_base',
    layEnc_prod' _ (adm_noTbl _ rfl) (adm_noTbl _ rfl), layEnc_base']; omega

private theorem spqrNegotiateInit_toQ_len_le {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom
      (spqrKTag S ℓ Pt MP w hWin .spqrNegotiateInit)).denote)
    (hx : (aEnc ℓ Pt (.bytes 32) x.2.2).length ≤ 577) :
    (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (spqrKTag S ℓ Pt MP w hWin .spqrNegotiateInit) x)).length ≤ 6100000 := by
  have h := spqrFlat_toQ_len (S := S) (MP := MP) (hWin := hWin) .spqrNegotiateInit rfl x
  rcases x with ⟨v, d, ak⟩; dsimp only at hx
  have hv : (aEnc ℓ Pt .u8 v).length = 8 := encode_bv_length _
  have hd : (aEnc ℓ Pt .u32 d).length = 32 := encode_bv_length _
  have hl : (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (sessDomTy ℓ Pt (.spqr .spqrNegotiateInit))
      (sessDom_noTbl _)) (v, d, ak)).length ≤ 617 := by
    rw [layEnc_prod' _ (adm_noTbl _ rfl) (adm_noTbl _ rfl), layEnc_base',
      layEnc_prod' _ (adm_noTbl _ rfl) (adm_noTbl _ rfl), layEnc_base', layEnc_base']; omega
  omega

private theorem spqrBraidRecv_toQ_len_le {S : Setup} {ℓ w W : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom
      (spqrKTag S ℓ Pt MP w hWin .spqrBraidRecv)).denote)
    (hv1 : bLen ℓ Pt x.1 ≤ 2 ^ 20) (hrem : bLen ℓ Pt x.2.2 ≤ W) :
    (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (spqrKTag S ℓ Pt MP w hWin .spqrBraidRecv) x)).length ≤ W + 2 ^ 21 := by
  have h := spqrFlat_toQ_len (S := S) (MP := MP) (hWin := hWin) .spqrBraidRecv rfl x
  rcases x with ⟨v1, ep, rem⟩; dsimp only [bLen] at hv1 hrem
  have hep : (aEnc ℓ Pt .u64 ep).length = 64 := encode_bv_length _
  have hl : (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (sessDomTy ℓ Pt (.spqr .spqrBraidRecv))
      (sessDom_noTbl _)) (v1, ep, rem)).length ≤ 2 ^ 20 + 64 + W := by
    rw [layEnc_prod' _ (adm_noTbl _ rfl) (adm_noTbl _ rfl), layEnc_base',
      layEnc_prod' _ (adm_noTbl _ rfl) (adm_noTbl _ rfl), layEnc_base', layEnc_base']; omega
  have h20 : (2 : ℕ) ^ 20 = 1048576 := by norm_num
  have h21 : (2 : ℕ) ^ 21 = 2097152 := by norm_num
  omega

private theorem spqrBraidSend_toQ_len_le {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom
      (spqrKTag S ℓ Pt MP w hWin .spqrBraidSend)).denote)
    (hx : bLen ℓ Pt x.1 ≤ 2 ^ 20) :
    (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (spqrKTag S ℓ Pt MP w hWin .spqrBraidSend) x)).length ≤ 1050000 := by
  have h := spqrFlat_toQ_len (S := S) (MP := MP) (hWin := hWin) .spqrBraidSend rfl x
  rcases x with ⟨v1, rc⟩; dsimp only [bLen] at hx
  have hrc : (aEnc ℓ Pt .bv512 rc).length = 512 := encode_bv_length _
  have hl : (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (sessDomTy ℓ Pt (.spqr .spqrBraidSend))
      (sessDom_noTbl _)) (v1, rc)).length ≤ 2 ^ 20 + 512 := by
    rw [layEnc_prod' _ (adm_noTbl _ rfl) (adm_noTbl _ rfl), layEnc_base', layEnc_base']; omega
  have h20 : (2 : ℕ) ^ 20 = 1048576 := by norm_num
  omega

private theorem spqrChainFromVn_toQ_len_le {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom
      (spqrKTag S ℓ Pt MP w hWin .spqrChainFromVn)).denote)
    (hx : Sat (aEnc ℓ Pt) (spqrVnT (ℓ := ℓ) (Pt := Pt)) (spqrVnWorkShpK ℓ Pt) x) :
    (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (spqrKTag S ℓ Pt MP w hWin .spqrChainFromVn) x)).length ≤ 6100000 := by
  have h := spqrFlat_toQ_len (S := S) (MP := MP) (hWin := hWin) .spqrChainFromVn rfl x
  have hv : (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (sessDomTy ℓ Pt (.spqr .spqrChainFromVn))
      (sessDom_noTbl _)) x).length ≤ 706 := layEnc_vn_le x hx
  omega

private theorem spqrChainAddEpoch_toQ_len_le {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom
      (spqrKTag S ℓ Pt MP w hWin .spqrChainAddEpoch)).denote)
    (hx : ChainK ℓ Pt x.1) :
    (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (spqrKTag S ℓ Pt MP w hWin .spqrChainAddEpoch) x)).length ≤ 6100000 := by
  have hb := congrArg List.length (e2eOpSer_bits MP
    (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) (e2eKeyIndWireBijR S ℓ Pt w (hwPos hWin)) w
    (spqrAOp ℓ MP .spqrChainAddEpoch) (spqrAOp_tabled S ℓ Pt MP .spqrChainAddEpoch) rfl x)
  have hnt := congrArg (fun l => ([false, true] ++ sessOpTagBits (.spqr .spqrChainAddEpoch) ++ l).length)
    (noTblSer_bits (S := atomicSig ℓ Pt) (w := w) regQ_ge13
      (sessDomTy ℓ Pt (.spqr .spqrChainAddEpoch)) (sessDom_noTbl _) [] x)
  have hpre := spqrTagPre_len_le .spqrChainAddEpoch
  have hsl := congrArg List.length
    (sLay_layEnc (ℓ := ℓ) (Pt := Pt) (sessDomTy ℓ Pt (.spqr .spqrChainAddEpoch)) (sessDom_noTbl _) x)
  have hq : (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (spqrKTag S ℓ Pt MP w hWin .spqrChainAddEpoch) x)).length ≤
      22 + (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (sessDomTy ℓ Pt (.spqr .spqrChainAddEpoch))
        (sessDom_noTbl _)) x).length := by
    refine (le_of_eq hb.symm).trans ((le_of_eq hnt).trans ?_)
    rw [List.length_append, hsl]
    exact Nat.add_le_add_right hpre _
  clear hb hnt hpre hsl
  rcases x with ⟨c, u, k⟩; dsimp only [ChainK] at hx
  have hu : (aEnc ℓ Pt .u64 u).length = 64 := encode_bv_length _
  have hk : (aEnc ℓ Pt .bv256 k).length = 256 := encode_bv_length _
  have hl : (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (sessDomTy ℓ Pt (.spqr .spqrChainAddEpoch))
      (sessDom_noTbl _)) (c, u, k)).length ≤ 6000320 := by
    rw [layEnc_prod' (t := spqrChainT (ℓ := ℓ) (Pt := Pt)) (u := .prod U64 BV256)
        _ (adm_noTbl _ rfl) (adm_noTbl _ rfl),
      layEnc_prod' (t := U64 (ℓ := ℓ) (Pt := Pt)) (u := BV256 (ℓ := ℓ) (Pt := Pt))
        _ (adm_noTbl _ rfl) (adm_noTbl _ rfl),
      layEnc_base', layEnc_base']; omega
  omega

private theorem spqrChainNextKey_toQ_len_le {S : Setup} {ℓ w L N : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    (hLN : L + 64 ≤ N)
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom
      (spqrKTag S ℓ Pt MP w hWin .spqrChainNextKey)).denote)
    (hx : bLen ℓ Pt x.1 ≤ L) :
    (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (spqrKTag S ℓ Pt MP w hWin .spqrChainNextKey) x)).length ≤ N := by
  have h := spqrFlat_toQ_len (S := S) (MP := MP) (hWin := hWin) .spqrChainNextKey rfl x
  rcases x with ⟨nx, u⟩; dsimp only [bLen] at hx
  have hu : (aEnc ℓ Pt .u32 u).length = 32 := encode_bv_length _
  have hl : (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (sessDomTy ℓ Pt (.spqr .spqrChainNextKey))
      (sessDom_noTbl _)) (nx, u)).length ≤ L + 32 := by
    rw [layEnc_prod' _ (adm_noTbl _ rfl) (adm_noTbl _ rfl), layEnc_base', layEnc_base']; omega
  omega

private theorem chainK_of_optLay {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {N : ℕ} (hN : N ≤ 6000001)
    (y : Option (spqrChainT (ℓ := ℓ) (Pt := Pt)).denote)
    (h : ∀ hn : (Ty.opt (spqrChainT (ℓ := ℓ) (Pt := Pt))).NoTbl,
      (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.opt (spqrChainT (ℓ := ℓ) (Pt := Pt))) hn) y).length ≤ N) :
    ∀ ch, y = some ch → ChainK ℓ Pt ch := by
  rintro ch rfl
  have h1 := h (adm_noTbl _ rfl)
  rw [layEnc_opt_some' _ (adm_noTbl _ rfl)] at h1
  unfold ChainK; omega

private theorem chainK_of_prodOptLay {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {N : ℕ} (hN : N ≤ 6000002)
    (y : Bool × Option (spqrChainT (ℓ := ℓ) (Pt := Pt)).denote)
    (h : ∀ hn : (Ty.prod .bool (.opt (spqrChainT (ℓ := ℓ) (Pt := Pt)))).NoTbl,
      (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.prod .bool (.opt (spqrChainT (ℓ := ℓ) (Pt := Pt)))) hn) y).length ≤ N) :
    ∀ ch, y.2 = some ch → ChainK ℓ Pt ch := by
  rcases y with ⟨b, o⟩; rintro ch rfl
  have h1 := h (adm_noTbl _ rfl)
  rw [layEnc_prod' (t := .bool) _ trivial (adm_noTbl _ rfl), layEnc_opt_some' _ (adm_noTbl _ rfl)] at h1
  have hb : (layEnc (aEnc ℓ Pt) (sLay ℓ Pt .bool trivial) b).length = 1 := by
    simp only [sLay, layEnc, List.length_singleton]
  unfold ChainK; omega

private theorem nk_bLen_of_lay {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (y : Bool × Option ((B (ℓ := ℓ) (Pt := Pt) 32).denote × BitVec 32 × BitVec 256))
    (h : ∀ hn, (layEnc (aEnc ℓ Pt) (sLay ℓ Pt
      (.prod .bool (.opt (.prod (B 32) (.prod U32 BV256)))) hn) y).length ≤ 1024) :
    ∀ o, y.2 = some o → bLen ℓ Pt o.1 ≤ 768 := by
  rcases y with ⟨b, o?⟩; rintro ⟨k, c, v⟩ rfl
  have h1 := h (adm_noTbl _ rfl)
  rw [layEnc_prod' (t := .bool) _ trivial (adm_noTbl _ rfl), layEnc_opt_some' _ (adm_noTbl _ rfl),
    layEnc_prod' _ (adm_noTbl _ rfl) (adm_noTbl _ rfl), layEnc_base' (.bytes 32),
    layEnc_prod' _ (adm_noTbl _ rfl) (adm_noTbl _ rfl), layEnc_base' .u32, layEnc_base' .bv256] at h1
  have hb : (layEnc (aEnc ℓ Pt) (sLay ℓ Pt .bool trivial) b).length = 1 := by
    simp only [sLay, layEnc, List.length_singleton]
  have hc : (aEnc ℓ Pt .u32 c).length = 32 := encode_bv_length _
  have hv : (aEnc ℓ Pt .bv256 v).length = 256 := encode_bv_length _
  dsimp only [bLen]; omega

/-! ## §3. Pure List & SPQR Helper `PureBnd` Certificates -/

section PureHelpers

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}

private theorem foldr_snd_len_le {α β : Type} (f : α → ℕ × List β → ℕ × List β)
    (hf : ∀ x acc, (f x acc).2.length ≤ acc.2.length + 1) (n0 : ℕ) (xs : List α) :
    (xs.foldr f (n0, [])).2.length ≤ xs.length :=
  foldr_inv_len f (n0, []) (fun m acc => acc.2.length ≤ m) le_rfl
    (fun x _ acc h => (hf x acc).trans (Nat.add_le_add_right h 1)) xs

private theorem pureBnd_listGet (hWin : RAMWordWindow w)
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {t : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop} (K : ℕ) (hK : K ≤ 1000000000)
    {idx : Expr (drOO ℓ MP) Γ .nat} {l : Expr (drOO ℓ MP) Γ (.list t)} {Bi Bl : ℕ}
    (hi : PureBnd ℓ w Pt MP (liftE2EExpr idx) P Bi)
    (hl : PureBnd ℓ w Pt MP (liftE2EExpr l) P Bl) :
    PureBnd ℓ w Pt MP (liftE2EExpr (listGetExpr K idx l)) P (Bi + Bl) := by
  have hle : Nat.ble K 1000000000 = true := by simp [Nat.ble_eq, hK]
  refine (PureBnd.letE (hi.pair hl) (Bb := 0) ?_).mono (by omega)
  refine PureBnd.ofStatic hWin _ ?_
  simp [liftE2EExpr, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
    AutoCompHaltedKindKOK.staticPureBound, AutoCompHaltedKindKOK.optAdd,
    AutoCompHaltedKindKOK.optMax, AutoCompHaltedKindKOK.optMul, hle]

private theorem pureBnd_listDrop (hWin : RAMWordWindow w)
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {t : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop} (K : ℕ) (hK : K ≤ 1000000000)
    {n : Expr (drOO ℓ MP) Γ .nat} {l : Expr (drOO ℓ MP) Γ (.list t)} {Bn Bl : ℕ}
    (hn : PureBnd ℓ w Pt MP (liftE2EExpr n) P Bn)
    (hl : PureBnd ℓ w Pt MP (liftE2EExpr l) P Bl) :
    PureBnd ℓ w Pt MP (liftE2EExpr (listDropExpr K n l)) P (Bn + Bl) := by
  have hK' : Fits w K := fits_of_lt64 hWin (by omega)
  have hle : Nat.ble K 1000000000 = true := by simp [Nat.ble_eq, hK]
  unfold listDropExpr; dsimp only [liftE2EExpr]
  refine (PureBnd.letE (hn.pair hl) (Bb := 0) ?_).mono (by omega)
  refine (PureBnd.snd (PureBnd.foldrB_inv K hK' (Bl := 0) (Bz := 0) (Bf := 0)
    (fun _ m (acc : ℕ × List (liftTy (Pt := Pt) t).denote) => acc.2.length ≤ m)
    (PureBnd.ofStatic hWin _ rfl)
    (PureBnd.ofStatic hWin _ (B := 0) (by
      simp [liftE2EExpr, Expr.v0, AutoCompHaltedKindKOK.staticPureBound,
        AutoCompHaltedKindKOK.optAdd, hle]))
    (fun _ _ => le_rfl)
    (fun _ _ m acc _ _ hi => by
      simp only [liftE2EExpr, Expr.v0, Expr.v1, Expr.v2, Expr.v3, liftVar, Expr.eval, Env.get]
      split_ifs
      · simp only [List.length_cons]; omega
      · omega)
    ?hf)).mono (by omega)
  case hf =>
    refine PureBnd.letE (Ba := 0) (Bb := 0) ?_ ?_
    · exact PureBnd.ofStatic hWin _ rfl
    · refine PureBnd.pair (Ba := 0) (Bb := 0) ?_ ?_
      · exact PureBnd.ofStatic hWin _ rfl
      · refine PureBnd.ite (Bc := 0) (Ba := 0) (Bb := 0) ?_ ?_ ?_
        · exact PureBnd.ofStatic hWin _ rfl
        · refine PureBnd.cons (Bx := 0) (Bl := 0) ?_ ?_
            (fun ρ ⟨⟨m, hm, _, hi⟩, _⟩ => fits_of_lt64 hWin (by
              rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨acc, _⟩⟩⟩
              simp only [liftE2EExpr, Expr.v2, liftVar, Expr.eval, Env.get, envTl, envHd] at hi ⊢
              omega))
          · exact PureBnd.ofStatic hWin _ rfl
          · exact PureBnd.ofStatic hWin _ rfl
        · exact PureBnd.ofStatic hWin _ rfl

private theorem pureBnd_listSet (hWin : RAMWordWindow w)
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {t : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop} (K : ℕ) (hK : K ≤ 1000000000)
    {idx : Expr (drOO ℓ MP) Γ .nat} {val : Expr (drOO ℓ MP) Γ t}
    {l : Expr (drOO ℓ MP) Γ (.list t)} {Bi Bv Bl : ℕ}
    (hi : PureBnd ℓ w Pt MP (liftE2EExpr idx) P Bi)
    (hv : PureBnd ℓ w Pt MP (liftE2EExpr val) P Bv)
    (hl : PureBnd ℓ w Pt MP (liftE2EExpr l) P Bl) :
    PureBnd ℓ w Pt MP (liftE2EExpr (listSetExpr K idx val l)) P (Bi + Bv + Bl) := by
  have hK' : Fits w K := fits_of_lt64 hWin (by omega)
  have hle : Nat.ble K 1000000000 = true := by simp [Nat.ble_eq, hK]
  unfold listSetExpr; dsimp only [liftE2EExpr]
  refine (PureBnd.letE (hi.pair (hv.pair hl)) (Bb := 0) ?_).mono (by omega)
  refine (PureBnd.snd (PureBnd.foldrB_inv K hK' (Bl := 0) (Bz := 0) (Bf := 0)
    (fun _ m (acc : ℕ × List (liftTy (Pt := Pt) t).denote) => acc.2.length ≤ m)
    (PureBnd.ofStatic hWin _ rfl)
    (PureBnd.ofStatic hWin _ (B := 0) (by
      simp [liftE2EExpr, Expr.v0, AutoCompHaltedKindKOK.staticPureBound,
        AutoCompHaltedKindKOK.optAdd, hle]))
    (fun _ _ => le_rfl)
    (fun _ _ m acc _ _ hi => by
      simp only [liftE2EExpr, Expr.v0, Expr.v1, Expr.v2, Expr.v3, liftVar, Expr.eval, Env.get,
        List.length_cons]
      omega)
    ?hf)).mono (by omega)
  case hf =>
    refine PureBnd.letE (Ba := 0) (Bb := 0) ?_ ?_
    · exact PureBnd.ofStatic hWin _ rfl
    · refine PureBnd.pair (Ba := 0) (Bb := 0) ?_ ?_
      · exact PureBnd.ofStatic hWin _ rfl
      · refine PureBnd.cons (Bx := 0) (Bl := 0) ?_ ?_
          (fun ρ ⟨⟨m, hm, _, hi⟩, _⟩ => fits_of_lt64 hWin (by
            rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨acc, _⟩⟩⟩
            simp only [liftE2EExpr, Expr.v2, liftVar, Expr.eval, Env.get, envTl, envHd] at hi ⊢
            omega))
        · exact PureBnd.ofStatic hWin _ rfl
        · exact PureBnd.ofStatic hWin _ rfl

private theorem pureBnd_spqrEpochIdx (hWin : RAMWordWindow w)
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    {curEp : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.U64}
    {linksLen : Expr (drOO ℓ MP) Γ .nat}
    {epoch : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.U64} {Bc Bl Be : ℕ}
    (hc : PureBnd ℓ w Pt MP (liftE2EExpr curEp) P Bc)
    (hl : PureBnd ℓ w Pt MP (liftE2EExpr linksLen) P Bl)
    (he : PureBnd ℓ w Pt MP (liftE2EExpr epoch) P Be) :
    PureBnd ℓ w Pt MP (liftE2EExpr (spqrEpochIdxExpr curEp linksLen epoch)) P
      (Bc + Bl + Be + 126400) := by
  refine (PureBnd.letE (hc.pair (hl.pair he)) (PureBnd.ofStatic hWin _ rfl)).mono (by omega)

private theorem pureBnd_linksClearSendPrefix (hWin : RAMWordWindow w)
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    {n : Expr (drOO ℓ MP) Γ .nat}
    {lks : Expr (drOO ℓ MP) Γ (.list CryptoVerification.E2E.Costed.spqrEpochLinkT)} {Bn Bl : ℕ}
    (hn : PureBnd ℓ w Pt MP (liftE2EExpr n) P Bn)
    (hl : PureBnd ℓ w Pt MP (liftE2EExpr lks) P Bl) :
    PureBnd ℓ w Pt MP (liftE2EExpr (linksClearSendPrefixExpr n lks)) P (Bn + Bl + 236800) := by
  have hK' : Fits w 4 := fits_of_lt64 hWin (by norm_num)
  unfold linksClearSendPrefixExpr; dsimp only [liftE2EExpr]
  refine (PureBnd.letE (hn.pair hl) (Bb := 236800) ?_).mono (by omega)
  refine (PureBnd.snd (PureBnd.foldrB_inv 4 hK' (Bl := 0) (Bz := 0) (Bf := 59200)
    (fun _ m (acc : ℕ × List (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).denote) => acc.2.length ≤ m)
    (PureBnd.ofStatic hWin _ rfl) (PureBnd.ofStatic hWin _ rfl)
    (fun _ _ => le_rfl)
    (fun _ _ m acc _ _ hi => by
      simp only [liftE2EExpr, Expr.v0, Expr.v1, Expr.v2, Expr.v3, liftVar, Expr.eval, Env.get,
        List.length_cons]
      omega)
    ?hf)).mono (by omega)
  case hf =>
    refine PureBnd.letE (Ba := 0) (Bb := 59200) ?_ ?_
    · exact PureBnd.ofStatic hWin _ rfl
    · refine PureBnd.pair (Ba := 0) (Bb := 59200) ?_ ?_
      · exact PureBnd.ofStatic hWin _ rfl
      · refine PureBnd.cons (Bx := 59200) (Bl := 0) ?_ ?_
          (fun ρ ⟨⟨m, hm, _, hi⟩, _⟩ => fits_of_lt64 hWin (by
            rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨acc, _⟩⟩⟩
            simp only [liftE2EExpr, Expr.v2, liftVar, Expr.eval, Env.get, envTl, envHd] at hi ⊢
            omega))
        · exact (PureBnd.ofStatic hWin _ rfl).mono (by norm_num)
        · exact PureBnd.ofStatic hWin _ rfl

private theorem pureBnd_spqrListRev (hWin : RAMWordWindow w)
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {t : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop} (K : ℕ) (hK : K ≤ 1000000000)
    {dflt : Expr (drOO ℓ MP) Γ t} {l : Expr (drOO ℓ MP) Γ (.list t)} {Bd Bl : ℕ}
    (hd : PureBnd ℓ w Pt MP (liftE2EExpr dflt) P Bd)
    (hl : PureBnd ℓ w Pt MP (liftE2EExpr l) P Bl) :
    PureBnd ℓ w Pt MP (liftE2EExpr (spqrListRevExpr K dflt l)) P (Bd + Bl) := by
  have hK' : Fits w K := fits_of_lt64 hWin (by omega)
  have hle : Nat.ble K 1000000000 = true := by simp [Nat.ble_eq, hK]
  unfold spqrListRevExpr; dsimp only [liftE2EExpr]
  refine (PureBnd.letE (hd.pair ((PureBnd.nat K hK').take hl)) (Bb := 0) ?_).mono (by omega)
  refine (PureBnd.letE (PureBnd.ofStatic hWin _ rfl) (Bb := 0) ?_).mono (by omega)
  refine (PureBnd.letE (PureBnd.ofStatic hWin _ (B := 0) (by
    simp [liftE2EExpr, Expr.v0, Expr.v1, Expr.v2, AutoCompHaltedKindKOK.staticPureBound,
      AutoCompHaltedKindKOK.optAdd, AutoCompHaltedKindKOK.optMul, hle])) (Bb := 0) ?_).mono (by omega)
  refine (PureBnd.snd (PureBnd.foldrB_inv K hK' (Bl := 0) (Bz := 0) (Bf := 0)
    (fun _ m (acc : ℕ × List (liftTy (Pt := Pt) t).denote) => acc.2.length ≤ m)
    (PureBnd.ofStatic hWin _ rfl) (PureBnd.ofStatic hWin _ rfl)
    (fun _ _ => le_rfl)
    (fun _ _ m acc _ _ hi => by
      simp only [liftE2EExpr, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, liftVar, Expr.eval,
        Env.get, List.length_cons]
      omega)
    ?hf)).mono (by omega)
  case hf =>
    refine PureBnd.letE (Ba := 0) (Bb := 0) ?_ ?_
    · exact PureBnd.ofStatic hWin _ rfl
    · refine PureBnd.pair (Ba := 0) (Bb := 0) ?_ ?_
      · exact PureBnd.ofStatic hWin _ rfl
      · refine PureBnd.cons (Bx := 0) (Bl := 0) ?_ ?_
          (fun ρ ⟨⟨m, hm, _, hi⟩, _⟩ => fits_of_lt64 hWin (by
            rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨acc, _⟩⟩⟩
            simp only [liftE2EExpr, Expr.v2, liftVar, Expr.eval, Env.get, envTl, envHd] at hi ⊢
            omega))
        · exact PureBnd.ofStatic hWin _ rfl
        · exact PureBnd.ofStatic hWin _ rfl

private theorem spqrListRev_length_le {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {t : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)} (K : ℕ)
    (dflt : Expr (drOO ℓ MP) Γ t) (l : Expr (drOO ℓ MP) Γ (.list t))
    (ρ : Env (liftCtx (Pt := Pt) Γ)) :
    ((liftE2EExpr (Pt := Pt) (spqrListRevExpr K dflt l)).eval ρ).length ≤ K := by
  simp only [spqrListRevExpr, liftE2EExpr, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, liftVar,
    Expr.eval, Env.get]
  exact (foldr_snd_len_le _ (fun _ acc => by simp only [List.length_cons]; omega) _ _).trans
    (by simp only [List.length_take]; omega)

private theorem pureBnd_bytesLen32 (hWin : RAMWordWindow w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a : AE Γ (B 32)} {P : Env Γ → Prop} {Ba : ℕ}
    (ha : PureBnd ℓ w Pt MP a P Ba) (hlen : ∀ ρ, P ρ → (a.eval ρ).length ≤ 666666) :
    PureBnd ℓ w Pt MP
      (Expr.op (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (.inl (.inl (.bytesLen 32))) a) P (Ba + 34000000) := by
  refine PureBnd.atomicOp hWin (Bo := 34000000) (.bytesLen 32) a ha
    (fun ρ hP => fits_of_lt64 hWin (lt_of_le_of_lt (hlen ρ hP) (by norm_num)))
    (fun ρ hP => by
      have hl := hlen ρ hP
      have hb := bits_le_of_le_pow (k := 20) (le_trans hl (by norm_num))
      change ((a.eval ρ).length + 31) / 32 + 1 + (_root_.ReductionDsl.bits (a.eval ρ).length / 256 + 1) ≤ 2 ^ 40
      omega)
    (fun ρ hP => by
      have hl := hlen ρ hP
      have hb := bits_le_of_le_pow (k := 20) (le_trans hl (by norm_num))
      refine (rkPureOpW_le_1600 ℓ Pt w _ _).trans ?_
      change 1600 * 8 + 1600 * (((a.eval ρ).length + 31) / 32 + 1 +
        (_root_.ReductionDsl.bits (a.eval ρ).length / 256 + 1)) ≤ 34000000
      omega)

private theorem pureBnd_spqrPrevGet (hWin : RAMWordWindow w)
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    {es : Expr (drOO ℓ MP) Γ (.list CryptoVerification.E2E.Costed.spqrPrevEntryT)}
    {tl : Expr (drOO ℓ MP) Γ (CryptoVerification.E2E.Costed.B 35)}
    {atIdx curCtr maxOoo : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.U32}
    {Be Bt Ba Bc Bm : ℕ}
    (he : PureBnd ℓ w Pt MP (liftE2EExpr es) P Be)
    (ht : PureBnd ℓ w Pt MP (liftE2EExpr tl) P Bt)
    (ha : PureBnd ℓ w Pt MP (liftE2EExpr atIdx) P Ba)
    (hc : PureBnd ℓ w Pt MP (liftE2EExpr curCtr) P Bc)
    (hm : PureBnd ℓ w Pt MP (liftE2EExpr maxOoo) P Bm)
    (htlen : ∀ ρ, P ρ → ((liftE2EExpr tl).eval ρ).length ≤ 2 ^ 20) :
    PureBnd ℓ w Pt MP (liftE2EExpr (spqrPrevGetExpr es tl atIdx curCtr maxOoo)) P
      (Be + Bt + Ba + Bc + Bm + 100000000) := by
  unfold spqrPrevGetExpr spqrPrevGetFuelExpr; dsimp only [liftE2EExpr]
  refine (PureBnd.letE ((he.pair ht).pair (ha.pair (hc.pair hm))) (Bb := 100000000) ?_).mono (by omega)
  refine (PureBnd.ite
    (PureBnd.not (PureBnd.bytesEq_nil hWin 35 (PureBnd.ofStatic hWin _ rfl)
      (fun ρ ⟨hP, heq⟩ => by
        rcases ρ with _ | ⟨x, ρ⟩
        simp only [liftE2EExpr, Expr.v0, liftVar, envTl, envHd, Expr.eval, Env.get] at heq hP ⊢
        rw [heq]; exact htlen ρ hP)))
    (PureBnd.ofStatic hWin _ rfl)
    (PureBnd.ite (PureBnd.ofStatic hWin _ rfl) (PureBnd.ofStatic hWin _ rfl)
      (PureBnd.ite (PureBnd.ofStatic hWin _ rfl) (PureBnd.ofStatic hWin _ rfl)
        (PureBnd.letE (PureBnd.ofStatic hWin _ rfl)
          (PureBnd.caseOpt (PureBnd.ofStatic hWin _ rfl) (PureBnd.ofStatic hWin _ rfl)
            (PureBnd.letE (PureBnd.ofStatic hWin _ rfl)
              (PureBnd.caseOpt
                (pureBnd_listGet hWin 2201 (by norm_num)
                  (PureBnd.ofStatic hWin _ rfl) (PureBnd.ofStatic hWin _ rfl))
                (PureBnd.ofStatic hWin _ rfl)
                (PureBnd.some (((PureBnd.ofStatic hWin _ rfl).take
                  (pureBnd_listSet hWin 2201 (by norm_num)
                    (PureBnd.ofStatic hWin _ rfl) (PureBnd.ofStatic hWin _ rfl)
                    (PureBnd.ofStatic hWin _ rfl))).pair
                  (PureBnd.ofStatic hWin _ rfl)))))))))).mono (by
                    change _ ≤ 100000000; norm_num)

private theorem spqrPrevGet_len_le {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (es : Expr (drOO ℓ MP) Γ (.list CryptoVerification.E2E.Costed.spqrPrevEntryT))
    (tl : Expr (drOO ℓ MP) Γ (CryptoVerification.E2E.Costed.B 35))
    (atIdx curCtr maxOoo : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.U32)
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (res : List (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt)).denote × BitVec 256)
    (hres : (liftE2EExpr (Pt := Pt) (spqrPrevGetExpr es tl atIdx curCtr maxOoo)).eval ρ = some res) :
    res.1.length ≤ 2201 := by
  unfold spqrPrevGetExpr spqrPrevGetFuelExpr at hres
  simp only [liftE2EExpr, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, liftVar,
    Expr.eval, Env.get] at hres
  split_ifs at hres
  all_goals try exact Option.noConfusion hres
  split at hres
  · cases hres
  · split at hres
    · cases hres
    · injection hres with hres'; rw [← hres']; dsimp only
      simp only [List.length_take]
      refine (Nat.min_le_right _ _).trans ?_
      simp only [listSetExpr, liftE2EExpr, Expr.v0, Expr.v1, Expr.v2, Expr.v3, liftVar,
        Expr.eval, Env.get]
      exact (foldr_snd_len_le _ (fun _ acc => by simp only [List.length_cons]; omega) _ _).trans
        (by simp only [List.length_take]; omega)

private theorem pureBnd_spqrPrevGc (hWin : RAMWordWindow w)
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    {es : Expr (drOO ℓ MP) Γ (.list CryptoVerification.E2E.Costed.spqrPrevEntryT)}
    {curKey maxOoo : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.U32}
    {trimSize : Expr (drOO ℓ MP) Γ .nat} {Be Bc Bm Bt : ℕ}
    (he : PureBnd ℓ w Pt MP (liftE2EExpr es) P Be)
    (hc : PureBnd ℓ w Pt MP (liftE2EExpr curKey) P Bc)
    (hm : PureBnd ℓ w Pt MP (liftE2EExpr maxOoo) P Bm)
    (ht : PureBnd ℓ w Pt MP (liftE2EExpr trimSize) P Bt) :
    PureBnd ℓ w Pt MP (liftE2EExpr (spqrPrevGcExpr es curKey maxOoo trimSize)) P
      (Be + Bc + Bm + Bt + 2 ^ 27) := by
  unfold spqrPrevGcExpr spqrPrevGcFuelExpr; dsimp only [liftE2EExpr]
  have hK : Fits w 4201 := fits_of_lt64 hWin (by norm_num)
  refine (PureBnd.letE (((PureBnd.nat 4201 hK).take he).pair (hc.pair (hm.pair ht)))
    (Bb := 2 ^ 27) ?_).mono (by omega)
  refine (PureBnd.letE (PureBnd.ofStatic hWin _ rfl) (Bb := 2 ^ 27) ?_).mono (by omega)
  refine (PureBnd.ite (PureBnd.ofStatic hWin _ rfl) (PureBnd.ofStatic hWin _ rfl)
    (PureBnd.ite (PureBnd.ofStatic hWin _ rfl) (PureBnd.ofStatic hWin _ rfl)
      (PureBnd.letE (PureBnd.ofStatic hWin _ rfl)
        (PureBnd.letE (PureBnd.ofStatic hWin _ rfl)
          (PureBnd.letE
            (PureBnd.foldrB_inv 4201 hK (Bl := 0) (Bz := 0) (Bf := 8000)
              (fun _ m (acc : ℕ × (ℕ × (ℕ → (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt)).denote))) => acc.1 ≤ m)
              (PureBnd.ofStatic hWin _ rfl) (PureBnd.ofStatic hWin _ rfl)
              (fun _ _ => le_rfl)
              (fun _ _ m acc _ _ hi => by
                simp only [liftE2EExpr, Expr.v0, Expr.v1, Expr.v2, Expr.v3, liftVar, Expr.eval, Env.get]
                split_ifs <;> omega)
              ?hf1)
            (PureBnd.some (PureBnd.snd (PureBnd.foldrB_inv 4201 hK (Bl := 0) (Bz := 0) (Bf := 0)
              (fun _ m (acc : ℕ × List (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt)).denote) => acc.2.length ≤ m)
              (PureBnd.ofStatic hWin _ rfl) (PureBnd.ofStatic hWin _ rfl)
              (fun _ _ => le_rfl)
              (fun _ _ m acc _ _ hi => by
                simp only [liftE2EExpr, Expr.v0, Expr.v1, Expr.v2, Expr.v3, liftVar, Expr.eval, Env.get]
                split_ifs
                · simp only [List.length_cons]; omega
                · omega)
              ?hf2)))))))).mono (by norm_num)
  case hf1 =>
    refine PureBnd.ite (Bc := 0) (Ba := 8000) (Bb := 0) ?_ ?_ ?_
    · exact PureBnd.ofStatic hWin _ rfl
    · refine PureBnd.ite (Bc := 8000) (Ba := 0) (Bb := 0) ?_ ?_ ?_
      · exact (PureBnd.ofStatic hWin _ rfl).mono (by norm_num)
      · exact PureBnd.ofStatic hWin _ rfl
      · refine PureBnd.pair (Ba := 0) (Bb := 0) ?_ ?_
        · refine PureBnd.add (Ba := 0) (Bb := 0) ?_ ?_ (fun ρ ⟨m, hm, _, hi⟩ => fits_of_lt64 hWin (by
            rcases ρ with _ | ⟨_, _ | ⟨acc, _⟩⟩
            simp only [liftE2EExpr, Expr.v1, liftVar, Expr.eval, Env.get, envTl, envHd] at hi ⊢
            omega))
          · exact PureBnd.ofStatic hWin _ rfl
          · exact PureBnd.ofStatic hWin _ rfl
        · exact PureBnd.ofStatic hWin _ rfl
    · exact PureBnd.ofStatic hWin _ rfl
  case hf2 =>
    refine PureBnd.letE (Ba := 0) (Bb := 0) ?_ ?_
    · exact PureBnd.ofStatic hWin _ rfl
    · refine PureBnd.pair (Ba := 0) (Bb := 0) ?_ ?_
      · exact PureBnd.ofStatic hWin _ rfl
      · refine PureBnd.ite (Bc := 0) (Ba := 0) (Bb := 0) ?_ ?_ ?_
        · exact PureBnd.ofStatic hWin _ rfl
        · refine PureBnd.cons (Bx := 0) (Bl := 0) ?_ ?_
            (fun ρ ⟨⟨m, hm, _, hi⟩, _⟩ => fits_of_lt64 hWin (by
              rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨acc, _⟩⟩⟩
              simp only [liftE2EExpr, Expr.v2, liftVar, Expr.eval, Env.get, envTl, envHd] at hi ⊢
              omega))
          · exact PureBnd.ofStatic hWin _ rfl
          · exact PureBnd.ofStatic hWin _ rfl
        · exact PureBnd.ofStatic hWin _ rfl

private theorem spqrPrevGc_io_le {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (es : Expr (drOO ℓ MP) Γ (.list CryptoVerification.E2E.Costed.spqrPrevEntryT))
    (curKey maxOoo : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.U32)
    (trimSize : Expr (drOO ℓ MP) Γ .nat)
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (l : List (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt)).denote)
    (hl : (liftE2EExpr (Pt := Pt) (spqrPrevGcExpr es curKey maxOoo trimSize)).eval ρ = some l) :
    entriesIo ℓ Pt l ≤ entriesIo ℓ Pt ((liftE2EExpr es).eval ρ) := by
  have hlen : l.length ≤ ((liftE2EExpr es).eval ρ).length := by
    simp only [spqrPrevGcExpr, spqrPrevGcFuelExpr, liftE2EExpr, Expr.v0, Expr.v1, Expr.v2,
      Expr.v3, Expr.v4, liftVar, Expr.eval, Env.get] at hl
    split_ifs at hl <;> try exact Option.noConfusion hl
    · injection hl with hl'; rw [← hl']; simp only [List.length_take]; omega
    · injection hl with hl'; rw [← hl']
      exact (foldr_snd_len_le _ (fun _ acc => by
        split_ifs
        · simp only [List.length_cons]; omega
        · dsimp only; omega) _ _).trans
        (by simp only [List.length_take]; omega)
  rw [entriesIo_eq_len, entriesIo_eq_len]; omega

private theorem pureBnd_spqrAssembleMsg (hWin : RAMWordWindow w)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    {a : AE Γ (.prod U64 (.prod U32 (B 64)))} {P : Env Γ → Prop} {Ba : ℕ}
    (ha : PureBnd ℓ w Pt MP a P Ba)
    (hsfx : ∀ ρ, P ρ → (aEnc ℓ Pt (.bytes 64) (a.eval ρ).2.2).length ≤ 2 ^ 20) :
    PureBnd ℓ w Pt MP
      (Expr.op (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (.inl (.inl .spqrAssembleMsg)) a) P (Ba + 6000000) := by
  have hout : ∀ x : (Ty.prod U64 (.prod U32 (B (ℓ := ℓ) (Pt := Pt) 64))).denote,
      ((atomicPureOps ℓ Pt).eval .spqrAssembleMsg x).length ≤ 96 :=
    fun _ => List.length_take_le (32 * 3) _
  refine PureBnd.atomicOp hWin (Bo := 6000000) .spqrAssembleMsg a ha
    (fun ρ _ => fits_of_lt64 hWin (by
      rw [aEnc_bytes_length]; have := hout (a.eval ρ); omega))
    (fun ρ hP => by
      have hs := hsfx ρ hP; rw [aEnc_bytes_length] at hs
      have ho := hout (a.eval ρ)
      have h20 : (2 : ℕ) ^ 20 = 1048576 := by norm_num
      change 1 + 1 + (1 + 1 + (((a.eval ρ).2.2.length + 31) / 32 + 1)) +
        ((((atomicPureOps ℓ Pt).eval .spqrAssembleMsg (a.eval ρ)).length + 31) / 32 + 1) ≤ 2 ^ 40
      omega)
    (fun ρ hP => by
      have hs := hsfx ρ hP; rw [aEnc_bytes_length] at hs
      have ho := hout (a.eval ρ)
      have h20 : (2 : ℕ) ^ 20 = 1048576 := by norm_num
      refine (rkPureOpW_le_1600 ℓ Pt w _ _).trans ?_
      change 1600 * 6 + 1600 * (1 + 1 + (1 + 1 + (((a.eval ρ).2.2.length + 31) / 32 + 1)) +
        ((((atomicPureOps ℓ Pt).eval .spqrAssembleMsg (a.eval ρ)).length + 31) / 32 + 1)) ≤ 6000000
      omega)

private theorem keok_some_pure {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    {ea : AE Γ a} (hpa : ExprOps IsPureE2EOp ea) {Qa : Env Γ → a.denote → Prop} {Ba : ℕ}
    (ha : KEOK S ℓ w cap MP hWin qc Q_dom P ea Qa Ba) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (.some ea) (fun ρ y => ∀ v, y = some v → Qa ρ v) Ba := by
  unfold KEOK at ha ⊢
  rw [lowerKindE_pure S ℓ MP w (hwPos hWin) ea hpa] at ha
  rw [lowerKindE_pure S ℓ MP w (hwPos hWin) (.some ea) hpa]
  refine KindOK.ret _ _ _ (fun ρ hP hρ => ha.sok.fits ρ hP hρ)
    (fun ρ hP hρ v hv => by
      change some ((pureifyExpr ea hpa).eval ρ) = some v at hv
      injection hv with hv'; subst hv'
      exact ha.sok.post ρ hP hρ _ (by simp [wireEval, gsupp]))
    (fun ρ hP hρ => ha.sok.dyn ρ hP hρ)

end PureHelpers

/-! ## §4. Shared Chain Sub-Certificates -/

private theorem liftDrC_kcok {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {t : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop} {c : Comp (drOO ℓ MP) (drIe ℓ) Γ t}
    {Q : Env (liftCtx (Pt := Pt) Γ) → (liftTy (Pt := Pt) t).denote → Prop} {B : ℕ}
    (h : KCOK S ℓ w cap MP hWin qc Q_dom P (liftDrC S ℓ MP c) Q B) :
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (liftE2ECoinComp (_root_.ReductionDsl.e2eKeyIndTargetIface S ℓ Pt) rfl c) Q B :=
  h

section SharedChain

variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
  {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w)
  {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}

private theorem spqrResolveChain_kcok (hℓ : ℓ < 10 ^ 6)
    (hcap : cap ≤ 2 ^ 30) {BqFromVn : ℕ}
    (hQry : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainFromVn 6100000 BqFromVn)
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (vn? : Expr (drOO ℓ MP) Γ (.opt CryptoVerification.E2E.Costed.spqrVnT))
    (ch? : Expr (drOO ℓ MP) Γ (.opt CryptoVerification.E2E.Costed.spqrChainT))
    {Bvn Bch : ℕ}
    (hvn : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr vn?)
      (fun _ v => Sat (aEnc ℓ Pt) (.opt spqrVnT) (spqrVnWorkShpK ℓ Pt) v) Bvn)
    (hch : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr ch?)
      (fun _ c => ∀ ch, c = some ch → ChainK ℓ Pt ch) Bch) :
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (liftDrC S ℓ MP (spqrResolveChainComp (drIe ℓ) vn? ch?))
      (fun _ c => ∀ ch, c = some ch → ChainK ℓ Pt ch) (Bvn + Bch + BqFromVn) := by
  unfold spqrResolveChainComp spqrChainFromVnC liftDrC; simp only [liftE2ECoinComp]
  refine KCOK.conseq (B := Bch + (Bvn + (0 + BqFromVn))) ?_
    (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)
  refine KCOK.caseOpt hch ?_ (KCOK.conseq (B := 0)
    (KCOK.ret (KEOK.struct _ rfl fun ρ h ch hch' => by rcases ρ with _ | ⟨c, _⟩; exact h.2 ch hch'))
    (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega))
  refine KCOK.caseOpt (KEOK.conseq hvn (fun _ h _ => h.1) (fun _ _ _ _ h => h) le_rfl)
    (KCOK.conseq (B := 0) (KCOK.ret (KEOK.struct _ rfl fun _ _ _ h => nomatch h))
      (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)) ?_
  refine KCOK.ret (KEOK.spqrTabledLay hWin hℓ hcap .spqrChainFromVn hQry _
    (Qa := fun _ v => Sat (aEnc ℓ Pt) spqrVnT (spqrVnWorkShpK ℓ Pt) v)
    (KEOK.struct _ rfl fun ρ h => by rcases ρ with _ | ⟨_, _⟩; exact h.2)
    (fun _ x _ hx => spqrChainFromVn_toQ_len_le x hx)
    (fun _ _ y _ _ hly _ => chainK_of_optLay (N := 2048) (by norm_num) y hly))

private theorem spqrAddEpochOpt_kcok (hℓ : ℓ < 10 ^ 6)
    (hcap : cap ≤ 2 ^ 30) {BqAdd : ℕ}
    (hQry : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainAddEpoch 6100000 BqAdd)
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (ch : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.spqrChainT)
    (epSec? : Expr (drOO ℓ MP) Γ (.opt (.prod CryptoVerification.E2E.Costed.U64 CryptoVerification.E2E.Costed.BV256)))
    {Bch Bep : ℕ}
    (hch : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr ch) (fun _ c => ChainK ℓ Pt c) Bch)
    (hep : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr epSec?) (fun _ _ => True) Bep) :
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (liftDrC S ℓ MP (spqrAddEpochOptComp (drIe ℓ) ch epSec?))
      (fun _ c => ∀ ch', c = some ch' → ChainK ℓ Pt ch') (Bch + Bep + BqAdd) := by
  unfold spqrAddEpochOptComp spqrChainAddEpochC liftDrC; simp only [liftE2ECoinComp]
  refine KCOK.conseq (B := (Bch + Bep) + (0 + ((0 + BqAdd) + 0))) ?_
    (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)
  refine KCOK.bind (KCOK.ret (KEOK.conseq (KEOK.pair hch hep)
    (fun _ h _ => h) (fun _ _ _ _ h => h.1) le_rfl)) ?_
  refine KCOK.caseOpt (Qe := fun _ _ => True) (KEOK.struct _ rfl fun _ _ => trivial)
    (KCOK.conseq (B := 0)
      (KCOK.ret (KEOK.struct _ rfl fun ρ h ch' hch' => by
        rcases ρ with _ | ⟨⟨c, _⟩, _⟩; exact (Option.some.inj hch') ▸ h.1.2))
      (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)) ?_
  dsimp only [liftE2EExpr]
  refine KCOK.bind (KCOK.ret (KEOK.spqrTabledLay hWin hℓ hcap .spqrChainAddEpoch hQry _
    (Qa := fun _ x => ChainK ℓ Pt x.1)
    (KEOK.struct _ rfl fun ρ h => by rcases ρ with _ | ⟨_, _ | ⟨⟨c, _⟩, _⟩⟩; exact h.1.2)
    (fun _ x _ hx => spqrChainAddEpoch_toQ_len_le x hx)
    (fun _ _ y _ _ hly _ => chainK_of_prodOptLay (N := 6000000) (by norm_num) y hly))) ?_
  exact KCOK.ret (KEOK.struct _ rfl fun ρ h ch' hch' => by
    rcases ρ with _ | ⟨y, _⟩; exact h.2 ch' hch')

private theorem nextKey_keok (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30)
    {L N Bq : ℕ} (hLN : L + 64 ≤ N)
    (hQry : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainNextKey N Bq)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (a : AE Γ (.prod (B 32) U32)) {Ba : ℕ}
    (ha : KEOK S ℓ w cap MP hWin qc Q_dom P a (fun _ x => bLen ℓ Pt x.1 ≤ L) Ba) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (.op (spqrAOp ℓ MP .spqrChainNextKey) a)
      (fun _ y => ∀ o, y.2 = some o → bLen ℓ Pt o.1 ≤ 768) (Ba + Bq) :=
  KEOK.spqrTabledLay hWin hℓ hcap .spqrChainNextKey hQry a ha
    (fun _ x _ hx => spqrChainNextKey_toQ_len_le hLN x hx)
    (fun _ _ y _ _ hly _ => nk_bLen_of_lay y hly)

end SharedChain

/-! ## §5. Receive Chain & Main (`spqrRecvKCOK`) -/

section SpqrRecv

variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
  {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w)
  {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}

private theorem keyAdvance_kcok (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30)
    {BqNk : ℕ} (hNk : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainNextKey 1024 BqNk)
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (ctr0 : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.U32)
    (next0 : Expr (drOO ℓ MP) Γ (CryptoVerification.E2E.Costed.B 32))
    (entries0 : Expr (drOO ℓ MP) Γ (.list CryptoVerification.E2E.Costed.spqrPrevEntryT))
    (atIdx maxOoo : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.U32)
    (E : Env (liftCtx (Pt := Pt) Γ) → ℕ) {Bc Bn Be Ba Bm : ℕ}
    (hc : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr ctr0) (fun _ _ => True) Bc)
    (hn : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr next0)
      (fun _ x => bLen ℓ Pt x ≤ 6000000) Bn)
    (he : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr entries0)
      (fun ρ es => entriesIo ℓ Pt es ≤ E ρ) Be)
    (ha : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr atIdx) (fun _ _ => True) Ba)
    (hm : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr maxOoo) (fun _ _ => True) Bm) :
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (liftDrC S ℓ MP (spqrKeyAdvanceComp (drIe ℓ) ctr0 next0 entries0 atIdx maxOoo))
      (fun ρ r => ∀ x, r = some x →
        bLen ℓ Pt x.2.1 ≤ 6000000 ∧ entriesIo ℓ Pt x.2.2 ≤ E ρ + 20000)
      (Bc + Bn + Be + Ba + Bm + 25000 * BqNk + 2 ^ 30) := by
  unfold spqrKeyAdvanceComp spqrKeyAdvanceFuelComp spqrKeyAdvanceStep spqrChainNextKeyC liftDrC
  simp only [liftE2ECoinComp]
  refine KCOK.conseq
    (B := (Bc + Bn + (Be + (Ba + Bm))) + (200000 + (0 + (35000000 + ((0 + 25000 * (0 + ((0 + BqNk) + 40000))) + 100000)))))
    ?_ (fun _ h _ => h) (fun _ _ _ _ h => h) (by norm_num; omega)
  refine KCOK.bind (KCOK.ret (KEOK.conseq
    (KEOK.pair (KEOK.pair hc hn) (KEOK.pair he (KEOK.pair ha hm)))
    (fun _ h _ => h) (fun ρ y _ _ h => (⟨h.1.2, h.2.1⟩ : bLen ℓ Pt y.1.2 ≤ 6000000 ∧ entriesIo ℓ Pt y.2.1 ≤ E ρ))
    le_rfl)) ?_
  refine KCOK.bind (Qa := fun _ _ => True)
    (KCOK.ret (KEOK.ofStatic_true hWin _ rfl (by norm_num))) ?_
  refine KCOK.ite (Qb := fun _ _ => True)
    (KEOK.ofStatic_true hWin _ rfl le_rfl) ?_
    (KCOK.conseq (B := 0) (KCOK.ret (KEOK.struct _ rfl fun ρ h x hx => by
      rcases ρ with _ | ⟨_, _ | ⟨s, ρ⟩⟩
      injection hx with hx'; subst hx'
      exact ⟨h.1.1.2.1, le_trans h.1.1.2.2 (Nat.le_add_right _ _)⟩))
      (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega))
  have hguard : PureBnd ℓ w Pt MP
      (liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
        (Γ := .prod .nat .nat :: .prod (.prod CryptoVerification.E2E.Costed.U32 (CryptoVerification.E2E.Costed.B 32))
          (.prod (.list CryptoVerification.E2E.Costed.spqrPrevEntryT)
            (.prod CryptoVerification.E2E.Costed.U32 CryptoVerification.E2E.Costed.U32)) :: Γ)
        (.and (.eqN (e2ePureOp (.bytesLen 32) (.snd (.fst .v1))) (.nat 32))
          (.not (e2ePureOp .u32Lt (.pair
            (e2ePureOp .u32Sub (.pair (e2ePureOp (.u32Lit 0xffffffff#32) .unit) (.snd (.snd (.snd .v1)))))
            (e2ePureOp .u32Sub (.pair (.fst (.snd (.snd .v1))) (e2ePureOp (.u32Lit 1#32) .unit))))))))
      (fun ρ => ((P (envTl (envTl ρ)) ∧ bLen ℓ Pt (envHd (envTl ρ)).1.2 ≤ 6000000 ∧
          entriesIo ℓ Pt (envHd (envTl ρ)).2.1 ≤ E (envTl (envTl ρ))) ∧ True) ∧ True)
      35000000 := by
    refine (((pureBnd_bytesLen32 hWin (PureBnd.ofStatic hWin _ rfl) fun ρ h => by
      rcases ρ with _ | ⟨_, _ | ⟨s, ρ⟩⟩
      have hb : 9 * s.1.2.length + 1 ≤ 6000000 := aEnc_bytes_length ℓ Pt 32 s.1.2 ▸ h.1.1.2.1
      change s.1.2.length ≤ 666666; omega).eqN (PureBnd.ofStatic hWin _ rfl)).and
      (PureBnd.ofStatic hWin _ rfl)).mono (by norm_num)
  refine KCOK.ite
    (Qb := fun (ρ : Env (liftCtx (Pt := Pt) (.prod .nat .nat ::
      .prod (.prod CryptoVerification.E2E.Costed.U32 (CryptoVerification.E2E.Costed.B 32))
        (.prod (.list CryptoVerification.E2E.Costed.spqrPrevEntryT)
          (.prod CryptoVerification.E2E.Costed.U32 CryptoVerification.E2E.Costed.U32)) :: Γ))) b =>
      b = true → bLen ℓ Pt (envHd (envTl ρ)).1.2 ≤ 768)
    (hguard.toKEOK_post fun ρ _ htrue => by
      rcases ρ with _ | ⟨_, _ | ⟨s, ρ⟩⟩
      simp only [liftE2EExpr, Expr.v1, Expr.eval, Bool.and_eq_true] at htrue
      have hlen : s.1.2.length = 32 := of_decide_eq_true htrue.1
      simp only [envHd, envTl]; unfold bLen; rw [aEnc_bytes_length, hlen]; norm_num)
    ?_
    (KCOK.conseq (B := 0) (KCOK.ret (KEOK.struct _ rfl fun _ _ _ h => nomatch h))
      (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega))
  refine KCOK.bind
    (KCOK.iter_pure 25000 (Be := 0) (Bb := 0 + ((0 + BqNk) + 40000))
      (by exact ⟨trivial, trivial, trivial, trivial⟩)
      (fun _ j (acc : ℕ × List (BitVec 32 × BitVec 256) × List (BitVec 8) × BitVec 32) =>
        acc.2.1.length ≤ j ∧ bLen ℓ Pt acc.2.2.1 ≤ 768)
      (fits_of_lt64 hWin (by norm_num))
      ((PureBnd.ofStatic hWin _ rfl).toKEOK_post fun ρ h => by
        rcases ρ with _ | ⟨_, _ | ⟨s, ρ⟩⟩
        exact ⟨Nat.zero_le _, h.2 rfl⟩)
      (fun j hj => by
        refine KCOK.ite (Qb := fun _ _ => True) (KEOK.ofStatic_true hWin _ rfl le_rfl) ?_
          (KCOK.conseq (B := 0) (KCOK.ret (KEOK.struct _ rfl fun ρ h => by
            rcases ρ with _ | ⟨acc, _⟩; exact ⟨Nat.le_succ_of_le h.1.2.1, h.1.2.2⟩))
            (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega))
        dsimp only [liftE2EExpr]
        refine KCOK.bind
          (Qa := fun _ (y : Bool × Option (List (BitVec 8) × BitVec 32 × BitVec 256)) =>
            ∀ x, y.2 = some x → bLen ℓ Pt x.1 ≤ 768)
          (KCOK.ret (nextKey_keok hWin hℓ hcap (L := 768) (N := 1024) (by norm_num)
            hNk _ (KEOK.struct (B := 0) _ rfl fun ρ h => by rcases ρ with _ | ⟨acc, _⟩; exact h.1.2.2))) ?_
        refine KCOK.conseq (B := 0 + 40000) (KCOK.caseOpt
          (a := .prod (B (ℓ := ℓ) (Pt := Pt) 32)
            (.prod (U32 (ℓ := ℓ) (Pt := Pt)) (BV256 (ℓ := ℓ) (Pt := Pt))))
          (Qe := fun _ o => ∀ (x : List (BitVec 8) × BitVec 32 × BitVec 256),
            o = some x → bLen ℓ Pt x.1 ≤ 768) ?hcoE ?hcoN ?hcoS)
          (fun _ h _ => h) (fun _ _ _ _ h => h) le_rfl
        case hcoE => exact KEOK.struct (B := 0) _ rfl fun ρ h => by rcases ρ with _ | ⟨y, _⟩; exact h.2
        case hcoN =>
          exact KCOK.conseq (B := 0) (KCOK.ret (KEOK.struct _ rfl fun ρ h => by
            rcases ρ with _ | ⟨_, _ | ⟨acc, _⟩⟩; exact ⟨Nat.le_succ_of_le h.1.1.1.2.1, h.1.1.1.2.2⟩))
            (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)
        case hcoS =>
          refine KCOK.ret (PureBnd.toKEOK_post ?hstepPb fun ρ h => by
            rcases ρ with _ | ⟨o, _ | ⟨y, _ | ⟨acc, _⟩⟩⟩
            have hlen : acc.2.1.length ≤ j := h.1.1.1.2.1
            have ho : bLen ℓ Pt o.1 ≤ 768 := h.2 o rfl
            simp only [liftE2EExpr, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, liftVar, Expr.eval, Env.get]
            refine ⟨?_, ho⟩
            split_ifs
            · simp only [List.length_cons]; omega
            · omega)
          case hstepPb =>
            refine (PureBnd.letE (Ba := 0) (Bb := 40000) ?_ ?_).mono (by norm_num)
            · exact PureBnd.ofStatic hWin _ rfl
            · refine PureBnd.pair (Ba := 0) (Bb := 40000) ?_ ?_
              · exact PureBnd.ofStatic hWin _ rfl
              · refine PureBnd.pair (Ba := 40000) (Bb := 0) ?_ ?_
                · refine PureBnd.ite (Bc := 40000) (Ba := 0) (Bb := 0) ?_ ?_ ?_
                  · exact (PureBnd.ofStatic hWin _ rfl).mono (by norm_num)
                  · refine PureBnd.cons (Bx := 0) (Bl := 0) ?_ ?_ (fun ρ h => by
                      rcases ρ with _ | ⟨_, _ | ⟨o, _ | ⟨_, _ | ⟨acc, _⟩⟩⟩⟩
                      have : acc.2.1.length ≤ j := h.1.1.1.1.2.1
                      exact fits_of_lt64 hWin (by change acc.2.1.length + 1 < 2 ^ 64; omega))
                    · exact PureBnd.ofStatic hWin _ rfl
                    · exact PureBnd.ofStatic hWin _ rfl
                  · exact PureBnd.ofStatic hWin _ rfl
                · exact PureBnd.ofStatic hWin _ rfl)) ?_
  refine KCOK.ret (PureBnd.toKEOK_post ?hfin ?hfinPost)
  case hfinPost =>
    intro ρ h x hx
    rcases ρ with _ | ⟨acc, _ | ⟨a0, _ | ⟨s, ρ⟩⟩⟩
    injection hx with hx'; subst hx'
    refine ⟨h.2.2.trans (by norm_num), ?_⟩
    have hrev := spqrListRev_length_le (MP := MP)
      (Γ := .prod .nat (.prod (.list CryptoVerification.E2E.Costed.spqrPrevEntryT)
        (.prod (CryptoVerification.E2E.Costed.B 32) CryptoVerification.E2E.Costed.U32)) ::
        .prod .nat .nat ::
        .prod (.prod CryptoVerification.E2E.Costed.U32 (CryptoVerification.E2E.Costed.B 32))
          (.prod (.list CryptoVerification.E2E.Costed.spqrPrevEntryT)
            (.prod CryptoVerification.E2E.Costed.U32 CryptoVerification.E2E.Costed.U32)) :: Γ)
      2000
      (.pair (e2ePureOp (.u32Lit 0#32) .unit) (e2ePureOp (.bv256Lit 0#256) .unit))
      (.fst (.snd .v0)) (.cons acc (.cons a0 (.cons s ρ)))
    set revL := (liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
      (decT := MP.sp.decT) (encT := MP.sp.encT)
      (Γ := .prod .nat (.prod (.list CryptoVerification.E2E.Costed.spqrPrevEntryT)
        (.prod (CryptoVerification.E2E.Costed.B 32) CryptoVerification.E2E.Costed.U32)) ::
        .prod .nat .nat ::
        .prod (.prod CryptoVerification.E2E.Costed.U32 (CryptoVerification.E2E.Costed.B 32))
          (.prod (.list CryptoVerification.E2E.Costed.spqrPrevEntryT)
            (.prod CryptoVerification.E2E.Costed.U32 CryptoVerification.E2E.Costed.U32)) :: Γ)
      (spqrListRevExpr 2000
        (.pair (e2ePureOp (.u32Lit 0#32) .unit) (e2ePureOp (.bv256Lit 0#256) .unit))
        (.fst (.snd .v0)))).eval (.cons acc (.cons a0 (.cons s ρ)))
    change entriesIo ℓ Pt ((s.2.1 ++ revL).take 4201) ≤ E ρ + 20000
    have hlen : ((s.2.1 ++ revL).take 4201).length ≤ s.2.1.length + 2000 := by
      simp only [List.length_take, List.length_append]; omega
    have hio0 : entriesIo ℓ Pt s.2.1 ≤ E ρ := h.1.1.1.1.2.2
    rw [entriesIo_eq_len] at hio0 ⊢; omega
  case hfin =>
    dsimp only [liftE2EExpr]
    refine (PureBnd.some (PureBnd.pair (Ba := 0) (Bb := 100000) (PureBnd.ofStatic hWin _ rfl)
      (PureBnd.pair (Ba := 0) (Bb := 100000) (PureBnd.ofStatic hWin _ rfl)
        (PureBnd.appendL 4201 (Ba := 0) (Bb := 100000) (fits_of_lt64 hWin (by norm_num))
          (PureBnd.ofStatic hWin _ rfl)
          ((pureBnd_spqrListRev hWin 2000 (by norm_num) (Bd := 40000) (Bl := 0)
            ((PureBnd.ofStatic hWin _ rfl).mono (by norm_num)) (PureBnd.ofStatic hWin _ rfl)).mono (by norm_num)))))).mono (by norm_num)

private theorem dirKeyFwd_kcok (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30)
    {BqNk BqNkF : ℕ}
    (hNk : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainNextKey 1024 BqNk)
    (hNkF : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainNextKey 6100000 BqNkF)
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (ctr0 : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.U32)
    (next0 : Expr (drOO ℓ MP) Γ (CryptoVerification.E2E.Costed.B 32))
    (entriesInit : Expr (drOO ℓ MP) Γ (.list CryptoVerification.E2E.Costed.spqrPrevEntryT))
    (atIdx maxOoo : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.U32)
    (trimSize : Expr (drOO ℓ MP) Γ .nat)
    (E : Env (liftCtx (Pt := Pt) Γ) → ℕ) {Bc Bn Be Ba Bm Bt : ℕ}
    (hc : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr ctr0) (fun _ _ => True) Bc)
    (hn : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr next0)
      (fun _ x => bLen ℓ Pt x ≤ 6000000) Bn)
    (he : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr entriesInit)
      (fun ρ es => entriesIo ℓ Pt es ≤ E ρ) Be)
    (ha : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr atIdx) (fun _ _ => True) Ba)
    (hm : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr maxOoo) (fun _ _ => True) Bm)
    (ht : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr trimSize) (fun _ _ => True) Bt) :
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (liftDrC S ℓ MP (spqrDirKeyFwdComp (drIe ℓ) ctr0 next0 entriesInit atIdx maxOoo trimSize))
      (fun ρ r => ∀ x, r = some x →
        dirIo ℓ Pt x.1 ≤ E ρ + 25000 ∧ Sat (aEnc ℓ Pt) (.opt BV256) (1, 256) (some x.2))
      (Bc + Bn + Be + Ba + Bm + Bt + 25000 * BqNk + BqNkF + 2 ^ 31) := by
  unfold spqrDirKeyFwdComp spqrChainNextKeyC liftDrC; simp only [liftE2ECoinComp]
  refine KCOK.conseq
    (B := (Bc + Bn + (Be + (Ba + (Bm + Bt)))) +
      ((0 + 0 + 0 + 0 + 0 + 25000 * BqNk + 2 ^ 30) +
        (0 + ((0 + 0 + 0 + 0 + 2 ^ 27) + ((0 + BqNkF) + (0 + 100000))))))
    ?_ (fun _ h _ => h) (fun _ _ _ _ h => h) (by norm_num; omega)
  refine KCOK.bind (KCOK.ret (KEOK.conseq
    (KEOK.pair (KEOK.pair hc hn) (KEOK.pair he (KEOK.pair ha (KEOK.pair hm ht))))
    (fun _ h _ => h) (fun ρ y _ _ h => (⟨h.1.2, h.2.1⟩ : bLen ℓ Pt y.1.2 ≤ 6000000 ∧ entriesIo ℓ Pt y.2.1 ≤ E ρ))
    le_rfl)) ?_
  refine KCOK.bind (keyAdvance_kcok hWin hℓ hcap hNk
    (.fst (.fst .v0)) (.snd (.fst .v0)) (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))
    (.fst (.snd (.snd (.snd .v0)))) (fun ρ => E (envTl ρ))
    (KEOK.struct _ rfl fun _ _ => trivial)
    (KEOK.struct _ rfl fun ρ h => by rcases ρ with _ | ⟨x, ρ⟩; exact h.2.1)
    (KEOK.struct _ rfl fun ρ h => by rcases ρ with _ | ⟨x, ρ⟩; exact h.2.2)
    (KEOK.struct _ rfl fun _ _ => trivial)
    (KEOK.struct _ rfl fun _ _ => trivial)) ?_
  refine KCOK.caseOpt
    (Qe := fun ρ o => ∀ (x : BitVec 32 × List (BitVec 8) × List (BitVec 32 × BitVec 256)),
      o = some x → bLen ℓ Pt x.2.1 ≤ 6000000 ∧ entriesIo ℓ Pt x.2.2 ≤ E (envTl (envTl ρ)) + 20000)
    (KEOK.struct _ rfl fun ρ h => by rcases ρ with _ | ⟨x, ρ⟩; exact h.2)
    (KCOK.conseq (B := 0) (KCOK.ret (KEOK.struct _ rfl fun _ _ _ h => nomatch h))
      (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)) ?_
  refine KCOK.caseOpt
    (Qe := fun ρ o => ∀ (l : List (BitVec 32 × BitVec 256)),
      o = some l → entriesIo ℓ Pt l ≤ E (envTl (envTl (envTl ρ))) + 20000)
    ?hgc
    (KCOK.conseq (B := 0) (KCOK.ret (KEOK.struct _ rfl fun _ _ _ h => nomatch h))
      (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)) ?_
  case hgc =>
    refine PureBnd.toKEOK_post ?hpb fun ρ h l hl =>
      (spqrPrevGc_io_le (.snd (.snd .v0)) (.fst .v0) (.fst (.snd (.snd (.snd .v2))))
        (.snd (.snd (.snd (.snd .v2)))) ρ l hl).trans (by
        rcases ρ with _ | ⟨ka, _ | ⟨_, _ | ⟨_, ρ⟩⟩⟩; exact (h.2 ka rfl).2)
    case hpb =>
      refine pureBnd_spqrPrevGc hWin (Be := 0) (Bc := 0) (Bm := 0) (Bt := 0) ?_ ?_ ?_ ?_
      · exact PureBnd.ofStatic hWin _ rfl
      · exact PureBnd.ofStatic hWin _ rfl
      · exact PureBnd.ofStatic hWin _ rfl
      · exact PureBnd.ofStatic hWin _ rfl
  refine KCOK.bind (KCOK.ret (nextKey_keok hWin hℓ hcap (L := 6000000) (N := 6100000) (by norm_num)
    hNkF _ (KEOK.struct _ rfl fun ρ h => by rcases ρ with _ | ⟨_, _ | ⟨ka, _⟩⟩; exact (h.1.2 ka rfl).1))) ?_
  refine KCOK.caseOpt
    (Qe := fun _ o => ∀ (x : List (BitVec 8) × BitVec 32 × BitVec 256), o = some x → bLen ℓ Pt x.1 ≤ 768)
    (KEOK.struct _ rfl fun ρ h => by rcases ρ with _ | ⟨y, _⟩; exact h.2)
    (KCOK.conseq (B := 0) (KCOK.ret (KEOK.struct _ rfl fun _ _ _ h => nomatch h))
      (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)) ?_
  exact KCOK.ret (((PureBnd.ofStatic hWin _ rfl).mono (by norm_num : _ ≤ 100000)).toKEOK_post
    fun ρ h x hx => by
      rcases ρ with _ | ⟨o, _ | ⟨_, _ | ⟨l, _ | ⟨_, _ | ⟨_, _ | ⟨_, ρ⟩⟩⟩⟩⟩⟩
      injection hx with hx'; subst hx'
      refine ⟨?_, sat_opt_bv256 o.2.2⟩
      have ho : 9 * o.1.length + 1 ≤ 768 := aEnc_bytes_length ℓ Pt 32 o.1 ▸ h.2 o rfl
      have hl : entriesIo ℓ Pt l ≤ E ρ + 20000 := h.1.1.2 l rfl
      rw [dirIo_eq]
      change 1 + 1 + (1 + ((o.1.length + 31) / 32 + 1) +
        (1 + entriesIo ℓ Pt l + ((0 + 31) / 32 + 1))) ≤ E ρ + 25000
      omega)

private theorem dirKey_kcok (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30)
    {BqNk BqNkF : ℕ}
    (hNk : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainNextKey 1024 BqNk)
    (hNkF : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainNextKey 6100000 BqNkF)
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (recvDir : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.spqrDirT)
    (atIdx maxJump maxOoo : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.U32)
    (trimSize : Expr (drOO ℓ MP) Γ .nat)
    (D : Env (liftCtx (Pt := Pt) Γ) → ℕ) {Bd Ba Bj Bm Bt : ℕ}
    (hd : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr recvDir)
      (fun ρ d => bLen ℓ Pt d.2.1 ≤ 6000000 ∧ dirIo ℓ Pt d ≤ D ρ ∧ d.2.2.2.length ≤ 2 ^ 20) Bd)
    (ha : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr atIdx) (fun _ _ => True) Ba)
    (hj : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr maxJump) (fun _ _ => True) Bj)
    (hm : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr maxOoo) (fun _ _ => True) Bm)
    (ht : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr trimSize) (fun _ _ => True) Bt) :
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (liftDrC S ℓ MP (spqrDirKeyComp (drIe ℓ) recvDir atIdx maxJump maxOoo trimSize))
      (fun ρ r => ∀ x, r = some x →
        dirIo ℓ Pt x.1 ≤ D ρ + 30000 ∧ Sat (aEnc ℓ Pt) (.opt BV256) (1, 256) (some x.2))
      (Bd + Ba + Bj + Bm + Bt + 25000 * BqNk + BqNkF + 2 ^ 32) := by
  unfold spqrDirKeyComp liftDrC; simp only [liftE2ECoinComp]
  refine KCOK.conseq
    (B := (Bd + (Ba + (Bj + (Bm + Bt)))) +
      (16000 + max ((0 + 0 + 0 + 0 + 0 + 100000000) + 100000)
        (16000 + (32000 + (32000 + (0 + 0 + 32000 + 0 + 0 + 0 + 25000 * BqNk + BqNkF + 2 ^ 31))))))
    ?_ (fun _ h _ => h) (fun _ _ _ _ h => h) (by norm_num; omega)
  refine KCOK.bind (KCOK.ret (KEOK.conseq
    (KEOK.pair hd (KEOK.pair ha (KEOK.pair hj (KEOK.pair hm ht))))
    (fun _ h _ => h)
    (fun ρ y _ _ h => (⟨h.1.1, h.1.2.1, h.1.2.2⟩ :
      bLen ℓ Pt y.1.2.1 ≤ 6000000 ∧ dirIo ℓ Pt y.1 ≤ D ρ ∧ y.1.2.2.2.length ≤ 2 ^ 20))
    le_rfl)) ?_
  refine KCOK.ite (Qb := fun _ _ => True)
    (KEOK.ofStatic_true hWin _ rfl (by norm_num))
    (KCOK.conseq (B := (0 + 0 + 0 + 0 + 0 + 100000000) + 100000) ?hPrev
      (fun _ h _ => h) (fun _ _ _ _ h => h) (le_max_left _ _))
    (KCOK.conseq (B := 16000 + (32000 + (32000 + (0 + 0 + 32000 + 0 + 0 + 0 + 25000 * BqNk + BqNkF + 2 ^ 31))))
      ?hFwd (fun _ h _ => h) (fun _ _ _ _ h => h) (le_max_right _ _))
  case hPrev =>
    refine KCOK.caseOpt
      (Qe := fun _ o => ∀ (res : List (BitVec 32 × BitVec 256) × BitVec 256), o = some res → res.1.length ≤ 2201)
      ?hpg
      (KCOK.conseq (B := 0) (KCOK.ret (KEOK.struct _ rfl fun _ _ _ h => nomatch h))
        (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega))
      (KCOK.ret (((PureBnd.ofStatic hWin _ rfl).mono (by norm_num : _ ≤ 100000)).toKEOK_post
        fun ρ h x hx => by
          rcases ρ with _ | ⟨res, _ | ⟨y, ρ⟩⟩
          injection hx with hx'; subst hx'
          refine ⟨?_, sat_opt_bv256 res.2⟩
          have hres : res.1.length ≤ 2201 := h.2 res rfl
          have hdio : dirIo ℓ Pt y.1 ≤ D ρ := h.1.1.2.2.1
          simp only [liftE2EExpr, Expr.v0, Expr.v1, liftVar, Expr.eval, Env.get, envTl]
          rw [dirIo_eq] at hdio ⊢
          have h1 := entriesIo_eq_len ℓ Pt res.1
          have hnil : (([] : List (BitVec 8)).length + 31) / 32 + 1 = 1 := rfl
          change 1 + 1 + (1 + ((y.1.2.1.length + 31) / 32 + 1) +
            (1 + entriesIo ℓ Pt res.1 + ((([] : List (BitVec 8)).length + 31) / 32 + 1))) ≤ D ρ + 30000
          rw [hnil]; omega))
    case hpg =>
      refine PureBnd.toKEOK_post ?hpgPb (fun ρ _ res hres =>
        spqrPrevGet_len_le (.fst (.snd (.snd (.fst .v0)))) (.snd (.snd (.snd (.fst .v0))))
          (.fst (.snd .v0)) (.fst (.fst .v0)) (.fst (.snd (.snd (.snd .v0)))) ρ res hres)
      case hpgPb =>
        refine pureBnd_spqrPrevGet hWin (Be := 0) (Bt := 0) (Ba := 0) (Bc := 0) (Bm := 0)
          ?_ ?_ ?_ ?_ ?_ (fun ρ h => by rcases ρ with _ | ⟨x, ρ⟩; exact h.1.2.2.2)
        · exact PureBnd.ofStatic hWin _ rfl
        · exact PureBnd.ofStatic hWin _ rfl
        · exact PureBnd.ofStatic hWin _ rfl
        · exact PureBnd.ofStatic hWin _ rfl
        · exact PureBnd.ofStatic hWin _ rfl
  case hFwd =>
    refine KCOK.ite (Qb := fun _ _ => True) (KEOK.ofStatic_true hWin _ rfl (by norm_num))
      (KCOK.conseq (B := 0) (KCOK.ret (KEOK.struct _ rfl fun _ _ _ h => nomatch h))
        (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)) ?_
    refine KCOK.ite (Qb := fun _ _ => True) (KEOK.ofStatic_true hWin _ rfl (by norm_num))
      (KCOK.conseq (B := 0) (KCOK.ret (KEOK.struct _ rfl fun _ _ _ h => nomatch h))
        (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)) ?_
    refine KCOK.ite (Qb := fun _ _ => True) (KEOK.ofStatic_true hWin _ rfl (by norm_num))
      (KCOK.conseq (B := 0) (KCOK.ret (KEOK.struct _ rfl fun _ _ _ h => nomatch h))
        (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)) ?_
    refine KCOK.conseq (dirKeyFwd_kcok hWin hℓ hcap hNk hNkF
      (.fst (.fst .v0)) (.fst (.snd (.fst .v0)))
      (.ite (e2ePureOp .u32Lt (.pair (e2ePureOp .u32Add (.pair (.fst (.fst .v0)) (.fst (.snd (.snd (.snd .v0))))))
        (.fst (.snd .v0)))) .nil (.fst (.snd (.snd (.fst .v0)))))
      (.fst (.snd .v0)) (.fst (.snd (.snd (.snd .v0)))) (.snd (.snd (.snd (.snd .v0))))
      (fun ρ => D (envTl ρ))
      (KEOK.struct (B := 0) _ rfl fun _ _ => trivial)
      (KEOK.struct (B := 0) _ rfl fun ρ h => by rcases ρ with _ | ⟨y, _⟩; exact h.1.1.1.1.2.1)
      (((PureBnd.ofStatic hWin _ rfl).mono (by norm_num : _ ≤ 32000)).toKEOK_post fun ρ h => by
        rcases ρ with _ | ⟨y, ρ⟩
        have hdio : dirIo ℓ Pt y.1 ≤ D ρ := h.1.1.1.1.2.2.1
        rw [dirIo_eq] at hdio
        simp only [liftE2EExpr, Expr.v0, liftVar, Expr.eval, Env.get, envTl]
        split_ifs
        · rw [entriesIo_eq_len]; simp only [List.length_nil]; omega
        · omega)
      (KEOK.struct (B := 0) _ rfl fun _ _ => trivial)
      (KEOK.struct (B := 0) _ rfl fun _ _ => trivial)
      (KEOK.struct (B := 0) _ rfl fun _ _ => trivial))
      (fun _ h _ => h) (fun ρ r _ _ h x hx => ⟨by have := (h x hx).1; omega, (h x hx).2⟩) le_rfl

private theorem chainRecvKey_kcok (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30)
    {BqNk BqNkF : ℕ}
    (hNk : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainNextKey 1024 BqNk)
    (hNkF : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainNextKey 6100000 BqNkF)
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (ch : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.spqrChainT)
    (epoch : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.U64)
    (index : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.U32) {Bch Bep Bi : ℕ}
    (hch : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr ch) (fun _ c => ChainK ℓ Pt c) Bch)
    (hep : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr epoch) (fun _ _ => True) Bep)
    (hi : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr index) (fun _ _ => True) Bi) :
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (liftDrC S ℓ MP (spqrChainRecvKeyComp (drIe ℓ) ch epoch index))
      (fun _ r => ∀ p, r = some p →
        ChainJoinK ℓ Pt p.1 ∧ Sat (aEnc ℓ Pt) (.opt BV256) (1, 256) p.2)
      (Bch + Bep + Bi + 25000 * BqNk + BqNkF + 2 ^ 33) := by
  unfold spqrChainRecvKeyComp liftDrC; simp only [liftE2ECoinComp]
  refine KCOK.conseq
    (B := (Bch + (Bep + Bi)) + (40000 + ((0 + 0 + 0 + 126400) +
      ((0 + 0) + (0 + (0 + (200000 + ((0 + 0 + 0 + 0 + 0 + 25000 * BqNk + BqNkF + 2 ^ 32) +
        (0 + (0 + 0 + 0))))))))))
    ?_ (fun _ h _ => h) (fun _ _ _ _ h => h) (by norm_num; omega)
  refine KCOK.bind (KCOK.ret (KEOK.conseq (KEOK.pair hch (KEOK.pair hep hi))
    (fun _ h _ => h) (fun _ y _ _ h => h.1) le_rfl)) ?_
  refine KCOK.ite (Qb := fun _ _ => True) (KEOK.ofStatic_true hWin _ rfl (by norm_num))
    (KCOK.conseq (B := 0) (KCOK.ret (KEOK.struct _ rfl fun ρ h p hp => by
      rcases ρ with _ | ⟨⟨c, _⟩, _⟩; injection hp with hp'; subst hp'
      exact ⟨chainK_to_joinK c h.1.2, trivial⟩))
      (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)) ?_
  refine KCOK.caseOpt (Qe := fun _ _ => True) ?hepIdx
    (KCOK.conseq (B := 0) (KCOK.ret (KEOK.struct _ rfl fun _ _ _ h => nomatch h))
      (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)) ?_
  case hepIdx =>
    refine PureBnd.toKEOK_post ?hepPb (fun _ _ => trivial)
    case hepPb =>
      refine pureBnd_spqrEpochIdx hWin (Bc := 0) (Bl := 0) (Be := 0) ?_ ?_ ?_
      · exact PureBnd.ofStatic hWin _ rfl
      · exact PureBnd.ofStatic hWin _ rfl
      · exact PureBnd.ofStatic hWin _ rfl
  refine KCOK.caseOpt
    (Qe := fun (ρ : Env (liftCtx (Pt := Pt) (.nat ::
      .prod CryptoVerification.E2E.Costed.spqrChainT
        (.prod CryptoVerification.E2E.Costed.U64 CryptoVerification.E2E.Costed.U32) :: Γ))) o =>
      o = ((envHd (envTl ρ)).1.2.2.1.take 4)[envHd ρ]?)
    ?hlg
    (KCOK.conseq (B := 0) (KCOK.ret (KEOK.struct _ rfl fun _ _ _ h => nomatch h))
      (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)) ?_
  case hlg =>
    refine PureBnd.toKEOK_post ?hlgPb (fun ρ _ => by
      rcases ρ with _ | ⟨idx, _ | ⟨⟨c, _⟩, _⟩⟩
      change _ = (c.2.2.1.take 4)[idx]?
      have h4 : (c.2.2.1.take 4).length ≤ 4 := List.length_take_le 4 _
      have he := eval_listGetExpr (O := drOO ℓ MP) (t := CryptoVerification.E2E.Costed.spqrEpochLinkT) 4
        (idx := .var .zero) (l := .var (.succ .zero))
        (.cons idx (.cons (c.2.2.1.take 4) .nil)) (by dsimp only [Expr.eval, Env.get]; exact h4)
      simp only [listGetExpr, liftE2EExpr, Expr.v0, Expr.v1, Expr.v2, Expr.v3, liftVar, Expr.eval,
        Env.get, List.take_take] at he ⊢
      exact (he : _ = _))
    case hlgPb =>
      refine pureBnd_listGet hWin 4 (by norm_num) (Bi := 0) (Bl := 0) ?_ ?_
      · exact PureBnd.ofStatic hWin _ rfl
      · exact PureBnd.ofStatic hWin _ rfl
  refine KCOK.caseOpt
    (Qe := fun (ρ : Env (liftCtx (Pt := Pt) (CryptoVerification.E2E.Costed.spqrEpochLinkT :: _))) o =>
      o = (envHd ρ).2)
    (KEOK.struct _ rfl fun ρ _ => by rcases ρ with _ | ⟨lk, _⟩; exact (rfl : lk.2 = lk.2))
    (KCOK.conseq (B := 0) (KCOK.ret (KEOK.struct _ rfl fun _ _ _ h => nomatch h))
      (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)) ?_
  refine KCOK.caseOpt (Qe := fun _ _ => True) (KEOK.struct _ rfl fun _ _ => trivial)
    (KCOK.conseq (B := 0) (KCOK.ret (KEOK.struct _ rfl fun _ _ _ h => nomatch h))
      (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)) ?_
  refine KCOK.bind (Qa := fun _ _ => True)
    (KCOK.ret (PureBnd.toKEOK_post ?hdefs (fun _ _ => trivial))) ?_
  case hdefs =>
    dsimp only [liftE2EExpr]
    refine (PureBnd.letE (Ba := 40000) (Bb := 160000)
      ((PureBnd.ofStatic hWin _ rfl).mono (by norm_num))
      (PureBnd.pair (Ba := 40000) (Bb := 120000)
        ((PureBnd.ofStatic hWin _ rfl).mono (by norm_num))
        (PureBnd.pair (Ba := 0) (Bb := 120000)
          (PureBnd.ofStatic hWin _ rfl)
          ((PureBnd.add (Ba := 60000) (Bb := 0)
            (PureBnd.divK 10 (fits_of_lt64 hWin (by norm_num))
              (PureBnd.mulK 11 (fits_of_lt64 hWin (by norm_num))
                ((PureBnd.ofStatic hWin _ rfl).mono (by norm_num))
                (fun ρ _ => by
                  rcases ρ with _ | ⟨v, _⟩
                  exact fits_of_lt64 hWin (by
                    have hv := v.isLt; change 11 * v.toNat < 2 ^ 64; omega))))
            (PureBnd.ofStatic hWin _ rfl)
            (fun ρ _ => by
              rcases ρ with _ | ⟨v, _⟩
              exact fits_of_lt64 hWin (by
                have hv := v.isLt; change 11 * v.toNat / 10 + 1 < 2 ^ 64; omega))).mono (by norm_num))))).mono (by norm_num)
  refine KCOK.bind
    (Qa := fun ρ o => ∀ (x : (spqrDirT (ℓ := ℓ) (Pt := Pt)).denote × BitVec 256),
      o = some x → dirIo ℓ Pt x.1 ≤ dirIo ℓ Pt (envHd (envTl (envTl ρ))) + 30000 ∧
        Sat (aEnc ℓ Pt) (.opt BV256) (1, 256) (some x.2))
    ?hdk ?_
  case hdk =>
    refine liftDrC_kcok (dirKey_kcok hWin hℓ hcap hNk hNkF
      .v2 (.snd (.snd .v5)) (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0))
      (fun ρ => dirIo ℓ Pt (envHd (envTl (envTl ρ))))
      (Bd := 0) (Ba := 0) (Bj := 0) (Bm := 0) (Bt := 0) ?_ ?_ ?_ ?_ ?_)
    · exact KEOK.struct _ rfl fun ρ h => by
        rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨d, _ | ⟨lk, _ | ⟨idx, _ | ⟨⟨c, _⟩, _⟩⟩⟩⟩⟩⟩
        have hch : ChainK ℓ Pt c := h.1.1.1.1.1.1.2
        have hlk : (c.2.2.1.take 4)[idx]? = some lk := h.1.1.1.2.symm
        have hmem : lk ∈ c.2.2.1 := List.mem_of_mem_take (List.mem_of_getElem? hlk)
        have hd : lk.2 = some d := h.1.1.2.symm
        exact ⟨chain_link_next_le c hch lk hmem d (Or.inr hd), le_rfl,
          chain_link_tail_le c hch lk hmem d (Or.inr hd)⟩
    · exact KEOK.struct _ rfl fun _ _ => trivial
    · exact KEOK.struct _ rfl fun _ _ => trivial
    · exact KEOK.struct _ rfl fun _ _ => trivial
    · exact KEOK.struct _ rfl fun _ _ => trivial
  refine KCOK.caseOpt (a := .prod spqrDirT BV256)
    (Qe := fun ρ o => ∀ x, o = some x → dirIo ℓ Pt x.1 ≤ dirIo ℓ Pt (envHd (envTl (envTl (envTl ρ)))) + 30000 ∧ Sat (aEnc ℓ Pt) (.opt BV256) (1, 256) (some x.2))
    (KEOK.struct _ rfl fun ρ h => by rcases ρ with _ | ⟨o, _⟩; exact h.2)
    (KCOK.conseq (B := 0) (KCOK.ret (KEOK.struct _ rfl fun _ _ _ h => nomatch h))
      (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)) ?_
  refine KCOK.ret (PureBnd.toKEOK_post ?hcrkRet fun ρ h p hp => by
      rcases ρ with _ | ⟨dk, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨d, _ | ⟨lk, _ | ⟨idx, _ | ⟨⟨c, _⟩, _⟩⟩⟩⟩⟩⟩⟩⟩
      injection hp with hp'; subst hp'
      have hch : ChainK ℓ Pt c := h.1.1.1.1.1.1.1.1.2
      have hlk : (c.2.2.1.take 4)[idx]? = some lk := h.1.1.1.1.1.2.symm
      have hd : lk.2 = some d := h.1.1.1.1.2.symm
      have hdk := h.2 dk rfl
      refine ⟨?_, hdk.2⟩
      have hset' := chain_set_recv_joinK c hch idx lk hlk d dk.1 hd hdk.1
      dsimp only [liftE2EExpr, Expr.v0, Expr.v5, Expr.v6, liftVar, Expr.eval, Env.get]
      convert hset' using 4
      · rfl
      · rfl
      · have h4 : (c.2.2.1.take 4).length ≤ 4 := List.length_take_le 4 _
        have he := eval_listSetExpr (O := drOO ℓ MP) (t := CryptoVerification.E2E.Costed.spqrEpochLinkT) 4
          (idx := .var .zero) (val := .var (.succ .zero)) (l := .var (.succ (.succ .zero)))
          (.cons idx (.cons (lk.1, some dk.1) (.cons (c.2.2.1.take 4) .nil)))
          (by dsimp only [Expr.eval, Env.get]; exact h4)
        simp only [listSetExpr, liftE2EExpr, Expr.v0, Expr.v1, Expr.v2, Expr.v3, liftVar,
          Expr.eval, Env.get, List.take_take] at he ⊢
        exact (he : _ = _)
      · rfl)
  case hcrkRet =>
    try dsimp only [liftE2EExpr]
    refine PureBnd.some (PureBnd.pair (Ba := 0) (Bb := 0)
      (PureBnd.pair (Ba := 0) (Bb := 0) (PureBnd.ofStatic hWin _ rfl)
        (PureBnd.pair (Ba := 0) (Bb := 0) (PureBnd.ofStatic hWin _ rfl)
          (PureBnd.pair (Ba := 0) (Bb := 0)
            (pureBnd_listSet hWin 4 (by norm_num) (Bi := 0) (Bv := 0) (Bl := 0)
              (PureBnd.ofStatic hWin _ rfl) (PureBnd.ofStatic hWin _ rfl) (PureBnd.ofStatic hWin _ rfl))
            (PureBnd.ofStatic hWin _ rfl))))
      (PureBnd.ofStatic hWin _ rfl))

private theorem recvPrepState_kcok (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30)
    {BqNeg BqFromVn : ℕ}
    (hNeg : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrNegotiateInit 6100000 BqNeg)
    (hFromVn : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainFromVn 6100000 BqFromVn)
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (parts : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.spqrStatePartsT)
    (msgVer curVer : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.U8)
    (stillNeg : Expr (drOO ℓ MP) Γ .bool) {Bp Bmv Bcv Bsn : ℕ}
    (hp : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr parts) (fun _ p => PartsK ℓ Pt p) Bp)
    (hmv : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr msgVer) (fun _ _ => True) Bmv)
    (hcv : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr curVer) (fun _ _ => True) Bcv)
    (hsn : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr stillNeg) (fun _ _ => True) Bsn) :
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (liftDrC S ℓ MP (spqrRecvPrepStateComp (drIe ℓ) parts msgVer curVer stillNeg))
      (fun _ o => ∀ p, o = some p → PartsK ℓ Pt p)
      (Bp + Bmv + Bcv + Bsn + BqNeg + BqFromVn + 48000) := by
  unfold spqrRecvPrepStateComp spqrNegotiateInitC liftDrC; simp only [liftE2ECoinComp]
  refine KCOK.conseq (B := (Bp + (Bmv + (Bcv + Bsn))) +
      (16000 + (32000 + (0 + ((0 + BqNeg) + (0 + ((0 + 0 + BqFromVn) + 0)))))))
    ?_ (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)
  refine KCOK.bind (KCOK.ret (KEOK.pair hp (KEOK.pair hmv (KEOK.pair hcv hsn)))) ?_
  refine KCOK.ite (Qb := fun _ _ => True) (KEOK.ofStatic_true hWin _ rfl (by norm_num))
    (KCOK.conseq (B := 0) (KCOK.ret (KEOK.struct _ rfl fun ρ h p hp' => by
      rcases ρ with _ | ⟨⟨p0, _⟩, _⟩; exact (Option.some.inj hp') ▸ h.1.2.1))
      (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)) ?_
  refine KCOK.ite (Qb := fun _ _ => True) (KEOK.ofStatic_true hWin _ rfl (by norm_num))
    (KCOK.conseq (B := 0) (KCOK.ret (KEOK.struct _ rfl fun _ _ _ h => nomatch h))
      (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)) ?_
  refine KCOK.caseOpt
    (Qe := fun _ v => Sat (aEnc ℓ Pt) (.opt spqrVnT) (spqrVnWorkShpK ℓ Pt) v)
    (KEOK.struct _ rfl fun ρ h => by rcases ρ with _ | ⟨⟨p0, _⟩, _⟩; exact h.1.1.2.1.2.1)
    (KCOK.conseq (B := 0) (KCOK.ret (KEOK.struct _ rfl fun _ _ _ h => nomatch h))
      (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)) ?_
  dsimp only [liftE2EExpr]
  refine KCOK.bind (KCOK.ret (KEOK.spqrTabled hWin hℓ hcap .spqrNegotiateInit hNeg _
    (Qa := fun _ x => (aEnc ℓ Pt (.bytes 32) x.2.2).length ≤ 577)
    (Q := fun _ y => ∀ o, y.2 = some o → ∀ b, o = some b → bLen ℓ Pt b ≤ 2 ^ 20)
    (KEOK.struct _ rfl fun ρ h => by rcases ρ with _ | ⟨vn, _⟩; exact h.2.1.2)
    (fun _ x _ hx => spqrNegotiateInit_toQ_len_le x hx)
    (fun _ _ y _ _ hsy => by
      intro o ho b hb
      have h2 := hsy.2; rw [ho] at h2; rw [hb] at h2
      have hcap_le : e2eOpGuardCap ℓ (spqrAOp ℓ MP .spqrNegotiateInit) ≤ 2 ^ 20 := by
        unfold e2eOpGuardCap; norm_num
      exact h2.2.trans hcap_le))) ?_
  refine KCOK.caseOpt
    (Qe := fun _ y => ∀ o, y = some o → ∀ b, o = some b → bLen ℓ Pt b ≤ 2 ^ 20)
    (KEOK.struct _ rfl fun ρ h => by rcases ρ with _ | ⟨y, _⟩; exact h.2)
    (KCOK.conseq (B := 0) (KCOK.ret (KEOK.struct _ rfl fun _ _ _ h => nomatch h))
      (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)) ?_
  refine KCOK.bind (spqrResolveChain_kcok hWin hℓ hcap hFromVn (.some .v2) (.snd (.snd (.fst .v3)))
    (Bvn := 0) (Bch := 0)
    (KEOK.struct _ rfl fun ρ h => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨vn, _⟩⟩⟩; exact h.1.1.2)
    (KEOK.struct _ rfl fun ρ h => by
      rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨p0, _⟩, _⟩⟩⟩⟩; exact h.1.1.1.1.1.2.1.2.2)) ?_
  refine KCOK.caseOpt
    (Qe := fun _ c? => ∀ ch, c? = some ch → ChainK ℓ Pt ch)
    (KEOK.struct (B := 0) _ rfl fun ρ h => by rcases ρ with _ | ⟨c?, _⟩; exact h.2)
    (KCOK.conseq (B := 0) (KCOK.ret (KEOK.struct _ rfl fun _ _ _ h => nomatch h))
      (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega))
    (KCOK.ret (KEOK.struct (B := 0) _ rfl fun ρ h p hp' => by
      rcases ρ with _ | ⟨ch, _ | ⟨_, _ | ⟨v1?, _ | ⟨_, _⟩⟩⟩⟩
      injection hp' with hp''; subst hp''
      exact ⟨fun b hb => h.1.1.2 v1? rfl b hb, trivial, fun c hc => (Option.some.inj hc) ▸ h.2 ch rfl⟩))

private theorem runRecvChain_kcok (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30)
    {BqFromVn BqAdd BqNk BqNkF : ℕ}
    (hFromVn : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainFromVn 6100000 BqFromVn)
    (hAdd : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainAddEpoch 6100000 BqAdd)
    (hNk : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainNextKey 1024 BqNk)
    (hNkF : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainNextKey 6100000 BqNkF)
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (vn? : Expr (drOO ℓ MP) Γ (.opt CryptoVerification.E2E.Costed.spqrVnT))
    (ch? : Expr (drOO ℓ MP) Γ (.opt CryptoVerification.E2E.Costed.spqrChainT))
    (epSec? : Expr (drOO ℓ MP) Γ (.opt (.prod CryptoVerification.E2E.Costed.U64 CryptoVerification.E2E.Costed.BV256)))
    (msgEpoch : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.U64)
    (msgIdx : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.U32) {Bvn Bch Bep Bme Bmi : ℕ}
    (hvn : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr vn?)
      (fun _ v => Sat (aEnc ℓ Pt) (.opt spqrVnT) (spqrVnWorkShpK ℓ Pt) v) Bvn)
    (hch : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr ch?)
      (fun _ c => ∀ ch, c = some ch → ChainK ℓ Pt ch) Bch)
    (hep : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr epSec?) (fun _ _ => True) Bep)
    (hme : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr msgEpoch) (fun _ _ => True) Bme)
    (hmi : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr msgIdx) (fun _ _ => True) Bmi) :
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (liftDrC S ℓ MP (spqrRunRecvChainComp (drIe ℓ) vn? ch? epSec? msgEpoch msgIdx))
      (fun _ r => ∀ p, r = some p →
        ChainJoinK ℓ Pt p.1 ∧ Sat (aEnc ℓ Pt) (.opt BV256) (1, 256) p.2)
      (Bvn + Bch + Bep + Bme + Bmi + BqFromVn + BqAdd + 25000 * BqNk + BqNkF + 2 ^ 33 + 100000) := by
  unfold spqrRunRecvChainComp liftDrC; simp only [liftE2ECoinComp]
  refine KCOK.conseq (B := ((Bvn + Bch) + (Bep + (Bme + Bmi))) +
      (20000 + ((0 + 0 + BqFromVn) + (0 + ((0 + 0 + BqAdd) +
        (0 + (0 + 20000 + 0 + 25000 * BqNk + BqNkF + 2 ^ 33)))))))
    ?_ (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)
  refine KCOK.bind (KCOK.ret (KEOK.pair (KEOK.pair hvn hch) (KEOK.pair hep (KEOK.pair hme hmi)))) ?_
  refine KCOK.ite (Qb := fun _ _ => True) (KEOK.ofStatic_true hWin _ rfl (by norm_num))
    (KCOK.conseq (B := 0) (KCOK.ret (KEOK.struct _ rfl fun _ _ _ h => nomatch h))
      (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)) ?_
  refine KCOK.bind (spqrResolveChain_kcok hWin hℓ hcap hFromVn (.fst (.fst .v0)) (.snd (.fst .v0))
    (KEOK.struct _ rfl fun ρ h => by rcases ρ with _ | ⟨x, _⟩; exact h.1.2.1.1)
    (KEOK.struct _ rfl fun ρ h => by rcases ρ with _ | ⟨x, _⟩; exact h.1.2.1.2)) ?_
  refine KCOK.caseOpt
    (Qe := fun _ c? => ∀ ch, c? = some ch → ChainK ℓ Pt ch)
    (KEOK.struct _ rfl fun ρ h => by rcases ρ with _ | ⟨c?, _⟩; exact h.2)
    (KCOK.conseq (B := 0) (KCOK.ret (KEOK.struct _ rfl fun _ _ _ h => nomatch h))
      (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)) ?_
  refine KCOK.bind (spqrAddEpochOpt_kcok hWin hℓ hcap hAdd .v0 (.fst (.snd .v2))
    (KEOK.struct _ rfl fun ρ h => by rcases ρ with _ | ⟨c, _⟩; exact h.2 c rfl)
    (KEOK.struct _ rfl fun _ _ => trivial)) ?_
  refine KCOK.caseOpt
    (Qe := fun _ c? => ∀ ch, c? = some ch → ChainK ℓ Pt ch)
    (KEOK.struct _ rfl fun ρ h => by rcases ρ with _ | ⟨c?, _⟩; exact h.2)
    (KCOK.conseq (B := 0) (KCOK.ret (KEOK.struct _ rfl fun _ _ _ h => nomatch h))
      (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)) ?_
  let Γ' : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)) :=
    CryptoVerification.E2E.Costed.spqrChainT ::
    .opt CryptoVerification.E2E.Costed.spqrChainT ::
    CryptoVerification.E2E.Costed.spqrChainT ::
    .opt CryptoVerification.E2E.Costed.spqrChainT ::
    .prod (.prod (.opt CryptoVerification.E2E.Costed.spqrVnT) (.opt CryptoVerification.E2E.Costed.spqrChainT))
      (.prod (.opt (.prod CryptoVerification.E2E.Costed.U64 CryptoVerification.E2E.Costed.BV256))
        (.prod CryptoVerification.E2E.Costed.U64 CryptoVerification.E2E.Costed.U32)) :: Γ
  apply liftDrC_kcok (Γ := Γ')
  refine chainRecvKey_kcok (Γ := Γ') hWin hℓ hcap hNk hNkF .v0
    (e2ePureOp .u64Sub (.pair (.fst (.snd (.snd .v4))) (e2ePureOp (.u64Lit 1#64) .unit)))
    (.snd (.snd (.snd .v4))) (Bch := 0) (Bep := 20000) (Bi := 0) ?_ ?_ ?_
  · exact KEOK.struct (B := 0) _ rfl fun ρ h => by rcases ρ with _ | ⟨c, _⟩; exact h.2 c rfl
  · exact KEOK.ofStatic_true hWin _ rfl (by norm_num)
  · exact KEOK.struct (B := 0) _ rfl fun _ _ => trivial

omit [Inhabited Pt] [Zero Pt] in
private theorem keok_emptyRes
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop} :
    KEOK S ℓ w cap MP hWin qc Q_dom P
      (liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
        (.some (.pair (e2ePureOp (.bytesLit 32 []) .unit)
          (.none : Expr (drOO ℓ MP) Γ (.opt CryptoVerification.E2E.Costed.BV256)))))
      (fun _ y => Sat (aEnc ℓ Pt) (.opt (.prod (B 32) (.opt BV256))) ((11000, 9 * 352000 + 1), (1, 256)) y)
      100000 :=
  ((PureBnd.ofStatic hWin _ rfl).mono (by norm_num)).toKEOK_post fun _ _ => by
    refine ⟨⟨by change (([] : List (BitVec 8)).length + 31) / 32 ≤ 11000; simp, ?_⟩, trivial⟩
    change (aEnc ℓ Pt (.bytes 32) []).length ≤ 9 * 352000 + 1
    rw [aEnc_bytes_length, List.length_nil]; omega

private theorem greater_kcok (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30)
    {BqFromVn BqNk BqNkF : ℕ}
    (hFromVn : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainFromVn 6100000 BqFromVn)
    (hNk : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainNextKey 1024 BqNk)
    (hNkF : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainNextKey 6100000 BqNkF)
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (parts : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.spqrStatePartsT)
    (msgIdx : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.U32) {Bp Bmi : ℕ}
    (hp : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr parts) (fun _ p => PartsK ℓ Pt p) Bp)
    (hmi : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr msgIdx) (fun _ _ => True) Bmi) :
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (liftDrC S ℓ MP (spqrRecvGreaterComp (drIe ℓ) parts msgIdx))
      (fun _ y => Sat (aEnc ℓ Pt) (.opt (.prod (B 32) (.opt BV256))) ((11000, 9 * 352000 + 1), (1, 256)) y)
      (Bp + Bmi + BqFromVn + 25000 * BqNk + BqNkF + 2 ^ 33 + 10200000000 + 20000) := by
  unfold spqrRecvGreaterComp liftDrC; simp only [liftE2ECoinComp]
  refine KCOK.conseq (B := (Bp + Bmi) + ((0 + 0 + BqFromVn) +
      (0 + ((0 + 10000 + 0 + 25000 * BqNk + BqNkF + 2 ^ 33) + (0 + ((0 + 10200000000) + 0))))))
    ?_ (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)
  refine KCOK.bind (KCOK.ret (KEOK.pair hp hmi)) ?_
  refine KCOK.bind (spqrResolveChain_kcok hWin hℓ hcap hFromVn
    (.fst (.snd (.fst .v0))) (.snd (.snd (.fst .v0)))
    (KEOK.struct _ rfl fun ρ h => by rcases ρ with _ | ⟨⟨p, _⟩, _⟩; exact h.2.1.2.1)
    (KEOK.struct _ rfl fun ρ h => by rcases ρ with _ | ⟨⟨p, _⟩, _⟩; exact h.2.1.2.2)) ?_
  refine KCOK.caseOpt
    (Qe := fun _ c? => ∀ ch, c? = some ch → ChainK ℓ Pt ch)
    (KEOK.struct _ rfl fun ρ h => by rcases ρ with _ | ⟨c?, _⟩; exact h.2)
    (KCOK.conseq (B := 0) (KCOK.ret (KEOK.struct _ rfl fun _ _ => trivial))
      (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)) ?_
  refine KCOK.bind (chainRecvKey_kcok hWin hℓ hcap hNk hNkF .v0
    (e2ePureOp (.u64Lit 0#64) .unit) (.snd .v2)
    (KEOK.struct _ rfl fun ρ h => by rcases ρ with _ | ⟨c, _⟩; exact h.2 c rfl)
    (KEOK.ofStatic_true hWin _ rfl (by norm_num))
    (KEOK.struct _ rfl fun _ _ => trivial)) ?_
  refine KCOK.caseOpt
    (Qe := fun _ r? => ∀ (p : (spqrChainT (ℓ := ℓ) (Pt := Pt)).denote × Option (BitVec 256)),
      r? = some p → ChainJoinK ℓ Pt p.1 ∧ Sat (aEnc ℓ Pt) (.opt BV256) (1, 256) p.2)
    (KEOK.struct _ rfl fun ρ h => by rcases ρ with _ | ⟨r?, _⟩; exact h.2)
    (KCOK.conseq (B := 0) (KCOK.ret (KEOK.struct _ rfl fun _ _ => trivial))
      (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)) ?_
  refine KCOK.ret (KEOK.conseq (keok_some_pure
    (by dsimp only [liftE2EExpr]
        exact ⟨⟨trivial, ExprOps.mono (fun _ hf => hf.elim) _ (isStruct_noOps _ rfl)⟩,
          ExprOps.mono (fun _ hf => hf.elim) _ (isStruct_noOps _ rfl)⟩)
    (KEOK.pair
      (Qb := fun _ y => Sat (aEnc ℓ Pt) (.opt BV256) (1, 256) y)
      (KEOK.conseq (KEOK.spqrStateJoin hWin
        (ExprOps.mono (fun _ hf => hf.elim) _ (isStruct_noOps _ rfl))
        (KEOK.struct _ rfl fun ρ h => by
          rcases ρ with _ | ⟨r, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨p, _⟩, _⟩⟩⟩⟩⟩
          have hp : PartsK ℓ Pt p := h.1.1.1.1.2.1
          have hr : ChainJoinK ℓ Pt r.1 := (h.2 r rfl).1
          exact spqrStateParts_io_le_join ℓ Pt (p.1, (p.2.1, some r.1))
            hp.1 hp.2.1 (fun c hc => Option.some.inj hc ▸ hr)))
        (fun _ h _ => h) (fun _ _ _ _ h => h.1) le_rfl)
      (KEOK.struct _ rfl fun ρ h => by rcases ρ with _ | ⟨r, _⟩; exact (h.2 r rfl).2)))
    (fun _ h _ => h) (fun _ y _ _ h => by cases y with | none => trivial | some v => exact h v rfl) le_rfl)

private theorem v1Body_kcok (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30)
    {BqFromVn BqAdd BqNk BqNkF W BqBraidW : ℕ}
    (hBraid : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrBraidRecv (W + 2 ^ 21) BqBraidW)
    (hFromVn : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainFromVn 6100000 BqFromVn)
    (hAdd : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainAddEpoch 6100000 BqAdd)
    (hNk : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainNextKey 1024 BqNk)
    (hNkF : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainNextKey 6100000 BqNkF)
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (stateParts : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.spqrStatePartsT)
    (msgEp : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.U64)
    (msgIdx : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.U32)
    (msgRem : Expr (drOO ℓ MP) Γ (CryptoVerification.E2E.Costed.B 32)) {Bp Bme Bmi Bmr : ℕ}
    (hp : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr stateParts) (fun _ p => PartsK ℓ Pt p) Bp)
    (hme : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr msgEp) (fun _ _ => True) Bme)
    (hmi : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr msgIdx) (fun _ _ => True) Bmi)
    (hmr : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr msgRem) (fun _ r => bLen ℓ Pt r ≤ W) Bmr) :
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (liftDrC S ℓ MP (spqrRecvV1BodyComp (drIe ℓ) stateParts msgEp msgIdx msgRem))
      (fun _ y => Sat (aEnc ℓ Pt) (.opt (.prod (B 32) (.opt BV256))) ((11000, 9 * 352000 + 1), (1, 256)) y)
      (Bp + Bme + Bmi + Bmr + BqBraidW + BqFromVn + BqAdd + 25000 * BqNk + BqNkF +
        2 ^ 33 + 10200000000 + 200000) := by
  unfold spqrRecvV1BodyComp spqrBraidRecvC liftDrC; simp only [liftE2ECoinComp]
  refine KCOK.conseq (B := (Bp + (Bme + (Bmi + Bmr))) +
      (0 + max 100000 ((0 + BqBraidW) + (0 + ((0 + 0 + 0 + 0 + 0 + BqFromVn + BqAdd +
        25000 * BqNk + BqNkF + 2 ^ 33 + 100000) + (0 + ((0 + 10200000000) + 0)))))))
    ?_ (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)
  refine KCOK.bind (KCOK.ret (KEOK.pair hp (KEOK.pair hme (KEOK.pair hmi hmr)))) ?_
  refine KCOK.caseOpt
    (Qe := fun _ v1? => ∀ b, v1? = some b → bLen ℓ Pt b ≤ 2 ^ 20)
    (KEOK.struct _ rfl fun ρ h b hb => by rcases ρ with _ | ⟨⟨p, _⟩, _⟩; exact h.2.1.1 b hb)
    (KCOK.conseq (B := 100000) (KCOK.ret (keok_emptyRes (S := S) (ℓ := ℓ) (cap := cap) (Pt := Pt)
      (MP := MP) (qc := qc) (Q_dom := Q_dom) (Γ := _ :: Γ) hWin))
      (fun _ h _ => h) (fun _ _ _ _ h => h) (le_max_left _ _))
    (KCOK.conseq (B := (0 + BqBraidW) + (0 + ((0 + 0 + 0 + 0 + 0 + BqFromVn + BqAdd +
        25000 * BqNk + BqNkF + 2 ^ 33 + 100000) + (0 + ((0 + 10200000000) + 0)))))
      ?_ (fun _ h _ => h) (fun _ _ _ _ h => h) (le_max_right _ _))
  dsimp only [liftE2EExpr]
  refine KCOK.bind (KCOK.ret (KEOK.spqrTabled hWin hℓ hcap .spqrBraidRecv hBraid _
    (Qa := fun _ x => bLen ℓ Pt x.1 ≤ 2 ^ 20 ∧ bLen ℓ Pt x.2.2 ≤ W)
    (Q := fun _ y => ∀ (o : Option (BitVec 64 × BitVec 256) × List (BitVec 8)), y.2.2 = some o → bLen ℓ Pt o.2 ≤ 2 ^ 20)
    (KEOK.struct _ rfl fun ρ h => by
      rcases ρ with _ | ⟨v1, _ | ⟨⟨_, _, _, rem⟩, _⟩⟩; exact ⟨h.2 v1 rfl, h.1.2.2.2.2⟩)
    (fun _ x _ hx => spqrBraidRecv_toQ_len_le x hx.1 hx.2)
    (fun _ _ y _ _ hsy o ho => by
      have h2 := hsy.2.2; rw [ho] at h2
      have hcap_le : e2eOpGuardCap ℓ (spqrAOp ℓ MP .spqrBraidRecv) ≤ 2 ^ 20 := by
        unfold e2eOpGuardCap; norm_num
      exact h2.2.2.trans hcap_le))) ?_
  refine KCOK.caseOpt
    (Qe := fun _ y => ∀ (o : Option (BitVec 64 × BitVec 256) × List (BitVec 8)), y = some o → bLen ℓ Pt o.2 ≤ 2 ^ 20)
    (KEOK.struct _ rfl fun ρ h => by rcases ρ with _ | ⟨y, _⟩; exact h.2)
    (KCOK.conseq (B := 0) (KCOK.ret (KEOK.struct _ rfl fun _ _ => trivial))
      (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)) ?_
  refine KCOK.bind
    (Qa := fun _ r? => ∀ (p : (spqrChainT (ℓ := ℓ) (Pt := Pt)).denote × Option (BitVec 256)),
      r? = some p → ChainJoinK ℓ Pt p.1 ∧ Sat (aEnc ℓ Pt) (.opt BV256) (1, 256) p.2)
    ?hrr ?_
  case hrr =>
    let Γ' : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)) :=
      .prod (.opt (.prod CryptoVerification.E2E.Costed.U64 CryptoVerification.E2E.Costed.BV256))
        (CryptoVerification.E2E.Costed.B 32) ::
      .prod .bool (.prod .bool (.opt (.prod (.opt (.prod CryptoVerification.E2E.Costed.U64
        CryptoVerification.E2E.Costed.BV256)) (CryptoVerification.E2E.Costed.B 32)))) ::
      CryptoVerification.E2E.Costed.B 32 ::
      .prod CryptoVerification.E2E.Costed.spqrStatePartsT (.prod CryptoVerification.E2E.Costed.U64
        (.prod CryptoVerification.E2E.Costed.U32 (CryptoVerification.E2E.Costed.B 32))) :: Γ
    apply liftDrC_kcok (Γ := Γ')
    refine runRecvChain_kcok (Γ := Γ') hWin hℓ hcap hFromVn hAdd hNk hNkF
      (.fst (.snd (.fst .v3))) (.snd (.snd (.fst .v3))) (.fst .v0) (.fst (.snd .v3)) (.fst (.snd (.snd .v3)))
      (Bvn := 0) (Bch := 0) (Bep := 0) (Bme := 0) (Bmi := 0) ?_ ?_ ?_ ?_ ?_
    · exact KEOK.struct _ rfl fun ρ h => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨p, _⟩, _⟩⟩⟩⟩; exact h.1.1.1.2.1.2.1
    · exact KEOK.struct _ rfl fun ρ h => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨p, _⟩, _⟩⟩⟩⟩; exact h.1.1.1.2.1.2.2
    · exact KEOK.struct _ rfl fun _ _ => trivial
    · exact KEOK.struct _ rfl fun _ _ => trivial
    · exact KEOK.struct _ rfl fun _ _ => trivial
  refine KCOK.caseOpt
    (Qe := fun _ r? => ∀ (p : (spqrChainT (ℓ := ℓ) (Pt := Pt)).denote × Option (BitVec 256)),
      r? = some p → ChainJoinK ℓ Pt p.1 ∧ Sat (aEnc ℓ Pt) (.opt BV256) (1, 256) p.2)
    (KEOK.struct _ rfl fun ρ h => by rcases ρ with _ | ⟨r?, _⟩; exact h.2)
    (KCOK.conseq (B := 0) (KCOK.ret (KEOK.struct _ rfl fun _ _ => trivial))
      (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)) ?_
  refine KCOK.ret (KEOK.conseq (keok_some_pure
    (by exact ⟨⟨trivial, ExprOps.mono (fun _ hf => hf.elim) _ (isStruct_noOps _ rfl)⟩,
          ExprOps.mono (fun _ hf => hf.elim) _ (isStruct_noOps _ rfl)⟩)
    (KEOK.pair
      (Qb := fun _ y => Sat (aEnc ℓ Pt) (.opt BV256) (1, 256) y)
      (KEOK.conseq (KEOK.spqrStateJoin hWin
        (ExprOps.mono (fun _ hf => hf.elim) _ (isStruct_noOps _ rfl))
        (KEOK.struct _ rfl fun ρ h => by
          rcases ρ with _ | ⟨r, _ | ⟨_, _ | ⟨o, _ | ⟨_, _⟩⟩⟩⟩
          exact spqrStateParts_io_le_join ℓ Pt (some o.2, (none, some r.1))
            (fun b hb => Option.some.inj hb ▸ h.1.1.2 o rfl) trivial
            (fun c hc => Option.some.inj hc ▸ (h.2 r rfl).1)))
        (fun _ h _ => h) (fun _ _ _ _ h => h.1) le_rfl)
      (KEOK.struct _ rfl fun ρ h => by rcases ρ with _ | ⟨r, _⟩; exact (h.2 r rfl).2)))
    (fun _ h _ => h) (fun _ y _ _ h => by cases y with | none => trivial | some v => exact h v rfl) le_rfl)

end SpqrRecv

/-- **Full `SpqrRecvKCOKStmt` certificate** (`spqrRecvComp`). -/
theorem spqrRecvKCOK (S : Setup) (ℓ w cap : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin)))
    (Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop) :
    SpqrRecvKCOKStmt S ℓ w cap Pt MP hWin qc Q_dom := by
  intro _ _ hℓ hcap hPt BqNeg BqFromVn BqAdd BqNk BqNkF BqBraid
    ⟨hNeg, hFromVn, hAdd, hNk, hNkF, hBraid⟩ W_msg hWFit Γ P e Be he
  unfold spqrRecvComp liftDrC; simp only [liftE2ECoinComp]
  have hFit32 : Fits w (16 * w * (W_msg + 32)) :=
    lt_of_le_of_lt (Nat.mul_le_mul_left (16 * w) (by omega)) hWFit
  refine KCOK.conseq
    (B := Be + ((0 + 12 * W_msg + 50000) + ((0 + 400000000) + (100000 +
      (20000 + (30000 + (20000 + (20000 +
        max (0 + 0 + BqFromVn + 25000 * BqNk + BqNkF + 2 ^ 33 + 10200000000 + 20000)
          ((0 + 0 + 0 + 0 + BqNeg + BqFromVn + 48000) +
            (0 + (0 + 0 + 0 + 0 + BqBraid W_msg + BqFromVn + BqAdd + 25000 * BqNk + BqNkF +
              2 ^ 33 + 10200000000 + 200000)))))))))))
    ?_ (fun _ h _ => h) (fun _ _ _ _ h => h)
    (by
      unfold spqrRecvBudget spqrRecvSlope spqrRecvConstK spqrRecvJoinK spqrRecvGlueK
        spqrRecvResA spqrRecvAddA spqrRecvCrkA spqrRecvPrepA
      have h30 : (2 : ℕ) ^ 30 = 1073741824 := by norm_num
      have h33 : (2 : ℕ) ^ 33 = 8589934592 := by norm_num
      have h16 : (2 : ℕ) ^ 16 = 65536 := by norm_num
      omega)
  refine KCOK.bind (KCOK.ret he) ?_
  refine KCOK.caseOpt
    (KEOK.spqrParsePreamble hWin hFit32
      (ExprOps.mono (fun _ hf => hf.elim) _ (isStruct_noOps _ rfl))
      (KEOK.struct _ rfl fun ρ h => by rcases ρ with _ | ⟨x, _⟩; exact h.2.2))
    (KCOK.conseq (B := 0) (KCOK.ret (KEOK.struct _ rfl fun _ _ => trivial))
      (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)) ?_
  refine KCOK.caseOpt
    (Qe := fun _ o => ∀ p, o = some p → PartsK ℓ Pt p)
    ?hsplit
    (KCOK.conseq (B := 0) (KCOK.ret (KEOK.struct _ rfl fun _ _ => trivial))
      (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)) ?_
  case hsplit =>
    exact KEOK.conseq (KEOK.spqrStateSplit hWin hPt
      (ExprOps.mono (fun _ hf => hf.elim) _ (isStruct_noOps _ rfl))
      (KEOK.struct _ rfl fun ρ h => by
        rcases ρ with _ | ⟨_, _ | ⟨x, _⟩⟩
        have hb : 9 * x.1.length + 1 ≤ 2 ^ 25 := aEnc_bytes_length ℓ Pt 32 x.1 ▸ h.1.2.1
        have h25 : (2 : ℕ) ^ 25 = 33554432 := by norm_num
        have h22 : (2 : ℕ) ^ 22 = 4194304 := by norm_num
        change x.1.length ≤ 2 ^ 22; omega))
      (fun _ h _ => h) (fun _ y _ _ h p hp => by rw [hp] at h; exact partsKOfSplit h.1) le_rfl
  refine KCOK.bind (Qa := fun _ _ => True)
    (KCOK.ret (PureBnd.toKEOK_post ?hhdr (fun _ _ => trivial))) ?_
  case hhdr =>
    dsimp only [liftE2EExpr, e2ePureOp, liftE2EOp, castExprTy]
    refine (PureBnd.letE (Ba := 30000) (Bb := 64000)
      ((PureBnd.ofStatic hWin _ rfl).mono (by norm_num))
      (PureBnd.pair (Ba := 0) (Bb := 64000)
        (PureBnd.ofStatic hWin _ rfl)
        (PureBnd.caseOpt (Be := 0) (Bn := 30000) (Bs := 64000)
          (PureBnd.ofStatic hWin _ rfl)
          ((PureBnd.ofStatic hWin _ rfl).mono (by norm_num))
          (PureBnd.pair (Ba := 64000) (Bb := 0)
            (PureBnd.u8OfNat hWin (PureBnd.ofStatic hWin _ rfl) fun ρ _ => by
              rcases ρ with _ | ⟨vn, _⟩
              change vn.2.2.1.toNat < 2 ^ 64
              exact lt_trans vn.2.2.1.isLt (by norm_num))
            (PureBnd.ofStatic hWin _ rfl))))).mono (by norm_num)
  refine KCOK.ite (Qb := fun _ _ => True) (KEOK.ofStatic_true hWin _ rfl (by norm_num))
    (KCOK.conseq (B := 0) (KCOK.ret (KEOK.struct _ rfl fun _ _ => trivial))
      (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)) ?_
  refine KCOK.ite (Qb := fun _ _ => True) (KEOK.ofStatic_true hWin _ rfl (by norm_num))
    (KCOK.conseq (B := 0) (KCOK.ret (KEOK.struct _ rfl fun _ _ => trivial))
      (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)) ?_
  refine KCOK.ite (Qb := fun _ _ => True) (KEOK.ofStatic_true hWin _ rfl (by norm_num))
    (KCOK.conseq (B := 100000) (KCOK.ret (((PureBnd.ofStatic hWin _ rfl).mono (by norm_num)).toKEOK_post
      fun _ _ => by
        refine ⟨⟨by change (([] : List (BitVec 8)).length + 31) / 32 ≤ 11000; simp, ?_⟩, trivial⟩
        change (aEnc ℓ Pt (.bytes 32) []).length ≤ 9 * 352000 + 1
        rw [aEnc_bytes_length, List.length_nil]; omega))
      (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)) ?_
  refine KCOK.ite (Qb := fun _ _ => True) (KEOK.ofStatic_true hWin _ rfl (by norm_num))
    (KCOK.conseq (B := 0 + 0 + BqFromVn + 25000 * BqNk + BqNkF + 2 ^ 33 + 10200000000 + 20000)
      ?hgr (fun _ h _ => h) (fun _ _ _ _ h => h) (le_max_left _ _))
    (KCOK.conseq (B := (0 + 0 + 0 + 0 + BqNeg + BqFromVn + 48000) +
        (0 + (0 + 0 + 0 + 0 + BqBraid W_msg + BqFromVn + BqAdd + 25000 * BqNk + BqNkF +
          2 ^ 33 + 10200000000 + 200000)))
      ?_ (fun _ h _ => h) (fun _ _ _ _ h => h) (le_max_right _ _))
  case hgr =>
    let Γ' : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)) :=
      .prod CryptoVerification.E2E.Costed.U8 (.prod CryptoVerification.E2E.Costed.U8 .bool) ::
      CryptoVerification.E2E.Costed.spqrStatePartsT ::
      .prod CryptoVerification.E2E.Costed.U8 (.prod CryptoVerification.E2E.Costed.U64
        (.prod CryptoVerification.E2E.Costed.U32 (CryptoVerification.E2E.Costed.B 32))) ::
      .prod (CryptoVerification.E2E.Costed.B 32) (CryptoVerification.E2E.Costed.B 32) :: Γ
    apply liftDrC_kcok (Γ := Γ')
    refine greater_kcok (Γ := Γ') hWin hℓ hcap hFromVn hNk hNkF .v1 (.fst (.snd (.snd .v2))) (Bp := 0) (Bmi := 0) ?_ ?_
    · exact KEOK.struct _ rfl fun ρ h => by rcases ρ with _ | ⟨_, _ | ⟨p, _⟩⟩; exact h.1.1.1.1.1.2 p rfl
    · exact KEOK.struct _ rfl fun _ _ => trivial
  refine KCOK.bind (Qa := fun _ o => ∀ p, o = some p → PartsK ℓ Pt p) ?hprep ?_
  case hprep =>
    let Γ' : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)) :=
      .prod CryptoVerification.E2E.Costed.U8 (.prod CryptoVerification.E2E.Costed.U8 .bool) ::
      CryptoVerification.E2E.Costed.spqrStatePartsT ::
      .prod CryptoVerification.E2E.Costed.U8 (.prod CryptoVerification.E2E.Costed.U64
        (.prod CryptoVerification.E2E.Costed.U32 (CryptoVerification.E2E.Costed.B 32))) ::
      .prod (CryptoVerification.E2E.Costed.B 32) (CryptoVerification.E2E.Costed.B 32) :: Γ
    apply liftDrC_kcok (Γ := Γ')
    refine recvPrepState_kcok (Γ := Γ') hWin hℓ hcap hNeg hFromVn
      .v1 (.fst .v2) (.fst .v0) (.snd (.snd .v0)) (Bp := 0) (Bmv := 0) (Bcv := 0) (Bsn := 0) ?_ ?_ ?_ ?_
    · exact KEOK.struct _ rfl fun ρ h => by rcases ρ with _ | ⟨_, _ | ⟨p, _⟩⟩; exact h.1.1.1.1.1.2 p rfl
    · exact KEOK.struct _ rfl fun _ _ => trivial
    · exact KEOK.struct _ rfl fun _ _ => trivial
    · exact KEOK.struct _ rfl fun _ _ => trivial
  refine KCOK.caseOpt
    (Qe := fun _ o => ∀ p, o = some p → PartsK ℓ Pt p)
    (KEOK.struct _ rfl fun ρ h => by rcases ρ with _ | ⟨p?, _⟩; exact h.2)
    (KCOK.conseq (B := 0) (KCOK.ret (KEOK.struct _ rfl fun _ _ => trivial))
      (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)) ?_
  let Γ' : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)) :=
    CryptoVerification.E2E.Costed.spqrStatePartsT ::
    .opt CryptoVerification.E2E.Costed.spqrStatePartsT ::
    .prod CryptoVerification.E2E.Costed.U8 (.prod CryptoVerification.E2E.Costed.U8 .bool) ::
    CryptoVerification.E2E.Costed.spqrStatePartsT ::
    .prod CryptoVerification.E2E.Costed.U8 (.prod CryptoVerification.E2E.Costed.U64
      (.prod CryptoVerification.E2E.Costed.U32 (CryptoVerification.E2E.Costed.B 32))) ::
    .prod (CryptoVerification.E2E.Costed.B 32) (CryptoVerification.E2E.Costed.B 32) :: Γ
  apply liftDrC_kcok (Γ := Γ')
  refine v1Body_kcok (Γ := Γ') hWin hℓ hcap (hBraid W_msg) hFromVn hAdd hNk hNkF
    .v0 (.fst (.snd .v4)) (.fst (.snd (.snd .v4))) (.snd (.snd (.snd .v4)))
    (Bp := 0) (Bme := 0) (Bmi := 0) (Bmr := 0) ?_ ?_ ?_ ?_
  · exact KEOK.struct _ rfl fun ρ h => by rcases ρ with _ | ⟨p, _⟩; exact h.2 p rfl
  · exact KEOK.struct _ rfl fun _ _ => trivial
  · exact KEOK.struct _ rfl fun _ _ => trivial
  · exact KEOK.struct _ rfl fun ρ h => by
      rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨pre, _⟩⟩⟩⟩⟩
      exact h.1.1.1.1.1.1.1.1.2 pre rfl

/-! ## §6. Send Chain & Main (`spqrSend_kcok_of`) -/

section SpqrSend

variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
  {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w)
  {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}

private theorem spqrChainSendKey_kcok (hℓ : ℓ < 10 ^ 6)
    (hcap : cap ≤ 2 ^ 30) {BqNk : ℕ}
    (hNk : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainNextKey 6100000 BqNk)
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (ch : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.spqrChainT)
    (epoch : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.U64) {Bch Bep : ℕ}
    (hch : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr ch) (fun _ c => ChainK ℓ Pt c) Bch)
    (hep : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr epoch) (fun _ _ => True) Bep) :
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (liftDrC S ℓ MP (spqrChainSendKeyComp (drIe ℓ) ch epoch))
      (fun _ y => ∀ v, y = some v → ChainJoinK ℓ Pt v.1)
      (Bch + Bep + 20000000 + BqNk) := by
  unfold spqrChainSendKeyComp spqrChainNextKeyC liftDrC; simp only [liftE2ECoinComp]
  refine KCOK.conseq
    (B := (Bch + Bep) + (16000 + ((0 + 0 + 0 + 126400) +
      (300000 + ((0 + 0) + (0 + ((0 + BqNk) + (0 + (0 + 0 + 0)))))))))
    ?_ (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)
  refine KCOK.bind (KCOK.ret (KEOK.conseq (KEOK.pair hch hep)
    (fun _ h _ => h) (fun _ _ _ _ h => h.1) le_rfl)) ?_
  refine KCOK.ite (Qb := fun _ _ => True) (KEOK.ofStatic_true hWin _ rfl (by norm_num))
    (KCOK.conseq (B := 0) (KCOK.ret (KEOK.struct _ rfl fun _ _ _ h => nomatch h))
      (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)) ?_
  refine KCOK.caseOpt (Qe := fun _ _ => True) ?hepIdxS
    (KCOK.conseq (B := 0) (KCOK.ret (KEOK.struct _ rfl fun _ _ _ h => nomatch h))
      (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)) ?_
  case hepIdxS =>
    refine PureBnd.toKEOK_post ?hepPbS (fun _ _ => trivial)
    case hepPbS =>
      refine pureBnd_spqrEpochIdx hWin (Bc := 0) (Bl := 0) (Be := 0) ?_ ?_ ?_
      · exact PureBnd.ofStatic hWin _ rfl
      · exact PureBnd.ofStatic hWin _ rfl
      · exact PureBnd.ofStatic hWin _ rfl
  have hprep : PureBnd ℓ w Pt MP
      (liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
        (Γ := .nat :: .prod CryptoVerification.E2E.Costed.spqrChainT CryptoVerification.E2E.Costed.U64 :: Γ)
        (.ite (e2ePureOp .u64Eq (.pair (.fst (.snd (.snd (.snd (.snd (.fst .v1)))))) (.snd .v1)))
          (.pair (.fst (.snd (.snd (.snd (.snd (.fst .v1)))))) (.pair (.fst (.snd (.snd (.fst .v1)))) .v0))
          (.letE (.sub .v0 (.nat 1))
            (.letE (.sub .v1 .v0)
              (.pair (.snd .v3)
                (.pair (linksClearSendPrefixExpr .v0 (listDropExpr 4 .v1 (.fst (.snd (.snd (.fst .v3))))))
                  .v0))))))
      (fun _ => True) 300000 := by
    dsimp only [liftE2EExpr]
    refine (PureBnd.ite (PureBnd.ofStatic hWin _ rfl) (PureBnd.ofStatic hWin _ rfl)
      (PureBnd.letE (PureBnd.ofStatic hWin _ rfl)
        (PureBnd.letE (PureBnd.ofStatic hWin _ rfl)
          ((PureBnd.ofStatic hWin _ rfl).pair
            ((pureBnd_linksClearSendPrefix hWin (PureBnd.ofStatic hWin _ rfl)
              (pureBnd_listDrop hWin 4 (by norm_num) (PureBnd.ofStatic hWin _ rfl)
                (PureBnd.ofStatic hWin _ rfl))).pair
              (PureBnd.ofStatic hWin _ rfl)))))).mono (by norm_num)
  refine KCOK.bind (KCOK.ret ((hprep.conseq (fun _ _ => trivial) le_rfl).toKEOK_post
    (Q := fun (ρ : Env (liftCtx (Pt := Pt) (.nat ::
      .prod CryptoVerification.E2E.Costed.spqrChainT CryptoVerification.E2E.Costed.U64 :: Γ)))
      (res : BitVec 64 × List (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).denote × ℕ) =>
      LinkListOK ℓ Pt (envHd (envTl ρ)).1.2.2.1 res.2.1)
    fun ρ h => by
      rcases ρ with _ | ⟨idx, _ | ⟨⟨c, ep⟩, ρ₀⟩⟩
      have hch : ChainK ℓ Pt c := h.1.1.2
      have h0 := linkListOK_of_chainK c hch
      simp only [liftE2EExpr, Expr.v0, Expr.v1, liftVar, Expr.eval, Env.get, envTl, envHd]
      split_ifs
      · exact h0
      · have h4 : (c.2.2.1.take 4).length ≤ 4 := List.length_take_le 4 _
        have hdrop_eq : (liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
            (decT := MP.sp.decT) (encT := MP.sp.encT)
            (listDropExpr 4 .v1 (.fst (.snd (.snd (.fst .v3)))))).eval
            (.cons (idx - (idx - 1)) (.cons (idx - 1) (.cons idx (.cons (c, ep) ρ₀)))) =
            (c.2.2.1.take 4).drop (idx - 1) := by
          have he := eval_listDropExpr (O := drOO ℓ MP) (t := CryptoVerification.E2E.Costed.spqrEpochLinkT) 4
            (n := .var .zero) (l := .var (.succ .zero))
            (.cons (idx - 1) (.cons (c.2.2.1.take 4) .nil)) (by dsimp only [Expr.eval, Env.get]; exact h4)
          simp only [listDropExpr, liftE2EExpr, Expr.v0, Expr.v1, Expr.v2, Expr.v3, liftVar, Expr.eval, Env.get,
            List.take_take] at he ⊢
          exact (he : _ = _)
        have hd_len : ((c.2.2.1.take 4).drop (idx - 1)).length ≤ 4 := by
          simp only [List.length_drop]; omega
        have hclr_eq : (liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
            (decT := MP.sp.decT) (encT := MP.sp.encT)
            (linksClearSendPrefixExpr .v0 (listDropExpr 4 .v1 (.fst (.snd (.snd (.fst .v3))))))).eval
            (.cons (idx - (idx - 1)) (.cons (idx - 1) (.cons idx (.cons (c, ep) ρ₀)))) =
            clearSendPrefixV (ℓ := ℓ) (idx - (idx - 1)) ((c.2.2.1.take 4).drop (idx - 1)) := by
          have he := eval_linksClearSendPrefixExpr (ℓ := ℓ) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
            (decT := MP.sp.decT) (encT := MP.sp.encT) (Pt := Pt)
            (Γ := [.nat, .list CryptoVerification.E2E.Costed.spqrEpochLinkT])
            (n := .var .zero) (links := .var (.succ .zero))
            (.cons (idx - (idx - 1)) (.cons ((c.2.2.1.take 4).drop (idx - 1)) .nil))
            (by simp only [Expr.eval, Env.get]; exact hd_len)
          dsimp only [linksClearSendPrefixExpr, liftE2EExpr, Expr.eval, Env.get] at he ⊢
          rw [hdrop_eq]
          have hbl1 : ∀ {Γ' : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))} (ρ' : Env Γ'),
              (e2ePureOp (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
                (decT := MP.sp.decT) (encT := MP.sp.encT) (.bytesLit 32 []) .unit).eval ρ' = [] := fun _ => rfl
          have hbl2 : ∀ {Γ' : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))} (ρ' : Env (liftCtx (Pt := Pt) Γ')),
              (liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
                (decT := MP.sp.decT) (encT := MP.sp.encT)
                (e2ePureOp (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
                  (decT := MP.sp.decT) (encT := MP.sp.encT) (.bytesLit 32 []) .unit)).eval ρ' = [] := fun _ => rfl
          simp only [clearLinkSendNextExpr, liftE2EExpr, Expr.v0, Expr.v1,
            Expr.v2, Expr.v3, liftVar, Expr.eval, Env.get, List.take_of_length_le hd_len,
            hbl1, hbl2] at he ⊢
          change @Eq (List (CryptoVerification.E2E.Costed.spqrEpochLinkT (ℓ := ℓ)).denote) _ _
          rw [← he]
          congr 1; congr 1
          funext x acc
          by_cases hlt : acc.1 - 1 < idx - (idx - 1)
          · simp only [hlt, decide_true, ↓reduceIte]; cases x.1 <;> rfl
          · simp [hlt]
        dsimp only [Expr.v0, Expr.v1] at hclr_eq
        change LinkListOK ℓ Pt c.2.2.1 _
        rw [hclr_eq]
        exact linkListOK_clearSendPrefix c.2.2.1 _ _
          (linkListOK_drop ⟨(list_io_take c.2.2.1 4).trans h0.1,
            fun lk hm => h0.2 lk (List.mem_of_mem_take hm)⟩ _))) ?_
  refine KCOK.caseOpt
    (Qe := fun (ρ : Env (liftCtx (Pt := Pt) (.prod CryptoVerification.E2E.Costed.U64
      (.prod (.list CryptoVerification.E2E.Costed.spqrEpochLinkT) .nat) :: .nat ::
      .prod CryptoVerification.E2E.Costed.spqrChainT CryptoVerification.E2E.Costed.U64 :: Γ))) o =>
      o = ((envHd ρ).2.1.take 4)[(envHd ρ).2.2]?)
    ?hlgS
    (KCOK.conseq (B := 0) (KCOK.ret (KEOK.struct _ rfl fun _ _ _ h => nomatch h))
      (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)) ?_
  case hlgS =>
    refine PureBnd.toKEOK_post ?hlgSPb (fun ρ _ => by
      rcases ρ with _ | ⟨res, _⟩
      change _ = (res.2.1.take 4)[res.2.2]?
      have h4 : (res.2.1.take 4).length ≤ 4 := List.length_take_le 4 _
      have he := eval_listGetExpr (O := drOO ℓ MP) (t := CryptoVerification.E2E.Costed.spqrEpochLinkT) 4
        (idx := .var .zero) (l := .var (.succ .zero))
        (.cons res.2.2 (.cons (res.2.1.take 4) .nil)) (by dsimp only [Expr.eval, Env.get]; exact h4)
      simp only [listGetExpr, liftE2EExpr, Expr.v0, Expr.v1, Expr.v2, Expr.v3, liftVar, Expr.eval, Env.get,
        List.take_take] at he ⊢
      exact (he : _ = _))
    case hlgSPb =>
      refine pureBnd_listGet hWin 4 (by norm_num) (Bi := 0) (Bl := 0) ?_ ?_
      · exact PureBnd.ofStatic hWin _ rfl
      · exact PureBnd.ofStatic hWin _ rfl
  refine KCOK.caseOpt
    (Qe := fun (ρ : Env (liftCtx (Pt := Pt) (CryptoVerification.E2E.Costed.spqrEpochLinkT ::
      .prod CryptoVerification.E2E.Costed.U64
        (.prod (.list CryptoVerification.E2E.Costed.spqrEpochLinkT) .nat) :: .nat ::
      .prod CryptoVerification.E2E.Costed.spqrChainT CryptoVerification.E2E.Costed.U64 :: Γ))) o =>
      o = (envHd ρ).1)
    (KEOK.struct _ rfl fun ρ _ => by rcases ρ with _ | ⟨lk, _⟩; exact (rfl : lk.1 = lk.1))
    (KCOK.conseq (B := 0) (KCOK.ret (KEOK.struct _ rfl fun _ _ _ h => nomatch h))
      (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)) ?_
  dsimp only [liftE2EExpr]
  refine KCOK.bind (KCOK.ret (nextKey_keok hWin hℓ hcap (L := 6000000) (N := 6100000) (by norm_num)
    hNk _ (KEOK.struct _ rfl fun ρ h => by
      rcases ρ with _ | ⟨d, _ | ⟨lk, _ | ⟨res, _⟩⟩⟩
      have hll := h.1.1.2
      have hget : (res.2.1.take 4)[res.2.2]? = some lk := h.1.2.symm
      exact hll.2 lk (List.mem_of_mem_take (List.mem_of_getElem? hget)) d h.2.symm))) ?_
  refine KCOK.caseOpt
    (Qe := fun _ y => ∀ (o : List (BitVec 8) × BitVec 32 × BitVec 256), y = some o → bLen ℓ Pt o.1 ≤ 768)
    (KEOK.struct _ rfl fun ρ h => by rcases ρ with _ | ⟨y, _⟩; exact h.2)
    (KCOK.conseq (B := 0) (KCOK.ret (KEOK.struct _ rfl fun _ _ _ h => nomatch h))
      (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)) ?_
  refine KCOK.ret (PureBnd.toKEOK_post ?hskRet fun ρ h v hv => by
      rcases ρ with _ | ⟨nk, _ | ⟨y₀, _ | ⟨d, _ | ⟨lk, _ | ⟨res, _ | ⟨idx₀, _ | ⟨⟨c, ep₀⟩, ρ₀⟩⟩⟩⟩⟩⟩⟩
      injection hv with hv'; subst hv'
      have hch : ChainK ℓ Pt c := h.1.1.1.1.1.1.1.2
      have hll : LinkListOK ℓ Pt c.2.2.1 res.2.1 := h.1.1.1.1.2
      have hlk : (res.2.1.take 4)[res.2.2]? = some lk := h.1.1.1.2.symm
      have hd : lk.1 = some d := h.1.1.2.symm
      have hnk : bLen ℓ Pt nk.1 ≤ 1024 := (h.2 nk rfl).trans (by norm_num)
      have hcj := chain_set_send_joinK c hch res.2.1 hll res.2.2 lk hlk d hd nk.2.1 nk.1 hnk res.1
      dsimp only [liftE2EExpr, Expr.v0, Expr.v2, Expr.v3, Expr.v4, Expr.v6, liftVar, Expr.eval, Env.get]
      convert hcj using 4
      · rfl
      · rfl
      · have h4 : (res.2.1.take 4).length ≤ 4 := List.length_take_le 4 _
        have he := eval_listSetExpr (O := drOO ℓ MP) (t := CryptoVerification.E2E.Costed.spqrEpochLinkT) 4
          (idx := .var .zero) (val := .var (.succ .zero)) (l := .var (.succ (.succ .zero)))
          (.cons res.2.2 (.cons (some (nk.2.1, (nk.1, d.2.2)), lk.2) (.cons (res.2.1.take 4) .nil)))
          (by dsimp only [Expr.eval, Env.get]; exact h4)
        simp only [listSetExpr, liftE2EExpr, Expr.v0, Expr.v1, Expr.v2, Expr.v3, liftVar,
          Expr.eval, Env.get, List.take_take] at he ⊢
        exact (he : _ = _)
      · rfl)
  case hskRet =>
    refine PureBnd.some (PureBnd.pair (Ba := 0) (Bb := 0)
      (PureBnd.pair (Ba := 0) (Bb := 0) (PureBnd.ofStatic hWin _ rfl)
        (PureBnd.pair (Ba := 0) (Bb := 0) (PureBnd.ofStatic hWin _ rfl)
          (PureBnd.pair (Ba := 0) (Bb := 0)
            (pureBnd_listSet hWin 4 (by norm_num) (Bi := 0) (Bv := 0) (Bl := 0)
              (PureBnd.ofStatic hWin _ rfl) (PureBnd.ofStatic hWin _ rfl) (PureBnd.ofStatic hWin _ rfl))
            (PureBnd.ofStatic hWin _ rfl))))
      (PureBnd.ofStatic hWin _ rfl))

private theorem spqrRunSendChain_kcok (hℓ : ℓ < 10 ^ 6)
    (hcap : cap ≤ 2 ^ 30) {BqFromVn BqAdd BqNk : ℕ}
    (hFromVn : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainFromVn 6100000 BqFromVn)
    (hAdd : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainAddEpoch 6100000 BqAdd)
    (hNk : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainNextKey 6100000 BqNk)
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (vn? : Expr (drOO ℓ MP) Γ (.opt CryptoVerification.E2E.Costed.spqrVnT))
    (ch? : Expr (drOO ℓ MP) Γ (.opt CryptoVerification.E2E.Costed.spqrChainT))
    (epSec? : Expr (drOO ℓ MP) Γ (.opt (.prod CryptoVerification.E2E.Costed.U64 CryptoVerification.E2E.Costed.BV256)))
    (msgEpoch : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.U64) {Bvn Bch Bep Bme : ℕ}
    (hvn : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr vn?)
      (fun _ v => Sat (aEnc ℓ Pt) (.opt spqrVnT) (spqrVnWorkShpK ℓ Pt) v) Bvn)
    (hch : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr ch?)
      (fun _ c => ∀ ch, c = some ch → ChainK ℓ Pt ch) Bch)
    (hep : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr epSec?) (fun _ _ => True) Bep)
    (hme : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr msgEpoch) (fun _ _ => True) Bme) :
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (liftDrC S ℓ MP (spqrRunSendChainComp (drIe ℓ) vn? ch? epSec? msgEpoch))
      (fun _ y => ∀ v, y = some v → ChainJoinK ℓ Pt v.1)
      (Bvn + Bch + Bep + Bme + 25000000 + BqFromVn + BqAdd + BqNk) := by
  unfold spqrRunSendChainComp liftDrC; simp only [liftE2ECoinComp]
  refine KCOK.conseq (B := ((Bvn + Bch) + (Bep + Bme)) +
      ((0 + 0 + BqFromVn) + (0 + ((0 + 0 + BqAdd) + (0 + (20000 + (0 + 20000 + 20000000 + BqNk)))))))
    ?_ (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)
  refine KCOK.bind (KCOK.ret (KEOK.pair (KEOK.pair hvn hch) (KEOK.pair hep hme))) ?_
  refine KCOK.bind (spqrResolveChain_kcok hWin hℓ hcap hFromVn (.fst (.fst .v0)) (.snd (.fst .v0))
    (KEOK.struct _ rfl fun ρ h => by rcases ρ with _ | ⟨x, _⟩; exact h.2.1.1)
    (KEOK.struct _ rfl fun ρ h => by rcases ρ with _ | ⟨x, _⟩; exact h.2.1.2)) ?_
  refine KCOK.caseOpt
    (Qe := fun _ c? => ∀ ch, c? = some ch → ChainK ℓ Pt ch)
    (KEOK.struct _ rfl fun ρ h => by rcases ρ with _ | ⟨c?, _⟩; exact h.2)
    (KCOK.conseq (B := 0) (KCOK.ret (KEOK.struct _ rfl fun _ _ _ h => nomatch h))
      (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)) ?_
  refine KCOK.bind (spqrAddEpochOpt_kcok hWin hℓ hcap hAdd .v0 (.fst (.snd .v2))
    (KEOK.struct _ rfl fun ρ h => by rcases ρ with _ | ⟨c, _⟩; exact h.2 c rfl)
    (KEOK.struct _ rfl fun _ _ => trivial)) ?_
  refine KCOK.caseOpt
    (Qe := fun _ c? => ∀ ch, c? = some ch → ChainK ℓ Pt ch)
    (KEOK.struct _ rfl fun ρ h => by rcases ρ with _ | ⟨c?, _⟩; exact h.2)
    (KCOK.conseq (B := 0) (KCOK.ret (KEOK.struct _ rfl fun _ _ _ h => nomatch h))
      (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)) ?_
  refine KCOK.ite (Qb := fun _ _ => True) (KEOK.ofStatic_true hWin _ rfl (by norm_num))
    (KCOK.conseq (B := 0) (KCOK.ret (KEOK.struct _ rfl fun _ _ _ h => nomatch h))
      (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)) ?_
  let Γ' : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)) :=
    CryptoVerification.E2E.Costed.spqrChainT ::
    .opt CryptoVerification.E2E.Costed.spqrChainT ::
    CryptoVerification.E2E.Costed.spqrChainT ::
    .opt CryptoVerification.E2E.Costed.spqrChainT ::
    .prod (.prod (.opt CryptoVerification.E2E.Costed.spqrVnT) (.opt CryptoVerification.E2E.Costed.spqrChainT))
      (.prod (.opt (.prod CryptoVerification.E2E.Costed.U64 CryptoVerification.E2E.Costed.BV256))
        CryptoVerification.E2E.Costed.U64) :: Γ
  apply liftDrC_kcok (Γ := Γ')
  refine spqrChainSendKey_kcok (Γ := Γ') hWin hℓ hcap hNk .v0
    (e2ePureOp .u64Sub (.pair (.snd (.snd .v4)) (e2ePureOp (.u64Lit 1#64) .unit))) (Bch := 0) (Bep := 20000) ?_ ?_
  · exact KEOK.struct (B := 0) _ rfl fun ρ h => by rcases ρ with _ | ⟨c, _⟩; exact h.1.2 c rfl
  · exact KEOK.ofStatic_true hWin _ rfl (by norm_num)

end SpqrSend

/-- **`KCOK` certificate for `spqrSendComp`.** -/
theorem spqrSend_kcok_of {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [Zero Pt] {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w)
    (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {BqBraid BqFromVn BqAdd BqNk : ℕ}
    (hBraid : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrBraidSend 1050000 BqBraid)
    (hFromVn : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainFromVn 6100000 BqFromVn)
    (hAdd : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainAddEpoch 6100000 BqAdd)
    (hNk : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainNextKey 6100000 BqNk)
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (e : Expr (drOO ℓ MP) Γ
      (.prod (CryptoVerification.E2E.Costed.B 32) CryptoVerification.E2E.Costed.BV512))
    {Be : ℕ}
    (he : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr e)
      (fun _ x => bLen ℓ Pt x.1 ≤ 2 ^ 25) Be) :
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (liftDrC S ℓ MP (spqrSendComp (drIe ℓ) e))
      (fun _ y => ∀ v, y = some v →
        Sat (aEnc ℓ Pt) (B 32) (11000, 9 * 352000 + 1) v.1 ∧ bLen ℓ Pt v.2.2 ≤ 865)
      (Be + 10700000000 + BqBraid + BqFromVn + BqAdd + BqNk) := by
  unfold spqrSendComp spqrBraidSendC liftDrC; simp only [liftE2ECoinComp]
  refine KCOK.conseq (B := Be + ((0 + 400000000) +
      (0 + max 150000 ((0 + BqBraid) + (0 + ((0 + 0 + 0 + 0 + 25000000 + BqFromVn + BqAdd + BqNk) +
        (0 + ((0 + 10200000000) + (0 + (0 + 6000000))))))))))
    ?_ (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)
  refine KCOK.bind (KCOK.ret he) ?_
  refine KCOK.caseOpt
    (Qe := fun _ o => Sat (aEnc ℓ Pt) (.opt spqrStatePartsT) spqrStatePartsConstShp o)
    ?hsplitS
    (KCOK.conseq (B := 0) (KCOK.ret (KEOK.struct _ rfl fun _ _ _ h => nomatch h))
      (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)) ?_
  case hsplitS =>
    exact KEOK.conseq (KEOK.spqrStateSplit hWin hPt
      (ExprOps.mono (fun _ hf => hf.elim) _ (isStruct_noOps _ rfl))
      (KEOK.struct _ rfl fun ρ h => by
        rcases ρ with _ | ⟨x, _⟩
        have hb : 9 * x.1.length + 1 ≤ 2 ^ 25 := aEnc_bytes_length ℓ Pt 32 x.1 ▸ h.2
        have h25 : (2 : ℕ) ^ 25 = 33554432 := by norm_num
        have h22 : (2 : ℕ) ^ 22 = 4194304 := by norm_num
        change x.1.length ≤ 2 ^ 22; omega))
      (fun _ h _ => h) (fun _ _ _ _ h => h.1) le_rfl
  refine KCOK.caseOpt
    (Qe := fun _ o => ∀ v1, o = some v1 → bLen ℓ Pt v1 ≤ 2 ^ 20)
    (KEOK.struct _ rfl fun ρ h v1 hv1 => by
      rcases ρ with _ | ⟨p, _⟩
      have h1 := h.2.1; simp only [envHd] at h1; change p.1 = some v1 at hv1; rw [hv1] at h1
      exact h1.2.trans (by unfold spqrStatePartsConstShp; norm_num))
    (KCOK.conseq (B := 150000) (KCOK.ret (((PureBnd.ofStatic hWin _ rfl).mono (by norm_num)).toKEOK_post
      fun _ _ v hv => by
        injection hv with hv'; subst hv'
        refine ⟨⟨by change (([] : List (BitVec 8)).length + 31) / 32 ≤ 11000; simp, ?_⟩, ?_⟩
        · change (aEnc ℓ Pt (.bytes 32) []).length ≤ 9 * 352000 + 1
          rw [aEnc_bytes_length, List.length_nil]; omega
        · change (aEnc ℓ Pt (.bytes 32) []).length ≤ 865
          rw [aEnc_bytes_length, List.length_nil]; omega))
      (fun _ h _ => h) (fun _ _ _ _ h => h) (le_max_left _ _))
    (KCOK.conseq (B := (0 + BqBraid) + (0 + ((0 + 0 + 0 + 0 + 25000000 + BqFromVn + BqAdd + BqNk) +
        (0 + ((0 + 10200000000) + (0 + (0 + 6000000)))))))
      ?_ (fun _ h _ => h) (fun _ _ _ _ h => h) (le_max_right _ _))
  dsimp only [liftE2EExpr]
  refine KCOK.bind (KCOK.ret (KEOK.spqrTabled hWin hℓ hcap .spqrBraidSend hBraid _
    (Qa := fun _ x => bLen ℓ Pt x.1 ≤ 2 ^ 20)
    (Q := fun _ y => ∀ (br : List (BitVec 8) × BitVec 64 × Option (BitVec 64 × BitVec 256) × List (BitVec 8)),
      y.2 = some br → bLen ℓ Pt br.1 ≤ 2 ^ 20 ∧ (aEnc ℓ Pt (.bytes 64) br.2.2.2).length ≤ 2 ^ 20)
    (KEOK.struct _ rfl fun ρ h => by rcases ρ with _ | ⟨v1, _⟩; exact h.2 v1 rfl)
    (fun _ x _ hx => spqrBraidSend_toQ_len_le x hx)
    (fun _ _ y _ _ hsy br hbr => by
      rcases y with ⟨_, y2⟩; dsimp only at hbr; subst hbr
      have hcap_le : e2eOpGuardCap ℓ (spqrAOp ℓ MP .spqrBraidSend) ≤ 2 ^ 20 := by
        unfold e2eOpGuardCap; norm_num
      exact ⟨hsy.2.1.2.trans hcap_le, hsy.2.2.2.2.2.trans hcap_le⟩))) ?_
  refine KCOK.caseOpt
    (Qe := fun _ o => ∀ (br : List (BitVec 8) × BitVec 64 × Option (BitVec 64 × BitVec 256) × List (BitVec 8)),
      o = some br → bLen ℓ Pt br.1 ≤ 2 ^ 20 ∧ (aEnc ℓ Pt (.bytes 64) br.2.2.2).length ≤ 2 ^ 20)
    (KEOK.struct _ rfl fun ρ h => by rcases ρ with _ | ⟨y, _⟩; exact h.2)
    (KCOK.conseq (B := 0) (KCOK.ret (KEOK.struct _ rfl fun _ _ _ h => nomatch h))
      (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)) ?_
  refine KCOK.bind
    (Qa := fun _ y => ∀ (v : (spqrChainT (ℓ := ℓ) (Pt := Pt)).denote × BitVec 32 × BitVec 256),
      y = some v → ChainJoinK ℓ Pt v.1)
    ?hrunS ?_
  case hrunS =>
    let Γ' : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)) :=
      .prod (CryptoVerification.E2E.Costed.B 32) (.prod CryptoVerification.E2E.Costed.U64
        (.prod (.opt (.prod CryptoVerification.E2E.Costed.U64 CryptoVerification.E2E.Costed.BV256))
          (CryptoVerification.E2E.Costed.B 64))) ::
      .prod .bool (.opt (.prod (CryptoVerification.E2E.Costed.B 32) (.prod CryptoVerification.E2E.Costed.U64
        (.prod (.opt (.prod CryptoVerification.E2E.Costed.U64 CryptoVerification.E2E.Costed.BV256))
          (CryptoVerification.E2E.Costed.B 64))))) ::
      CryptoVerification.E2E.Costed.B 32 ::
      CryptoVerification.E2E.Costed.spqrStatePartsT ::
      .prod (CryptoVerification.E2E.Costed.B 32) CryptoVerification.E2E.Costed.BV512 :: Γ
    apply liftDrC_kcok (Γ := Γ')
    refine spqrRunSendChain_kcok (Γ := Γ') hWin hℓ hcap hFromVn hAdd hNk
      (.fst (.snd .v3)) (.snd (.snd .v3)) (.fst (.snd (.snd .v0))) (.fst (.snd .v0))
      (Bvn := 0) (Bch := 0) (Bep := 0) (Bme := 0) ?_ ?_ ?_ ?_
    · exact KEOK.struct _ rfl fun ρ h => by
        rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨parts, _⟩⟩⟩⟩; exact h.1.1.1.2.2.1
    · exact KEOK.struct _ rfl fun ρ h ch hch => by
        rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨parts, _⟩⟩⟩⟩
        have hs := h.1.1.1.2.2.2; simp only [envHd, envTl] at hs; change parts.2.2 = some ch at hch; rw [hch] at hs
        exact chainK_of_constShp hs
    · exact KEOK.struct _ rfl fun _ _ => trivial
    · exact KEOK.struct _ rfl fun _ _ => trivial
  refine KCOK.caseOpt
    (Qe := fun _ y => ∀ (v : (spqrChainT (ℓ := ℓ) (Pt := Pt)).denote × BitVec 32 × BitVec 256),
      y = some v → ChainJoinK ℓ Pt v.1)
    (KEOK.struct _ rfl fun ρ h => by rcases ρ with _ | ⟨y, _⟩; exact h.2)
    (KCOK.conseq (B := 0) (KCOK.ret (KEOK.struct _ rfl fun _ _ _ h => nomatch h))
      (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)) ?_
  refine KCOK.ret (KEOK.conseq (keok_some_pure
    (by exact ⟨⟨trivial, ExprOps.mono (fun _ hf => hf.elim) _ (isStruct_noOps _ rfl)⟩,
          ExprOps.mono (fun _ hf => hf.elim) _ (isStruct_noOps _ rfl),
          ⟨trivial, ExprOps.mono (fun _ hf => hf.elim) _ (isStruct_noOps _ rfl)⟩⟩)
    (KEOK.pair
      (KEOK.conseq (KEOK.spqrStateJoin hWin
        (ExprOps.mono (fun _ hf => hf.elim) _ (isStruct_noOps _ rfl))
        (KEOK.struct _ rfl fun ρ h => by
          rcases ρ with _ | ⟨rc, _ | ⟨_, _ | ⟨br, _ | ⟨_, _ | ⟨_, _ | ⟨parts, _⟩⟩⟩⟩⟩⟩
          have hbr := h.1.1.2 br rfl
          exact spqrStateParts_io_le_join ℓ Pt (some br.1, (parts.2.1, some rc.1))
            (fun b hb => Option.some.inj hb ▸ hbr.1) h.1.1.1.1.1.2.2.1
            (fun c hc => Option.some.inj hc ▸ h.2 rc rfl)))
        (fun _ h _ => h) (fun _ _ _ _ h => h.1) le_rfl)
      (KEOK.pair (Qa := fun _ _ => True) (Qb := fun _ y => bLen ℓ Pt y ≤ 865)
        (KEOK.struct _ rfl fun _ _ => trivial) ?hasm)))
    (fun _ h _ => h) (fun _ _ _ _ h v hv => ⟨(h v hv).1, (h v hv).2.2⟩) le_rfl)
  case hasm =>
    try dsimp only [liftE2EExpr]
    refine (pureBnd_spqrAssembleMsg hWin (PureBnd.ofStatic hWin _ rfl) fun ρ h => by
      rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨br, _ | ⟨_, _⟩⟩⟩⟩
      exact (h.1.1.2 br rfl).2).toKEOK_post fun _ _ => by
        refine (le_of_eq (aEnc_bytes_length ℓ Pt 32 _)).trans ?_
        have h96 : ∀ x, 9 * (ReductionDsl.AtomicPureOp.eval ℓ Pt .spqrAssembleMsg x).length + 1 ≤ 865 :=
          fun x => by
            have : (ReductionDsl.AtomicPureOp.eval ℓ Pt .spqrAssembleMsg x).length ≤ 96 :=
              List.length_take_le (32 * 3) _
            omega
        dsimp only [Expr.eval, atomicE2EOps, ReductionDsl.atomicAdapterOps, ReductionDsl.Ops.sum, Sum.elim]
        exact h96 _

end Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindSpqr
