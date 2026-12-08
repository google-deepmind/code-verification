/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`SpqrRecvKCOKStmt`, `SpqrQryOK`, `bLen`, `drIe`, `drOO`, `liftDrC` in exports)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSpqrRecvKCOK
-- proof-setup: allow-public-import (`spqrSendComp` in exported `spqrSend_kcok_of`)
public import Computational.Proofs.E2E.Dsl.SpqrSimSend
-- proof-setup: allow-public-import (`e2eOpGuardCap`, `ofCapAndNat` in exported `KEOK.spqrTabledD`)
public import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
-- proof-setup: allow-public-import (`ofCapAndNat` in exported `KEOK.spqrTabledD`)
public import Computational.Proofs.WordRAM.Session.SessLiftSOK
-- proof-setup: allow-public-import (`compKindQueryCode17`, `KEOK`, `KCOK` in exports)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr
-- proof-setup: allow-public-import (`hwFour` in exported `XQ17` bounds)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
import Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter
import Computational.Proofs.E2E.Dsl.SpqrSimChain
import Computational.Proofs.E2E.Dsl.SpqrSimHist
import Computational.Proofs.E2E.Dsl.SpqrSimRecv
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompCompileOpsOn
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKiQueryOkKEOKRo
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindV2Base
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.Inst2
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Native.DesCost
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLay
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.OuterDFSimHooks

/-!
# V2 Unified SPQR Send/Receive, Sharp `XQ17`, & `PureBnd` Engine (`HaltedKindV2Spqr`)

Untrusted, proofs only (`std3` axioms, `0` option raises). Supersedes
`AutoCompHaltedKindSpqr`, `HaltedKindXQSpqrSharp`, and `HaltedKindDlBraidKEOK` on top of
`HaltedKindV2Base`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindV2Spqr

open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.SignalPqxdh (Primitives Setup keyIndSpec)
open _root_.CryptoGames.LibsignalSession (Crypto)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E.Costed (e2eSig)
private abbrev Costed.U8 {ℓ : ℕ} := CryptoVerification.E2E.Costed.U8 (ℓ := ℓ)
private abbrev Costed.U32 {ℓ : ℕ} := CryptoVerification.E2E.Costed.U32 (ℓ := ℓ)
private abbrev Costed.U64 {ℓ : ℕ} := CryptoVerification.E2E.Costed.U64 (ℓ := ℓ)
private abbrev Costed.B {ℓ : ℕ} := CryptoVerification.E2E.Costed.B (ℓ := ℓ)
private abbrev Costed.BV256 {ℓ : ℕ} := CryptoVerification.E2E.Costed.BV256 (ℓ := ℓ)
private abbrev Costed.BV512 {ℓ : ℕ} := CryptoVerification.E2E.Costed.BV512 (ℓ := ℓ)
private abbrev Costed.spqrChainT {ℓ : ℕ} := CryptoVerification.E2E.Costed.spqrChainT (ℓ := ℓ)
private abbrev Costed.spqrDirT {ℓ : ℕ} := CryptoVerification.E2E.Costed.spqrDirT (ℓ := ℓ)
private abbrev Costed.spqrEpochLinkT {ℓ : ℕ} := CryptoVerification.E2E.Costed.spqrEpochLinkT (ℓ := ℓ)
private abbrev Costed.spqrPrevEntryT {ℓ : ℕ} := CryptoVerification.E2E.Costed.spqrPrevEntryT (ℓ := ℓ)
private abbrev Costed.spqrStatePartsT {ℓ : ℕ} := CryptoVerification.E2E.Costed.spqrStatePartsT (ℓ := ℓ)
private abbrev Costed.spqrVnT {ℓ : ℕ} := CryptoVerification.E2E.Costed.spqrVnT (ℓ := ℓ)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (AtomicPureOp AtomicSort AtomicSpqrKemOp AtomicSymOp B BV256 Comp Env
  Expr PU32 Ty U8 U32 U64 atomicE2EOps atomicPureOps atomicSig spqrChainT spqrDirT spqrEpochLinkT
  spqrParamsT spqrPrevEntryT spqrStatePartsT spqrVnT)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (castExprTy liftE2ECoinComp liftE2EExpr
  liftE2EOp)
open Computational.Proofs.E2E.Dsl.SpqrSimChain (clearLinkSendNext clearLinkSendNextExpr
  clearSendPrefixV eval_linksClearSendPrefixExpr eval_listDropExpr eval_listGetExpr eval_listSetExpr
  linksClearSendPrefixExpr listDropExpr listGetExpr listSetExpr spqrAddEpochOptComp spqrBraidRecvC
  spqrBraidSendC spqrChainAddEpochC spqrChainFromVnC spqrChainNextKeyC spqrChainSendKeyComp
  spqrEpochIdxExpr spqrNegotiateInitC spqrResolveChainComp)
open Computational.Proofs.E2E.Dsl.SpqrSimHist (spqrChainRecvKeyComp spqrDirKeyComp spqrDirKeyFwdComp
  spqrKeyAdvanceComp spqrKeyAdvanceFuelComp spqrKeyAdvanceStep spqrListRevExpr spqrPrevGcExpr
  spqrPrevGcFuelExpr spqrPrevGetExpr spqrPrevGetFuelExpr)
open Computational.Proofs.E2E.Dsl.SpqrSimRecv (spqrRecvComp spqrRecvGreaterComp
  spqrRecvPrepStateComp spqrRecvV1BodyComp spqrRunRecvChainComp)
open Computational.Proofs.E2E.Dsl.SpqrSimSend (spqrRunSendChainComp spqrSendComp)
open Computational.Proofs.E2E.Dsl.TablesHonest (e2ePureOp)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftTy liftVar)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork foldrX foldrX_le_mul loopX_le_mul)
open Computational.Proofs.ReductionDsl.OpQuery (liftIface withOpQ)
open Computational.Proofs.ReductionDsl.OpQuery.Iface (addRest)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (e2eIface e2eRawTbl modelRawTbl)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (ExprOps.mono)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compSz)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Interface (ValFitsW exprFitsW opFitsK)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat Shp)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (NSerS compKindQueryCode
  compKindQueryCode_XQ_static_le e2eOpCod_adm e2eOpGuardCap e2eOpRawExt e2eOpSer e2eOpSer_bits
  layKB layK_sLay_le noTblSer_bits sessOpTagBits_len_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (KCOK.bind KCOK.conseq
  KCOK.iter_pure KCOK.ret KEOK.conseq KEOK.spqrParsePreamble KEOK.spqrStateJoin KEOK.spqrStateSplit
  spqrChainT_io_le_layEnc)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKiQueryOkKEOKRo (KEOK.mono KEOK.struct
  isStruct_noOps)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi (
  exprFitsW_pureifyExpr exprOps_noOps_pureifyExpr exprWork_eq_zero_of_noOps)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSOKD (ramWordWindow_ge64)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (pureifyExpr pureifyExpr_eval
  rkPureOpW rkPureOpW_le_1600)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KCOK KCOK.caseOpt KCOK.ite
  KEOK KEOK.pair KEOK.pure compKindQueryCode17 xq17_op_eq)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSpqrRecvKCOK (SpqrQryOK
  SpqrRecvKCOKStmt bLen drIe drOO liftDrC spqrAOp spqrAOp_tabled spqrKTag spqrRecvAddA
  spqrRecvBudget spqrRecvConstK spqrRecvCrkA spqrRecvGlueK spqrRecvJoinK spqrRecvPrepA spqrRecvResA
  spqrRecvSlope)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindV2Base (KEOK.some KEOK.tabledOpLay
  bits_le_of_le_pow fits_of_lt64 fits_opFitsK_of_le40 isZeroWork isZeroWork_fits isZeroWork_noOps
  layEnc_base layEnc_bool layEnc_opt_none layEnc_opt_some layEnc_prod sessDomSer_noNat_time_le
  xq17_static_t24_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (hwFour)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindBij compKindIface
  e2eKeyIndTargetIfaceR e2eKeyIndWireBijR hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (isNonHmacE2EOp)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsPureE2EOp exprUnInl)
open Computational.Proofs.WordRAM.Native.DesCost (layK)
open Computational.Proofs.WordRAM.Native.Layout (layEnc layEncList)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl)
open Computational.Proofs.WordRAM.Native.SessLay (sLay sLay_layEnc)
open Computational.Proofs.WordRAM.Native.SessQuerySer (prefixedFlatSer_bits regQ_ge13 sessDomTy
  sessDom_noTbl sessDom_tyFlat sessOpFlat sessOpTagBits)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.WordRAM.Session.OuterDFSimHooks (spqrStatePartsConstShp)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length aEnc_pbytes_length
  ofCapAndNat)

/-! ## §1. Compact `PureBnd`, `staticPureBound`, & SPQR Tabled-Op Combinators -/

private abbrev AExpr (ℓ : ℕ) {Pt : Type} (MP : ModelPrimArgs ℓ Pt) :=
  Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)

section PureBndEngine

/-- Pure expression fit-and-work certificate on precondition `P` at budget `B`. -/
@[expose] def PureBnd (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t)
    (P : Env Γ → Prop) (B : ℕ) : Prop :=
  ∃ hp : ExprOps IsPureE2EOp e, ∀ ρ, P ρ →
    exprFitsW w (aEnc ℓ Pt) (pureifyExpr e hp) ρ ∧
    exprWork (rkPureOpW ℓ Pt w) (pureifyExpr e hp) ρ ≤ B

variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}
  {hWin : RAMWordWindow w}
  {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}

local notation "AE" => Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)

theorem KCOK.mono {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (_root_.ReductionDsl.e2eKeyIndTargetIface S ℓ Pt) Γ t}
    {Q : Env Γ → t.denote → Prop} {B B' : ℕ}
    (h : KCOK S ℓ w cap MP hWin qc Q_dom P c Q B) (hB : B ≤ B') :
    KCOK S ℓ w cap MP hWin qc Q_dom P c Q B' :=
  KCOK.conseq h (fun _ hp _ => hp) (fun _ _ _ _ hq => hq) hB

theorem PureBnd.toKEOK {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {e : AE Γ t} {P : Env Γ → Prop} {B : ℕ} (h : PureBnd ℓ w Pt MP e P B) :
    KEOK S ℓ w cap MP hWin qc Q_dom P e (fun ρ y => y = e.eval ρ) B := by
  obtain ⟨hp, hb⟩ := h
  exact KEOK.pure e hp (fun ρ hP _ => (hb ρ hP).1) (fun _ _ _ => rfl) (fun ρ hP _ => (hb ρ hP).2)

theorem PureBnd.toKEOK_post {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {e : AE Γ t} {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (h : PureBnd ℓ w Pt MP e P B) (hq : ∀ ρ, P ρ → Q ρ (e.eval ρ)) :
    KEOK S ℓ w cap MP hWin qc Q_dom P e Q B :=
  KEOK.conseq h.toKEOK (fun _ hp _ => hp) (fun ρ _ hp _ hy => hy ▸ hq ρ hp) le_rfl

theorem PureBnd.conseq {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {e : AE Γ t} {P₁ P₂ : Env Γ → Prop} {B₁ B₂ : ℕ}
    (h : PureBnd ℓ w Pt MP e P₁ B₁) (hP : ∀ ρ, P₂ ρ → P₁ ρ) (hB : B₁ ≤ B₂) :
    PureBnd ℓ w Pt MP e P₂ B₂ := by
  obtain ⟨hp, hb⟩ := h
  exact ⟨hp, fun ρ h2 => ⟨(hb ρ (hP ρ h2)).1, (hb ρ (hP ρ h2)).2.trans hB⟩⟩

theorem PureBnd.mono {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {e : AE Γ t} {P : Env Γ → Prop} {B₁ B₂ : ℕ}
    (h : PureBnd ℓ w Pt MP e P B₁) (hB : B₁ ≤ B₂) :
    PureBnd ℓ w Pt MP e P B₂ :=
  h.conseq (fun _ hp => hp) hB

private theorem PureBnd.zw (hWin : RAMWordWindow w) {Γ : List (Ty (atomicSig ℓ Pt))}
    {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop} (e : AE Γ t) (h : isZeroWork e = true) :
    PureBnd ℓ w Pt MP e P 0 := by
  have h0 := isZeroWork_noOps e h
  have hp : ExprOps IsPureE2EOp e := ExprOps.mono (fun _ hf => hf.elim) e h0
  exact ⟨hp, fun ρ _ => ⟨by rw [exprFitsW_pureifyExpr]; exact isZeroWork_fits w (fits_of_lt64 hWin (by decide)) _ e ρ h,
    (exprWork_eq_zero_of_noOps _ _ ρ (exprOps_noOps_pureifyExpr e hp h0)).le⟩⟩

theorem PureBnd.nat {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} (n : ℕ)
    (hn : Fits w n) : PureBnd ℓ w Pt MP (.nat n : AE Γ .nat) P 0 :=
  ⟨trivial, fun _ _ => ⟨hn, le_rfl⟩⟩

theorem PureBnd.snd {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {e : AE Γ (.prod a b)} {P : Env Γ → Prop} {B : ℕ} (h : PureBnd ℓ w Pt MP e P B) :
    PureBnd ℓ w Pt MP (.snd e) P B := h

theorem PureBnd.some {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    {e : AE Γ a} {P : Env Γ → Prop} {B : ℕ} (h : PureBnd ℓ w Pt MP e P B) :
    PureBnd ℓ w Pt MP (.some e) P B := h

theorem PureBnd.not {Γ : List (Ty (atomicSig ℓ Pt))}
    {e : AE Γ .bool} {P : Env Γ → Prop} {B : ℕ} (h : PureBnd ℓ w Pt MP e P B) :
    PureBnd ℓ w Pt MP (.not e) P B := h

theorem PureBnd.pair {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {ea : AE Γ a} {eb : AE Γ b} {P : Env Γ → Prop} {Ba Bb : ℕ}
    (ha : PureBnd ℓ w Pt MP ea P Ba) (hb : PureBnd ℓ w Pt MP eb P Bb) :
    PureBnd ℓ w Pt MP (.pair ea eb) P (Ba + Bb) := by
  obtain ⟨hpa, hba⟩ := ha
  obtain ⟨hpb, hbb⟩ := hb
  exact ⟨⟨hpa, hpb⟩, fun ρ hP => ⟨⟨(hba ρ hP).1, (hbb ρ hP).1⟩, Nat.add_le_add (hba ρ hP).2 (hbb ρ hP).2⟩⟩

theorem PureBnd.eqN {Γ : List (Ty (atomicSig ℓ Pt))}
    {ea eb : AE Γ .nat} {P : Env Γ → Prop} {Ba Bb : ℕ}
    (ha : PureBnd ℓ w Pt MP ea P Ba) (hb : PureBnd ℓ w Pt MP eb P Bb) :
    PureBnd ℓ w Pt MP (.eqN ea eb) P (Ba + Bb) := by
  obtain ⟨hpa, hba⟩ := ha
  obtain ⟨hpb, hbb⟩ := hb
  exact ⟨⟨hpa, hpb⟩, fun ρ hP => ⟨⟨(hba ρ hP).1, (hbb ρ hP).1⟩, Nat.add_le_add (hba ρ hP).2 (hbb ρ hP).2⟩⟩

theorem PureBnd.and {Γ : List (Ty (atomicSig ℓ Pt))}
    {ea eb : AE Γ .bool} {P : Env Γ → Prop} {Ba Bb : ℕ}
    (ha : PureBnd ℓ w Pt MP ea P Ba) (hb : PureBnd ℓ w Pt MP eb P Bb) :
    PureBnd ℓ w Pt MP (.and ea eb) P (Ba + Bb) := by
  obtain ⟨hpa, hba⟩ := ha
  obtain ⟨hpb, hbb⟩ := hb
  exact ⟨⟨hpa, hpb⟩, fun ρ hP => ⟨⟨(hba ρ hP).1, (hbb ρ hP).1⟩, Nat.add_le_add (hba ρ hP).2 (hbb ρ hP).2⟩⟩

theorem PureBnd.take {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    {en : AE Γ .nat} {el : AE Γ (.list a)} {P : Env Γ → Prop} {Bn Bl : ℕ}
    (hn : PureBnd ℓ w Pt MP en P Bn) (hl : PureBnd ℓ w Pt MP el P Bl) :
    PureBnd ℓ w Pt MP (.take en el) P (Bn + Bl) := by
  obtain ⟨hpn, hbn⟩ := hn
  obtain ⟨hpl, hbl⟩ := hl
  exact ⟨⟨hpn, hpl⟩, fun ρ hP => ⟨⟨(hbn ρ hP).1, (hbl ρ hP).1⟩, Nat.add_le_add (hbn ρ hP).2 (hbl ρ hP).2⟩⟩

theorem PureBnd.add {Γ : List (Ty (atomicSig ℓ Pt))} {ea eb : AE Γ .nat}
    {P : Env Γ → Prop} {Ba Bb : ℕ}
    (ha : PureBnd ℓ w Pt MP ea P Ba) (hb : PureBnd ℓ w Pt MP eb P Bb)
    (hfit : ∀ ρ, P ρ → Fits w (ea.eval ρ + eb.eval ρ)) :
    PureBnd ℓ w Pt MP (.add ea eb) P (Ba + Bb) := by
  obtain ⟨hpa, hba⟩ := ha
  obtain ⟨hpb, hbb⟩ := hb
  refine ⟨⟨hpa, hpb⟩, fun ρ hP => ⟨⟨(hba ρ hP).1, (hbb ρ hP).1, ?_⟩,
    Nat.add_le_add (hba ρ hP).2 (hbb ρ hP).2⟩⟩
  change Fits w ((pureifyExpr ea hpa).eval ρ + (pureifyExpr eb hpb).eval ρ)
  rw [pureifyExpr_eval, pureifyExpr_eval]
  exact hfit ρ hP

theorem PureBnd.mulK {Γ : List (Ty (atomicSig ℓ Pt))} (k : ℕ) {ea : AE Γ .nat}
    {P : Env Γ → Prop} {Ba : ℕ} (hk : Fits w k) (ha : PureBnd ℓ w Pt MP ea P Ba)
    (hfit : ∀ ρ, P ρ → Fits w (k * ea.eval ρ)) :
    PureBnd ℓ w Pt MP (.mulK k ea) P Ba := by
  obtain ⟨hpa, hba⟩ := ha
  refine ⟨hpa, fun ρ hP => ⟨⟨hk, (hba ρ hP).1, ?_⟩, (hba ρ hP).2⟩⟩
  change Fits w (k * (pureifyExpr ea hpa).eval ρ)
  rw [pureifyExpr_eval]
  exact hfit ρ hP

theorem PureBnd.divK {Γ : List (Ty (atomicSig ℓ Pt))} (k : ℕ) {ea : AE Γ .nat}
    {P : Env Γ → Prop} {Ba : ℕ} (hk : Fits w k) (ha : PureBnd ℓ w Pt MP ea P Ba) :
    PureBnd ℓ w Pt MP (.divK k ea) P Ba := by
  obtain ⟨hpa, hba⟩ := ha
  exact ⟨hpa, fun ρ hP => ⟨⟨hk, (hba ρ hP).1⟩, (hba ρ hP).2⟩⟩

theorem PureBnd.cons {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    {ex : AE Γ a} {el : AE Γ (.list a)} {P : Env Γ → Prop} {Bx Bl : ℕ}
    (hx : PureBnd ℓ w Pt MP ex P Bx) (hl : PureBnd ℓ w Pt MP el P Bl)
    (hfit : ∀ ρ, P ρ → Fits w ((el.eval ρ).length + 1)) :
    PureBnd ℓ w Pt MP (.cons ex el) P (Bx + Bl) := by
  obtain ⟨hpx, hbx⟩ := hx
  obtain ⟨hpl, hbl⟩ := hl
  refine ⟨⟨hpx, hpl⟩, fun ρ hP => ⟨⟨(hbx ρ hP).1, (hbl ρ hP).1, ?_⟩,
    Nat.add_le_add (hbx ρ hP).2 (hbl ρ hP).2⟩⟩
  change Fits w (((pureifyExpr el hpl).eval ρ).length + 1)
  rw [pureifyExpr_eval]
  exact hfit ρ hP

theorem PureBnd.appendL {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    (K : ℕ) {ea eb : AE Γ (.list a)} {P : Env Γ → Prop} {Ba Bb : ℕ}
    (hK : Fits w K) (ha : PureBnd ℓ w Pt MP ea P Ba) (hb : PureBnd ℓ w Pt MP eb P Bb) :
    PureBnd ℓ w Pt MP (.appendL K ea eb) P (Ba + Bb) := by
  obtain ⟨hpa, hba⟩ := ha
  obtain ⟨hpb, hbb⟩ := hb
  exact ⟨⟨hpa, hpb⟩, fun ρ hP => ⟨⟨hK, (hba ρ hP).1, (hbb ρ hP).1⟩, Nat.add_le_add (hba ρ hP).2 (hbb ρ hP).2⟩⟩

theorem PureBnd.letE {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {ea : AE Γ a} {eb : AE (a :: Γ) b} {P : Env Γ → Prop} {Ba Bb : ℕ}
    (ha : PureBnd ℓ w Pt MP ea P Ba)
    (hb : PureBnd ℓ w Pt MP eb (fun ρ' => P (envTl ρ') ∧ envHd ρ' = ea.eval (envTl ρ')) Bb) :
    PureBnd ℓ w Pt MP (.letE ea eb) P (Ba + Bb) := by
  obtain ⟨hpa, hba⟩ := ha
  obtain ⟨hpb, hbb⟩ := hb
  refine ⟨⟨hpa, hpb⟩, fun ρ hP => ?_⟩
  have h1 := hba ρ hP
  have h2 := hbb (.cons (ea.eval ρ) ρ) ⟨hP, rfl⟩
  have hev := pureifyExpr_eval ea hpa ρ
  refine ⟨⟨h1.1, ?_⟩, ?_⟩
  · change exprFitsW w (aEnc ℓ Pt) (pureifyExpr eb hpb) (.cons ((pureifyExpr ea hpa).eval ρ) ρ)
    rw [hev]; exact h2.1
  · change exprWork (rkPureOpW ℓ Pt w) (pureifyExpr ea hpa) ρ +
      exprWork (rkPureOpW ℓ Pt w) (pureifyExpr eb hpb) (.cons ((pureifyExpr ea hpa).eval ρ) ρ) ≤ Ba + Bb
    rw [hev]; exact Nat.add_le_add h1.2 h2.2

private theorem PureBnd.letE_drop {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {ea : AE Γ a} {eb : AE (a :: Γ) b} {P : Env Γ → Prop} {Ba Bb : ℕ}
    (ha : PureBnd ℓ w Pt MP ea P Ba) (hb : PureBnd ℓ w Pt MP eb (fun _ => True) Bb) :
    PureBnd ℓ w Pt MP (.letE ea eb) P (Ba + Bb) :=
  ha.letE (hb.conseq (fun _ _ => trivial) le_rfl)

theorem PureBnd.ite {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {ec : AE Γ .bool} {ea eb : AE Γ t} {P : Env Γ → Prop} {Bc Ba Bb : ℕ}
    (hc : PureBnd ℓ w Pt MP ec P Bc) (ha : PureBnd ℓ w Pt MP ea P Ba)
    (hb : PureBnd ℓ w Pt MP eb P Bb) :
    PureBnd ℓ w Pt MP (.ite ec ea eb) P (Bc + max Ba Bb) := by
  obtain ⟨hpc, hbc⟩ := hc
  obtain ⟨hpa, hba⟩ := ha
  obtain ⟨hpb, hbb⟩ := hb
  refine ⟨⟨hpc, hpa, hpb⟩, fun ρ hP => ?_⟩
  have h1 := hbc ρ hP
  have h2a := hba ρ hP
  have h2b := hbb ρ hP
  change (exprFitsW w (aEnc ℓ Pt) (pureifyExpr ec hpc) ρ ∧
      if (pureifyExpr ec hpc).eval ρ = true then exprFitsW w (aEnc ℓ Pt) (pureifyExpr ea hpa) ρ
      else exprFitsW w (aEnc ℓ Pt) (pureifyExpr eb hpb) ρ) ∧
    exprWork (rkPureOpW ℓ Pt w) (pureifyExpr ec hpc) ρ +
      max (exprWork (rkPureOpW ℓ Pt w) (pureifyExpr ea hpa) ρ)
        (exprWork (rkPureOpW ℓ Pt w) (pureifyExpr eb hpb) ρ) ≤ Bc + max Ba Bb
  rw [pureifyExpr_eval ec hpc ρ]
  refine ⟨⟨h1.1, by split; exact h2a.1; exact h2b.1⟩, ?_⟩
  have := h1.2
  have := h2a.2
  have := h2b.2
  omega

theorem PureBnd.caseOpt {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {ee : AE Γ (.opt a)} {en : AE Γ t} {es : AE (a :: Γ) t} {P : Env Γ → Prop} {Be Bn Bs : ℕ}
    (he : PureBnd ℓ w Pt MP ee P Be)
    (hn : PureBnd ℓ w Pt MP en (fun ρ => P ρ ∧ ee.eval ρ = none) Bn)
    (hs : PureBnd ℓ w Pt MP es
      (fun ρ' => P (envTl ρ') ∧ ee.eval (envTl ρ') = Option.some (envHd ρ')) Bs) :
    PureBnd ℓ w Pt MP (.caseOpt ee en es) P (Be + max Bn Bs) := by
  obtain ⟨hpe, hbe⟩ := he
  obtain ⟨hpn, hbn⟩ := hn
  obtain ⟨hps, hbs⟩ := hs
  refine ⟨⟨hpe, hpn, hps⟩, fun ρ hP => ?_⟩
  have h1 := hbe ρ hP
  have hev := pureifyExpr_eval ee hpe ρ
  dsimp only [pureifyExpr, exprUnInl, exprFitsW, exprWork] at h1 ⊢
  dsimp only [pureifyExpr, exprUnInl] at hev
  rw [hev]
  cases hev0 : ee.eval ρ with
  | none =>
      have h2 := hbn ρ ⟨hP, hev0⟩
      dsimp only [pureifyExpr, exprUnInl] at h2
      refine ⟨⟨h1.1, h2.1⟩, ?_⟩
      have := h1.2; have := h2.2
      dsimp only [Option.elim]; omega
  | some x =>
      have h2 := hbs (.cons x ρ) ⟨hP, hev0⟩
      dsimp only [pureifyExpr, exprUnInl] at h2
      refine ⟨⟨h1.1, h2.1⟩, ?_⟩
      have := h1.2; have := h2.2
      dsimp only [Option.elim]; omega

theorem PureBnd.caseSum {Γ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)}
    {ee : AE Γ (.sum a b)} {el : AE (a :: Γ) t} {er : AE (b :: Γ) t}
    {P : Env Γ → Prop} {Be Bl Br : ℕ}
    (he : PureBnd ℓ w Pt MP ee P Be)
    (hl : PureBnd ℓ w Pt MP el
      (fun ρ' => P (envTl ρ') ∧ ee.eval (envTl ρ') = Sum.inl (envHd ρ')) Bl)
    (hr : PureBnd ℓ w Pt MP er
      (fun ρ' => P (envTl ρ') ∧ ee.eval (envTl ρ') = Sum.inr (envHd ρ')) Br) :
    PureBnd ℓ w Pt MP (.caseSum ee el er) P (Be + max Bl Br) := by
  obtain ⟨hpe, hbe⟩ := he
  obtain ⟨hpl, hbl⟩ := hl
  obtain ⟨hpr, hbr⟩ := hr
  refine ⟨⟨hpe, hpl, hpr⟩, fun ρ hP => ?_⟩
  have h1 := hbe ρ hP
  have hev := pureifyExpr_eval ee hpe ρ
  dsimp only [pureifyExpr, exprUnInl, exprFitsW, exprWork] at h1 ⊢
  dsimp only [pureifyExpr, exprUnInl] at hev
  rw [hev]
  cases hev0 : ee.eval ρ with
  | inl x =>
      have h2 := hbl (.cons x ρ) ⟨hP, hev0⟩
      dsimp only [pureifyExpr, exprUnInl] at h2
      refine ⟨⟨h1.1, h2.1⟩, ?_⟩
      have := h1.2; have := h2.2
      dsimp only [Sum.elim]; omega
  | inr y =>
      have h2 := hbr (.cons y ρ) ⟨hP, hev0⟩
      dsimp only [pureifyExpr, exprUnInl] at h2
      refine ⟨⟨h1.1, h2.1⟩, ?_⟩
      have := h1.2; have := h2.2
      dsimp only [Sum.elim]; omega

theorem PureBnd.atomicOp (hWin : RAMWordWindow w) {Γ : List (Ty (atomicSig ℓ Pt))}
    (o : AtomicPureOp) (a : AE Γ ((atomicPureOps ℓ Pt).dom o))
    {P : Env Γ → Prop} {Ba Bo : ℕ} (ha : PureBnd ℓ w Pt MP a P Ba)
    (hvf : ∀ ρ, P ρ → ValFitsW w (aEnc ℓ Pt) ((atomicPureOps ℓ Pt).cod o)
      ((atomicPureOps ℓ Pt).eval o (a.eval ρ)))
    (hio : ∀ ρ, P ρ → (atomicPureOps ℓ Pt).ioW o (a.eval ρ) ≤ 2 ^ 40)
    (hwork : ∀ ρ, P ρ → rkPureOpW ℓ Pt w o (a.eval ρ) ≤ Bo) :
    PureBnd ℓ w Pt MP
      (Expr.op (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (.inl (.inl o)) a)
      P (Ba + Bo) := by
  obtain ⟨hpa, hba⟩ := ha
  refine ⟨⟨trivial, hpa⟩, fun ρ hP => ?_⟩
  have h1 := hba ρ hP
  change (exprFitsW w (aEnc ℓ Pt) (pureifyExpr a hpa) ρ ∧
      ValFitsW w (aEnc ℓ Pt) ((atomicPureOps ℓ Pt).cod o)
        ((atomicPureOps ℓ Pt).eval o ((pureifyExpr a hpa).eval ρ)) ∧
      Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW o ((pureifyExpr a hpa).eval ρ) + 1))) ∧
    exprWork (rkPureOpW ℓ Pt w) (pureifyExpr a hpa) ρ +
      rkPureOpW ℓ Pt w o ((pureifyExpr a hpa).eval ρ) ≤ Ba + Bo
  rw [pureifyExpr_eval a hpa ρ]
  exact ⟨⟨h1.1, hvf ρ hP, fits_opFitsK_of_le40 hWin (hio ρ hP)⟩, Nat.add_le_add h1.2 (hwork ρ hP)⟩

theorem foldr_inv_len {α β : Type} (f : α → β → β) (z : β) (Inv : ℕ → β → Prop)
    (hz : Inv 0 z) (hstep : ∀ x m acc, Inv m acc → Inv (m + 1) (f x acc)) :
    ∀ xs : List α, Inv xs.length (xs.foldr f z)
  | [] => hz
  | x :: xs => hstep x xs.length (xs.foldr f z) (foldr_inv_len f z Inv hz hstep xs)

private theorem foldrX_le_of_inv {α β : Type} (f : α → β → β) (g : α → β → ℕ)
    (z : β) (Inv : ℕ → β → Prop) (Bf K : ℕ)
    (hz : Inv 0 z) (hstep : ∀ x m acc, m < K → Inv m acc → Inv (m + 1) (f x acc))
    (hg : ∀ x m acc, m < K → Inv m acc → g x acc ≤ Bf) :
    ∀ xs : List α, xs.length ≤ K → Inv xs.length (xs.foldr f z) ∧ foldrX f g xs z ≤ xs.length * Bf
  | [], _ => ⟨hz, Nat.zero_le _⟩
  | x :: xs, hlen => by
      have hlt : xs.length < K := by simp only [List.length_cons] at hlen; omega
      obtain ⟨hinv, hwx⟩ := foldrX_le_of_inv f g z Inv Bf K hz hstep hg xs (le_of_lt hlt)
      have hstepW := hg x xs.length _ hlt hinv
      refine ⟨hstep x xs.length _ hlt hinv, ?_⟩
      simp only [foldrX, List.length_cons, Nat.succ_mul]
      omega

theorem PureBnd.foldrB_inv {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    (K : ℕ) (hK : Fits w K) {el : AE Γ (.list a)} {ez : AE Γ b}
    {ef : AE (a :: b :: Γ) b} {P : Env Γ → Prop} {Bl Bz Bf : ℕ}
    (Inv : Env Γ → ℕ → b.denote → Prop)
    (hl : PureBnd ℓ w Pt MP el P Bl) (hz : PureBnd ℓ w Pt MP ez P Bz)
    (hz_inv : ∀ ρ, P ρ → Inv ρ 0 (ez.eval ρ))
    (hf_step : ∀ ρ x m acc, P ρ → m < K → Inv ρ m acc →
      Inv ρ (m + 1) (ef.eval (.cons x (.cons acc ρ))))
    (hf : PureBnd ℓ w Pt MP ef
      (fun ρ' => ∃ m < K, P (envTl (envTl ρ')) ∧ Inv (envTl (envTl ρ')) m (envHd (envTl ρ'))) Bf) :
    PureBnd ℓ w Pt MP (.foldrB K el ez ef) P (Bl + Bz + K * Bf) := by
  obtain ⟨hpl, hbl⟩ := hl
  obtain ⟨hpz, hbz⟩ := hz
  obtain ⟨hpf, hbf⟩ := hf
  refine ⟨⟨hpl, hpz, hpf⟩, fun ρ hP => ?_⟩
  have hevl := pureifyExpr_eval el hpl ρ
  have hevz := pureifyExpr_eval ez hpz ρ
  have hfold_eq : ∀ s : List a.denote,
      s.foldr (fun y acc => (pureifyExpr ef hpf).eval (.cons y (.cons acc ρ))) (ez.eval ρ) =
      s.foldr (fun y acc => ef.eval (.cons y (.cons acc ρ))) (ez.eval ρ) :=
    fun s => by congr 1; funext y acc; exact pureifyExpr_eval ef hpf _
  have htake_len : ((el.eval ρ).take K).length ≤ K := by simp only [List.length_take]; omega
  refine ⟨⟨hK, (hbl ρ hP).1, (hbz ρ hP).1, ?_⟩, ?_⟩
  · intro j x hj
    change (List.take K ((pureifyExpr el hpl).eval ρ))[j]? = Option.some x at hj
    change exprFitsW w (aEnc ℓ Pt) (pureifyExpr ef hpf) (.cons x (.cons
      ((List.drop (j + 1) (List.take K ((pureifyExpr el hpl).eval ρ))).foldr
        (fun y acc => (pureifyExpr ef hpf).eval (.cons y (.cons acc ρ)))
        ((pureifyExpr ez hpz).eval ρ)) ρ))
    rw [hevl] at hj ⊢
    rw [hevz]
    have hjlt : j < ((el.eval ρ).take K).length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hj
      cases hj
    set suf := ((el.eval ρ).take K).drop (j + 1)
    have hsuf_lt : suf.length < K := by simp only [suf, List.length_drop]; omega
    rw [hfold_eq suf]
    have hinv := (foldrX_le_of_inv (fun y acc => ef.eval (.cons y (.cons acc ρ)))
      (fun _ _ => 0) (ez.eval ρ) (Inv ρ) 0 K (hz_inv ρ hP)
      (fun y m acc hm hi => hf_step ρ y m acc hP hm hi) (fun _ _ _ _ _ => le_rfl)
      suf (le_of_lt hsuf_lt)).1
    exact (hbf (.cons x (.cons _ ρ)) ⟨suf.length, hsuf_lt, by dsimp only [envTl]; exact hP,
      by dsimp only [envTl, envHd]; exact hinv⟩).1
  · change exprWork (rkPureOpW ℓ Pt w) (pureifyExpr el hpl) ρ +
      exprWork (rkPureOpW ℓ Pt w) (pureifyExpr ez hpz) ρ +
      foldrX (fun y acc => (pureifyExpr ef hpf).eval (.cons y (.cons acc ρ)))
        (fun y acc => exprWork (rkPureOpW ℓ Pt w) (pureifyExpr ef hpf) (.cons y (.cons acc ρ)))
        (((pureifyExpr el hpl).eval ρ).take K) ((pureifyExpr ez hpz).eval ρ) ≤ Bl + Bz + K * Bf
    have h1 := (hbl ρ hP).2
    have h2 := (hbz ρ hP).2
    have hfx := (foldrX_le_of_inv
      (fun y acc => (pureifyExpr ef hpf).eval (.cons y (.cons acc ρ)))
      (fun y acc => exprWork (rkPureOpW ℓ Pt w) (pureifyExpr ef hpf) (.cons y (.cons acc ρ)))
      (ez.eval ρ) (Inv ρ) Bf K (hz_inv ρ hP)
      (fun y m acc hm hi => by rw [pureifyExpr_eval ef hpf]; exact hf_step ρ y m acc hP hm hi)
      (fun y m acc hm hi => (hbf (.cons y (.cons acc ρ)) ⟨m, hm, hP, hi⟩).2)
      ((el.eval ρ).take K) htake_len).2
    have hmul : ((el.eval ρ).take K).length * Bf ≤ K * Bf := Nat.mul_le_mul_right Bf htake_len
    rw [hevl, hevz]
    omega

/-- Upper bound on `rkPureOpW` for fixed-width / small `AtomicPureOp`s. -/
@[expose] def smallPureOpWork (o : AtomicPureOp) : Option ℕ :=
  AtomicPureOp.casesOn (motive := fun _ => Option ℕ) o
    (fun k v => if Nat.ble k.val 64 && Nat.ble v.length 64 then some (1600 * (k.val + v.length + 5)) else none)
    (fun _ _ => none) (fun _ _ => none) (fun _ _ => none) (fun _ _ => none)
    (fun _ => none) (fun _ => none) (fun _ => none) (fun _ _ => none) none
    (fun k v => if Nat.ble k.val 64 && Nat.ble v.length 64 then some (1600 * (k.val + v.length + 5)) else none)
    (fun _ _ => none) none none (fun _ _ => none) (fun _ _ => none) (fun _ _ => none)
    (fun _ => none) (fun _ => none) (fun _ => none) (fun _ _ => none) (fun _ _ => none)
    (fun _ => none) (fun _ => none)
    (fun _ => some 4800) none (some 56000) (some 8000) (some 8000) (some 8000)
    (fun _ => some 4800) none (some 17600) (some 8000) (some 8000)
    (fun _ => some 4800) none (some 56000) (some 8000) (some 8000) (some 8000) (some 8000) none
    (fun _ => some 6400) none (some 107200) (some 9600) (some 9600) (some 9600) (some 9600) (some 8000)
    none none (fun _ => none) (fun _ => none) (fun _ => none) none none none none
    (fun _ => some 9600) (some 9600) (some 57600) none (some 57600) none
    (fun _ => some 11200) none none none none (some 12800) none none none (some 12800)
    none none none none none none none none none none none none none none none none none none none none none

@[expose] def optAdd (a b : Option ℕ) : Option ℕ :=
  Option.casesOn a none fun x => Option.casesOn b none fun y => some (x + y)

@[expose] def optMax (a b : Option ℕ) : Option ℕ :=
  Option.casesOn a none fun x => Option.casesOn b none fun y => some (max x y)

@[expose] def optMul (k : ℕ) (a : Option ℕ) : Option ℕ :=
  Option.casesOn a none fun x => some (k * x)

/-- Computable static pure fit-and-work checker on `Expr (atomicE2EOps ...)`. -/
@[expose] noncomputable def staticPureBound {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : _root_.CryptoGames.LibsignalSession.PublicKey → Option Pt}
    {encT : Pt → _root_.CryptoGames.LibsignalSession.PublicKey}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicE2EOps ℓ P C K decT encT) Γ t) : Option ℕ :=
  Expr.rec
    (motive := fun _ _ _ => Option ℕ)
    (var := fun _ => some 0)
    (unit := some 0)
    (bool := fun _ => some 0)
    (nat := fun n => if Nat.ble n 1000000000 then some 0 else none)
    (add := fun _ _ _ _ => none)
    (sub := fun _ _ a b => optAdd a b)
    (mulK := fun _ _ _ => none)
    (divK := fun k _ a => if Nat.ble k 1000000000 then a else none)
    (modK := fun k _ a => if Nat.ble k 1000000000 then a else none)
    (lt := fun _ _ a b => optAdd a b)
    (eqN := fun _ _ a b => optAdd a b)
    (not := fun _ a => a)
    (and := fun _ _ a b => optAdd a b)
    (ite := fun _ _ _ c a b => optAdd c (optMax a b))
    (pair := fun _ _ a b => optAdd a b)
    (fst := fun _ a => a)
    (snd := fun _ a => a)
    (inl := fun _ a => a)
    (inr := fun _ a => a)
    (none := some 0)
    (some := fun _ a => a)
    (caseOpt := fun _ _ _ c a b => optAdd c (optMax a b))
    (caseSum := fun _ _ _ c a b => optAdd c (optMax a b))
    (letE := fun _ _ a b => optAdd a b)
    (op := fun o _ a =>
      Sum.casesOn o (fun o1 => Sum.casesOn o1 (fun op => optAdd a (smallPureOpWork op)) (fun _ => none)) (fun _ => none))
    (nil := some 0)
    (cons := fun _ _ _ _ => none)
    (len := fun _ a => a)
    (take := fun _ _ a b => optAdd a b)
    (appendL := fun K _ _ a b => if Nat.ble K 1000000000 then optAdd a b else none)
    (findB := fun K _ _ l p => if Nat.ble K 1000000000 then optAdd l (optMul K p) else none)
    (anyB := fun K _ _ l p => if Nat.ble K 1000000000 then optAdd l (optMul K p) else none)
    (mapB := fun K _ _ l p => if Nat.ble K 1000000000 then optAdd l (optMul K p) else none)
    (foldrB := fun K _ _ _ l z f => if Nat.ble K 1000000000 then optAdd (optAdd l z) (optMul K f) else none)
    (tconst := fun _ a => a)
    (tget := fun _ _ a b => optAdd a b)
    (tset := fun _ _ _ m i a => optAdd (optAdd m i) a)
    e

private theorem optAdd_eq_some {a b : Option ℕ} {n : ℕ} (h : optAdd a b = some n) :
    ∃ x y, a = some x ∧ b = some y ∧ x + y = n := by
  cases a <;> cases b <;> cases h
  exact ⟨_, _, rfl, rfl, rfl⟩

private theorem optMax_eq_some {a b : Option ℕ} {n : ℕ} (h : optMax a b = some n) :
    ∃ x y, a = some x ∧ b = some y ∧ max x y = n := by
  cases a <;> cases b <;> cases h
  exact ⟨_, _, rfl, rfl, rfl⟩

private theorem optMul_eq_some {k : ℕ} {a : Option ℕ} {n : ℕ} (h : optMul k a = some n) :
    ∃ x, a = some x ∧ k * x = n := by
  cases a <;> cases h; exact ⟨_, rfl, rfl⟩

private theorem fits_of_ble_1G {w n : ℕ} (hWin : RAMWordWindow w)
    (h : Nat.ble n 1000000000 = true) : Fits w n :=
  fits_of_lt64 hWin (Nat.lt_of_le_of_lt (Nat.le_of_ble_eq_true h) (by decide))

private theorem valFits_bv {w n : ℕ} (hWin : RAMWordWindow w)
    (hn : Nat.ble n 512 = true) (v : BitVec n) : Fits w (BitCodec.encode v).length := by
  rw [encode_bv_length]
  exact fits_of_lt64 hWin (Nat.lt_of_le_of_lt (Nat.le_of_ble_eq_true hn) (by decide))

private theorem valFits_pu32 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hWin : RAMWordWindow w)
    (v : UInt32) : ValFitsW w (aEnc ℓ Pt) PU32 v := by
  change Fits w (BitCodec.encode v).length
  have hl : (BitCodec.encode v).length = 32 := List.length_ofFn
  rw [hl]; exact fits_of_lt64 hWin (by decide)

private theorem smallOp_const {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (o : AtomicPureOp) (cCost cIo cBo Bo : ℕ) (hBo : some cBo = some Bo)
    (x : ((atomicPureOps ℓ Pt).dom o).denote)
    (hvf : ValFitsW w (aEnc ℓ Pt) ((atomicPureOps ℓ Pt).cod o) ((atomicPureOps ℓ Pt).eval o x))
    (hc : (atomicPureOps ℓ Pt).cost o = cCost) (hio : (atomicPureOps ℓ Pt).ioW o x = cIo)
    (hsz : compSz ℓ Pt w o x = (atomicPureOps ℓ Pt).ioW o x)
    (hle : Nat.ble cIo 100 = true) (hw : Nat.ble (1600 * cCost + 1600 * cIo) cBo = true) :
    ValFitsW w (aEnc ℓ Pt) ((atomicPureOps ℓ Pt).cod o) ((atomicPureOps ℓ Pt).eval o x) ∧
    (atomicPureOps ℓ Pt).ioW o x ≤ 2 ^ 40 ∧ rkPureOpW ℓ Pt w o x ≤ Bo := by
  cases hBo
  have h1 : cIo ≤ 2 ^ 40 := (Nat.le_of_ble_eq_true hle).trans (by decide)
  have h2 : 1600 * cCost + 1600 * cIo ≤ cBo := Nat.le_of_ble_eq_true hw
  refine ⟨hvf, hio ▸ h1, (rkPureOpW_le_1600 ℓ Pt w o x).trans ?_⟩
  rw [hc, hsz, hio]; exact h2

private theorem smallOp_toNat {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (o : AtomicPureOp) (cCost k cBo Bo : ℕ) (hBo : some cBo = some Bo)
    (x : ((atomicPureOps ℓ Pt).dom o).denote) (n : ℕ)
    (hn : n < 2 ^ k) (hk : Nat.ble k 64 = true)
    (hvf : ValFitsW w (aEnc ℓ Pt) ((atomicPureOps ℓ Pt).cod o) ((atomicPureOps ℓ Pt).eval o x))
    (hc : (atomicPureOps ℓ Pt).cost o = cCost)
    (hio : (atomicPureOps ℓ Pt).ioW o x = 1 + (_root_.ReductionDsl.bits n / 256 + 1))
    (hsz : compSz ℓ Pt w o x = (atomicPureOps ℓ Pt).ioW o x)
    (hw : Nat.ble (1600 * cCost + 3200) cBo = true) :
    ValFitsW w (aEnc ℓ Pt) ((atomicPureOps ℓ Pt).cod o) ((atomicPureOps ℓ Pt).eval o x) ∧
    (atomicPureOps ℓ Pt).ioW o x ≤ 2 ^ 40 ∧ rkPureOpW ℓ Pt w o x ≤ Bo := by
  cases hBo
  have hk' : k ≤ 64 := Nat.le_of_ble_eq_true hk
  have hw' : 1600 * cCost + 3200 ≤ cBo := Nat.le_of_ble_eq_true hw
  have hb : _root_.ReductionDsl.bits n ≤ 65 := (bits_le_of_le_pow (le_of_lt hn)).trans (Nat.add_le_add_right hk' 1)
  have hd : _root_.ReductionDsl.bits n / 256 = 0 := Nat.div_eq_of_lt (by omega)
  refine ⟨hvf, by rw [hio, hd]; decide, (rkPureOpW_le_1600 ℓ Pt w o x).trans ?_⟩
  rw [hc, hsz, hio, hd]; omega

private theorem lt64_2p8 : 2 ^ 8 < 2 ^ 64 := by decide
private theorem lt64_2p32 : 2 ^ 32 < 2 ^ 64 := by decide

private theorem smallOp_pbytesLit {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hWin : RAMWordWindow w)
    (k : ℕ+) (v : SignalPqxdh.Bytes) (Bo : ℕ) (h : smallPureOpWork (.pbytesLit k v) = some Bo) :
    ValFitsW w (aEnc ℓ Pt) ((atomicPureOps ℓ Pt).cod (.pbytesLit k v))
      ((atomicPureOps ℓ Pt).eval (.pbytesLit k v) ()) ∧
    (atomicPureOps ℓ Pt).ioW (.pbytesLit k v) () ≤ 2 ^ 40 ∧ rkPureOpW ℓ Pt w (.pbytesLit k v) () ≤ Bo := by
  dsimp only [smallPureOpWork] at h
  split at h
  · rename_i hc; cases h
    obtain ⟨hk, hv⟩ := Bool.and_eq_true_iff.1 hc
    have hk' := Nat.le_of_ble_eq_true hk; have hv' := Nat.le_of_ble_eq_true hv
    refine ⟨fits_of_lt64 hWin (by rw [aEnc_pbytes_length]; change 9 * v.length + 1 < 2 ^ 64; omega),
      by change 1 + ((v.length + 31) / 32 + 1) ≤ 2 ^ 40; omega,
      (rkPureOpW_le_1600 ℓ Pt w _ _).trans (by
        change 1600 * (k.val + v.length) + 1600 * (1 + ((v.length + 31) / 32 + 1)) ≤ 1600 * (k.val + v.length + 5); omega)⟩
  · cases h

private theorem smallOp_bytesLit {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hWin : RAMWordWindow w)
    (k : ℕ+) (v : List (BitVec 8)) (Bo : ℕ) (h : smallPureOpWork (.bytesLit k v) = some Bo) :
    ValFitsW w (aEnc ℓ Pt) ((atomicPureOps ℓ Pt).cod (.bytesLit k v))
      ((atomicPureOps ℓ Pt).eval (.bytesLit k v) ()) ∧
    (atomicPureOps ℓ Pt).ioW (.bytesLit k v) () ≤ 2 ^ 40 ∧ rkPureOpW ℓ Pt w (.bytesLit k v) () ≤ Bo := by
  dsimp only [smallPureOpWork] at h
  split at h
  · rename_i hc; cases h
    obtain ⟨hk, hv⟩ := Bool.and_eq_true_iff.1 hc
    have hk' := Nat.le_of_ble_eq_true hk; have hv' := Nat.le_of_ble_eq_true hv
    refine ⟨fits_of_lt64 hWin (by rw [aEnc_bytes_length]; change 9 * v.length + 1 < 2 ^ 64; omega),
      by change 1 + ((v.length + 31) / 32 + 1) ≤ 2 ^ 40; omega,
      (rkPureOpW_le_1600 ℓ Pt w _ _).trans (by
        change 1600 * (k.val + v.length) + 1600 * (1 + ((v.length + 31) / 32 + 1)) ≤ 1600 * (k.val + v.length + 5); omega)⟩
  · cases h

private theorem smallOp_bv256Pb {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hWin : RAMWordWindow w)
    (Bo : ℕ) (h : smallPureOpWork .bv256ToPbytes32 = some Bo) (x : BitVec 256) :
    ValFitsW w (aEnc ℓ Pt) ((atomicPureOps ℓ Pt).cod .bv256ToPbytes32)
      ((atomicPureOps ℓ Pt).eval .bv256ToPbytes32 x) ∧
    (atomicPureOps ℓ Pt).ioW .bv256ToPbytes32 x ≤ 2 ^ 40 ∧ rkPureOpW ℓ Pt w .bv256ToPbytes32 x ≤ Bo := by
  have hl : (_root_.SignalPqxdh.word256ToBytes x).length = 32 := List.length_ofFn
  exact smallOp_const .bv256ToPbytes32 32 3 57600 Bo h x
    (fits_of_lt64 hWin (by
      rw [aEnc_pbytes_length]
      change 9 * (_root_.SignalPqxdh.word256ToBytes x).length + 1 < 2 ^ 64
      rw [hl]; decide))
    rfl (by change 1 + ((_root_.SignalPqxdh.word256ToBytes x).length + 31) / 32 + 1 = 3; rw [hl]) rfl rfl rfl

private theorem smallOp_bv256B {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hWin : RAMWordWindow w)
    (Bo : ℕ) (h : smallPureOpWork .bv256ToBytes32 = some Bo) (x : BitVec 256) :
    ValFitsW w (aEnc ℓ Pt) ((atomicPureOps ℓ Pt).cod .bv256ToBytes32)
      ((atomicPureOps ℓ Pt).eval .bv256ToBytes32 x) ∧
    (atomicPureOps ℓ Pt).ioW .bv256ToBytes32 x ≤ 2 ^ 40 ∧ rkPureOpW ℓ Pt w .bv256ToBytes32 x ≤ Bo := by
  have hl : (CryptoGames.HMAC.keyToBytes32 x).length = 32 := List.length_ofFn
  exact smallOp_const .bv256ToBytes32 32 3 57600 Bo h x
    (fits_of_lt64 hWin (by
      rw [aEnc_bytes_length]
      change 9 * (CryptoGames.HMAC.keyToBytes32 x).length + 1 < 2 ^ 64
      rw [hl]; decide))
    rfl (by change 1 + ((CryptoGames.HMAC.keyToBytes32 x).length + 31) / 32 + 1 = 3; rw [hl]) rfl rfl rfl

private theorem smallPureOpWork_ok {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hWin : RAMWordWindow w)
    (o : AtomicPureOp) {Bo : ℕ} (h : smallPureOpWork o = some Bo)
    (x : ((atomicPureOps ℓ Pt).dom o).denote) :
    ValFitsW w (aEnc ℓ Pt) ((atomicPureOps ℓ Pt).cod o) ((atomicPureOps ℓ Pt).eval o x) ∧
    (atomicPureOps ℓ Pt).ioW o x ≤ 2 ^ 40 ∧ rkPureOpW ℓ Pt w o x ≤ Bo := by
  let n0 {β : Type} {P : β → Prop} (h : none = some Bo) (x : β) : P x := nomatch h
  let n1 {α : Type} {β : α → Type} {P : ∀ a, β a → Prop} (a : α) (h : none = some Bo) (x : β a) : P a x := nomatch h
  let n2 {α γ : Type} {β : α → γ → Type} {P : ∀ a b, β a b → Prop} (a : α) (b : γ) (h : none = some Bo) (x : β a b) : P a b x := nomatch h
  revert h x
  exact AtomicPureOp.casesOn
    (motive := fun o => smallPureOpWork o = some Bo →
      ∀ x : ((atomicPureOps ℓ Pt).dom o).denote,
        ValFitsW w (aEnc ℓ Pt) ((atomicPureOps ℓ Pt).cod o) ((atomicPureOps ℓ Pt).eval o x) ∧
        (atomicPureOps ℓ Pt).ioW o x ≤ 2 ^ 40 ∧ rkPureOpW ℓ Pt w o x ≤ Bo)
    o
    (fun k v h _ => smallOp_pbytesLit hWin k v Bo h)
    n2 n2 n2 n2 n1 n1 n1 n2 n0
    (fun k v h _ => smallOp_bytesLit hWin k v Bo h)
    n2 n0 n0 n2 n2 n2 n1 n1 n1 n2 n2 n1 n1
    (fun k h x => smallOp_const _ 1 2 4800 Bo h x (valFits_pu32 hWin k) rfl rfl rfl rfl rfl)
    n0
    (fun h x => smallOp_toNat .pu32ToNat 32 32 56000 Bo h x x.toNat x.toBitVec.isLt rfl
      (fits_of_lt64 hWin (lt_trans x.toBitVec.isLt lt64_2p32)) rfl rfl rfl rfl)
    (fun h x => smallOp_const _ 1 4 8000 Bo h x trivial rfl rfl rfl rfl rfl)
    (fun h x => smallOp_const _ 1 2 8000 Bo h x (valFits_bv hWin rfl _) rfl rfl rfl rfl rfl)
    (fun h x => smallOp_const _ 1 2 8000 Bo h x (valFits_pu32 hWin _) rfl rfl rfl rfl rfl)
    (fun v h x => smallOp_const _ 1 2 4800 Bo h x (valFits_bv hWin rfl v) rfl rfl rfl rfl rfl)
    n0
    (fun h x => smallOp_toNat .u8ToNat 8 8 17600 Bo h x x.toNat x.isLt rfl
      (fits_of_lt64 hWin (lt_trans x.isLt lt64_2p8)) rfl rfl rfl rfl)
    (fun h x => smallOp_const _ 1 4 8000 Bo h x trivial rfl rfl rfl rfl rfl)
    (fun h x => smallOp_const _ 1 4 8000 Bo h x trivial rfl rfl rfl rfl rfl)
    (fun v h x => smallOp_const _ 1 2 4800 Bo h x (valFits_bv hWin rfl v) rfl rfl rfl rfl rfl)
    n0
    (fun h x => smallOp_toNat .u32ToNat 32 32 56000 Bo h x x.toNat x.isLt rfl
      (fits_of_lt64 hWin (lt_trans x.isLt lt64_2p32)) rfl rfl rfl rfl)
    (fun h x => smallOp_const _ 1 4 8000 Bo h x trivial rfl rfl rfl rfl rfl)
    (fun h x => smallOp_const _ 1 4 8000 Bo h x trivial rfl rfl rfl rfl rfl)
    (fun h x => smallOp_const _ 1 4 8000 Bo h x (valFits_bv hWin rfl _) rfl rfl rfl rfl rfl)
    (fun h x => smallOp_const _ 1 4 8000 Bo h x (valFits_bv hWin rfl _) rfl rfl rfl rfl rfl)
    n0
    (fun v h x => smallOp_const _ 2 2 6400 Bo h x (valFits_bv hWin rfl v) rfl rfl rfl rfl rfl)
    n0
    (fun h x => smallOp_toNat .u64ToNat 64 64 107200 Bo h x x.toNat x.isLt rfl
      (fits_of_lt64 hWin x.isLt) rfl rfl rfl rfl)
    (fun h x => smallOp_const _ 2 4 9600 Bo h x trivial rfl rfl rfl rfl rfl)
    (fun h x => smallOp_const _ 2 4 9600 Bo h x trivial rfl rfl rfl rfl rfl)
    (fun h x => smallOp_const _ 2 4 9600 Bo h x (valFits_bv hWin rfl _) rfl rfl rfl rfl rfl)
    (fun h x => smallOp_const _ 2 4 9600 Bo h x (valFits_bv hWin rfl _) rfl rfl rfl rfl rfl)
    (fun h x => smallOp_const _ 1 2 8000 Bo h x (valFits_bv hWin rfl _) rfl rfl rfl rfl rfl)
    n0 n0 n1 n1 n1 n0 n0 n0 n0
    (fun v h x => smallOp_const _ 2 2 9600 Bo h x (valFits_bv hWin rfl v) rfl rfl rfl rfl rfl)
    (fun h x => smallOp_const _ 2 4 9600 Bo h x trivial rfl rfl rfl rfl rfl)
    (fun h x => smallOp_bv256Pb hWin Bo h x) n0
    (fun h x => smallOp_bv256B hWin Bo h x) n0
    (fun v h x => smallOp_const _ 3 3 11200 Bo h x (valFits_bv hWin rfl v) rfl rfl rfl rfl rfl)
    n0 n0 n0 n0
    (fun h x => smallOp_const _ 2 6 12800 Bo h x trivial rfl rfl rfl rfl rfl)
    n0 n0 n0
    (fun h x => smallOp_const _ 2 6 12800 Bo h x trivial rfl rfl rfl rfl rfl)
    n0 n0 n0 n0 n0 n0 n0 n0 n0 n0 n0 n0 n0 n0 n0 n0 n0 n0 n0 n0 n0

private theorem pb_zero {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {e : AE Γ t} {B : ℕ}
    (hp : ExprOps IsPureE2EOp e)
    (hf : ∀ ρ, exprFitsW w (aEnc ℓ Pt) (pureifyExpr e hp) ρ ∧
      exprWork (rkPureOpW ℓ Pt w) (pureifyExpr e hp) ρ = 0)
    (h : some 0 = some B) : PureBnd ℓ w Pt MP e P B := by
  cases h; exact ⟨hp, fun ρ _ => ⟨(hf ρ).1, (hf ρ).2.le⟩⟩

private theorem pb_nat {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} (hWin : RAMWordWindow w)
    (n : ℕ) {B : ℕ} (h : (if Nat.ble n 1000000000 = true then some 0 else none) = some B) :
    PureBnd ℓ w Pt MP (.nat n : AE Γ .nat) P B := by
  split at h
  · rename_i hn; cases h; exact ⟨trivial, fun _ _ => ⟨fits_of_ble_1G hWin hn, le_rfl⟩⟩
  · cases h

private theorem pb_bin {Γ : List (Ty (atomicSig ℓ Pt))} {ta tb t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {a : AE Γ ta} {b : AE Γ tb} {c : AE Γ t} {B : ℕ}
    (h : optAdd (staticPureBound a) (staticPureBound b) = some B)
    (ha : ∀ {Ba}, staticPureBound a = some Ba → PureBnd ℓ w Pt MP a P Ba)
    (hb : ∀ {Bb}, staticPureBound b = some Bb → PureBnd ℓ w Pt MP b P Bb)
    (hc : ∀ {Ba Bb}, PureBnd ℓ w Pt MP a P Ba → PureBnd ℓ w Pt MP b P Bb → PureBnd ℓ w Pt MP c P (Ba + Bb)) :
    PureBnd ℓ w Pt MP c P B := by
  obtain ⟨_, _, h1, h2, rfl⟩ := optAdd_eq_some h
  exact hc (ha h1) (hb h2)

private theorem pb_divMod {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} (hWin : RAMWordWindow w)
    (k : ℕ) {a c : AE Γ .nat} {B : ℕ}
    (h : (if Nat.ble k 1000000000 = true then staticPureBound a else none) = some B)
    (ha : ∀ {Ba}, staticPureBound a = some Ba → PureBnd ℓ w Pt MP a P Ba)
    (hc : ∀ {Ba}, Fits w k → PureBnd ℓ w Pt MP a P Ba → PureBnd ℓ w Pt MP c P Ba) :
    PureBnd ℓ w Pt MP c P B := by
  split at h
  · rename_i hk; exact hc (fits_of_ble_1G hWin hk) (ha h)
  · cases h

private theorem pb_appendL {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (hWin : RAMWordWindow w) (K : ℕ) {a b : AE Γ (.list t)} {B : ℕ}
    (h : (if Nat.ble K 1000000000 = true then optAdd (staticPureBound a) (staticPureBound b) else none) = some B)
    (ha : ∀ {Ba}, staticPureBound a = some Ba → PureBnd ℓ w Pt MP a P Ba)
    (hb : ∀ {Bb}, staticPureBound b = some Bb → PureBnd ℓ w Pt MP b P Bb) :
    PureBnd ℓ w Pt MP (.appendL K a b) P B := by
  split at h
  · rename_i hK; obtain ⟨_, _, h1, h2, rfl⟩ := optAdd_eq_some h
    exact PureBnd.appendL K (fits_of_ble_1G hWin hK) (ha h1) (hb h2)
  · cases h

private theorem pb_loopB {Γ : List (Ty (atomicSig ℓ Pt))} {ta tp t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (hWin : RAMWordWindow w) (K : ℕ)
    {l : AE Γ (.list ta)} {p : AE (ta :: Γ) tp} {c : AE Γ t} {B : ℕ}
    (h : (if Nat.ble K 1000000000 = true then optAdd (staticPureBound l) (optMul K (staticPureBound p)) else none) = some B)
    (hl : ∀ {Bl}, staticPureBound l = some Bl → PureBnd ℓ w Pt MP l P Bl)
    (hp : ∀ {Bp}, staticPureBound p = some Bp → PureBnd ℓ w Pt MP p (fun _ => True) Bp)
    (hc : ∀ {Bl Bp}, Fits w K → PureBnd ℓ w Pt MP l P Bl → PureBnd ℓ w Pt MP p (fun _ => True) Bp →
      PureBnd ℓ w Pt MP c P (Bl + K * Bp)) :
    PureBnd ℓ w Pt MP c P B := by
  split at h
  · rename_i hK
    obtain ⟨_, _, h1, hkp, rfl⟩ := optAdd_eq_some h
    obtain ⟨_, h2, rfl⟩ := optMul_eq_some hkp
    exact hc (fits_of_ble_1G hWin hK) (hl h1) (hp h2)
  · cases h

private theorem pb_foldrB {Γ : List (Ty (atomicSig ℓ Pt))} {ta tb : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (hWin : RAMWordWindow w) (K : ℕ)
    {l : AE Γ (.list ta)} {z : AE Γ tb} {f : AE (ta :: tb :: Γ) tb} {B : ℕ}
    (h : (if Nat.ble K 1000000000 = true then
        optAdd (optAdd (staticPureBound l) (staticPureBound z)) (optMul K (staticPureBound f)) else none) = some B)
    (hl : ∀ {Bl}, staticPureBound l = some Bl → PureBnd ℓ w Pt MP l P Bl)
    (hz : ∀ {Bz}, staticPureBound z = some Bz → PureBnd ℓ w Pt MP z P Bz)
    (hf : ∀ {Bf}, staticPureBound f = some Bf → PureBnd ℓ w Pt MP f (fun _ => True) Bf) :
    PureBnd ℓ w Pt MP (.foldrB K l z f) P B := by
  split at h
  · rename_i hK
    obtain ⟨_, _, hlz, hkf, rfl⟩ := optAdd_eq_some h
    obtain ⟨_, _, h1, h2, rfl⟩ := optAdd_eq_some hlz
    obtain ⟨Bf, h3, rfl⟩ := optMul_eq_some hkf
    obtain ⟨hpl, hbl⟩ := hl h1; obtain ⟨hpz, hbz⟩ := hz h2; obtain ⟨hpf, hbf⟩ := hf h3
    exact ⟨⟨hpl, hpz, hpf⟩, fun ρ hP => ⟨⟨fits_of_ble_1G hWin hK, (hbl ρ hP).1, (hbz ρ hP).1,
      fun _ _ _ => (hbf _ trivial).1⟩, Nat.add_le_add (Nat.add_le_add (hbl ρ hP).2 (hbz ρ hP).2)
      (foldrX_le_mul _ K Bf _ _ fun x y => (hbf (.cons x (.cons y ρ)) trivial).2)⟩⟩
  · cases h

private theorem pb_op {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} (hWin : RAMWordWindow w)
    (o : (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    {a : AE Γ ((atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).dom o)} {B : ℕ}
    (h : staticPureBound (.op o a) = some B)
    (ha : ∀ {Ba}, staticPureBound a = some Ba → PureBnd ℓ w Pt MP a P Ba) :
    PureBnd ℓ w Pt MP (.op o a) P B := by
  rcases o with (o | _) | _
  · obtain ⟨_, _, h1, ho, rfl⟩ := optAdd_eq_some h
    exact PureBnd.atomicOp hWin o a (ha h1) (fun _ _ => (smallPureOpWork_ok hWin o ho _).1)
      (fun _ _ => (smallPureOpWork_ok hWin o ho _).2.1) (fun _ _ => (smallPureOpWork_ok hWin o ho _).2.2)
  · cases h
  · cases h

private theorem pb_sub {Γ : List (Ty (atomicSig ℓ Pt))} {a b : AE Γ .nat} {P : Env Γ → Prop} {Ba Bb : ℕ}
    (ha : PureBnd ℓ w Pt MP a P Ba) (hb : PureBnd ℓ w Pt MP b P Bb) : PureBnd ℓ w Pt MP (.sub a b) P (Ba + Bb) := by
  obtain ⟨hpa, hba⟩ := ha; obtain ⟨hpb, hbb⟩ := hb
  exact ⟨⟨hpa, hpb⟩, fun ρ hP => ⟨⟨(hba ρ hP).1, (hbb ρ hP).1⟩, Nat.add_le_add (hba ρ hP).2 (hbb ρ hP).2⟩⟩

private theorem pb_lt {Γ : List (Ty (atomicSig ℓ Pt))} {a b : AE Γ .nat} {P : Env Γ → Prop} {Ba Bb : ℕ}
    (ha : PureBnd ℓ w Pt MP a P Ba) (hb : PureBnd ℓ w Pt MP b P Bb) : PureBnd ℓ w Pt MP (.lt a b) P (Ba + Bb) := by
  obtain ⟨hpa, hba⟩ := ha; obtain ⟨hpb, hbb⟩ := hb
  exact ⟨⟨hpa, hpb⟩, fun ρ hP => ⟨⟨(hba ρ hP).1, (hbb ρ hP).1⟩, Nat.add_le_add (hba ρ hP).2 (hbb ρ hP).2⟩⟩

private theorem pb_tget {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {a : AE Γ (.tbl t)} {b : AE Γ .nat} {P : Env Γ → Prop} {Ba Bb : ℕ}
    (ha : PureBnd ℓ w Pt MP a P Ba) (hb : PureBnd ℓ w Pt MP b P Bb) : PureBnd ℓ w Pt MP (.tget a b) P (Ba + Bb) := by
  obtain ⟨hpa, hba⟩ := ha; obtain ⟨hpb, hbb⟩ := hb
  exact ⟨⟨hpa, hpb⟩, fun ρ hP => ⟨⟨(hba ρ hP).1, (hbb ρ hP).1⟩, Nat.add_le_add (hba ρ hP).2 (hbb ρ hP).2⟩⟩

private theorem pb_modK {Γ : List (Ty (atomicSig ℓ Pt))} (k : ℕ) {a : AE Γ .nat} {P : Env Γ → Prop} {Ba : ℕ}
    (hk : Fits w k) (ha : PureBnd ℓ w Pt MP a P Ba) : PureBnd ℓ w Pt MP (.modK k a) P Ba := by
  obtain ⟨hpa, hba⟩ := ha; exact ⟨hpa, fun ρ hP => ⟨⟨hk, (hba ρ hP).1⟩, (hba ρ hP).2⟩⟩

private theorem pb_ite {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    {c : AE Γ .bool} {a b : AE Γ t} {B : ℕ}
    (h : optAdd (staticPureBound c) (optMax (staticPureBound a) (staticPureBound b)) = some B)
    (hc : ∀ {Bc}, staticPureBound c = some Bc → PureBnd ℓ w Pt MP c P Bc)
    (ha : ∀ {Ba}, staticPureBound a = some Ba → PureBnd ℓ w Pt MP a P Ba)
    (hb : ∀ {Bb}, staticPureBound b = some Bb → PureBnd ℓ w Pt MP b P Bb) : PureBnd ℓ w Pt MP (.ite c a b) P B := by
  obtain ⟨_, _, h1, hm, rfl⟩ := optAdd_eq_some h; obtain ⟨_, _, h2, h3, rfl⟩ := optMax_eq_some hm
  exact (hc h1).ite (ha h2) (hb h3)

private theorem pb_caseOpt {Γ : List (Ty (atomicSig ℓ Pt))} {ta t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    {c : AE Γ (.opt ta)} {a : AE Γ t} {b : AE (ta :: Γ) t} {B : ℕ}
    (h : optAdd (staticPureBound c) (optMax (staticPureBound a) (staticPureBound b)) = some B)
    (hc : ∀ {Bc}, staticPureBound c = some Bc → PureBnd ℓ w Pt MP c P Bc)
    (ha : ∀ {Ba}, staticPureBound a = some Ba → PureBnd ℓ w Pt MP a (fun _ => True) Ba)
    (hb : ∀ {Bb}, staticPureBound b = some Bb → PureBnd ℓ w Pt MP b (fun _ => True) Bb) :
    PureBnd ℓ w Pt MP (.caseOpt c a b) P B := by
  obtain ⟨_, _, h1, hm, rfl⟩ := optAdd_eq_some h; obtain ⟨_, _, h2, h3, rfl⟩ := optMax_eq_some hm
  exact (hc h1).caseOpt ((ha h2).conseq (fun _ _ => trivial) le_rfl) ((hb h3).conseq (fun _ _ => trivial) le_rfl)

private theorem pb_caseSum {Γ : List (Ty (atomicSig ℓ Pt))} {ta tb t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    {c : AE Γ (.sum ta tb)} {a : AE (ta :: Γ) t} {b : AE (tb :: Γ) t} {B : ℕ}
    (h : optAdd (staticPureBound c) (optMax (staticPureBound a) (staticPureBound b)) = some B)
    (hc : ∀ {Bc}, staticPureBound c = some Bc → PureBnd ℓ w Pt MP c P Bc)
    (ha : ∀ {Ba}, staticPureBound a = some Ba → PureBnd ℓ w Pt MP a (fun _ => True) Ba)
    (hb : ∀ {Bb}, staticPureBound b = some Bb → PureBnd ℓ w Pt MP b (fun _ => True) Bb) :
    PureBnd ℓ w Pt MP (.caseSum c a b) P B := by
  obtain ⟨_, _, h1, hm, rfl⟩ := optAdd_eq_some h; obtain ⟨_, _, h2, h3, rfl⟩ := optMax_eq_some hm
  exact (hc h1).caseSum ((ha h2).conseq (fun _ _ => trivial) le_rfl) ((hb h3).conseq (fun _ _ => trivial) le_rfl)

private theorem pb_letE {Γ : List (Ty (atomicSig ℓ Pt))} {ta t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    {a : AE Γ ta} {b : AE (ta :: Γ) t} {B : ℕ} (h : optAdd (staticPureBound a) (staticPureBound b) = some B)
    (ha : ∀ {Ba}, staticPureBound a = some Ba → PureBnd ℓ w Pt MP a P Ba)
    (hb : ∀ {Bb}, staticPureBound b = some Bb → PureBnd ℓ w Pt MP b (fun _ => True) Bb) :
    PureBnd ℓ w Pt MP (.letE a b) P B := by
  obtain ⟨_, _, h1, h2, rfl⟩ := optAdd_eq_some h; exact (ha h1).letE_drop (hb h2)

private theorem pb_tset {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    {m : AE Γ (.tbl t)} {i : AE Γ .nat} {a : AE Γ t} {B : ℕ}
    (h : optAdd (optAdd (staticPureBound m) (staticPureBound i)) (staticPureBound a) = some B)
    (hm : ∀ {Bm}, staticPureBound m = some Bm → PureBnd ℓ w Pt MP m P Bm)
    (hi : ∀ {Bi}, staticPureBound i = some Bi → PureBnd ℓ w Pt MP i P Bi)
    (ha : ∀ {Ba}, staticPureBound a = some Ba → PureBnd ℓ w Pt MP a P Ba) :
    PureBnd ℓ w Pt MP (.tset m i a) P B := by
  obtain ⟨_, _, hmi, h3, rfl⟩ := optAdd_eq_some h; obtain ⟨_, _, h1, h2, rfl⟩ := optAdd_eq_some hmi
  obtain ⟨hpm, hbm⟩ := hm h1; obtain ⟨hpi, hbi⟩ := hi h2; obtain ⟨hpa, hba⟩ := ha h3
  exact ⟨⟨hpm, hpi, hpa⟩, fun ρ hP => ⟨⟨(hbm ρ hP).1, (hbi ρ hP).1, (hba ρ hP).1⟩,
    Nat.add_le_add (Nat.add_le_add (hbm ρ hP).2 (hbi ρ hP).2) (hba ρ hP).2⟩⟩

private theorem pb_findB {Γ : List (Ty (atomicSig ℓ Pt))} {ta : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (K : ℕ) (hK : Fits w K) {l : AE Γ (.list ta)} {p : AE (ta :: Γ) .bool} {Bl Bp : ℕ}
    (hl : PureBnd ℓ w Pt MP l P Bl) (hp : PureBnd ℓ w Pt MP p (fun _ => True) Bp) :
    PureBnd ℓ w Pt MP (.findB K l p) P (Bl + K * Bp) := by
  obtain ⟨hpl, hbl⟩ := hl; obtain ⟨hpp, hbp⟩ := hp
  exact ⟨⟨hpl, hpp⟩, fun ρ hP => ⟨⟨hK, (hbl ρ hP).1, fun x _ => (hbp (.cons x ρ) trivial).1⟩,
    Nat.add_le_add (hbl ρ hP).2 (loopX_le_mul K _ _ fun x => (hbp (.cons x ρ) trivial).2)⟩⟩

private theorem pb_anyB {Γ : List (Ty (atomicSig ℓ Pt))} {ta : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (K : ℕ) (hK : Fits w K) {l : AE Γ (.list ta)} {p : AE (ta :: Γ) .bool} {Bl Bp : ℕ}
    (hl : PureBnd ℓ w Pt MP l P Bl) (hp : PureBnd ℓ w Pt MP p (fun _ => True) Bp) :
    PureBnd ℓ w Pt MP (.anyB K l p) P (Bl + K * Bp) := by
  obtain ⟨hpl, hbl⟩ := hl; obtain ⟨hpp, hbp⟩ := hp
  exact ⟨⟨hpl, hpp⟩, fun ρ hP => ⟨⟨hK, (hbl ρ hP).1, fun x _ => (hbp (.cons x ρ) trivial).1⟩,
    Nat.add_le_add (hbl ρ hP).2 (loopX_le_mul K _ _ fun x => (hbp (.cons x ρ) trivial).2)⟩⟩

private theorem pb_mapB {Γ : List (Ty (atomicSig ℓ Pt))} {ta tb : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (K : ℕ) (hK : Fits w K) {l : AE Γ (.list ta)} {p : AE (ta :: Γ) tb} {Bl Bp : ℕ}
    (hl : PureBnd ℓ w Pt MP l P Bl) (hp : PureBnd ℓ w Pt MP p (fun _ => True) Bp) :
    PureBnd ℓ w Pt MP (.mapB K l p) P (Bl + K * Bp) := by
  obtain ⟨hpl, hbl⟩ := hl; obtain ⟨hpp, hbp⟩ := hp
  exact ⟨⟨hpl, hpp⟩, fun ρ hP => ⟨⟨hK, (hbl ρ hP).1, fun x _ => (hbp (.cons x ρ) trivial).1⟩,
    Nat.add_le_add (hbl ρ hP).2 (loopX_le_mul K _ _ fun x => (hbp (.cons x ρ) trivial).2)⟩⟩

theorem PureBnd.ofStatic (hWin : RAMWordWindow w) {Γ : List (Ty (atomicSig ℓ Pt))}
    {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop} (e : AE Γ t) {B : ℕ}
    (h : staticPureBound e = Option.some B) : PureBnd ℓ w Pt MP e P B := by
  exact Expr.rec
    (motive := fun Γ t e => ∀ (P : Env Γ → Prop) (B : ℕ), staticPureBound e = Option.some B → PureBnd ℓ w Pt MP e P B)
    (var := fun v _ _ h => pb_zero (e := .var v) trivial (fun _ => ⟨trivial, rfl⟩) h)
    (unit := fun _ _ h => pb_zero (e := .unit) trivial (fun _ => ⟨trivial, rfl⟩) h)
    (bool := fun b _ _ h => pb_zero (e := .bool b) trivial (fun _ => ⟨trivial, rfl⟩) h)
    (nat := fun n _ _ h => pb_nat hWin n h)
    (add := fun _ _ _ _ _ _ h => nomatch h)
    (sub := fun _ _ iha ihb P _ h => pb_bin h (fun h1 => iha P _ h1) (fun h2 => ihb P _ h2) pb_sub)
    (mulK := fun _ _ _ _ _ h => nomatch h)
    (divK := fun k _ iha P _ h => pb_divMod hWin k h (fun h1 => iha P _ h1) (PureBnd.divK k))
    (modK := fun k _ iha P _ h => pb_divMod hWin k h (fun h1 => iha P _ h1) (pb_modK k))
    (lt := fun _ _ iha ihb P _ h => pb_bin h (fun h1 => iha P _ h1) (fun h2 => ihb P _ h2) pb_lt)
    (eqN := fun _ _ iha ihb P _ h => pb_bin h (fun h1 => iha P _ h1) (fun h2 => ihb P _ h2) PureBnd.eqN)
    (not := fun _ iha P _ h => iha P _ h)
    (and := fun _ _ iha ihb P _ h => pb_bin h (fun h1 => iha P _ h1) (fun h2 => ihb P _ h2) PureBnd.and)
    (ite := fun _ _ _ ihc iha ihb P _ h => pb_ite h (fun h1 => ihc P _ h1) (fun h2 => iha P _ h2) (fun h3 => ihb P _ h3))
    (pair := fun _ _ iha ihb P _ h => pb_bin h (fun h1 => iha P _ h1) (fun h2 => ihb P _ h2) PureBnd.pair)
    (fst := fun _ iha P _ h => iha P _ h)
    (snd := fun _ iha P _ h => iha P _ h)
    (inl := fun _ iha P _ h => iha P _ h)
    (inr := fun _ iha P _ h => iha P _ h)
    (none := fun _ _ h => pb_zero (e := .none) trivial (fun _ => ⟨trivial, rfl⟩) h)
    (some := fun _ iha P _ h => iha P _ h)
    (caseOpt := fun _ _ _ ihc iha ihb P _ h =>
      pb_caseOpt h (fun h1 => ihc P _ h1) (fun h2 => iha (fun _ => True) _ h2) (fun h3 => ihb (fun _ => True) _ h3))
    (caseSum := fun _ _ _ ihc iha ihb P _ h =>
      pb_caseSum h (fun h1 => ihc P _ h1) (fun h2 => iha (fun _ => True) _ h2) (fun h3 => ihb (fun _ => True) _ h3))
    (letE := fun _ _ iha ihb P _ h => pb_letE h (fun h1 => iha P _ h1) (fun h2 => ihb (fun _ => True) _ h2))
    (op := fun o _ iha P _ h => pb_op hWin o h (fun h1 => iha P _ h1))
    (nil := fun _ _ h => pb_zero (e := .nil) trivial (fun _ => ⟨trivial, rfl⟩) h)
    (cons := fun _ _ _ _ _ _ h => nomatch h)
    (len := fun _ iha P _ h => iha P _ h)
    (take := fun _ _ iha ihb P _ h => pb_bin h (fun h1 => iha P _ h1) (fun h2 => ihb P _ h2) PureBnd.take)
    (appendL := fun K _ _ iha ihb P _ h => pb_appendL hWin K h (fun h1 => iha P _ h1) (fun h2 => ihb P _ h2))
    (findB := fun K _ _ ihl ihp P _ h => pb_loopB hWin K h (fun h1 => ihl P _ h1) (fun h2 => ihp (fun _ => True) _ h2)
      fun hK hl hp => pb_findB K hK hl hp)
    (anyB := fun K _ _ ihl ihp P _ h => pb_loopB hWin K h (fun h1 => ihl P _ h1) (fun h2 => ihp (fun _ => True) _ h2)
      fun hK hl hp => pb_anyB K hK hl hp)
    (mapB := fun K _ _ ihl ihp P _ h => pb_loopB hWin K h (fun h1 => ihl P _ h1) (fun h2 => ihp (fun _ => True) _ h2)
      fun hK hl hp => pb_mapB K hK hl hp)
    (foldrB := fun K _ _ _ ihl ihz ihf P _ h =>
      pb_foldrB hWin K h (fun h1 => ihl P _ h1) (fun h2 => ihz P _ h2) (fun h3 => ihf (fun _ => True) _ h3))
    (tconst := fun _ iha P _ h => iha P _ h)
    (tget := fun _ _ iha ihb P _ h => pb_bin h (fun h1 => iha P _ h1) (fun h2 => ihb P _ h2) pb_tget)
    (tset := fun _ _ _ ihm ihi iha P _ h => pb_tset h (fun h1 => ihm P _ h1) (fun h2 => ihi P _ h2) (fun h3 => iha P _ h3))
    e P B h

theorem PureBnd.u8OfNat (hWin : RAMWordWindow w) {Γ : List (Ty (atomicSig ℓ Pt))}
    {a : AE Γ .nat} {P : Env Γ → Prop} {Ba : ℕ}
    (ha : PureBnd ℓ w Pt MP a P Ba) (hbound : ∀ ρ, P ρ → a.eval ρ < 2 ^ 64) :
    PureBnd ℓ w Pt MP
      (Expr.op (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (.inl (.inl .u8OfNat)) a) P (Ba + 8000) :=
  PureBnd.atomicOp hWin (Bo := 8000) .u8OfNat a ha (fun _ _ => valFits_bv hWin (by norm_num) _)
    (fun ρ hP => by
      have hb := bits_le_of_le_pow (le_of_lt (hbound ρ hP))
      simp only [_root_.ReductionDsl.Ops.ioW, Ty.io, AtomicSort.io]; omega)
    (fun ρ hP => by
      have hb := bits_le_of_le_pow (le_of_lt (hbound ρ hP))
      refine (rkPureOpW_le_1600 ℓ Pt w _ _).trans ?_
      simp only [compSz, _root_.ReductionDsl.Ops.ioW, Ty.io, AtomicPureOp.cost, AtomicSort.io]; omega)

private theorem pureBnd_bytesEq_nil35 (hWin : RAMWordWindow w) {Γ : List (Ty (atomicSig ℓ Pt))}
    {a : AE Γ (B 35)} {P : Env Γ → Prop} {Ba : ℕ}
    (ha : PureBnd ℓ w Pt MP a P Ba) (hlen : ∀ ρ, P ρ → (a.eval ρ).length ≤ 2 ^ 20) :
    PureBnd ℓ w Pt MP
      (Expr.op (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (.inl (.inl (.bytesEq 35 35)))
        (.pair a (Expr.op (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
          (.inl (.inl (.bytesLit 35 []))) .unit)))
      P (Ba + 53000000) :=
  (PureBnd.atomicOp hWin (Bo := 120000) (.bytesEq 35 35) _
    (ha.pair (PureBnd.ofStatic hWin _ rfl)) (fun _ _ => trivial)
    (fun ρ hP => by
      have hl := hlen ρ hP
      change 1 + (((a.eval ρ).length + 31) / 32 + 1) +
        ((([] : List (BitVec 8)).length + 31) / 32 + 1) + 1 ≤ 2 ^ 40
      simp only [List.length_nil]; omega)
    (fun ρ _ => (rkPureOpW_le_1600 ℓ Pt w _ _).trans (by
      change 1600 * (35 + 35) + 1600 * (min (a.eval ρ).length ([] : List (BitVec 8)).length / w + 1) ≤ _
      simp only [List.length_nil, Nat.min_zero, Nat.zero_div]; omega))).mono
    (by change Ba + (0 + 1600 * (35 + 0 + 5)) + 120000 ≤ Ba + 53000000; omega)

end PureBndEngine

section SpqrTabled

variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}

theorem KEOK.ofStatic (hWin : RAMWordWindow w)
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t)
    {B B' : ℕ} (h : staticPureBound e = some B) (hB : B ≤ B') :
    KEOK S ℓ w cap MP hWin qc Q_dom P e (fun ρ y => y = e.eval ρ) B' :=
  ((PureBnd.ofStatic hWin e h).mono hB).toKEOK

theorem KEOK.ofStatic_true (hWin : RAMWordWindow w)
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t)
    {B B' : ℕ} (h : staticPureBound e = some B) (hB : B ≤ B') :
    KEOK S ℓ w cap MP hWin qc Q_dom P e (fun _ _ => True) B' :=
  ((PureBnd.ofStatic hWin e h).mono hB).toKEOK_post fun _ _ => trivial

private theorem keok_spqrTabledLay [Inhabited Pt] [Zero Pt] (hWin : RAMWordWindow w)
    (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30)
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))} (op : AtomicSpqrKemOp) {N Bq Ba : ℕ}
    (hQry : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom op N Bq)
    (a : AExpr ℓ MP Γ ((atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).dom (spqrAOp ℓ MP op)))
    {P : Env Γ → Prop}
    {Qa : Env Γ → ((atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).dom (spqrAOp ℓ MP op)).denote → Prop}
    {Q : Env Γ → ((atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).cod (spqrAOp ℓ MP op)).denote → Prop}
    (ha : KEOK S ℓ w cap MP hWin qc Q_dom P a Qa Ba)
    (hqlen : ∀ ρ x, P ρ → Qa ρ x →
      (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
        (spqrKTag S ℓ Pt MP w hWin op) x)).length ≤ N)
    (hQ : ∀ ρ x y, P ρ → Qa ρ x →
      let codT := (compKindIface S ℓ Pt MP w (hwPos hWin)).cod (spqrKTag S ℓ Pt MP w hWin op)
      (∀ hn : codT.NoTbl, (layEnc (aEnc ℓ Pt) (sLay ℓ Pt codT hn) y).length ≤
        e2eOpGuardCap ℓ (spqrAOp ℓ MP op)) →
      Sat (aEnc ℓ Pt) codT (ofCapAndNat (e2eOpGuardCap ℓ (spqrAOp ℓ MP op)) 0 codT) y →
      Q ρ y) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (.op (spqrAOp ℓ MP op) a) Q (Ba + Bq) := by
  have hnh : isNonHmacE2EOp (spqrAOp ℓ MP op) = true := by cases op <;> rfl
  exact KEOK.mono
    (KEOK.tabledOpLay (hWin := hWin) hℓ hcap (spqrAOp ℓ MP op) (spqrAOp_tabled S ℓ Pt MP op) hnh a
      (Ba := Ba) (Bq := Bq) (Bpost := 0) ha (fun ρ x hP hx => hQry x (hqlen ρ x hP hx))
      (fun ρ x y hP _ hx _ _ hly hsy => ⟨trivial, hQ ρ x y hP hx hly hsy, le_rfl⟩)) (by omega)

/-- `KEOK` rule for any tabled `AtomicSpqrKemOp` (supersedes `HaltedKindDlBraidKEOK.KEOK.spqrTabledD`). -/
theorem KEOK.spqrTabledD [Inhabited Pt] [Zero Pt] (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hcap : cap ≤ 2 ^ 30) {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))} (op : AtomicSpqrKemOp) {N Bq Ba : ℕ}
    (hQry : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom op N Bq)
    (a : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      ((atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).dom (spqrAOp ℓ MP op)))
    {P : Env Γ → Prop}
    {Qa : Env Γ → ((atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).dom (spqrAOp ℓ MP op)).denote → Prop}
    {Q : Env Γ → ((atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).cod (spqrAOp ℓ MP op)).denote → Prop}
    (ha : KEOK S ℓ w cap MP hWin qc Q_dom P a Qa Ba)
    (hqlen : ∀ ρ x, P ρ → Qa ρ x →
      (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
        (spqrKTag S ℓ Pt MP w hWin op) x)).length ≤ N)
    (hQ : ∀ ρ x y, P ρ → Qa ρ x →
      let codT := (compKindIface S ℓ Pt MP w (hwPos hWin)).cod (spqrKTag S ℓ Pt MP w hWin op)
      Sat (aEnc ℓ Pt) codT (ofCapAndNat (e2eOpGuardCap ℓ (spqrAOp ℓ MP op)) 0 codT) y →
      Q ρ y) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (.op (spqrAOp ℓ MP op) a) Q (Ba + Bq) :=
  keok_spqrTabledLay hWin hℓ hcap op hQry a ha hqlen fun ρ x y hP hx _ hsy => hQ ρ x y hP hx hsy

/-- `.spqrBraidRecv` query wire-length bound (supersedes `HaltedKindDlBraidKEOK.dlBraidRecv_toQ_len`). -/
theorem dlBraidRecv_toQ_len (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom
      (spqrKTag S ℓ Pt MP w hWin .spqrBraidRecv)).denote) :
    (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (spqrKTag S ℓ Pt MP w hWin .spqrBraidRecv) x)).length ≤
      86 + bLen ℓ Pt x.1 + bLen ℓ Pt x.2.2 := by
  have hb := congrArg List.length (e2eOpSer_bits MP
    (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) (e2eKeyIndWireBijR S ℓ Pt w (hwPos hWin)) w
    (spqrAOp ℓ MP .spqrBraidRecv) (spqrAOp_tabled S ℓ Pt MP .spqrBraidRecv) rfl x)
  have htag := sessOpTagBits_len_le (.spqr .spqrBraidRecv) rfl
  have h64 := encode_bv_length x.2.1
  have hdom : (((sessDomTy ℓ Pt (.spqr .spqrBraidRecv)).bitCodec
      (sessDom_noTbl (.spqr .spqrBraidRecv))).encode x).length =
      bLen ℓ Pt x.1 + ((BitCodec.encode x.2.1).length + bLen ℓ Pt x.2.2) := by
    change (aEnc ℓ Pt (.bytes 32) x.1 ++
      (BitCodec.encode x.2.1 ++ aEnc ℓ Pt (.bytes 32) x.2.2)).length = _
    simp only [bLen, List.length_append]
  refine (le_of_eq hb.symm).trans ?_
  change ([false, true] ++ sessOpTagBits (.spqr .spqrBraidRecv) ++
    ((sessDomTy ℓ Pt (.spqr .spqrBraidRecv)).bitCodec
      (sessDom_noTbl (.spqr .spqrBraidRecv))).encode x).length ≤ _
  simp only [List.length_append, List.length_cons, List.length_nil, hdom]; omega

end SpqrTabled

/-! ## §2. Sharp `XQ17` Bounds for SPQR Ops & `.chainStep` (supersedes `HaltedKindXQSpqrSharp`) -/

section XQSpqrSharp

private theorem mk_t24_sharp_cap (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (o : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : (modelRawTbl ℓ Pt (keyIndSpec S) MP o).isSome = true)
    (hnh : isNonHmacE2EOp o = true) (hpowF : CompQuerySer.isPow8E2EOp o = false)
    (hRawStat : ∀ n, e2eOpRawExt ℓ o n = e2eOpRawExt ℓ o 0)
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom (.inl (.inl ⟨o, ho⟩))).denote)
    (ht24 : (e2eOpSer MP (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) w o ho hnh).2.time x ≤
      24 * ((e2eOpSer MP (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) w o ho hnh).2.bits x).length + 900)
    (Kl Cap Raw N B : ℕ)
    (hk : layK (sLay ℓ Pt ((e2eIface ℓ Pt (keyIndSpec S) MP
        (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin))).cod (.inl (.inl ⟨o, ho⟩)))
        (adm_noTbl _ (e2eOpCod_adm MP _ o ho))) ≤ Kl)
    (hcap : e2eOpGuardCap ℓ o = Cap) (hraw : e2eOpRawExt ℓ o 0 = Raw)
    (hq : (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (.inl (.inl ⟨o, ho⟩)) x)).length ≤ N)
    (hB : 54 * N + (2 * Raw + (Kl + 1) * (Cap + 1) + 7420) ≤ B) :
    (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)).XQ (.inl (.inl ⟨o, ho⟩)) x + 6 ≤ B := by
  have hw192 : w ≤ 192 := (ramWordWindow_ge64 hWin).2
  have h := xq17_static_t24_le S ℓ w Pt MP hWin o ho hnh hpowF hRawStat x ht24 Kl hk
  rw [hcap, hraw] at h; omega

theorem xq17_spqrChainNextKey_sharp_1024 (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (ho : (modelRawTbl ℓ Pt (keyIndSpec S) MP (spqrAOp ℓ MP .spqrChainNextKey)).isSome = true)
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom
      (.inl (.inl ⟨spqrAOp ℓ MP .spqrChainNextKey, ho⟩))).denote)
    (hq : (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (.inl (.inl ⟨spqrAOp ℓ MP .spqrChainNextKey, ho⟩)) x)).length ≤ 1024) :
    (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)).XQ
        (.inl (.inl ⟨spqrAOp ℓ MP .spqrChainNextKey, ho⟩)) x + 6 ≤ 877296 :=
  mk_t24_sharp_cap S ℓ w Pt MP hWin _ ho rfl rfl (fun _ => rfl) x
    (by dsimp only [e2eOpSer, NSerS.ofNSerI]
        exact sessDomSer_noNat_time_le w regQ_ge13 [false, true] (.spqr .spqrChainNextKey) rfl rfl rfl x)
    537 1024 131072 1024 877296
    ((layK_sLay_le ℓ Pt _ _).trans (by
      dsimp only [spqrAOp, e2eIface, liftIface, addRest, withOpQ, Sum.elim, Option.get, modelRawTbl,
        e2eRawTbl, AtomicSpqrKemOp.cod, B, U32, BV256, layKB]; omega))
    rfl (by change 2 ^ 17 = 131072; norm_num) hq (by norm_num)

theorem xq17_spqrChainNextKey_sharp_6p1M (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (ho : (modelRawTbl ℓ Pt (keyIndSpec S) MP (spqrAOp ℓ MP .spqrChainNextKey)).isSome = true)
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom
      (.inl (.inl ⟨spqrAOp ℓ MP .spqrChainNextKey, ho⟩))).denote)
    (hq : (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (.inl (.inl ⟨spqrAOp ℓ MP .spqrChainNextKey, ho⟩)) x)).length ≤ 6100000) :
    (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)).XQ
        (.inl (.inl ⟨spqrAOp ℓ MP .spqrChainNextKey, ho⟩)) x + 6 ≤ 330222000 :=
  mk_t24_sharp_cap S ℓ w Pt MP hWin _ ho rfl rfl (fun _ => rfl) x
    (by dsimp only [e2eOpSer, NSerS.ofNSerI]
        exact sessDomSer_noNat_time_le w regQ_ge13 [false, true] (.spqr .spqrChainNextKey) rfl rfl rfl x)
    537 1024 131072 6100000 330222000
    ((layK_sLay_le ℓ Pt _ _).trans (by
      dsimp only [spqrAOp, e2eIface, liftIface, addRest, withOpQ, Sum.elim, Option.get, modelRawTbl,
        e2eRawTbl, AtomicSpqrKemOp.cod, B, U32, BV256, layKB]; omega))
    rfl (by change 2 ^ 17 = 131072; norm_num) hq (by norm_num)

theorem xq17_spqrNegotiateInit_sharp_6p1M (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (ho : (modelRawTbl ℓ Pt (keyIndSpec S) MP (spqrAOp ℓ MP .spqrNegotiateInit)).isSome = true)
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom
      (.inl (.inl ⟨spqrAOp ℓ MP .spqrNegotiateInit, ho⟩))).denote)
    (hq : (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (.inl (.inl ⟨spqrAOp ℓ MP .spqrNegotiateInit, ho⟩)) x)).length ≤ 6100000) :
    (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)).XQ
        (.inl (.inl ⟨spqrAOp ℓ MP .spqrNegotiateInit, ho⟩)) x + 6 ≤ 598900000 :=
  mk_t24_sharp_cap S ℓ w Pt MP hWin _ ho rfl rfl (fun _ => rfl) x
    (by dsimp only [e2eOpSer, NSerS.ofNSerI]
        exact sessDomSer_noNat_time_le w regQ_ge13 [false, true] (.spqr .spqrNegotiateInit) rfl rfl rfl x)
    254 1048576 1048576 6100000 598900000
    ((layK_sLay_le ℓ Pt _ _).trans (by
      dsimp only [spqrAOp, e2eIface, liftIface, addRest, withOpQ, Sum.elim, Option.get, modelRawTbl,
        e2eRawTbl, AtomicSpqrKemOp.cod, B, layKB]; omega))
    (by change 2 ^ 20 = 1048576; norm_num) (by change 2 ^ 20 = 1048576; norm_num) hq (by norm_num)

theorem xq17_spqrChainFromVn_sharp_6p1M (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (ho : (modelRawTbl ℓ Pt (keyIndSpec S) MP (spqrAOp ℓ MP .spqrChainFromVn)).isSome = true)
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom
      (.inl (.inl ⟨spqrAOp ℓ MP .spqrChainFromVn, ho⟩))).denote)
    (hq : (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (.inl (.inl ⟨spqrAOp ℓ MP .spqrChainFromVn, ho⟩)) x)).length ≤ 6100000) :
    (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)).XQ
        (.inl (.inl ⟨spqrAOp ℓ MP .spqrChainFromVn, ho⟩)) x + 6 ≤ 351960000 :=
  mk_t24_sharp_cap S ℓ w Pt MP hWin _ ho rfl rfl (fun _ => rfl) x
    (by dsimp only [e2eOpSer, NSerS.ofNSerI]
        exact sessDomSer_noNat_time_le w regQ_ge13 [false, true] (.spqr .spqrChainFromVn) rfl rfl rfl x)
    2813 2048 8388608 6100000 351960000
    ((layK_sLay_le ℓ Pt _ _).trans (by
      dsimp only [spqrAOp, e2eIface, liftIface, addRest, withOpQ, Sum.elim, Option.get, modelRawTbl,
        e2eRawTbl, AtomicSpqrKemOp.cod, B, U32, U64, BV256, spqrParamsT, spqrDirT, spqrPrevEntryT,
        spqrEpochLinkT, spqrChainT, layKB]; omega))
    rfl (by change 2 ^ 23 = 8388608; norm_num) hq (by norm_num)

theorem xq17_spqrChainAddEpoch_sharp_6p1M (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (ho : (modelRawTbl ℓ Pt (keyIndSpec S) MP (spqrAOp ℓ MP .spqrChainAddEpoch)).isSome = true)
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom
      (.inl (.inl ⟨spqrAOp ℓ MP .spqrChainAddEpoch, ho⟩))).denote)
    (hq : (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (.inl (.inl ⟨spqrAOp ℓ MP .spqrChainAddEpoch, ho⟩)) x)).length ≤ 6100000) :
    (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)).XQ
        (.inl (.inl ⟨spqrAOp ℓ MP .spqrChainAddEpoch, ho⟩)) x + 6 ≤ 19081100000 := by
  have hw192 : w ≤ 192 := (ramWordWindow_ge64 hWin).2
  rw [xq17_op_eq S ℓ w (2 ^ 20) Pt MP (hwPos hWin) (hwFour hWin) ⟨spqrAOp ℓ MP .spqrChainAddEpoch, ho⟩ x]
  have h1 := compKindQueryCode_XQ_static_le S ℓ w (2 ^ 20) Pt MP (hwPos hWin) (hwFour hWin)
    (spqrAOp ℓ MP .spqrChainAddEpoch) ho rfl rfl x
  dsimp only at h1
  have hk : layK (sLay ℓ Pt ((e2eIface ℓ Pt (keyIndSpec S) MP
      (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin))).cod (.inl (.inl ⟨spqrAOp ℓ MP .spqrChainAddEpoch, ho⟩)))
      (adm_noTbl _ (e2eOpCod_adm MP _ (spqrAOp ℓ MP .spqrChainAddEpoch) ho))) ≤ 2850 :=
    (layK_sLay_le ℓ Pt _ _).trans (by
      dsimp only [spqrAOp, e2eIface, liftIface, addRest, withOpQ, Sum.elim, Option.get, modelRawTbl,
        e2eRawTbl, AtomicSpqrKemOp.cod, B, U32, U64, BV256, spqrParamsT, spqrDirT, spqrPrevEntryT,
        spqrEpochLinkT, spqrChainT, layKB]; omega)
  have hmul := Nat.mul_le_mul_right (e2eOpGuardCap ℓ (spqrAOp ℓ MP .spqrChainAddEpoch) + 1) (Nat.add_le_add_right hk 1)
  have hcap : e2eOpGuardCap ℓ (spqrAOp ℓ MP .spqrChainAddEpoch) = 6000000 := rfl
  have hraw : e2eOpRawExt ℓ (spqrAOp ℓ MP .spqrChainAddEpoch) 0 = 8388608 := by change 2 ^ 23 = 8388608; norm_num
  change (compKindQueryCode S ℓ Pt MP w (hwPos hWin) (hwFour hWin) (2 ^ 20)).XQ
      (.inl (.inl ⟨spqrAOp ℓ MP .spqrChainAddEpoch, ho⟩)) x ≤
    321 * (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (.inl (.inl ⟨spqrAOp ℓ MP .spqrChainAddEpoch, ho⟩)) x)).length + _ + _ + 10 * w + 5500 at h1
  rw [hraw] at h1
  rw [hcap] at hmul h1
  have hM := Nat.mul_le_mul_left 321 hq
  have hC : 321 * 6100000 + 2 * 8388608 + 2851 * 6000001 + 10 * 192 + 5506 ≤ 19081100000 := by norm_num
  omega

theorem xq17_chainStep_sharp_1024 (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (ho : (modelRawTbl ℓ Pt (keyIndSpec S) MP (.inr (.inr (.inl .chainStep)))).isSome = true)
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom
      (.inl (.inl ⟨.inr (.inr (.inl .chainStep)), ho⟩))).denote)
    (hq : (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (.inl (.inl ⟨.inr (.inr (.inl .chainStep)), ho⟩)) x)).length ≤ 1024) :
    (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)).XQ
        (.inl (.inl ⟨.inr (.inr (.inl .chainStep)), ho⟩)) x + 6 ≤ 839296 :=
  mk_t24_sharp_cap S ℓ w Pt MP hWin _ ho rfl rfl (fun _ => rfl) x
    (by dsimp only [e2eOpSer, NSerS.ofNSerI]
        exact sessDomSer_noNat_time_le w regQ_ge13 [false, true] (.sym .chainStep) rfl rfl rfl x)
    500 1024 131072 1024 839296
    ((layK_sLay_le ℓ Pt _ _).trans (by
      dsimp only [e2eIface, liftIface, addRest, withOpQ, Sum.elim, Option.get, modelRawTbl,
        e2eRawTbl, AtomicSymOp.cod, B, U32, BV256, layKB]; omega))
    rfl (by change 2 ^ 17 = 131072; norm_num) hq (by norm_num)

theorem spqrQryOK_negInit_xq17_sharp (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) :
    SpqrQryOK S ℓ w Pt MP hWin (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin))
      (fun _ _ => True) .spqrNegotiateInit 6100000 600000000 :=
  fun x hx => ⟨(xq17_spqrNegotiateInit_sharp_6p1M S ℓ w Pt MP hWin
    (spqrAOp_tabled S ℓ Pt MP .spqrNegotiateInit) x hx).trans (by decide), trivial⟩

end XQSpqrSharp

/-! ## §3. SPQR Invariants, `layEnc`/`io` Algebra, & Query Wire-Length Bounds -/

section SpqrAlgebra

private abbrev spqrVnWorkShpK (ℓ : ℕ) (Pt : Type) : Shp (spqrVnT (ℓ := ℓ) (Pt := Pt)) :=
  ((2, 577), ((1, 32), ((1, 32), ((1, 32), (1, 32)))))

private def ChainK (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (ch : (spqrChainT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (spqrChainT (ℓ := ℓ) (Pt := Pt)) (adm_noTbl _ rfl)) ch).length ≤ 6000000

private def ChainJoinK (ℓ : ℕ) (Pt : Type) (ch : (spqrChainT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  (spqrChainT (ℓ := ℓ) (Pt := Pt)).io ch ≤ 6250000

private def PartsK (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (p : (spqrStatePartsT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  (∀ b, p.1 = some b → bLen ℓ Pt b ≤ 2 ^ 20) ∧
  Sat (aEnc ℓ Pt) (.opt spqrVnT) (spqrVnWorkShpK ℓ Pt) p.2.1 ∧
  (∀ ch, p.2.2 = some ch → ChainK ℓ Pt ch)

private abbrev entriesIo (ℓ : ℕ) (Pt : Type)
    (es : (Ty.list (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt))).denote) : ℕ :=
  (Ty.list (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt))).io es

private abbrev dirIo (ℓ : ℕ) (Pt : Type) (d : (spqrDirT (ℓ := ℓ) (Pt := Pt)).denote) : ℕ :=
  (spqrDirT (ℓ := ℓ) (Pt := Pt)).io d

private def LinkListOK (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (orig lks : List (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  (Ty.list (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt))).io lks ≤
    (Ty.list (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt))).io orig ∧
  ∀ lk ∈ lks, ∀ d, lk.1 = some d → bLen ℓ Pt d.2.1 ≤ 6000000

private theorem io_list_cons {S₀ : _root_.ReductionDsl.Sig} {t : Ty S₀} (x : t.denote)
    (xs : List t.denote) : (Ty.list t).io (x :: xs) = t.io x + (Ty.list t).io xs := by
  simp only [Ty.io, List.map_cons, List.sum_cons]; omega

private theorem io_list_nil_le {S₀ : _root_.ReductionDsl.Sig} {t : Ty S₀} :
    ∀ xs : List t.denote, (Ty.list t).io [] ≤ (Ty.list t).io xs
  | [] => le_rfl
  | _ :: xs => by have := io_list_nil_le (t := t) xs; rw [io_list_cons]; omega

private theorem list_io_take {S₀ : _root_.ReductionDsl.Sig} {t : Ty S₀} :
    ∀ (l : List t.denote) (n : ℕ), (Ty.list t).io (l.take n) ≤ (Ty.list t).io l
  | [], _ => by simp
  | _ :: xs, 0 => by
      have := io_list_nil_le (t := t) xs
      simp only [List.take_zero]; rw [io_list_cons]; omega
  | _ :: xs, n + 1 => by
      have := list_io_take xs n
      simp only [List.take_succ_cons]; rw [io_list_cons, io_list_cons]; omega

private theorem list_io_drop {S₀ : _root_.ReductionDsl.Sig} {t : Ty S₀} :
    ∀ (l : List t.denote) (n : ℕ), (Ty.list t).io (l.drop n) ≤ (Ty.list t).io l
  | [], _ => by simp
  | _, 0 => le_rfl
  | _ :: xs, n + 1 => by
      have := list_io_drop xs n
      simp only [List.drop_succ_cons]; rw [io_list_cons]; omega

private theorem list_io_set {S₀ : _root_.ReductionDsl.Sig} {t : Ty S₀} (k : ℕ) (a x : t.denote)
    (hx : t.io x ≤ t.io a + k) :
    ∀ (l : List t.denote) (i : ℕ), l[i]? = some a → (Ty.list t).io (l.set i x) ≤ (Ty.list t).io l + k
  | [], _, h => by simp at h
  | _ :: _, 0, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [List.set_cons_zero]; rw [io_list_cons, io_list_cons]; omega
  | _ :: ys, i + 1, h => by
      simp only [List.getElem?_cons_succ] at h
      have := list_io_set k a x hx ys i h
      simp only [List.set_cons_succ]; rw [io_list_cons, io_list_cons]; omega

private theorem entriesIo_eq_len (ℓ : ℕ) (Pt : Type) :
    ∀ es : List (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt)).denote, entriesIo ℓ Pt es = 1 + 3 * es.length
  | [] => rfl
  | x :: xs => by
      have ih := entriesIo_eq_len ℓ Pt xs
      have hx : (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt)).io x = 3 := rfl
      unfold entriesIo at ih ⊢; rw [io_list_cons, hx, ih, List.length_cons]; omega

private theorem dirIo_eq (ℓ : ℕ) (Pt : Type) (d : (spqrDirT (ℓ := ℓ) (Pt := Pt)).denote) :
    dirIo ℓ Pt d =
      1 + 1 + (1 + ((d.2.1.length + 31) / 32 + 1) +
        (1 + entriesIo ℓ Pt d.2.2.1 + ((d.2.2.2.length + 31) / 32 + 1))) := rfl

private theorem layEnc_list_nil' {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {t : Ty (atomicSig ℓ Pt)} (h : (Ty.list t).NoTbl) :
    (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.list t) h) ([] : List t.denote)).length = 1 := by
  simp only [sLay, layEnc, layEncList, List.length_singleton]

private theorem layEnc_list_cons' {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {t : Ty (atomicSig ℓ Pt)} (h : (Ty.list t).NoTbl) (ht : t.NoTbl) (a : t.denote) (l : List t.denote) :
    (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.list t) h) (a :: l)).length =
      1 + (layEnc (aEnc ℓ Pt) (sLay ℓ Pt t ht) a).length +
        (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.list t) h) l).length := by
  have hp : h = ht := Subsingleton.elim _ _
  subst hp; simp only [sLay, layEnc, layEncList, List.length_cons, List.length_append]; omega

private theorem layEnc_prevEntries_len {ℓ : ℕ} {Pt : Type} [BitCodec Pt] :
    ∀ es : List (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt)).denote,
      (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.list (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt))) (adm_noTbl _ rfl)) es).length =
        1 + 289 * es.length
  | [] => by rw [layEnc_list_nil']; simp
  | (u, k) :: rest => by
      have ih := layEnc_prevEntries_len rest
      have hu : (aEnc ℓ Pt .u32 u).length = 32 := encode_bv_length _
      have hk : (aEnc ℓ Pt .bv256 k).length = 256 := encode_bv_length _
      rw [layEnc_list_cons' _ (adm_noTbl _ rfl), layEnc_prod _ (adm_noTbl _ rfl) (adm_noTbl _ rfl),
        layEnc_base, layEnc_base, List.length_cons]; omega

private abbrev constDirShp (ℓ : ℕ) (Pt : Type) : Shp (spqrDirT (ℓ := ℓ) (Pt := Pt)) :=
  ((1, 32), ((2, 577), ((2201, ((1, 32), (1, 256))), (1, 316))))

private theorem layEnc_spqrDirOpt_len_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (d? : Option (spqrDirT (ℓ := ℓ) (Pt := Pt)).denote)
    (hs : Sat (aEnc ℓ Pt) (.opt (spqrDirT (ℓ := ℓ) (Pt := Pt))) (constDirShp ℓ Pt) d?) :
    (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.opt (spqrDirT (ℓ := ℓ) (Pt := Pt))) (adm_noTbl _ rfl)) d?).length ≤
      637016 := by
  cases d? with
  | none => rw [layEnc_opt_none]; omega
  | some d =>
      rcases d with ⟨ctr, next, es, tail⟩
      have hc : (aEnc ℓ Pt .u32 ctr).length = 32 := encode_bv_length _
      have hn : (aEnc ℓ Pt (.bytes 32) next).length ≤ 577 := hs.2.1.2
      have hesLen : es.length ≤ 2201 := hs.2.2.1.1
      have hes := layEnc_prevEntries_len (ℓ := ℓ) (Pt := Pt) es
      have ht : (aEnc ℓ Pt (.bytes 35) tail).length ≤ 316 := hs.2.2.2.2
      rw [layEnc_opt_some _ (adm_noTbl _ rfl), layEnc_prod _ (adm_noTbl _ rfl) (adm_noTbl _ rfl),
        layEnc_base, layEnc_prod _ (adm_noTbl _ rfl) (adm_noTbl _ rfl), layEnc_base,
        layEnc_prod _ (adm_noTbl _ rfl) (adm_noTbl _ rfl), layEnc_base]; omega

private theorem layEnc_spqrLinks_len_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] :
    ∀ lks : List (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).denote,
      (∀ lk ∈ lks, Sat (aEnc ℓ Pt) (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)) (constDirShp ℓ Pt, constDirShp ℓ Pt) lk) →
      (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.list (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt))) (adm_noTbl _ rfl)) lks).length ≤
        1 + 1274033 * lks.length
  | [], _ => by rw [layEnc_list_nil']; omega
  | (s?, r?) :: rest, h => by
      have h0 := h (s?, r?) List.mem_cons_self
      have hs := layEnc_spqrDirOpt_len_le s? h0.1
      have hr := layEnc_spqrDirOpt_len_le r? h0.2
      have ih := layEnc_spqrLinks_len_le rest fun x hx => h x (List.mem_cons_of_mem _ hx)
      rw [layEnc_list_cons' _ (adm_noTbl _ rfl), layEnc_prod _ (adm_noTbl _ rfl) (adm_noTbl _ rfl),
        List.length_cons]; omega

private theorem layEnc_spqrParamsOpt_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (pr? : Option (spqrParamsT (ℓ := ℓ) (Pt := Pt)).denote) :
    (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.opt (spqrParamsT (ℓ := ℓ) (Pt := Pt))) (adm_noTbl _ rfl)) pr?).length ≤ 65 := by
  cases pr? with
  | none => rw [layEnc_opt_none]; omega
  | some p =>
      rcases p with ⟨p1, p2⟩
      have h1 : (aEnc ℓ Pt .u32 p1).length = 32 := encode_bv_length _
      have h2 : (aEnc ℓ Pt .u32 p2).length = 32 := encode_bv_length _
      rw [layEnc_opt_some _ (adm_noTbl _ rfl), layEnc_prod _ (adm_noTbl _ rfl) (adm_noTbl _ rfl),
        layEnc_base, layEnc_base]; omega

private theorem chainK_of_constShp {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ch : (spqrChainT (ℓ := ℓ) (Pt := Pt)).denote}
    (h : Sat (aEnc ℓ Pt) spqrChainT spqrStatePartsConstShp.2.2 ch) : ChainK ℓ Pt ch := by
  rcases ch with ⟨dir, curEp, lks, nextRoot, sendEp, params?⟩
  have hd : (aEnc ℓ Pt .u32 dir).length = 32 := encode_bv_length _
  have hc : (aEnc ℓ Pt .u64 curEp).length = 64 := encode_bv_length _
  have hlL : lks.length ≤ 4 := h.2.2.1.1
  have hl := layEnc_spqrLinks_len_le lks h.2.2.1.2
  have hnr : (aEnc ℓ Pt (.bytes 32) nextRoot).length ≤ 577 := h.2.2.2.1.2
  have hse : (aEnc ℓ Pt .u64 sendEp).length = 64 := encode_bv_length _
  have hpr := layEnc_spqrParamsOpt_le (ℓ := ℓ) (Pt := Pt) params?
  unfold ChainK
  rw [layEnc_prod _ (adm_noTbl _ rfl) (adm_noTbl _ rfl), layEnc_base,
    layEnc_prod _ (adm_noTbl _ rfl) (adm_noTbl _ rfl), layEnc_base,
    layEnc_prod _ (adm_noTbl _ rfl) (adm_noTbl _ rfl),
    layEnc_prod _ (adm_noTbl _ rfl) (adm_noTbl _ rfl), layEnc_base,
    layEnc_prod _ (adm_noTbl _ rfl) (adm_noTbl _ rfl), layEnc_base]; omega

private theorem partsKOfSplit {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {p : (spqrStatePartsT (ℓ := ℓ) (Pt := Pt)).denote}
    (hp : Sat (aEnc ℓ Pt) spqrStatePartsT spqrStatePartsConstShp p) : PartsK ℓ Pt p :=
  ⟨fun b hb => by
    have h1 := hp.1
    rw [hb] at h1
    exact h1.2.trans (by show (576001 : ℕ) ≤ 1048576; omega),
   hp.2.1, fun ch hch => by have h2 := hp.2.2; rw [hch] at h2; exact chainK_of_constShp h2⟩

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
          cases pr?
          · change 1 ≤ 4; omega
          · change 1 + (1 + 1 + 1) ≤ 4; omega
        have hio : (Ty.opt (spqrVnT (ℓ := ℓ) (Pt := Pt))).io (some (ak, (u1, (u2, pr?)))) =
            6 + ((ak.length + 31) / 32 + 1) + (Ty.opt (spqrParamsT (ℓ := ℓ) (Pt := Pt))).io pr? := by
          dsimp only [spqrVnT, U32, B, Ty.io, AtomicSort.io]; omega
        omega
  have hch : (Ty.opt (spqrChainT (ℓ := ℓ) (Pt := Pt))).io ch? ≤ 6250001 := by
    cases ch? with
    | none => change 1 ≤ 6250001; omega
    | some ch =>
        have hc := h3 ch rfl
        unfold ChainJoinK at hc; change 1 + _ ≤ _; omega
  change 1 + (Ty.opt (B (ℓ := ℓ) (Pt := Pt) 32)).io v1? +
    (1 + (Ty.opt (spqrVnT (ℓ := ℓ) (Pt := Pt))).io vn? +
      (Ty.opt (spqrChainT (ℓ := ℓ) (Pt := Pt))).io ch?) ≤ 6300000
  omega

private theorem links_mem_layEnc_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] :
    ∀ (lks : List (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).denote)
      (lk : (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).denote), lk ∈ lks →
      (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)) (adm_noTbl _ rfl)) lk).length ≤
      (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.list (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt))) (adm_noTbl _ rfl)) lks).length
  | [], _, h => by simp at h
  | _ :: ys, lk, h => by
      rw [layEnc_list_cons' _ (adm_noTbl _ rfl)]
      rcases List.mem_cons.1 h with rfl | h
      · omega
      · have := links_mem_layEnc_le ys lk h; omega

private theorem chain_link_dir_bounds {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (ch : (spqrChainT (ℓ := ℓ) (Pt := Pt)).denote) (hch : ChainK ℓ Pt ch)
    (lk : (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).denote) (hmem : lk ∈ ch.2.2.1)
    (d : (spqrDirT (ℓ := ℓ) (Pt := Pt)).denote) (hd : lk.1 = some d ∨ lk.2 = some d) :
    bLen ℓ Pt d.2.1 ≤ 6000000 ∧ d.2.2.2.length ≤ 2 ^ 20 := by
  have h1 : bLen ℓ Pt d.2.1 ≤
      (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)) (adm_noTbl _ rfl)) lk).length ∧
    (aEnc ℓ Pt (.bytes 35) d.2.2.2).length ≤
      (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)) (adm_noTbl _ rfl)) lk).length := by
    rcases lk with ⟨s?, r?⟩
    rw [layEnc_prod _ (adm_noTbl _ rfl) (adm_noTbl _ rfl)]
    rcases hd with h1 | h2 <;>
    · dsimp only at *; subst_vars; rcases d with ⟨ctr, next, es, tail⟩
      rw [layEnc_opt_some _ (adm_noTbl _ rfl), layEnc_prod _ (adm_noTbl _ rfl) (adm_noTbl _ rfl),
        layEnc_prod _ (adm_noTbl _ rfl) (adm_noTbl _ rfl), layEnc_prod _ (adm_noTbl _ rfl) (adm_noTbl _ rfl),
        layEnc_base (.bytes 32), layEnc_base (.bytes 35)]
      dsimp only [bLen]; omega
  have h2 := links_mem_layEnc_le ch.2.2.1 lk hmem
  have h3 : (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.list (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt))) (adm_noTbl _ rfl)) ch.2.2.1).length ≤
      (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (spqrChainT (ℓ := ℓ) (Pt := Pt)) (adm_noTbl _ rfl)) ch).length := by
    rcases ch with ⟨_, _, _, _, _, _⟩; simp only [spqrChainT, sLay, layEnc, List.length_append]; omega
  have h1r := h1.2
  rw [aEnc_bytes_length] at h1r
  unfold ChainK at hch
  have h20 : (2 : ℕ) ^ 20 = 1048576 := by norm_num
  exact ⟨by omega, by omega⟩

private theorem chainK_to_joinK {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (ch : (spqrChainT (ℓ := ℓ) (Pt := Pt)).denote) (hch : ChainK ℓ Pt ch) : ChainJoinK ℓ Pt ch := by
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
  rcases ch with ⟨a, b, L, c⟩; dsimp only at hlks h0 ⊢
  let cT : Ty (atomicSig ℓ Pt) := .prod (B 32) (.prod U64 (.opt spqrParamsT))
  change 1 + (U32 (ℓ := ℓ) (Pt := Pt)).io a + (1 + (U64 (ℓ := ℓ) (Pt := Pt)).io b +
    (1 + (Ty.list (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt))).io lks' + cT.io c)) ≤ 6250000
  change 1 + (U32 (ℓ := ℓ) (Pt := Pt)).io a + (1 + (U64 (ℓ := ℓ) (Pt := Pt)).io b +
    (1 + (Ty.list (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt))).io L + cT.io c)) ≤ _ at h0
  omega

private theorem chain_set_recv_joinK {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (ch : (spqrChainT (ℓ := ℓ) (Pt := Pt)).denote) (hch : ChainK ℓ Pt ch) (i : ℕ)
    (lk : (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).denote) (hlk : (ch.2.2.1.take 4)[i]? = some lk)
    (d d' : (spqrDirT (ℓ := ℓ) (Pt := Pt)).denote) (hd : lk.2 = some d)
    (hd' : dirIo ℓ Pt d' ≤ dirIo ℓ Pt d + 30000) :
    ChainJoinK ℓ Pt (ch.1, (ch.2.1, ((ch.2.2.1.take 4).set i (lk.1, some d'), ch.2.2.2))) := by
  have hx : (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).io (lk.1, some d') ≤
      (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).io lk + 30000 := by
    rcases lk with ⟨s, r⟩; dsimp only at hd ⊢; subst hd
    change 1 + (Ty.opt (spqrDirT (ℓ := ℓ) (Pt := Pt))).io s + (1 + dirIo ℓ Pt d') ≤
      1 + (Ty.opt (spqrDirT (ℓ := ℓ) (Pt := Pt))).io s + (1 + dirIo ℓ Pt d) + 30000; omega
  have hset := list_io_set 30000 lk (lk.1, some d') hx (ch.2.2.1.take 4) i hlk
  have htake := list_io_take ch.2.2.1 4
  exact chain_replace_links_joinK ch hch _ (by omega)

private theorem chain_set_send_joinK {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (ch : (spqrChainT (ℓ := ℓ) (Pt := Pt)).denote) (hch : ChainK ℓ Pt ch)
    (lks : List (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).denote) (hlks : LinkListOK ℓ Pt ch.2.2.1 lks)
    (i : ℕ) (lk : (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).denote) (hlk : (lks.take 4)[i]? = some lk)
    (d : (spqrDirT (ℓ := ℓ) (Pt := Pt)).denote) (hd : lk.1 = some d)
    (ctr' : BitVec 32) (nk : (B (ℓ := ℓ) (Pt := Pt) 32).denote) (hnk : bLen ℓ Pt nk ≤ 1024)
    (sendEp' : BitVec 64) :
    ChainJoinK ℓ Pt (ch.1, (ch.2.1, ((lks.take 4).set i (some (ctr', (nk, d.2.2)), lk.2),
      (ch.2.2.2.1, (sendEp', ch.2.2.2.2.2))))) := by
  have hnk_len : 9 * nk.length + 1 ≤ 1024 := aEnc_bytes_length ℓ Pt 32 nk ▸ hnk
  have hd' : dirIo ℓ Pt (ctr', (nk, d.2.2)) ≤ dirIo ℓ Pt d + 30000 := by rw [dirIo_eq, dirIo_eq]; dsimp only; omega
  have hx : (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).io (some (ctr', (nk, d.2.2)), lk.2) ≤
      (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).io lk + 30000 := by
    rcases lk with ⟨s, r⟩; dsimp only at hd ⊢; subst hd
    change 1 + (1 + dirIo ℓ Pt (ctr', (nk, d.2.2))) + (Ty.opt (spqrDirT (ℓ := ℓ) (Pt := Pt))).io r ≤
      1 + (1 + dirIo ℓ Pt d) + (Ty.opt (spqrDirT (ℓ := ℓ) (Pt := Pt))).io r + 30000; omega
  have hset := list_io_set 30000 lk _ hx (lks.take 4) i hlk
  have htake := list_io_take lks 4
  have hio_eq : (spqrChainT (ℓ := ℓ) (Pt := Pt)).io
      (ch.1, (ch.2.1, ((lks.take 4).set i (some (ctr', (nk, d.2.2)), lk.2),
        (ch.2.2.2.1, (sendEp', ch.2.2.2.2.2))))) =
      (spqrChainT (ℓ := ℓ) (Pt := Pt)).io
      (ch.1, (ch.2.1, ((lks.take 4).set i (some (ctr', (nk, d.2.2)), lk.2), ch.2.2.2))) := by
    rcases ch with ⟨_, _, _, _, _, _⟩; rfl
  unfold ChainJoinK; rw [hio_eq]
  exact chain_replace_links_joinK ch hch _ (by have := hlks.1; omega)

private theorem clearLinkSendNext_io_le {ℓ : ℕ} {Pt : Type}
    (x : (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).denote) :
    (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).io (clearLinkSendNext (ℓ := ℓ) x) ≤
      (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).io x := by
  rcases x with ⟨s?, r?⟩
  cases s? with
  | none => exact le_rfl
  | some s =>
      change 1 + (1 + dirIo ℓ Pt (s.1, ([], s.2.2))) + (Ty.opt (spqrDirT (ℓ := ℓ) (Pt := Pt))).io r? ≤
        1 + (1 + dirIo ℓ Pt s) + (Ty.opt (spqrDirT (ℓ := ℓ) (Pt := Pt))).io r?
      rw [dirIo_eq, dirIo_eq]; dsimp only
      have : (([] : List (BitVec 8)).length + 31) / 32 + 1 = 1 := rfl
      rw [this]; omega

private theorem linkListOK_clearSendPrefix {ℓ : ℕ} {Pt : Type} [BitCodec Pt] :
    ∀ (n : ℕ) (lks : List (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).denote),
      (∀ lk ∈ lks, ∀ d, lk.1 = some d → bLen ℓ Pt d.2.1 ≤ 6000000) →
      LinkListOK ℓ Pt lks (clearSendPrefixV (ℓ := ℓ) n lks)
  | 0, _, h => ⟨le_rfl, h⟩
  | _ + 1, [], h => ⟨le_rfl, h⟩
  | n + 1, lk :: rest, h => by
      have ih := linkListOK_clearSendPrefix n rest fun x hx => h x (List.mem_cons_of_mem _ hx)
      refine ⟨?_, fun x hx d hd => ?_⟩
      · simp only [clearSendPrefixV]; rw [io_list_cons, io_list_cons]
        have := clearLinkSendNext_io_le (ℓ := ℓ) (Pt := Pt) lk; have := ih.1; omega
      · simp only [clearSendPrefixV, List.mem_cons] at hx
        rcases hx with rfl | hx
        · rcases lk with ⟨s?, r?⟩
          cases s? with
          | none => simp [clearLinkSendNext] at hd
          | some s =>
              simp only [clearLinkSendNext, Option.map_some, Option.some.injEq] at hd
              subst hd
              unfold bLen; rw [aEnc_bytes_length, List.length_nil]; norm_num
        · exact ih.2 x hx d hd

private theorem sat_opt_bv256 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (k : BitVec 256) :
    Sat (aEnc ℓ Pt) (.opt BV256) (1, 256) (some k) := by
  have hlen : (aEnc ℓ Pt .bv256 k).length = 256 := encode_bv_length k
  dsimp only [Sat, BV256, atomicSig, AtomicSort.blocks]; rw [hlen]; exact ⟨le_rfl, le_rfl⟩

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
  have hpre : ([false, true] ++ sessOpTagBits (.spqr op)).length ≤ 22 := by
    have ht := sessOpTagBits_len_le (.spqr op) rfl
    rw [List.length_append]; change 2 + (sessOpTagBits (.spqr op)).length ≤ 22
    generalize (sessOpTagBits (.spqr op)).length = tlen at ht ⊢; omega
  have hsl := congrArg List.length (sLay_layEnc (ℓ := ℓ) (Pt := Pt) (sessDomTy ℓ Pt (.spqr op)) (sessDom_noTbl _) x)
  have hser : ((e2eOpSer MP (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) w
      (spqrAOp ℓ MP op) (spqrAOp_tabled S ℓ Pt MP op) rfl).2.bits x).length =
      ([false, true] ++ sessOpTagBits (.spqr op) ++
        ((sessDomTy ℓ Pt (.spqr op)).bitCodec (sessDom_noTbl _)).encode x).length := by
    cases op <;> first
      | exact absurd hflat (by decide)
      | exact congrArg List.length (prefixedFlatSer_bits (S := atomicSig ℓ Pt) (w := w) regQ_ge13
          ([false, true] ++ sessOpTagBits (.spqr _)) (sessDomTy ℓ Pt (.spqr _)) (sessDom_tyFlat _ hflat) x)
  refine (le_of_eq hb.symm).trans ((le_of_eq hser).trans ?_)
  rw [List.length_append, hsl]; exact Nat.add_le_add_right hpre _

private theorem spqrNegotiateInit_toQ_len_le {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom (spqrKTag S ℓ Pt MP w hWin .spqrNegotiateInit)).denote)
    (hx : (aEnc ℓ Pt (.bytes 32) x.2.2).length ≤ 577) :
    (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (spqrKTag S ℓ Pt MP w hWin .spqrNegotiateInit) x)).length ≤ 6100000 := by
  have h := spqrFlat_toQ_len (S := S) (MP := MP) (hWin := hWin) .spqrNegotiateInit rfl x
  rcases x with ⟨v, d, ak⟩; dsimp only at hx
  have hv : (aEnc ℓ Pt .u8 v).length = 8 := encode_bv_length _
  have hd : (aEnc ℓ Pt .u32 d).length = 32 := encode_bv_length _
  rw [layEnc_prod _ (adm_noTbl _ rfl) (adm_noTbl _ rfl), layEnc_base,
    layEnc_prod _ (adm_noTbl _ rfl) (adm_noTbl _ rfl), layEnc_base, layEnc_base] at h; omega

private theorem spqrBraidRecv_toQ_len_le {S : Setup} {ℓ w W : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom (spqrKTag S ℓ Pt MP w hWin .spqrBraidRecv)).denote)
    (hv1 : bLen ℓ Pt x.1 ≤ 2 ^ 20) (hrem : bLen ℓ Pt x.2.2 ≤ W) :
    (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (spqrKTag S ℓ Pt MP w hWin .spqrBraidRecv) x)).length ≤ W + 2 ^ 21 := by
  have h := dlBraidRecv_toQ_len S ℓ w Pt MP hWin x
  have h20 : (2 : ℕ) ^ 20 = 1048576 := by norm_num
  have h21 : (2 : ℕ) ^ 21 = 2097152 := by norm_num
  omega

private theorem spqrBraidSend_toQ_len_le {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom (spqrKTag S ℓ Pt MP w hWin .spqrBraidSend)).denote)
    (hx : bLen ℓ Pt x.1 ≤ 2 ^ 20) :
    (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (spqrKTag S ℓ Pt MP w hWin .spqrBraidSend) x)).length ≤ 1050000 := by
  have h := spqrFlat_toQ_len (S := S) (MP := MP) (hWin := hWin) .spqrBraidSend rfl x
  rcases x with ⟨v1, rc⟩; dsimp only [bLen] at hx
  have hrc : (aEnc ℓ Pt .bv512 rc).length = 512 := encode_bv_length _
  rw [layEnc_prod _ (adm_noTbl _ rfl) (adm_noTbl _ rfl), layEnc_base, layEnc_base] at h
  have h20 : (2 : ℕ) ^ 20 = 1048576 := by norm_num
  omega

private theorem spqrChainFromVn_toQ_len_le {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom (spqrKTag S ℓ Pt MP w hWin .spqrChainFromVn)).denote)
    (hx : Sat (aEnc ℓ Pt) (spqrVnT (ℓ := ℓ) (Pt := Pt)) (spqrVnWorkShpK ℓ Pt) x) :
    (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (spqrKTag S ℓ Pt MP w hWin .spqrChainFromVn) x)).length ≤ 6100000 := by
  have h := spqrFlat_toQ_len (S := S) (MP := MP) (hWin := hWin) .spqrChainFromVn rfl x
  rcases x with ⟨ak, u1, u2, pr?⟩
  have hak : (aEnc ℓ Pt (.bytes 32) ak).length ≤ 577 := hx.1.2
  have hu1 : (aEnc ℓ Pt .u32 u1).length = 32 := encode_bv_length _
  have hu2 : (aEnc ℓ Pt .u32 u2).length = 32 := encode_bv_length _
  have hpr := layEnc_spqrParamsOpt_le (ℓ := ℓ) (Pt := Pt) pr?
  rw [layEnc_prod _ (adm_noTbl _ rfl) (adm_noTbl _ rfl), layEnc_base,
    layEnc_prod _ (adm_noTbl _ rfl) (adm_noTbl _ rfl), layEnc_base,
    layEnc_prod _ (adm_noTbl _ rfl) (adm_noTbl _ rfl), layEnc_base] at h; omega

private theorem spqrChainAddEpoch_toQ_len_le {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom (spqrKTag S ℓ Pt MP w hWin .spqrChainAddEpoch)).denote)
    (hx : ChainK ℓ Pt x.1) :
    (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (spqrKTag S ℓ Pt MP w hWin .spqrChainAddEpoch) x)).length ≤ 6100000 := by
  have hb := congrArg List.length (e2eOpSer_bits MP
    (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) (e2eKeyIndWireBijR S ℓ Pt w (hwPos hWin)) w
    (spqrAOp ℓ MP .spqrChainAddEpoch) (spqrAOp_tabled S ℓ Pt MP .spqrChainAddEpoch) rfl x)
  have hpre : ([false, true] ++ sessOpTagBits (.spqr .spqrChainAddEpoch)).length ≤ 22 := by
    have ht := sessOpTagBits_len_le (.spqr .spqrChainAddEpoch) rfl
    rw [List.length_append]; change 2 + (sessOpTagBits (.spqr .spqrChainAddEpoch)).length ≤ 22
    generalize (sessOpTagBits (.spqr .spqrChainAddEpoch)).length = tlen at ht ⊢; omega
  have hnt := congrArg (fun l => ([false, true] ++ sessOpTagBits (.spqr .spqrChainAddEpoch) ++ l).length)
    (noTblSer_bits (S := atomicSig ℓ Pt) (w := w) regQ_ge13
      (sessDomTy ℓ Pt (.spqr .spqrChainAddEpoch)) (sessDom_noTbl _) [] x)
  have hsl := congrArg List.length (sLay_layEnc (ℓ := ℓ) (Pt := Pt)
    (sessDomTy ℓ Pt (.spqr .spqrChainAddEpoch)) (sessDom_noTbl _) x)
  have hq : (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (spqrKTag S ℓ Pt MP w hWin .spqrChainAddEpoch) x)).length ≤
      22 + (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (sessDomTy ℓ Pt (.spqr .spqrChainAddEpoch))
        (sessDom_noTbl _)) x).length := by
    refine (le_of_eq hb.symm).trans ((le_of_eq hnt).trans ?_)
    rw [List.length_append, hsl]; exact Nat.add_le_add_right hpre _
  clear hb hnt hpre hsl
  rcases x with ⟨ch, ep, sec⟩; dsimp only at hx; unfold ChainK at hx
  have hep : (aEnc ℓ Pt .u64 ep).length = 64 := encode_bv_length _
  have hsec : (aEnc ℓ Pt .bv256 sec).length = 256 := encode_bv_length _
  have h2 : (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.prod U64 BV256) (adm_noTbl _ rfl)) (ep, sec)).length = 320 := by
    rw [layEnc_prod _ (adm_noTbl _ rfl) (adm_noTbl _ rfl), layEnc_base, layEnc_base]; omega
  have hl : (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (sessDomTy ℓ Pt (.spqr .spqrChainAddEpoch)) (sessDom_noTbl _))
      (ch, ep, sec)).length ≤ 6000320 := by
    rw [layEnc_prod _ (adm_noTbl _ rfl) (adm_noTbl _ rfl), h2]; omega
  omega

private theorem spqrChainNextKey_toQ_len_le {S : Setup} {ℓ w L N : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w} (hLN : L + 64 ≤ N)
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom (spqrKTag S ℓ Pt MP w hWin .spqrChainNextKey)).denote)
    (hx : bLen ℓ Pt x.1 ≤ L) :
    (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (spqrKTag S ℓ Pt MP w hWin .spqrChainNextKey) x)).length ≤ N := by
  have h := spqrFlat_toQ_len (S := S) (MP := MP) (hWin := hWin) .spqrChainNextKey rfl x
  rcases x with ⟨nx, u⟩; dsimp only [bLen] at hx
  have hu : (aEnc ℓ Pt .u32 u).length = 32 := encode_bv_length _
  rw [layEnc_prod _ (adm_noTbl _ rfl) (adm_noTbl _ rfl), layEnc_base, layEnc_base] at h; omega

private theorem chainK_of_optLay {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {N : ℕ} (hN : N ≤ 6000001)
    (y : Option (spqrChainT (ℓ := ℓ) (Pt := Pt)).denote)
    (h : ∀ hn, (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.opt (spqrChainT (ℓ := ℓ) (Pt := Pt))) hn) y).length ≤ N) :
    ∀ ch, y = some ch → ChainK ℓ Pt ch := by
  rintro ch rfl
  have h1 := h (adm_noTbl _ rfl)
  rw [layEnc_opt_some _ (adm_noTbl _ rfl)] at h1; unfold ChainK; omega

private theorem chainK_of_prodOptLay {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {N : ℕ} (hN : N ≤ 6000002)
    (y : Bool × Option (spqrChainT (ℓ := ℓ) (Pt := Pt)).denote)
    (h : ∀ hn, (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.prod .bool (.opt (spqrChainT (ℓ := ℓ) (Pt := Pt)))) hn) y).length ≤ N) :
    ∀ ch, y.2 = some ch → ChainK ℓ Pt ch := by
  rcases y with ⟨b, o⟩; rintro ch rfl
  have h1 := h (adm_noTbl _ rfl)
  rw [layEnc_prod (t := .bool) _ trivial (adm_noTbl _ rfl), layEnc_bool, layEnc_opt_some _ (adm_noTbl _ rfl)] at h1
  unfold ChainK; omega

private theorem nk_bLen_of_lay {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (y : Bool × Option ((B (ℓ := ℓ) (Pt := Pt) 32).denote × BitVec 32 × BitVec 256))
    (h : ∀ hn, (layEnc (aEnc ℓ Pt) (sLay ℓ Pt
      (.prod .bool (.opt (.prod (B 32) (.prod U32 BV256)))) hn) y).length ≤ 1024) :
    ∀ o, y.2 = some o → bLen ℓ Pt o.1 ≤ 768 := by
  rcases y with ⟨b, o?⟩; rintro ⟨k, c, v⟩ rfl
  have h1 := h (adm_noTbl _ rfl)
  rw [layEnc_prod (t := .bool) _ trivial (adm_noTbl _ rfl), layEnc_bool,
    layEnc_opt_some _ (adm_noTbl _ rfl), layEnc_prod _ (adm_noTbl _ rfl) (adm_noTbl _ rfl),
    layEnc_base (.bytes 32), layEnc_prod _ (adm_noTbl _ rfl) (adm_noTbl _ rfl),
    layEnc_base .u32, layEnc_base .bv256] at h1
  have hc : (aEnc ℓ Pt .u32 c).length = 32 := encode_bv_length _
  have hv : (aEnc ℓ Pt .bv256 v).length = 256 := encode_bv_length _
  dsimp only [bLen]; omega

end SpqrAlgebra

/-! ## §4. Pure List/SPQR Helper `PureBnd`s & Shared Chain Sub-Certificates -/

section PureHelpers

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}

private theorem foldr_snd_len_le {α β : Type} (f : α → ℕ × List β → ℕ × List β)
    (hf : ∀ x acc, (f x acc).2.length ≤ acc.2.length + 1) (n0 : ℕ) (xs : List α) :
    (xs.foldr f (n0, [])).2.length ≤ xs.length :=
  foldr_inv_len f (n0, []) (fun m acc => acc.2.length ≤ m) le_rfl
    (fun x _ acc h => (hf x acc).trans (Nat.add_le_add_right h 1)) xs

/-- Shared `PureBnd` for the `(idx - 1, cons/ite)` `foldrB` accumulator pattern (`acc.2.length ≤ m`). -/
private theorem pureBnd_foldr_consLen (hWin : RAMWordWindow w) {Γ : List (Ty (atomicSig ℓ Pt))}
    {a b : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop} (K : ℕ) (hK : K ≤ 1000000000)
    {el : AExpr ℓ MP Γ (.list a)} {ez : AExpr ℓ MP Γ (.prod .nat (.list b))}
    {ef : AExpr ℓ MP (a :: .prod .nat (.list b) :: Γ) (.prod .nat (.list b))}
    {Bl Bz Bf : ℕ} (hl : PureBnd ℓ w Pt MP el P Bl) (hz : PureBnd ℓ w Pt MP ez P Bz)
    (hz0 : ∀ ρ, P ρ → (ez.eval ρ).2.length ≤ 0)
    (hstep : ∀ ρ x m acc, P ρ → m < K → acc.2.length ≤ m → (ef.eval (.cons x (.cons acc ρ))).2.length ≤ m + 1)
    (hf : PureBnd ℓ w Pt MP ef
      (fun ρ' => ∃ m < K, P (envTl (envTl ρ')) ∧ (envHd (envTl ρ')).2.length ≤ m) Bf) :
    PureBnd ℓ w Pt MP (.snd (.foldrB K el ez ef)) P (Bl + Bz + K * Bf) :=
  PureBnd.snd (PureBnd.foldrB_inv K (fits_of_lt64 hWin (by omega))
    (fun _ m (acc : ℕ × List b.denote) => acc.2.length ≤ m) hl hz hz0 hstep hf)

omit [BitCodec Pt] in
private theorem fits_cons_v2 (hWin : RAMWordWindow w) {Γ : List (Ty (atomicSig ℓ Pt))}
    {c a b : Ty (atomicSig ℓ Pt)} {Q : Prop} {K : ℕ} (hK : K ≤ 1000000000)
    (ρ : Env (c :: a :: .prod .nat (.list b) :: Γ))
    (h : ∃ m < K, Q ∧ (envHd (envTl (envTl ρ))).2.length ≤ m) :
    Fits w (((Expr.snd (.var (.succ (.succ .zero))) :
      AExpr ℓ MP (c :: a :: .prod .nat (.list b) :: Γ) (.list b)).eval ρ).length + 1) := by
  obtain ⟨m, hm, _, hi⟩ := h
  rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨acc, _⟩⟩⟩
  simp only [envTl, envHd] at hi
  exact fits_of_lt64 hWin (by change acc.2.length + 1 < 2 ^ 64; omega)

private theorem pureBnd_listGet (hWin : RAMWordWindow w) {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop} (K : ℕ) (hK : K ≤ 1000000000)
    {idx : Expr (drOO ℓ MP) Γ .nat} {l : Expr (drOO ℓ MP) Γ (.list t)} {Bi Bl : ℕ}
    (hi : PureBnd ℓ w Pt MP (liftE2EExpr idx) P Bi) (hl : PureBnd ℓ w Pt MP (liftE2EExpr l) P Bl) :
    PureBnd ℓ w Pt MP (liftE2EExpr (listGetExpr K idx l)) P (Bi + Bl) := by
  have hle : Nat.ble K 1000000000 = true := by rw [Nat.ble_eq]; exact hK
  exact (PureBnd.letE_drop (hi.pair hl) (Bb := 0) (PureBnd.ofStatic hWin _ (by
    dsimp only [liftE2EExpr, Expr.v0, Expr.v1, Expr.v2, Expr.v3, staticPureBound, optAdd, optMax, optMul]
    rw [hle]; rfl))).mono (by omega)

private theorem pureBnd_listDrop (hWin : RAMWordWindow w) {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop} (K : ℕ) (hK : K ≤ 1000000000)
    {n : Expr (drOO ℓ MP) Γ .nat} {l : Expr (drOO ℓ MP) Γ (.list t)} {Bn Bl : ℕ}
    (hn : PureBnd ℓ w Pt MP (liftE2EExpr n) P Bn) (hl : PureBnd ℓ w Pt MP (liftE2EExpr l) P Bl) :
    PureBnd ℓ w Pt MP (liftE2EExpr (listDropExpr K n l)) P (Bn + Bl) := by
  have hle : Nat.ble K 1000000000 = true := by rw [Nat.ble_eq]; exact hK
  unfold listDropExpr; dsimp only [liftE2EExpr]
  refine (PureBnd.letE_drop (hn.pair hl) (Bb := 0) ((pureBnd_foldr_consLen hWin K hK (Bl := 0) (Bz := 0) (Bf := 0)
    (PureBnd.zw hWin _ rfl)
    (PureBnd.ofStatic hWin _ (B := 0) (by dsimp only [liftE2EExpr, Expr.v0, staticPureBound, optAdd]; rw [hle]; rfl))
    (fun _ _ => le_rfl)
    (fun _ _ m acc _ _ hi => by
      simp only [liftE2EExpr, Expr.v0, Expr.v1, Expr.v2, Expr.v3, liftVar, Expr.eval, Env.get]
      split_ifs; exact Nat.succ_le_succ hi; exact hi.trans (Nat.le_succ m))
    (PureBnd.letE (Ba := 0) (Bb := 0) (PureBnd.ofStatic hWin _ rfl)
      (PureBnd.pair (Ba := 0) (Bb := 0) (PureBnd.zw hWin _ rfl)
        (PureBnd.ite (Bc := 0) (Ba := 0) (Bb := 0) (PureBnd.ofStatic hWin _ rfl)
          (PureBnd.cons (Bx := 0) (Bl := 0) (PureBnd.zw hWin _ rfl) (PureBnd.zw hWin _ rfl)
            fun ρ h => fits_cons_v2 hWin hK ρ h.1)
          (PureBnd.zw hWin _ rfl))))).mono (by omega))).mono (by omega)

private theorem pureBnd_listSet (hWin : RAMWordWindow w) {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop} (K : ℕ) (hK : K ≤ 1000000000)
    {idx : Expr (drOO ℓ MP) Γ .nat} {val : Expr (drOO ℓ MP) Γ t} {l : Expr (drOO ℓ MP) Γ (.list t)}
    {Bi Bv Bl : ℕ}
    (hi : PureBnd ℓ w Pt MP (liftE2EExpr idx) P Bi) (hv : PureBnd ℓ w Pt MP (liftE2EExpr val) P Bv)
    (hl : PureBnd ℓ w Pt MP (liftE2EExpr l) P Bl) :
    PureBnd ℓ w Pt MP (liftE2EExpr (listSetExpr K idx val l)) P (Bi + Bv + Bl) := by
  have hle : Nat.ble K 1000000000 = true := by rw [Nat.ble_eq]; exact hK
  unfold listSetExpr; dsimp only [liftE2EExpr]
  refine (PureBnd.letE_drop (hi.pair (hv.pair hl)) (Bb := 0) ((pureBnd_foldr_consLen hWin K hK (Bl := 0) (Bz := 0) (Bf := 0)
    (PureBnd.zw hWin _ rfl)
    (PureBnd.ofStatic hWin _ (B := 0) (by dsimp only [liftE2EExpr, Expr.v0, staticPureBound, optAdd]; rw [hle]; rfl))
    (fun _ _ => le_rfl)
    (fun _ _ _ _ _ _ hi => by
      simp only [liftE2EExpr, Expr.v0, Expr.v1, Expr.v3, liftVar, Expr.eval, Env.get, List.length_cons]; omega)
    (PureBnd.letE (Ba := 0) (Bb := 0) (PureBnd.ofStatic hWin _ rfl)
      (PureBnd.pair (Ba := 0) (Bb := 0) (PureBnd.zw hWin _ rfl)
        (PureBnd.cons (Bx := 0) (Bl := 0) (PureBnd.zw hWin _ rfl) (PureBnd.zw hWin _ rfl)
          fun ρ h => fits_cons_v2 hWin hK ρ h.1)))).mono (by omega))).mono (by omega)

private theorem pureBnd_spqrEpochIdx (hWin : RAMWordWindow w) {Γ : List (Ty (e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    {curEp : Expr (drOO ℓ MP) Γ Costed.U64} {linksLen : Expr (drOO ℓ MP) Γ .nat}
    {epoch : Expr (drOO ℓ MP) Γ Costed.U64} {Bc Bl Be : ℕ}
    (hc : PureBnd ℓ w Pt MP (liftE2EExpr curEp) P Bc) (hl : PureBnd ℓ w Pt MP (liftE2EExpr linksLen) P Bl)
    (he : PureBnd ℓ w Pt MP (liftE2EExpr epoch) P Be) :
    PureBnd ℓ w Pt MP (liftE2EExpr (spqrEpochIdxExpr curEp linksLen epoch)) P (Bc + Bl + Be + 126400) :=
  (PureBnd.letE_drop (hc.pair (hl.pair he)) (PureBnd.ofStatic hWin _ rfl)).mono (by omega)

private theorem pureBnd_linksClearSendPrefix (hWin : RAMWordWindow w) {Γ : List (Ty (e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop} {n : Expr (drOO ℓ MP) Γ .nat}
    {lks : Expr (drOO ℓ MP) Γ (.list Costed.spqrEpochLinkT)} {Bn Bl : ℕ}
    (hn : PureBnd ℓ w Pt MP (liftE2EExpr n) P Bn) (hl : PureBnd ℓ w Pt MP (liftE2EExpr lks) P Bl) :
    PureBnd ℓ w Pt MP (liftE2EExpr (linksClearSendPrefixExpr n lks)) P (Bn + Bl + 236800) := by
  unfold linksClearSendPrefixExpr; dsimp only [liftE2EExpr]
  refine (PureBnd.letE_drop (hn.pair hl) (Bb := 236800) ((pureBnd_foldr_consLen hWin 4 (by decide) (Bl := 0) (Bz := 0) (Bf := 59200)
    (PureBnd.zw hWin _ rfl) (PureBnd.ofStatic hWin _ rfl) (fun _ _ => le_rfl)
    (fun _ _ _ _ _ _ hi => by
      simp only [liftE2EExpr, Expr.v0, Expr.v1, Expr.v3, liftVar, Expr.eval, Env.get, List.length_cons]; omega)
    (PureBnd.letE (Ba := 0) (Bb := 59200) (PureBnd.ofStatic hWin _ rfl)
      (PureBnd.pair (Ba := 0) (Bb := 59200) (PureBnd.zw hWin _ rfl)
        (PureBnd.cons (Bx := 59200) (Bl := 0) ((PureBnd.ofStatic hWin _ rfl).mono (by decide))
          (PureBnd.zw hWin _ rfl) fun ρ h => fits_cons_v2 hWin (K := 4) (by decide) ρ h.1)))).mono (by omega))).mono (by omega)

private theorem pureBnd_spqrListRev (hWin : RAMWordWindow w) {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop} (K : ℕ) (hK : K ≤ 1000000000)
    {dflt : Expr (drOO ℓ MP) Γ t} {l : Expr (drOO ℓ MP) Γ (.list t)} {Bd Bl : ℕ}
    (hd : PureBnd ℓ w Pt MP (liftE2EExpr dflt) P Bd) (hl : PureBnd ℓ w Pt MP (liftE2EExpr l) P Bl) :
    PureBnd ℓ w Pt MP (liftE2EExpr (spqrListRevExpr K dflt l)) P (Bd + Bl) := by
  have hK' : Fits w K := fits_of_lt64 hWin (by omega)
  have hle : Nat.ble K 1000000000 = true := by rw [Nat.ble_eq]; exact hK
  unfold spqrListRevExpr; dsimp only [liftE2EExpr]
  refine (PureBnd.letE_drop (hd.pair ((PureBnd.nat K hK').take hl)) (Bb := 0)
    ((PureBnd.letE_drop (PureBnd.zw hWin _ rfl) (Bb := 0)
      ((PureBnd.letE_drop (PureBnd.ofStatic hWin _ (B := 0) (by
        dsimp only [liftE2EExpr, Expr.v0, Expr.v1, Expr.v2, staticPureBound, optAdd, optMul]
        rw [hle]; rfl)) (Bb := 0)
        ((pureBnd_foldr_consLen hWin K hK (Bl := 0) (Bz := 0) (Bf := 0)
          (PureBnd.zw hWin _ rfl) (PureBnd.zw hWin _ rfl) (fun _ _ => le_rfl)
          (fun _ _ _ _ _ _ hi => by
            simp only [liftE2EExpr, Expr.v0, Expr.v1, Expr.v3, Expr.v4, liftVar, Expr.eval, Env.get, List.length_cons]; omega)
          (PureBnd.letE (Ba := 0) (Bb := 0) (PureBnd.ofStatic hWin _ rfl)
            (PureBnd.pair (Ba := 0) (Bb := 0) (PureBnd.zw hWin _ rfl)
              (PureBnd.cons (Bx := 0) (Bl := 0) (PureBnd.ofStatic hWin _ rfl) (PureBnd.zw hWin _ rfl)
                fun ρ h => fits_cons_v2 hWin hK ρ h.1)))).mono (by omega))).mono (by omega))).mono (by omega))).mono (by omega)

omit [BitCodec Pt] in
private theorem spqrListRev_length_le {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)} (K : ℕ)
    (dflt : Expr (drOO ℓ MP) Γ t) (l : Expr (drOO ℓ MP) Γ (.list t)) (ρ : Env (liftCtx (Pt := Pt) Γ)) :
    ((liftE2EExpr (Pt := Pt) (spqrListRevExpr K dflt l)).eval ρ).length ≤ K := by
  simp only [spqrListRevExpr, liftE2EExpr, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, liftVar, Expr.eval, Env.get]
  exact (foldr_snd_len_le _ (fun _ acc => by simp only [List.length_cons]; omega) _ _).trans
    (by simp only [List.length_take]; omega)

private theorem pureBnd_bytesLen32 (hWin : RAMWordWindow w) {Γ : List (Ty (atomicSig ℓ Pt))}
    {a : AExpr ℓ MP Γ (B 32)} {P : Env Γ → Prop} {Ba : ℕ}
    (ha : PureBnd ℓ w Pt MP a P Ba) (hlen : ∀ ρ, P ρ → (a.eval ρ).length ≤ 666666) :
    PureBnd ℓ w Pt MP
      (Expr.op (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (.inl (.inl (.bytesLen 32))) a) P (Ba + 34000000) :=
  PureBnd.atomicOp hWin (Bo := 34000000) (.bytesLen 32) a ha
    (fun ρ hP => fits_of_lt64 hWin (lt_of_le_of_lt (hlen ρ hP) (by norm_num)))
    (fun ρ hP => by
      have hl := hlen ρ hP
      have hb := bits_le_of_le_pow (k := 20) (le_trans hl (by norm_num))
      change ((a.eval ρ).length + 31) / 32 + 1 + (_root_.ReductionDsl.bits (a.eval ρ).length / 256 + 1) ≤ 2 ^ 40; omega)
    (fun ρ hP => by
      have hl := hlen ρ hP
      have hb := bits_le_of_le_pow (k := 20) (le_trans hl (by norm_num))
      refine (rkPureOpW_le_1600 ℓ Pt w _ _).trans ?_
      change 1600 * 8 + 1600 * (((a.eval ρ).length + 31) / 32 + 1 +
        (_root_.ReductionDsl.bits (a.eval ρ).length / 256 + 1)) ≤ 34000000; omega)

private theorem pureBnd_spqrPrevGet (hWin : RAMWordWindow w) {Γ : List (Ty (e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    {es : Expr (drOO ℓ MP) Γ (.list Costed.spqrPrevEntryT)} {tl : Expr (drOO ℓ MP) Γ (Costed.B 35)}
    {atIdx curCtr maxOoo : Expr (drOO ℓ MP) Γ Costed.U32} {Be Bt Ba Bc Bm : ℕ}
    (he : PureBnd ℓ w Pt MP (liftE2EExpr es) P Be) (ht : PureBnd ℓ w Pt MP (liftE2EExpr tl) P Bt)
    (ha : PureBnd ℓ w Pt MP (liftE2EExpr atIdx) P Ba) (hc : PureBnd ℓ w Pt MP (liftE2EExpr curCtr) P Bc)
    (hm : PureBnd ℓ w Pt MP (liftE2EExpr maxOoo) P Bm)
    (htlen : ∀ ρ, P ρ → ((liftE2EExpr tl).eval ρ).length ≤ 2 ^ 20) :
    PureBnd ℓ w Pt MP (liftE2EExpr (spqrPrevGetExpr es tl atIdx curCtr maxOoo)) P
      (Be + Bt + Ba + Bc + Bm + 100000000) := by
  unfold spqrPrevGetExpr spqrPrevGetFuelExpr; dsimp only [liftE2EExpr]
  refine (PureBnd.letE ((he.pair ht).pair (ha.pair (hc.pair hm))) (Bb := 100000000)
    ((PureBnd.ite
      (PureBnd.not (pureBnd_bytesEq_nil35 hWin (PureBnd.zw hWin _ rfl) fun ρ ⟨hP, heq⟩ => by
        rcases ρ with _ | ⟨x, ρ⟩
        simp only [liftE2EExpr, Expr.v0, liftVar, envTl, envHd, Expr.eval, Env.get] at heq hP ⊢
        rw [heq]; exact htlen ρ hP))
      (PureBnd.zw hWin _ rfl)
      ((PureBnd.ite (PureBnd.ofStatic hWin _ rfl) (PureBnd.zw hWin _ rfl)
        (PureBnd.ite (PureBnd.ofStatic hWin _ rfl) (PureBnd.zw hWin _ rfl)
          (PureBnd.letE_drop (PureBnd.ofStatic hWin _ rfl)
            (PureBnd.caseOpt (PureBnd.ofStatic hWin _ rfl) (PureBnd.zw hWin _ rfl)
              (PureBnd.letE_drop (PureBnd.ofStatic hWin _ rfl)
                (PureBnd.caseOpt
                  (pureBnd_listGet hWin 2201 (by decide) (PureBnd.zw hWin _ rfl) (PureBnd.zw hWin _ rfl))
                  (PureBnd.zw hWin _ rfl)
                  (PureBnd.some (((PureBnd.ofStatic hWin _ rfl).take
                    (pureBnd_listSet hWin 2201 (by decide) (PureBnd.zw hWin _ rfl)
                      (PureBnd.ofStatic hWin _ rfl) (PureBnd.zw hWin _ rfl))).pair
                    (PureBnd.zw hWin _ rfl))))))))).conseq (fun _ _ => trivial) le_rfl)).mono (by decide))).mono (by omega)

private theorem eval_letE_some {S₀ : _root_.ReductionDsl.Sig} {O : _root_.ReductionDsl.Ops S₀}
    {Γ : List (Ty S₀)} {a b : Ty S₀} {e : Expr O Γ a} {body : Expr O (a :: Γ) (.opt b)}
    {ρ : Env Γ} {y : b.denote} (h : (Expr.letE e body).eval ρ = some y) :
    body.eval (.cons (e.eval ρ) ρ) = some y := h

private theorem eval_ite_none_some {S₀ : _root_.ReductionDsl.Sig} {O : _root_.ReductionDsl.Ops S₀}
    {Γ : List (Ty S₀)} {a : Ty S₀} {c : Expr O Γ .bool} {f : Expr O Γ (.opt a)}
    {ρ : Env Γ} {y : a.denote} (h : (Expr.ite c .none f).eval ρ = some y) :
    f.eval ρ = some y := by
  dsimp only [Expr.eval] at h
  by_cases hc : c.eval ρ = true
  · simp only [hc, ite_true] at h; cases h
  · simp only [hc] at h; exact h

private theorem eval_caseOpt_none_some {S₀ : _root_.ReductionDsl.Sig} {O : _root_.ReductionDsl.Ops S₀}
    {Γ : List (Ty S₀)} {a b : Ty S₀} {e : Expr O Γ (.opt a)} {s : Expr O (a :: Γ) (.opt b)}
    {ρ : Env Γ} {y : b.denote} (h : (Expr.caseOpt e .none s).eval ρ = some y) :
    ∃ x, s.eval (.cons x ρ) = some y := by
  dsimp only [Expr.eval] at h
  cases he : e.eval ρ with
  | none => rw [he] at h; cases h
  | some x => rw [he] at h; exact ⟨x, h⟩

private theorem eval_ite_some_cases {S₀ : _root_.ReductionDsl.Sig} {O : _root_.ReductionDsl.Ops S₀}
    {Γ : List (Ty S₀)} {a : Ty S₀} {c : Expr O Γ .bool} {t f : Expr O Γ (.opt a)}
    {ρ : Env Γ} {y : a.denote} (h : (Expr.ite c t f).eval ρ = some y) :
    t.eval ρ = some y ∨ f.eval ρ = some y := by
  dsimp only [Expr.eval] at h
  by_cases hc : c.eval ρ = true
  · simp only [hc, ite_true] at h; exact Or.inl h
  · simp only [hc] at h; exact Or.inr h

private theorem ite_cons_len_le {α : Type} {c : Prop} [Decidable c] {x : α} {l : List α} :
    (if c then x :: l else l).length ≤ l.length + 1 := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte, List.length_cons, le_refl]
  · simp only [hc, ↓reduceIte]; exact Nat.le_succ _

omit [BitCodec Pt] in
private theorem spqrPrevGet_len_le {Γ : List (Ty (e2eSig ℓ))}
    (es : Expr (drOO ℓ MP) Γ (.list Costed.spqrPrevEntryT)) (tl : Expr (drOO ℓ MP) Γ (Costed.B 35))
    (atIdx curCtr maxOoo : Expr (drOO ℓ MP) Γ Costed.U32) (ρ : Env (liftCtx (Pt := Pt) Γ))
    (res : List (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt)).denote × BitVec 256)
    (hres : (liftE2EExpr (Pt := Pt) (spqrPrevGetExpr es tl atIdx curCtr maxOoo)).eval ρ = some res) :
    res.1.length ≤ 2201 := by
  unfold spqrPrevGetExpr spqrPrevGetFuelExpr at hres
  have h1 := eval_letE_some (eval_ite_none_some (eval_ite_none_some (eval_ite_none_some (eval_letE_some hres))))
  obtain ⟨_, h2⟩ := eval_caseOpt_none_some h1
  obtain ⟨_, h3⟩ := eval_caseOpt_none_some (eval_letE_some h2)
  injection h3 with h3'
  rw [← h3']; dsimp only [liftE2EExpr, Expr.eval]; simp only [List.length_take]
  refine (Nat.min_le_right _ _).trans ?_
  dsimp only [listSetExpr, liftE2EExpr, Expr.eval]
  exact (foldr_snd_len_le _ (fun _ acc => by
    change (_ :: acc.2).length ≤ acc.2.length + 1; simp only [List.length_cons, le_refl]) _ _).trans
    (by simp only [List.length_take]; omega)

private theorem pureBnd_spqrPrevGc (hWin : RAMWordWindow w) {Γ : List (Ty (e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    {es : Expr (drOO ℓ MP) Γ (.list Costed.spqrPrevEntryT)}
    {curKey maxOoo : Expr (drOO ℓ MP) Γ Costed.U32} {trimSize : Expr (drOO ℓ MP) Γ .nat}
    {Be Bc Bm Bt : ℕ}
    (he : PureBnd ℓ w Pt MP (liftE2EExpr es) P Be) (hc : PureBnd ℓ w Pt MP (liftE2EExpr curKey) P Bc)
    (hm : PureBnd ℓ w Pt MP (liftE2EExpr maxOoo) P Bm) (ht : PureBnd ℓ w Pt MP (liftE2EExpr trimSize) P Bt) :
    PureBnd ℓ w Pt MP (liftE2EExpr (spqrPrevGcExpr es curKey maxOoo trimSize)) P
      (Be + Bc + Bm + Bt + 2 ^ 27) := by
  unfold spqrPrevGcExpr spqrPrevGcFuelExpr; dsimp only [liftE2EExpr]
  have hK : Fits w 4201 := fits_of_lt64 hWin (by decide)
  refine (PureBnd.letE_drop (((PureBnd.nat 4201 hK).take he).pair (hc.pair (hm.pair ht))) (Bb := 2 ^ 27) ?_).mono (by omega)
  refine (PureBnd.letE_drop (PureBnd.zw hWin _ rfl) (Bb := 100000000) ?_).mono (by decide)
  refine (PureBnd.ite (Bb := 99000000) (PureBnd.ofStatic hWin _ rfl) (PureBnd.zw hWin _ rfl) ?_).mono (by decide)
  refine (PureBnd.ite (Bb := 98000000) (PureBnd.ofStatic hWin _ rfl) (PureBnd.zw hWin _ rfl) ?_).mono (by decide)
  refine (PureBnd.letE_drop (Bb := 97000000) (PureBnd.ofStatic hWin _ rfl) ?_).mono (by decide)
  refine (PureBnd.letE_drop (Bb := 96000000) (PureBnd.ofStatic hWin _ rfl) ?_).mono (by decide)
  refine (PureBnd.letE_drop (Ba := 0 + 0 + 4201 * 8000) (Bb := 0 + 0 + 4201 * 0) ?hcnt ?hcol).mono (by decide)
  case hcnt =>
    exact PureBnd.foldrB_inv 4201 hK (Bl := 0) (Bz := 0) (Bf := 8000)
      (fun _ m (acc : ℕ × (ℕ × (ℕ → (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt)).denote))) => acc.1 ≤ m)
      (PureBnd.zw hWin _ rfl) (PureBnd.ofStatic hWin _ rfl) (fun _ _ => le_rfl)
      (fun _ _ m acc _ _ hi => by
        dsimp only [liftE2EExpr, Expr.v0, Expr.v1, Expr.v2, Expr.v3, liftVar, Expr.eval]
        simp only [Env.get]; split_ifs <;> omega)
      (PureBnd.ite (Bc := 0) (Ba := 8000) (Bb := 0) (PureBnd.ofStatic hWin _ rfl)
        (PureBnd.ite (Bc := 8000) (Ba := 0) (Bb := 0) ((PureBnd.ofStatic hWin _ rfl).mono (by decide))
          (PureBnd.ofStatic hWin _ rfl)
          (PureBnd.pair (Ba := 0) (Bb := 0)
            (PureBnd.add (Ba := 0) (Bb := 0) (PureBnd.zw hWin _ rfl) (PureBnd.ofStatic hWin _ rfl)
              fun ρ ⟨m, hm, _, hi⟩ => fits_of_lt64 hWin (by
                rcases ρ with _ | ⟨_, _ | ⟨acc, _⟩⟩
                simp only [liftE2EExpr, Expr.v1, liftVar, Expr.eval, Env.get, envTl, envHd] at hi ⊢; omega))
            (PureBnd.ofStatic hWin _ rfl)))
        (PureBnd.zw hWin _ rfl))
  case hcol =>
    exact PureBnd.some (pureBnd_foldr_consLen hWin 4201 (by decide) (Bl := 0) (Bz := 0) (Bf := 0)
      (PureBnd.zw hWin _ rfl) (PureBnd.zw hWin _ rfl) (fun _ _ => le_rfl)
      (fun _ _ m acc _ _ hi => by
        dsimp only [liftE2EExpr, Expr.v0, Expr.v1, Expr.v2, Expr.v3, liftVar, Expr.eval]
        simp only [Env.get]
        split_ifs
        · exact Nat.succ_le_succ hi
        · exact hi.trans (Nat.le_succ m))
      (PureBnd.letE (Ba := 0) (Bb := 0) (PureBnd.ofStatic hWin _ rfl)
        (PureBnd.pair (Ba := 0) (Bb := 0) (PureBnd.zw hWin _ rfl)
          (PureBnd.ite (Bc := 0) (Ba := 0) (Bb := 0) (PureBnd.ofStatic hWin _ rfl)
            (PureBnd.cons (Bx := 0) (Bl := 0) (PureBnd.ofStatic hWin _ rfl) (PureBnd.zw hWin _ rfl)
              fun ρ h => fits_cons_v2 hWin (K := 4201) (by decide) ρ h.1)
            (PureBnd.zw hWin _ rfl)))))

private theorem length_take_le_length {α : Type} (n : ℕ) (l : List α) :
    (l.take n).length ≤ l.length := by
  simp only [List.length_take]; exact Nat.min_le_right _ _

omit [BitCodec Pt] in
private theorem spqrPrevGc_io_le {Γ : List (Ty (e2eSig ℓ))}
    (es : Expr (drOO ℓ MP) Γ (.list Costed.spqrPrevEntryT))
    (curKey maxOoo : Expr (drOO ℓ MP) Γ Costed.U32)
    (trimSize : Expr (drOO ℓ MP) Γ .nat) (ρ : Env (liftCtx (Pt := Pt) Γ))
    (l : List (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt)).denote)
    (hl : (liftE2EExpr (Pt := Pt) (spqrPrevGcExpr es curKey maxOoo trimSize)).eval ρ = some l) :
    entriesIo ℓ Pt l ≤ entriesIo ℓ Pt ((liftE2EExpr es).eval ρ) := by
  have hlen : l.length ≤ ((liftE2EExpr es).eval ρ).length := by
    unfold spqrPrevGcExpr spqrPrevGcFuelExpr at hl
    have h0 := eval_letE_some (eval_letE_some hl)
    rcases eval_ite_some_cases h0 with h1 | h1
    · injection h1 with h1'; rw [← h1']
      exact length_take_le_length 4201 _
    · have h2 := eval_letE_some (eval_letE_some (eval_letE_some (eval_ite_none_some h1)))
      injection h2 with h2'; rw [← h2']
      dsimp only [liftE2EExpr, Expr.eval]
      exact (foldr_snd_len_le _ (fun _ _ => ite_cons_len_le) _ _).trans
        ((length_take_le_length 4201 _).trans (length_take_le_length 4201 _))
  rw [entriesIo_eq_len, entriesIo_eq_len]; omega

private theorem pureBnd_spqrAssembleMsg (hWin : RAMWordWindow w) {Γ : List (Ty (atomicSig ℓ Pt))}
    {a : AExpr ℓ MP Γ (.prod U64 (.prod U32 (B 64)))} {P : Env Γ → Prop} {Ba : ℕ}
    (ha : PureBnd ℓ w Pt MP a P Ba)
    (hsfx : ∀ ρ, P ρ → (aEnc ℓ Pt (.bytes 64) (a.eval ρ).2.2).length ≤ 2 ^ 20) :
    PureBnd ℓ w Pt MP
      (Expr.op (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (.inl (.inl .spqrAssembleMsg)) a) P (Ba + 6000000) := by
  have hout : ∀ x : (Ty.prod U64 (.prod U32 (B (ℓ := ℓ) (Pt := Pt) 64))).denote,
      ((atomicPureOps ℓ Pt).eval .spqrAssembleMsg x).length ≤ 96 :=
    fun _ => List.length_take_le (32 * 3) _
  refine PureBnd.atomicOp hWin (Bo := 6000000) .spqrAssembleMsg a ha
    (fun ρ _ => fits_of_lt64 hWin (by rw [aEnc_bytes_length]; have := hout (a.eval ρ); omega))
    (fun ρ hP => by
      have hs := hsfx ρ hP; rw [aEnc_bytes_length] at hs; have ho := hout (a.eval ρ)
      have h20 : (2 : ℕ) ^ 20 = 1048576 := by decide
      change 1 + 1 + (1 + 1 + (((a.eval ρ).2.2.length + 31) / 32 + 1)) +
        ((((atomicPureOps ℓ Pt).eval .spqrAssembleMsg (a.eval ρ)).length + 31) / 32 + 1) ≤ 2 ^ 40; omega)
    (fun ρ hP => by
      have hs := hsfx ρ hP; rw [aEnc_bytes_length] at hs; have ho := hout (a.eval ρ)
      have h20 : (2 : ℕ) ^ 20 = 1048576 := by decide
      refine (rkPureOpW_le_1600 ℓ Pt w _ _).trans ?_
      change 1600 * 6 + 1600 * (1 + 1 + (1 + 1 + (((a.eval ρ).2.2.length + 31) / 32 + 1)) +
        ((((atomicPureOps ℓ Pt).eval .spqrAssembleMsg (a.eval ρ)).length + 31) / 32 + 1)) ≤ 6000000; omega)

omit [BitCodec Pt] in
private theorem eval_lift_listGet4 {Γ : List (Ty (e2eSig ℓ))}
    (idx : Expr (drOO ℓ MP) Γ .nat) (l : Expr (drOO ℓ MP) Γ (.list Costed.spqrEpochLinkT))
    (ρ : Env (liftCtx (Pt := Pt) Γ)) :
    (liftE2EExpr (Pt := Pt) (listGetExpr 4 idx l)).eval ρ =
      (((liftE2EExpr (Pt := Pt) l).eval ρ).take 4)[(liftE2EExpr (Pt := Pt) idx).eval ρ]? := by
  have he := eval_listGetExpr (O := drOO ℓ MP) (t := Costed.spqrEpochLinkT) 4
    (idx := .var .zero) (l := .var (.succ .zero))
    (.cons ((liftE2EExpr (Pt := Pt) idx).eval ρ) (.cons (((liftE2EExpr (Pt := Pt) l).eval ρ).take 4) .nil))
    (by dsimp only [Expr.eval, Env.get]; exact List.length_take_le 4 _)
  simp only [listGetExpr, liftE2EExpr, Expr.v0, Expr.v1, Expr.v2, Expr.v3, liftVar, Expr.eval, Env.get, List.take_take] at he ⊢
  exact (he : _ = _)

omit [BitCodec Pt] in
private theorem eval_lift_listSet4 {Γ : List (Ty (e2eSig ℓ))}
    (idx : Expr (drOO ℓ MP) Γ .nat) (val : Expr (drOO ℓ MP) Γ Costed.spqrEpochLinkT)
    (l : Expr (drOO ℓ MP) Γ (.list Costed.spqrEpochLinkT)) (ρ : Env (liftCtx (Pt := Pt) Γ)) :
    (liftE2EExpr (Pt := Pt) (listSetExpr 4 idx val l)).eval ρ =
      (((liftE2EExpr (Pt := Pt) l).eval ρ).take 4).set
        ((liftE2EExpr (Pt := Pt) idx).eval ρ) ((liftE2EExpr (Pt := Pt) val).eval ρ) := by
  have he := eval_listSetExpr (O := drOO ℓ MP) (t := Costed.spqrEpochLinkT) 4
    (idx := .var .zero) (val := .var (.succ .zero)) (l := .var (.succ (.succ .zero)))
    (.cons ((liftE2EExpr (Pt := Pt) idx).eval ρ)
      (.cons ((liftE2EExpr (Pt := Pt) val).eval ρ) (.cons (((liftE2EExpr (Pt := Pt) l).eval ρ).take 4) .nil)))
    (by dsimp only [Expr.eval, Env.get]; exact List.length_take_le 4 _)
  simp only [listSetExpr, liftE2EExpr, Expr.v0, Expr.v1, Expr.v2, Expr.v3, liftVar, Expr.eval, Env.get, List.take_take] at he ⊢
  exact (he : _ = _)

omit [BitCodec Pt] in
private theorem eval_lift_listDrop4 {Γ : List (Ty (e2eSig ℓ))}
    (n : Expr (drOO ℓ MP) Γ .nat) (l : Expr (drOO ℓ MP) Γ (.list Costed.spqrEpochLinkT))
    (ρ : Env (liftCtx (Pt := Pt) Γ)) :
    (liftE2EExpr (Pt := Pt) (listDropExpr 4 n l)).eval ρ =
      (((liftE2EExpr (Pt := Pt) l).eval ρ).take 4).drop ((liftE2EExpr (Pt := Pt) n).eval ρ) := by
  have he := eval_listDropExpr (O := drOO ℓ MP) (t := Costed.spqrEpochLinkT) 4
    (n := .var .zero) (l := .var (.succ .zero))
    (.cons ((liftE2EExpr (Pt := Pt) n).eval ρ) (.cons (((liftE2EExpr (Pt := Pt) l).eval ρ).take 4) .nil))
    (by dsimp only [Expr.eval, Env.get]; exact List.length_take_le 4 _)
  simp only [listDropExpr, liftE2EExpr, Expr.v0, Expr.v1, Expr.v2, Expr.v3, liftVar, Expr.eval, Env.get, List.take_take] at he ⊢
  exact (he : _ = _)

omit [BitCodec Pt] in
private theorem eval_lift_linksClearSendPrefix {Γ : List (Ty (e2eSig ℓ))}
    (n : Expr (drOO ℓ MP) Γ .nat) (links : Expr (drOO ℓ MP) Γ (.list Costed.spqrEpochLinkT))
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hlen : ((liftE2EExpr (Pt := Pt) links).eval ρ).length ≤ 4) :
    (liftE2EExpr (Pt := Pt) (linksClearSendPrefixExpr n links)).eval ρ =
      clearSendPrefixV (ℓ := ℓ) ((liftE2EExpr (Pt := Pt) n).eval ρ)
        ((liftE2EExpr (Pt := Pt) links).eval ρ) := by
  have he := eval_linksClearSendPrefixExpr (ℓ := ℓ) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
    (decT := MP.sp.decT) (encT := MP.sp.encT) (Pt := Pt)
    (Γ := [.nat, .list Costed.spqrEpochLinkT]) (n := .var .zero) (links := .var (.succ .zero))
    (.cons ((liftE2EExpr (Pt := Pt) n).eval ρ) (.cons ((liftE2EExpr (Pt := Pt) links).eval ρ) .nil))
    (by dsimp only [Expr.eval, Env.get]; exact hlen)
  have hbl1 : ∀ {Γ' : List (Ty (e2eSig ℓ))} (ρ' : Env Γ'),
      (e2ePureOp (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) (.bytesLit 32 []) .unit).eval ρ' = [] := fun _ => rfl
  have hbl2 : ∀ {Γ' : List (Ty (e2eSig ℓ))} (ρ' : Env (liftCtx (Pt := Pt) Γ')),
      (liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT)
        (e2ePureOp (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
          (decT := MP.sp.decT) (encT := MP.sp.encT) (.bytesLit 32 []) .unit)).eval ρ' = [] := fun _ => rfl
  dsimp only [linksClearSendPrefixExpr, clearLinkSendNextExpr, liftE2EExpr, Expr.v0, Expr.v1,
    Expr.v2, Expr.v3, liftVar, Expr.eval] at he ⊢
  simp only [Env.get, List.take_of_length_le hlen, hbl1, hbl2] at he ⊢
  change @Eq (List (Costed.spqrEpochLinkT (ℓ := ℓ)).denote) _ _; rw [← he]
  congr 1; congr 1; funext x acc
  by_cases hlt : acc.1 - 1 < (liftE2EExpr (Pt := Pt) n).eval ρ
  · simp only [hlt, decide_true, ↓reduceIte]; cases x.1 <;> rfl
  · simp [hlt]

end PureHelpers

section SharedChain

variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
  {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
  {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}

private theorem keokT {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (e : AExpr ℓ MP Γ t)
    (hs : Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKiQueryOkKEOKRo.isStruct e = true) :
    KEOK S ℓ w cap MP hWin qc Q_dom P e (fun _ _ => True) 0 :=
  KEOK.struct e hs fun _ _ => trivial

private theorem kcok_ret_none {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Q : Env Γ → a.denote → Prop} {B : ℕ} :
    KCOK S ℓ w cap MP hWin qc Q_dom P (.ret (.none : AExpr ℓ MP Γ (.opt a)))
      (fun ρ y => ∀ x, y = some x → Q ρ x) B :=
  KCOK.mono (B := 0) (KCOK.ret (KEOK.struct _ rfl fun _ _ _ h => nomatch h)) (Nat.zero_le B)

private theorem kcok_ret_none_sat {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    {s : Shp a} {P : Env Γ → Prop} {B : ℕ} :
    KCOK S ℓ w cap MP hWin qc Q_dom P (.ret (.none : AExpr ℓ MP Γ (.opt a)))
      (fun _ y => Sat (aEnc ℓ Pt) (.opt a) s y) B :=
  KCOK.mono (B := 0) (KCOK.ret (KEOK.struct _ rfl fun _ _ => trivial)) (Nat.zero_le B)

private theorem liftDrC_kcok {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop} {c : Comp (drOO ℓ MP) (drIe ℓ) Γ t}
    {Q : Env (liftCtx (Pt := Pt) Γ) → (liftTy (Pt := Pt) t).denote → Prop} {B : ℕ}
    (h : KCOK S ℓ w cap MP hWin qc Q_dom P (liftDrC S ℓ MP c) Q B) :
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (liftE2ECoinComp (_root_.ReductionDsl.e2eKeyIndTargetIface S ℓ Pt) rfl c) Q B := h

private theorem kcok_ite_true {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {ec : AExpr ℓ MP Γ .bool}
    {ct cf : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (_root_.ReductionDsl.e2eKeyIndTargetIface S ℓ Pt) Γ t}
    {Q : Env Γ → t.denote → Prop} {Bc Bbody : ℕ}
    (hc : KEOK S ℓ w cap MP hWin qc Q_dom P ec (fun _ _ => True) Bc)
    (ht : KCOK S ℓ w cap MP hWin qc Q_dom P ct Q Bbody)
    (hf : KCOK S ℓ w cap MP hWin qc Q_dom P cf Q Bbody) :
    KCOK S ℓ w cap MP hWin qc Q_dom P (.ite ec ct cf) Q (Bc + Bbody) :=
  KCOK.ite hc (KCOK.conseq ht (fun _ h _ => h.1) (fun _ _ _ _ h => h) le_rfl)
    (KCOK.conseq hf (fun _ h _ => h.1) (fun _ _ _ _ h => h) le_rfl)

private theorem kcok_bind_true {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    {ca : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (_root_.ReductionDsl.e2eKeyIndTargetIface S ℓ Pt) Γ a}
    {cb : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (_root_.ReductionDsl.e2eKeyIndTargetIface S ℓ Pt) (a :: Γ) b}
    {Q : Env Γ → b.denote → Prop} {Ba Bb : ℕ}
    (ha : KCOK S ℓ w cap MP hWin qc Q_dom P ca (fun _ _ => True) Ba)
    (hb : KCOK S ℓ w cap MP hWin qc Q_dom (fun ρ => P (envTl ρ)) cb (fun ρ y => Q (envTl ρ) y) Bb) :
    KCOK S ℓ w cap MP hWin qc Q_dom P (.bind ca cb) Q (Ba + Bb) :=
  KCOK.bind ha (KCOK.conseq hb (fun _ h _ => h.1) (fun _ _ _ _ h => h) le_rfl)

private theorem kcok_caseOpt_true {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {ee : AExpr ℓ MP Γ (.opt a)}
    {cn : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (_root_.ReductionDsl.e2eKeyIndTargetIface S ℓ Pt) Γ t}
    {cs : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (_root_.ReductionDsl.e2eKeyIndTargetIface S ℓ Pt) (a :: Γ) t}
    {Q : Env Γ → t.denote → Prop} {Be Bbody : ℕ}
    (he : KEOK S ℓ w cap MP hWin qc Q_dom P ee (fun _ _ => True) Be)
    (hn : KCOK S ℓ w cap MP hWin qc Q_dom P cn Q Bbody)
    (hs : KCOK S ℓ w cap MP hWin qc Q_dom (fun ρ => P (envTl ρ)) cs (fun ρ y => Q (envTl ρ) y) Bbody) :
    KCOK S ℓ w cap MP hWin qc Q_dom P (.caseOpt ee cn cs) Q (Be + Bbody) :=
  KCOK.caseOpt he (KCOK.conseq hn (fun _ h _ => h.1) (fun _ _ _ _ h => h) le_rfl)
    (KCOK.conseq hs (fun _ h _ => h.1) (fun _ _ _ _ h => h) le_rfl)

private theorem kcok_bindOpt {Γ : List (Ty (atomicSig ℓ Pt))}
    {a b : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop} {Qa : Env Γ → Option a.denote → Prop}
    {c1 : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (_root_.ReductionDsl.e2eKeyIndTargetIface S ℓ Pt) Γ (.opt a)}
    {e : AExpr ℓ MP (.opt a :: Γ) (.opt a)} {en : AExpr ℓ MP (.opt a :: Γ) (.opt b)}
    {cs : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (_root_.ReductionDsl.e2eKeyIndTargetIface S ℓ Pt) (a :: .opt a :: Γ) (.opt b)}
    {Q : Env Γ → b.denote → Prop} {B1 B2 : ℕ}
    (hc1 : KCOK S ℓ w cap MP hWin qc Q_dom P c1 Qa B1)
    (he : e = .var .zero) (hen : en = .none)
    (hs : KCOK S ℓ w cap MP hWin qc Q_dom
      (fun ρ' => P (envTl (envTl ρ')) ∧ Qa (envTl (envTl ρ')) (some (envHd ρ')))
      cs (fun ρ' y => ∀ x, y = some x → Q (envTl (envTl ρ')) x) B2) :
    KCOK S ℓ w cap MP hWin qc Q_dom P (.bind c1 (.caseOpt e (.ret en) cs))
      (fun ρ y => ∀ x, y = some x → Q ρ x) (B1 + (0 + B2)) := by
  subst he hen
  exact KCOK.bind hc1 (KCOK.caseOpt (Qe := fun ρ o => Qa (envTl ρ) o)
    (KEOK.struct _ rfl fun ρ h => by rcases ρ with _ | ⟨_, _⟩; exact h.2) kcok_ret_none
    (KCOK.conseq hs (fun _ h _ => ⟨h.1.1, h.2⟩) (fun _ _ _ _ h => h) le_rfl))

private theorem kcok_bindOpt_sat {Γ : List (Ty (atomicSig ℓ Pt))}
    {a b : Ty (atomicSig ℓ Pt)} {s : Shp b} {P : Env Γ → Prop}
    {Qa : Env Γ → Option a.denote → Prop}
    {c1 : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (_root_.ReductionDsl.e2eKeyIndTargetIface S ℓ Pt) Γ (.opt a)}
    {e : AExpr ℓ MP (.opt a :: Γ) (.opt a)} {en : AExpr ℓ MP (.opt a :: Γ) (.opt b)}
    {cs : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (_root_.ReductionDsl.e2eKeyIndTargetIface S ℓ Pt) (a :: .opt a :: Γ) (.opt b)}
    {B1 B2 : ℕ}
    (hc1 : KCOK S ℓ w cap MP hWin qc Q_dom P c1 Qa B1)
    (he : e = .var .zero) (hen : en = .none)
    (hs : KCOK S ℓ w cap MP hWin qc Q_dom
      (fun ρ' => P (envTl (envTl ρ')) ∧ Qa (envTl (envTl ρ')) (some (envHd ρ')))
      cs (fun _ y => Sat (aEnc ℓ Pt) (.opt b) s y) B2) :
    KCOK S ℓ w cap MP hWin qc Q_dom P (.bind c1 (.caseOpt e (.ret en) cs))
      (fun _ y => Sat (aEnc ℓ Pt) (.opt b) s y) (B1 + (0 + B2)) := by
  subst he hen
  exact KCOK.bind hc1 (KCOK.caseOpt (Qe := fun ρ o => Qa (envTl ρ) o)
    (KEOK.struct _ rfl fun ρ h => by rcases ρ with _ | ⟨_, _⟩; exact h.2) kcok_ret_none_sat
    (KCOK.conseq hs (fun _ h _ => ⟨h.1.1, h.2⟩) (fun _ _ _ _ h => h) le_rfl))

end SharedChain

section SharedChain2

variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
  {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w)
  {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}

private theorem spqrResolveChain_kcok (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30) {BqFromVn : ℕ}
    (hQry : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainFromVn 6100000 BqFromVn)
    {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (vn? : Expr (drOO ℓ MP) Γ (.opt Costed.spqrVnT)) (ch? : Expr (drOO ℓ MP) Γ (.opt Costed.spqrChainT))
    {Bvn Bch : ℕ}
    (hvn : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr vn?)
      (fun _ v => Sat (aEnc ℓ Pt) (.opt spqrVnT) (spqrVnWorkShpK ℓ Pt) v) Bvn)
    (hch : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr ch?) (fun _ c => ∀ ch, c = some ch → ChainK ℓ Pt ch) Bch) :
    KCOK S ℓ w cap MP hWin qc Q_dom P (liftDrC S ℓ MP (spqrResolveChainComp (drIe ℓ) vn? ch?))
      (fun _ c => ∀ ch, c = some ch → ChainK ℓ Pt ch) (Bvn + Bch + BqFromVn) := by
  unfold spqrResolveChainComp spqrChainFromVnC liftDrC; dsimp only [liftE2ECoinComp]
  refine KCOK.mono (B := Bch + (Bvn + (0 + BqFromVn))) ?_ (by omega)
  refine KCOK.caseOpt hch ?_ (KCOK.mono (B := 0)
    (KCOK.ret (KEOK.struct _ rfl fun ρ h ch hch' => by rcases ρ with _ | ⟨_, _⟩; exact h.2 ch hch')) (by omega))
  refine KCOK.caseOpt (KEOK.conseq hvn (fun _ h _ => h.1) (fun _ _ _ _ h => h) le_rfl) kcok_ret_none ?_
  exact KCOK.ret (keok_spqrTabledLay hWin hℓ hcap .spqrChainFromVn hQry _
    (Qa := fun _ v => Sat (aEnc ℓ Pt) spqrVnT (spqrVnWorkShpK ℓ Pt) v)
    (KEOK.struct _ rfl fun ρ h => by rcases ρ with _ | ⟨_, _⟩; exact h.2)
    (fun _ x _ hx => spqrChainFromVn_toQ_len_le x hx)
    (fun _ _ y _ _ hly _ => chainK_of_optLay (N := 2048) (by decide) y hly))

private theorem spqrAddEpochOpt_kcok (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30) {BqAdd : ℕ}
    (hQry : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainAddEpoch 6100000 BqAdd)
    {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (ch : Expr (drOO ℓ MP) Γ Costed.spqrChainT)
    (epSec? : Expr (drOO ℓ MP) Γ (.opt (.prod Costed.U64 Costed.BV256))) {Bch Bep : ℕ}
    (hch : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr ch) (fun _ c => ChainK ℓ Pt c) Bch)
    (hep : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr epSec?) (fun _ _ => True) Bep) :
    KCOK S ℓ w cap MP hWin qc Q_dom P (liftDrC S ℓ MP (spqrAddEpochOptComp (drIe ℓ) ch epSec?))
      (fun _ c => ∀ ch', c = some ch' → ChainK ℓ Pt ch') (Bch + Bep + BqAdd) := by
  unfold spqrAddEpochOptComp spqrChainAddEpochC liftDrC; dsimp only [liftE2ECoinComp]
  refine KCOK.mono (B := (Bch + Bep) + (0 + ((0 + BqAdd) + 0))) ?_ (by omega)
  refine KCOK.bind (KCOK.ret (KEOK.conseq (KEOK.pair hch hep) (fun _ h _ => h) (fun _ _ _ _ h => h.1) le_rfl)) ?_
  refine kcok_caseOpt_true (keokT _ rfl)
    (KCOK.mono (B := 0) (KCOK.ret (KEOK.struct _ rfl fun ρ h ch' hch' => by
      rcases ρ with _ | ⟨⟨_, _⟩, _⟩; exact (Option.some.inj hch') ▸ h.2)) (by omega)) ?_
  refine KCOK.bind (KCOK.ret (keok_spqrTabledLay hWin hℓ hcap .spqrChainAddEpoch hQry _
    (Qa := fun _ x => ChainK ℓ Pt x.1)
    (KEOK.struct _ rfl fun ρ h => by rcases ρ with _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩; exact h.2)
    (fun _ x _ hx => spqrChainAddEpoch_toQ_len_le x hx)
    (fun _ _ y _ _ hly _ => chainK_of_prodOptLay (N := 6000000) (by decide) y hly))) ?_
  exact KCOK.ret (KEOK.struct _ rfl fun ρ h ch' hch' => by rcases ρ with _ | ⟨_, _⟩; exact h.2 ch' hch')

private theorem nextKey_keok (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30) {L N Bq : ℕ} (hLN : L + 64 ≤ N)
    (hQry : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainNextKey N Bq)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} (a : AExpr ℓ MP Γ (.prod (B 32) U32)) {Ba : ℕ}
    (ha : KEOK S ℓ w cap MP hWin qc Q_dom P a (fun _ x => bLen ℓ Pt x.1 ≤ L) Ba) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (.op (spqrAOp ℓ MP .spqrChainNextKey) a)
      (fun _ y => ∀ o, y.2 = some o → bLen ℓ Pt o.1 ≤ 768) (Ba + Bq) :=
  keok_spqrTabledLay hWin hℓ hcap .spqrChainNextKey hQry a ha
    (fun _ x _ hx => spqrChainNextKey_toQ_len_le hLN x hx)
    (fun _ _ y _ _ hly _ => nk_bLen_of_lay y hly)

end SharedChain2

/-! ## §5. Receive Chain & `spqrRecvKCOK` -/

section SpqrRecv

variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
  {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w)
  {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}

private theorem keyAdvance_kcok (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30) {BqNk : ℕ}
    (hNk : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainNextKey 1024 BqNk)
    {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (ctr0 : Expr (drOO ℓ MP) Γ Costed.U32) (next0 : Expr (drOO ℓ MP) Γ (Costed.B 32))
    (entries0 : Expr (drOO ℓ MP) Γ (.list Costed.spqrPrevEntryT))
    (atIdx maxOoo : Expr (drOO ℓ MP) Γ Costed.U32)
    (E : Env (liftCtx (Pt := Pt) Γ) → ℕ) {Bc Bn Be Ba Bm : ℕ}
    (hc : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr ctr0) (fun _ _ => True) Bc)
    (hn : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr next0) (fun _ x => bLen ℓ Pt x ≤ 6000000) Bn)
    (he : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr entries0) (fun ρ es => entriesIo ℓ Pt es ≤ E ρ) Be)
    (ha : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr atIdx) (fun _ _ => True) Ba)
    (hm : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr maxOoo) (fun _ _ => True) Bm) :
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (liftDrC S ℓ MP (spqrKeyAdvanceComp (drIe ℓ) ctr0 next0 entries0 atIdx maxOoo))
      (fun ρ r => ∀ x, r = some x → bLen ℓ Pt x.2.1 ≤ 6000000 ∧ entriesIo ℓ Pt x.2.2 ≤ E ρ + 20000)
      (Bc + Bn + Be + Ba + Bm + 25000 * BqNk + 2 ^ 30) := by
  unfold spqrKeyAdvanceComp spqrKeyAdvanceFuelComp spqrKeyAdvanceStep spqrChainNextKeyC liftDrC
  dsimp only [liftE2ECoinComp]
  refine KCOK.mono
    (B := (Bc + Bn + (Be + (Ba + Bm))) + (200000 + (0 + (35000000 + ((0 + 25000 * (0 + ((0 + BqNk) + 40000))) + 100000)))))
    ?_ (by norm_num; omega)
  refine KCOK.bind (KCOK.ret (KEOK.conseq (KEOK.pair (KEOK.pair hc hn) (KEOK.pair he (KEOK.pair ha hm)))
    (fun _ h _ => h) (fun ρ y _ _ h => (⟨h.1.2, h.2.1⟩ : bLen ℓ Pt y.1.2 ≤ 6000000 ∧ entriesIo ℓ Pt y.2.1 ≤ E ρ)) le_rfl)) ?_
  refine kcok_bind_true (KCOK.ret (KEOK.ofStatic_true hWin _ rfl (by decide))) ?_
  refine kcok_ite_true (KEOK.ofStatic_true hWin _ rfl le_rfl) ?_
    (KCOK.mono (B := 0) (KCOK.ret (KEOK.struct _ rfl fun ρ h x hx => by
      rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩
      injection hx with hx'; subst hx'
      exact ⟨h.2.1, le_trans h.2.2 (Nat.le_add_right _ _)⟩)) (by omega))
  refine KCOK.ite
    (Qb := fun (ρ : Env (liftCtx (Pt := Pt) (.prod .nat .nat ::
      .prod (.prod Costed.U32 (Costed.B 32))
        (.prod (.list Costed.spqrPrevEntryT) (.prod Costed.U32 Costed.U32)) :: Γ))) b =>
      b = true → bLen ℓ Pt (envHd (envTl ρ)).1.2 ≤ 768)
    (PureBnd.toKEOK_post (B := 35000000) ?hguard
      fun ρ _ htrue => by
        rcases ρ with _ | ⟨_, _ | ⟨s, _⟩⟩
        simp only [liftE2EExpr, Expr.v1, Expr.eval, Bool.and_eq_true] at htrue
        have hlen : s.1.2.length = 32 := of_decide_eq_true htrue.1
        simp only [envHd, envTl]; unfold bLen
        rw [aEnc_bytes_length, hlen]; decide) ?_ kcok_ret_none
  case hguard =>
    dsimp only [liftE2EExpr]
    exact (((pureBnd_bytesLen32 hWin (PureBnd.zw hWin _ rfl) fun ρ h => by
      rcases ρ with _ | ⟨_, _ | ⟨s, _⟩⟩
      have hb : 9 * s.1.2.length + 1 ≤ 6000000 := aEnc_bytes_length ℓ Pt 32 s.1.2 ▸ h.2.1
      change s.1.2.length ≤ 666666; omega).eqN (PureBnd.ofStatic hWin _ rfl)).and
      (PureBnd.ofStatic hWin _ rfl)).mono (by decide)
  refine KCOK.bind
    (KCOK.iter_pure 25000 (Be := 0) (Bb := 0 + ((0 + BqNk) + 40000))
      (by repeat (first | exact trivial | constructor))
      (fun _ j (acc : ℕ × List (BitVec 32 × BitVec 256) × List (BitVec 8) × BitVec 32) =>
        acc.2.1.length ≤ j ∧ bLen ℓ Pt acc.2.2.1 ≤ 768)
      (fits_of_lt64 hWin (by decide))
      ((PureBnd.zw hWin _ rfl).toKEOK_post fun ρ h => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact ⟨Nat.zero_le _, h.2 rfl⟩)
      (fun j hj => by
        refine kcok_ite_true (KEOK.ofStatic_true hWin _ rfl le_rfl) ?_
          (KCOK.mono (B := 0) (KCOK.ret (KEOK.struct _ rfl fun ρ h => by
            rcases ρ with _ | ⟨_, _⟩; exact ⟨Nat.le_succ_of_le h.2.1, h.2.2⟩)) (by omega))
        refine KCOK.bind
          (Qa := fun _ (y : Bool × Option (List (BitVec 8) × BitVec 32 × BitVec 256)) =>
            ∀ x, y.2 = some x → bLen ℓ Pt x.1 ≤ 768)
          (KCOK.ret (nextKey_keok hWin hℓ hcap (L := 768) (N := 1024) (by decide) hNk _
            (KEOK.struct (B := 0) _ rfl fun ρ h => by rcases ρ with _ | ⟨_, _⟩; exact h.2.2))) ?_
        refine KCOK.mono (B := 0 + 40000) ?_ (by omega)
        refine KCOK.caseOpt (a := .prod (B (ℓ := ℓ) (Pt := Pt) 32) (.prod (U32 (ℓ := ℓ) (Pt := Pt)) (BV256 (ℓ := ℓ) (Pt := Pt))))
          (Qe := fun _ o => ∀ (x : List (BitVec 8) × BitVec 32 × BitVec 256), o = some x → bLen ℓ Pt x.1 ≤ 768)
          (KEOK.struct (B := 0) _ rfl fun ρ h => by rcases ρ with _ | ⟨_, _⟩; exact h.2)
          (KCOK.mono (B := 0) (KCOK.ret (KEOK.struct _ rfl fun ρ h => by
            rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact ⟨Nat.le_succ_of_le h.1.1.2.1, h.1.1.2.2⟩)) (by omega))
          (KCOK.ret (PureBnd.toKEOK_post
            ((PureBnd.letE (Ba := 0) (Bb := 40000) (PureBnd.ofStatic hWin _ rfl)
              (PureBnd.pair (Ba := 0) (Bb := 40000) (PureBnd.zw hWin _ rfl)
                (PureBnd.pair (Ba := 40000) (Bb := 0)
                  (PureBnd.ite (Bc := 40000) (Ba := 0) (Bb := 0) ((PureBnd.ofStatic hWin _ rfl).mono (by decide))
                    (PureBnd.cons (Bx := 0) (Bl := 0) (PureBnd.zw hWin _ rfl) (PureBnd.zw hWin _ rfl)
                      fun ρ h => by
                        rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨acc, _⟩⟩⟩⟩
                        have : acc.2.1.length ≤ j := h.1.1.1.2.1
                        exact fits_of_lt64 hWin (by change acc.2.1.length + 1 < 2 ^ 64; omega))
                    (PureBnd.zw hWin _ rfl))
                  (PureBnd.zw hWin _ rfl)))).mono (by decide))
            fun ρ h => by
              rcases ρ with _ | ⟨o, _ | ⟨_, _ | ⟨acc, _⟩⟩⟩
              have hlen : acc.2.1.length ≤ j := h.1.1.2.1
              have ho : bLen ℓ Pt o.1 ≤ 768 := h.2 o rfl
              dsimp only [liftE2EExpr, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, liftVar, Expr.eval]
              simp only [Env.get]
              refine ⟨?_, ho⟩
              split_ifs
              · simp only [List.length_cons]; omega
              · omega)))) ?_
  refine KCOK.ret (PureBnd.toKEOK_post ?hfin fun ρ0 h x hx => by
    rcases ρ0 with _ | ⟨acc, _ | ⟨a0, _ | ⟨s, ρ⟩⟩⟩
    injection hx with hx'; subst hx'
    refine ⟨h.2.2.trans (by decide), ?_⟩
    let Γf : List (Ty (e2eSig ℓ)) :=
      (.prod .nat (.prod (.list Costed.spqrPrevEntryT) (.prod (Costed.B 32) Costed.U32))) ::
      (.prod .nat .nat) :: (.prod (.prod Costed.U32 (Costed.B 32)) (.prod (.list Costed.spqrPrevEntryT)
      (.prod Costed.U32 Costed.U32))) :: Γ
    have hrev := spqrListRev_length_le (MP := MP) (Γ := Γf) 2000
      (.pair (e2ePureOp (.u32Lit 0#32) .unit) (e2ePureOp (.bv256Lit 0#256) .unit))
      (.fst (.snd .v0)) (.cons acc (.cons a0 (.cons s ρ)))
    set revL := (liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
      (Γ := Γf) (spqrListRevExpr 2000 (.pair (e2ePureOp (.u32Lit 0#32) .unit) (e2ePureOp (.bv256Lit 0#256) .unit))
        (.fst (.snd .v0)))).eval (.cons acc (.cons a0 (.cons s ρ)))
    have hlen : ((s.2.1 ++ revL).take 4201).length ≤ s.2.1.length + 2000 := by
      simp only [List.length_take, List.length_append]; omega
    have hio0 : entriesIo ℓ Pt s.2.1 ≤ E ρ := h.1.1.2.2
    change entriesIo ℓ Pt ((s.2.1 ++ revL).take 4201) ≤ E ρ + 20000
    rw [entriesIo_eq_len] at hio0 ⊢; omega)
  case hfin =>
    dsimp only [liftE2EExpr]
    exact (PureBnd.some (PureBnd.pair (Ba := 0) (Bb := 100000) (PureBnd.zw hWin _ rfl)
      (PureBnd.pair (Ba := 0) (Bb := 100000) (PureBnd.zw hWin _ rfl)
        (PureBnd.appendL 4201 (Ba := 0) (Bb := 100000) (fits_of_lt64 hWin (by decide))
          (PureBnd.zw hWin _ rfl)
          ((pureBnd_spqrListRev hWin 2000 (by decide) (Bd := 40000) (Bl := 0)
            ((PureBnd.ofStatic hWin _ rfl).mono (by decide)) (PureBnd.zw hWin _ rfl)).mono (by decide)))))).mono (by decide)

private theorem dirKeyFwd_kcok (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30) {BqNk BqNkF : ℕ}
    (hNk : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainNextKey 1024 BqNk)
    (hNkF : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainNextKey 6100000 BqNkF)
    {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (ctr0 : Expr (drOO ℓ MP) Γ Costed.U32) (next0 : Expr (drOO ℓ MP) Γ (Costed.B 32))
    (entriesInit : Expr (drOO ℓ MP) Γ (.list Costed.spqrPrevEntryT))
    (atIdx maxOoo : Expr (drOO ℓ MP) Γ Costed.U32) (trimSize : Expr (drOO ℓ MP) Γ .nat)
    (E : Env (liftCtx (Pt := Pt) Γ) → ℕ) {Bc Bn Be Ba Bm Bt : ℕ}
    (hc : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr ctr0) (fun _ _ => True) Bc)
    (hn : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr next0) (fun _ x => bLen ℓ Pt x ≤ 6000000) Bn)
    (he : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr entriesInit) (fun ρ es => entriesIo ℓ Pt es ≤ E ρ) Be)
    (ha : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr atIdx) (fun _ _ => True) Ba)
    (hm : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr maxOoo) (fun _ _ => True) Bm)
    (ht : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr trimSize) (fun _ _ => True) Bt) :
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (liftDrC S ℓ MP (spqrDirKeyFwdComp (drIe ℓ) ctr0 next0 entriesInit atIdx maxOoo trimSize))
      (fun ρ r => ∀ x, r = some x → dirIo ℓ Pt x.1 ≤ E ρ + 25000 ∧ Sat (aEnc ℓ Pt) (.opt BV256) (1, 256) (some x.2))
      (Bc + Bn + Be + Ba + Bm + Bt + 25000 * BqNk + BqNkF + 2 ^ 31) := by
  unfold spqrDirKeyFwdComp spqrChainNextKeyC liftDrC; dsimp only [liftE2ECoinComp]
  refine KCOK.mono
    (B := (Bc + Bn + (Be + (Ba + (Bm + Bt)))) +
      ((0 + 0 + 0 + 0 + 0 + 25000 * BqNk + 2 ^ 30) + (0 + ((0 + 0 + 0 + 0 + 2 ^ 27) + ((0 + BqNkF) + (0 + 100000))))))
    ?_ (by norm_num; omega)
  refine KCOK.bind (KCOK.ret (KEOK.conseq (KEOK.pair (KEOK.pair hc hn) (KEOK.pair he (KEOK.pair ha (KEOK.pair hm ht))))
    (fun _ h _ => h) (fun ρ y _ _ h => (⟨h.1.2, h.2.1⟩ : bLen ℓ Pt y.1.2 ≤ 6000000 ∧ entriesIo ℓ Pt y.2.1 ≤ E ρ)) le_rfl)) ?_
  refine kcok_bindOpt (keyAdvance_kcok hWin hℓ hcap hNk
    (.fst (.fst .v0)) (.snd (.fst .v0)) (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))
    (.fst (.snd (.snd (.snd .v0)))) (fun ρ => E (envTl ρ))
    (keokT _ rfl) (KEOK.struct _ rfl fun ρ h => by rcases ρ with _ | ⟨_, _⟩; exact h.2.1)
    (KEOK.struct _ rfl fun ρ h => by rcases ρ with _ | ⟨_, _⟩; exact h.2.2)
    (keokT _ rfl) (keokT _ rfl)) rfl rfl ?_
  refine KCOK.caseOpt
    (Qe := fun ρ o => ∀ (l : List (BitVec 32 × BitVec 256)), o = some l → entriesIo ℓ Pt l ≤ E (envTl (envTl (envTl ρ))) + 20000)
    (PureBnd.toKEOK_post (pureBnd_spqrPrevGc hWin (Be := 0) (Bc := 0) (Bm := 0) (Bt := 0)
      (PureBnd.zw hWin _ rfl) (PureBnd.zw hWin _ rfl) (PureBnd.zw hWin _ rfl) (PureBnd.zw hWin _ rfl))
      fun ρ h l hl => by
        rcases ρ with _ | ⟨x, _ | ⟨y, _ | ⟨z, ρ0⟩⟩⟩
        exact (spqrPrevGc_io_le (MP := MP)
          (Γ := (.prod Costed.U32 (.prod (Costed.B 32) (.list Costed.spqrPrevEntryT))) ::
            (.opt (.prod Costed.U32 (.prod (Costed.B 32) (.list Costed.spqrPrevEntryT)))) ::
            (.prod (.prod Costed.U32 (Costed.B 32))
              (.prod (.list Costed.spqrPrevEntryT) (.prod Costed.U32 (.prod Costed.U32 .nat)))) :: Γ)
          (.snd (.snd .v0)) (.fst .v0) (.fst (.snd (.snd (.snd .v2))))
          (.snd (.snd (.snd (.snd .v2)))) (.cons x (.cons y (.cons z ρ0))) l hl).trans (h.2 x rfl).2) kcok_ret_none ?_
  refine KCOK.bind (KCOK.ret (nextKey_keok hWin hℓ hcap (L := 6000000) (N := 6100000) (by decide) hNkF _
    (KEOK.struct (B := 0) _ rfl fun ρ h => by rcases ρ with _ | ⟨_, _ | ⟨x, _⟩⟩; exact (h.1.2 x rfl).1))) ?_
  refine KCOK.caseOpt (Qe := fun _ y => ∀ (o : List (BitVec 8) × BitVec 32 × BitVec 256), y = some o → bLen ℓ Pt o.1 ≤ 768)
    (KEOK.struct _ rfl fun ρ h => by rcases ρ with _ | ⟨_, _⟩; exact h.2) kcok_ret_none ?_
  exact KCOK.ret (((PureBnd.ofStatic hWin _ rfl).mono (by decide : _ ≤ 100000)).toKEOK_post
    fun ρ h x hx => by
      rcases ρ with _ | ⟨o, _ | ⟨_, _ | ⟨l, _ | ⟨_, _ | ⟨_, _ | ⟨_, ρ0⟩⟩⟩⟩⟩⟩
      injection hx with hx'; subst hx'
      have ho : 9 * o.1.length + 1 ≤ 768 := aEnc_bytes_length ℓ Pt 32 o.1 ▸ h.2 o rfl
      have hl : entriesIo ℓ Pt l ≤ E ρ0 + 20000 := h.1.1.2 l rfl
      refine ⟨?_, sat_opt_bv256 o.2.2⟩
      rw [dirIo_eq]
      change 1 + 1 + (1 + ((o.1.length + 31) / 32 + 1) + (1 + entriesIo ℓ Pt l + ((0 + 31) / 32 + 1))) ≤ E ρ0 + 25000
      omega)

private theorem dirKey_kcok (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30) {BqNk BqNkF : ℕ}
    (hNk : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainNextKey 1024 BqNk)
    (hNkF : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainNextKey 6100000 BqNkF)
    {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (recvDir : Expr (drOO ℓ MP) Γ Costed.spqrDirT)
    (atIdx maxJump maxOoo : Expr (drOO ℓ MP) Γ Costed.U32) (trimSize : Expr (drOO ℓ MP) Γ .nat)
    (D : Env (liftCtx (Pt := Pt) Γ) → ℕ) {Bd Ba Bj Bm Bt : ℕ}
    (hd : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr recvDir)
      (fun ρ d => bLen ℓ Pt d.2.1 ≤ 6000000 ∧ dirIo ℓ Pt d ≤ D ρ ∧ d.2.2.2.length ≤ 2 ^ 20) Bd)
    (ha : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr atIdx) (fun _ _ => True) Ba)
    (hj : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr maxJump) (fun _ _ => True) Bj)
    (hm : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr maxOoo) (fun _ _ => True) Bm)
    (ht : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr trimSize) (fun _ _ => True) Bt) :
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (liftDrC S ℓ MP (spqrDirKeyComp (drIe ℓ) recvDir atIdx maxJump maxOoo trimSize))
      (fun ρ r => ∀ x, r = some x → dirIo ℓ Pt x.1 ≤ D ρ + 30000 ∧ Sat (aEnc ℓ Pt) (.opt BV256) (1, 256) (some x.2))
      (Bd + Ba + Bj + Bm + Bt + 25000 * BqNk + BqNkF + 2 ^ 32) := by
  unfold spqrDirKeyComp liftDrC; dsimp only [liftE2ECoinComp]
  refine KCOK.mono
    (B := (Bd + (Ba + (Bj + (Bm + Bt)))) +
      (16000 + max ((0 + 0 + 0 + 0 + 0 + 100000000) + 100000)
        (16000 + (32000 + (32000 + (0 + 0 + 32000 + 0 + 0 + 0 + 25000 * BqNk + BqNkF + 2 ^ 31))))))
    ?_ (by norm_num; omega)
  refine KCOK.bind (KCOK.ret (KEOK.conseq (KEOK.pair hd (KEOK.pair ha (KEOK.pair hj (KEOK.pair hm ht))))
    (fun _ h _ => h) (fun ρ y _ _ h => (⟨h.1.1, h.1.2.1, h.1.2.2⟩ :
      bLen ℓ Pt y.1.2.1 ≤ 6000000 ∧ dirIo ℓ Pt y.1 ≤ D ρ ∧ y.1.2.2.2.length ≤ 2 ^ 20)) le_rfl)) ?_
  refine kcok_ite_true (KEOK.ofStatic_true hWin _ rfl (by decide))
    (KCOK.mono (B := (0 + 0 + 0 + 0 + 0 + 100000000) + 100000) ?hPrev (le_max_left _ _))
    (KCOK.mono (B := 16000 + (32000 + (32000 + (0 + 0 + 32000 + 0 + 0 + 0 + 25000 * BqNk + BqNkF + 2 ^ 31))))
      ?hFwd (le_max_right _ _))
  case hPrev =>
    refine KCOK.caseOpt
      (Qe := fun _ o => ∀ (res : List (BitVec 32 × BitVec 256) × BitVec 256), o = some res → res.1.length ≤ 2201)
      (PureBnd.toKEOK_post (pureBnd_spqrPrevGet hWin (Be := 0) (Bt := 0) (Ba := 0) (Bc := 0) (Bm := 0)
        (PureBnd.zw hWin _ rfl) (PureBnd.zw hWin _ rfl) (PureBnd.zw hWin _ rfl)
        (PureBnd.zw hWin _ rfl) (PureBnd.zw hWin _ rfl) (fun ρ h => by rcases ρ with _ | ⟨_, _⟩; exact h.2.2.2))
        (fun ρ _ res hres => spqrPrevGet_len_le (.fst (.snd (.snd (.fst .v0)))) (.snd (.snd (.snd (.fst .v0))))
          (.fst (.snd .v0)) (.fst (.fst .v0)) (.fst (.snd (.snd (.snd .v0)))) ρ res hres))
      kcok_ret_none
      (KCOK.ret (((PureBnd.ofStatic hWin _ rfl).mono (by decide : _ ≤ 100000)).toKEOK_post
        fun ρ0 h x hx => by
          rcases ρ0 with _ | ⟨res, _ | ⟨y, ρ⟩⟩
          injection hx with hx'; subst hx'
          refine ⟨?_, sat_opt_bv256 res.2⟩
          have hres := h.2 res rfl
          have hdio : dirIo ℓ Pt y.1 ≤ D ρ := h.1.2.2.1
          dsimp only [liftE2EExpr, Expr.v0, Expr.v1, liftVar, Expr.eval]
          simp only [Env.get, envTl]
          rw [dirIo_eq] at hdio ⊢
          have h1 := entriesIo_eq_len ℓ Pt res.1
          have hnil : (([] : List (BitVec 8)).length + 31) / 32 + 1 = 1 := rfl
          change 1 + 1 + (1 + ((y.1.2.1.length + 31) / 32 + 1) +
            (1 + entriesIo ℓ Pt res.1 + ((([] : List (BitVec 8)).length + 31) / 32 + 1))) ≤ D ρ + 30000
          rw [hnil]; omega))
  case hFwd =>
    refine kcok_ite_true (KEOK.ofStatic_true hWin _ rfl (by decide)) kcok_ret_none ?_
    refine kcok_ite_true (KEOK.ofStatic_true hWin _ rfl (by decide)) kcok_ret_none ?_
    refine kcok_ite_true (KEOK.ofStatic_true hWin _ rfl (by decide)) kcok_ret_none ?_
    refine KCOK.conseq (dirKeyFwd_kcok hWin hℓ hcap hNk hNkF
      (.fst (.fst .v0)) (.fst (.snd (.fst .v0)))
      (.ite (e2ePureOp .u32Lt (.pair (e2ePureOp .u32Add (.pair (.fst (.fst .v0)) (.fst (.snd (.snd (.snd .v0))))))
        (.fst (.snd .v0)))) .nil (.fst (.snd (.snd (.fst .v0)))))
      (.fst (.snd .v0)) (.fst (.snd (.snd (.snd .v0)))) (.snd (.snd (.snd (.snd .v0))))
      (fun ρ => D (envTl ρ))
      (keokT _ rfl) (KEOK.struct (B := 0) _ rfl fun ρ h => by rcases ρ with _ | ⟨_, _⟩; exact h.2.1)
      (((PureBnd.ofStatic hWin _ rfl).mono (by decide : _ ≤ 32000)).toKEOK_post fun ρ0 h => by
        rcases ρ0 with _ | ⟨y, ρ⟩
        have hdio : dirIo ℓ Pt y.1 ≤ D ρ := h.2.2.1
        rw [dirIo_eq] at hdio
        dsimp only [liftE2EExpr, Expr.v0, liftVar, Expr.eval]
        simp only [Env.get, envTl]
        split_ifs
        · rw [entriesIo_eq_len]; simp only [List.length_nil]; omega
        · omega)
      (keokT _ rfl) (keokT _ rfl) (keokT _ rfl))
      (fun _ h _ => h) (fun ρ r _ _ h x hx => ⟨by have := (h x hx).1; omega, (h x hx).2⟩) le_rfl

private theorem chainRecvKey_kcok (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30) {BqNk BqNkF : ℕ}
    (hNk : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainNextKey 1024 BqNk)
    (hNkF : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainNextKey 6100000 BqNkF)
    {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (ch : Expr (drOO ℓ MP) Γ Costed.spqrChainT) (epoch : Expr (drOO ℓ MP) Γ Costed.U64)
    (index : Expr (drOO ℓ MP) Γ Costed.U32) {Bch Bep Bi : ℕ}
    (hch : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr ch) (fun _ c => ChainK ℓ Pt c) Bch)
    (hep : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr epoch) (fun _ _ => True) Bep)
    (hi : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr index) (fun _ _ => True) Bi) :
    KCOK S ℓ w cap MP hWin qc Q_dom P (liftDrC S ℓ MP (spqrChainRecvKeyComp (drIe ℓ) ch epoch index))
      (fun _ r => ∀ p, r = some p → ChainJoinK ℓ Pt p.1 ∧ Sat (aEnc ℓ Pt) (.opt BV256) (1, 256) p.2)
      (Bch + Bep + Bi + 25000 * BqNk + BqNkF + 2 ^ 33) := by
  unfold spqrChainRecvKeyComp liftDrC; dsimp only [liftE2ECoinComp]
  refine KCOK.mono
    (B := (Bch + (Bep + Bi)) + (40000 + ((0 + 0 + 0 + 126400) +
      ((0 + 0) + (0 + (0 + (200000 + ((0 + 0 + 0 + 0 + 0 + 25000 * BqNk + BqNkF + 2 ^ 32) + (0 + (0 + 0 + 0))))))))))
    ?_ (by norm_num; omega)
  refine KCOK.bind (KCOK.ret (KEOK.conseq (KEOK.pair hch (KEOK.pair hep hi)) (fun _ h _ => h) (fun _ _ _ _ h => h.1) le_rfl)) ?_
  refine kcok_ite_true (KEOK.ofStatic_true hWin _ rfl (by decide))
    (KCOK.mono (B := 0) (KCOK.ret (KEOK.struct _ rfl fun ρ h p hp => by
      rcases ρ with _ | ⟨⟨c, _⟩, _⟩
      injection hp with hp'; subst hp'; exact ⟨chainK_to_joinK c h.2, trivial⟩)) (by omega)) ?_
  refine kcok_caseOpt_true
    (PureBnd.toKEOK_post (pureBnd_spqrEpochIdx hWin (Bc := 0) (Bl := 0) (Be := 0)
      (PureBnd.zw hWin _ rfl) (PureBnd.zw hWin _ rfl) (PureBnd.zw hWin _ rfl)) (fun _ _ => trivial))
    kcok_ret_none ?_
  refine KCOK.caseOpt
    (Qe := fun (ρ : Env (liftCtx (Pt := Pt) (.nat :: .prod Costed.spqrChainT (.prod Costed.U64 Costed.U32) :: Γ))) o =>
      o = ((envHd (envTl ρ)).1.2.2.1.take 4)[envHd ρ]?)
    (PureBnd.toKEOK_post (pureBnd_listGet hWin 4 (by decide) (Bi := 0) (Bl := 0)
      (PureBnd.zw hWin _ rfl) (PureBnd.zw hWin _ rfl))
      fun ρ _ => by rcases ρ with _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩; exact eval_lift_listGet4 (MP := MP) .v0 (.fst (.snd (.snd (.fst .v1)))) _)
    kcok_ret_none ?_
  refine KCOK.caseOpt (Qe := fun (ρ : Env (liftCtx (Pt := Pt) (Costed.spqrEpochLinkT :: _))) o => o = (envHd ρ).2)
    (KEOK.struct _ rfl fun ρ _ => by rcases ρ with _ | ⟨_, _⟩; rfl) kcok_ret_none ?_
  refine kcok_caseOpt_true (keokT _ rfl) kcok_ret_none ?_
  refine kcok_bind_true (KCOK.ret (PureBnd.toKEOK_post ?hdefs (fun _ _ => trivial))) ?_
  case hdefs =>
    dsimp only [liftE2EExpr]
    exact (PureBnd.letE (Ba := 40000) (Bb := 160000) ((PureBnd.ofStatic hWin _ rfl).mono (by decide))
      (PureBnd.pair (Ba := 40000) (Bb := 120000) ((PureBnd.ofStatic hWin _ rfl).mono (by decide))
        (PureBnd.pair (Ba := 0) (Bb := 120000) (PureBnd.zw hWin _ rfl)
          ((PureBnd.add (Ba := 60000) (Bb := 0)
            (PureBnd.divK 10 (fits_of_lt64 hWin (by decide))
              (PureBnd.mulK 11 (fits_of_lt64 hWin (by decide)) ((PureBnd.ofStatic hWin _ rfl).mono (by decide))
                fun ρ _ => by
                  rcases ρ with _ | ⟨v, _⟩
                  exact fits_of_lt64 hWin (by have := v.isLt; change 11 * v.toNat < 2 ^ 64; omega)))
            (PureBnd.ofStatic hWin _ rfl)
            fun ρ _ => by
              rcases ρ with _ | ⟨v, _⟩
              exact fits_of_lt64 hWin (by have := v.isLt; change 11 * v.toNat / 10 + 1 < 2 ^ 64; omega)).mono (by decide))))).mono (by decide)
  refine kcok_bindOpt
    (Qa := fun ρ o => ∀ (x : (spqrDirT (ℓ := ℓ) (Pt := Pt)).denote × BitVec 256),
      o = some x → dirIo ℓ Pt x.1 ≤ dirIo ℓ Pt (envHd (envTl (envTl ρ))) + 30000 ∧ Sat (aEnc ℓ Pt) (.opt BV256) (1, 256) (some x.2))
    (liftDrC_kcok (dirKey_kcok hWin hℓ hcap hNk hNkF .v2 (.snd (.snd .v5)) (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0))
      (fun ρ => dirIo ℓ Pt (envHd (envTl (envTl ρ)))) (Bd := 0) (Ba := 0) (Bj := 0) (Bm := 0) (Bt := 0)
      (KEOK.struct _ rfl fun ρ h => by
        rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨d, _ | ⟨lk, _ | ⟨_, _ | ⟨⟨c, _⟩, _⟩⟩⟩⟩⟩⟩
        have hmem : lk ∈ c.2.2.1 := List.mem_of_mem_take (List.mem_of_getElem? h.1.2.symm)
        have hdb := chain_link_dir_bounds c h.1.1.2 lk hmem d (Or.inr h.2.symm)
        exact ⟨hdb.1, le_rfl, hdb.2⟩)
      (keokT _ rfl) (keokT _ rfl) (keokT _ rfl) (keokT _ rfl))) rfl rfl ?_
  refine KCOK.ret (PureBnd.toKEOK_post ?hcrkRet fun ρ h p hp => by
    rcases ρ with _ | ⟨dk, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨d, _ | ⟨lk, _ | ⟨idx, _ | ⟨⟨c, _⟩, _⟩⟩⟩⟩⟩⟩⟩⟩
    simp only [envHd, envTl] at h
    injection hp with hp'; subst hp'
    have hdk := h.2 dk rfl
    refine ⟨?_, hdk.2⟩
    have hset' := chain_set_recv_joinK c h.1.1.1.2 idx lk h.1.1.2.symm d dk.1 h.1.2.symm hdk.1
    dsimp only [liftE2EExpr, Expr.eval]; rw [eval_lift_listSet4]
    dsimp only [liftE2EExpr, Expr.v0, Expr.v5, Expr.v6, Expr.v7, liftVar, Expr.eval]
    simp only [Env.get]; exact hset')
  case hcrkRet =>
    dsimp only [liftE2EExpr]
    exact PureBnd.some (PureBnd.pair (Ba := 0) (Bb := 0)
      (PureBnd.pair (Ba := 0) (Bb := 0) (PureBnd.zw hWin _ rfl)
        (PureBnd.pair (Ba := 0) (Bb := 0) (PureBnd.zw hWin _ rfl)
          (PureBnd.pair (Ba := 0) (Bb := 0)
            (pureBnd_listSet hWin 4 (by decide) (Bi := 0) (Bv := 0) (Bl := 0)
              (PureBnd.zw hWin _ rfl) (PureBnd.zw hWin _ rfl) (PureBnd.zw hWin _ rfl))
            (PureBnd.zw hWin _ rfl)))) (PureBnd.zw hWin _ rfl))

private theorem recvPrepState_kcok (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30) {BqNeg BqFromVn : ℕ}
    (hNeg : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrNegotiateInit 6100000 BqNeg)
    (hFromVn : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainFromVn 6100000 BqFromVn)
    {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (parts : Expr (drOO ℓ MP) Γ Costed.spqrStatePartsT)
    (msgVer curVer : Expr (drOO ℓ MP) Γ Costed.U8) (stillNeg : Expr (drOO ℓ MP) Γ .bool)
    {Bp Bmv Bcv Bsn : ℕ}
    (hp : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr parts) (fun _ p => PartsK ℓ Pt p) Bp)
    (hmv : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr msgVer) (fun _ _ => True) Bmv)
    (hcv : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr curVer) (fun _ _ => True) Bcv)
    (hsn : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr stillNeg) (fun _ _ => True) Bsn) :
    KCOK S ℓ w cap MP hWin qc Q_dom P (liftDrC S ℓ MP (spqrRecvPrepStateComp (drIe ℓ) parts msgVer curVer stillNeg))
      (fun _ o => ∀ p, o = some p → PartsK ℓ Pt p) (Bp + Bmv + Bcv + Bsn + BqNeg + BqFromVn + 48000) := by
  unfold spqrRecvPrepStateComp spqrNegotiateInitC liftDrC; dsimp only [liftE2ECoinComp]
  refine KCOK.mono
    (B := (Bp + (Bmv + (Bcv + Bsn))) + (16000 + (32000 + (0 + ((0 + BqNeg) + (0 + ((0 + 0 + BqFromVn) + (0 + 0))))))))
    ?_ (by omega)
  refine KCOK.bind (KCOK.ret (KEOK.pair hp (KEOK.pair hmv (KEOK.pair hcv hsn)))) ?_
  refine kcok_ite_true (KEOK.ofStatic_true hWin _ rfl (by decide))
    (KCOK.mono (B := 0) (KCOK.ret (KEOK.struct _ rfl fun ρ h p hp' => by
      rcases ρ with _ | ⟨⟨_, _⟩, _⟩; exact (Option.some.inj hp') ▸ h.2.1)) (by omega)) ?_
  refine kcok_ite_true (KEOK.ofStatic_true hWin _ rfl (by decide)) kcok_ret_none ?_
  refine KCOK.caseOpt (Qe := fun _ v => Sat (aEnc ℓ Pt) (.opt spqrVnT) (spqrVnWorkShpK ℓ Pt) v)
    (KEOK.struct _ rfl fun ρ h => by rcases ρ with _ | ⟨⟨_, _⟩, _⟩; exact h.2.1.2.1) kcok_ret_none ?_
  refine KCOK.bind (KCOK.ret (KEOK.spqrTabledD hWin hℓ hcap .spqrNegotiateInit hNeg _
    (Qa := fun _ x => (aEnc ℓ Pt (.bytes 32) x.2.2).length ≤ 577)
    (Q := fun _ y => ∀ o, y.2 = some o → ∀ b, o = some b → bLen ℓ Pt b ≤ 2 ^ 20)
    (KEOK.struct _ rfl fun ρ h => by rcases ρ with _ | ⟨_, _⟩; exact h.2.1.2)
    (fun _ x _ hx => spqrNegotiateInit_toQ_len_le x hx)
    (fun _ _ y _ _ hsy o ho b hb => by
      have h2 := hsy.2; rw [ho] at h2; rw [hb] at h2
      exact h2.2.trans (by unfold e2eOpGuardCap; dsimp only [ofCapAndNat]; exact le_rfl)))) ?_
  refine KCOK.caseOpt (Qe := fun _ y => ∀ o, y = some o → ∀ b, o = some b → bLen ℓ Pt b ≤ 2 ^ 20)
    (KEOK.struct _ rfl fun ρ h => by rcases ρ with _ | ⟨_, _⟩; exact h.2) kcok_ret_none ?_
  exact kcok_bindOpt (spqrResolveChain_kcok hWin hℓ hcap hFromVn (.some .v2) (.snd (.snd (.fst .v3))) (Bvn := 0) (Bch := 0)
    (KEOK.struct _ rfl fun ρ h => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact h.1.1.2)
    (KEOK.struct _ rfl fun ρ h => by
      rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩; exact h.1.1.1.2.1.2.2)) rfl rfl
    (KCOK.ret (KEOK.struct (B := 0) _ rfl fun ρ h p hp' => by
      rcases ρ with _ | ⟨ch, _ | ⟨_, _ | ⟨v1?, _ | ⟨_, _⟩⟩⟩⟩
      injection hp' with hp''; subst hp''
      exact ⟨fun b hb => h.1.2 v1? rfl b hb, trivial, fun c hc => (Option.some.inj hc) ▸ h.2 ch rfl⟩))

private theorem runRecvChain_kcok (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30) {BqFromVn BqAdd BqNk BqNkF : ℕ}
    (hFromVn : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainFromVn 6100000 BqFromVn)
    (hAdd : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainAddEpoch 6100000 BqAdd)
    (hNk : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainNextKey 1024 BqNk)
    (hNkF : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainNextKey 6100000 BqNkF)
    {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (vn? : Expr (drOO ℓ MP) Γ (.opt Costed.spqrVnT)) (ch? : Expr (drOO ℓ MP) Γ (.opt Costed.spqrChainT))
    (epSec? : Expr (drOO ℓ MP) Γ (.opt (.prod Costed.U64 Costed.BV256)))
    (msgEpoch : Expr (drOO ℓ MP) Γ Costed.U64) (msgIdx : Expr (drOO ℓ MP) Γ Costed.U32)
    {Bvn Bch Bep Bme Bmi : ℕ}
    (hvn : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr vn?) (fun _ v => Sat (aEnc ℓ Pt) (.opt spqrVnT) (spqrVnWorkShpK ℓ Pt) v) Bvn)
    (hch : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr ch?) (fun _ c => ∀ ch, c = some ch → ChainK ℓ Pt ch) Bch)
    (hep : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr epSec?) (fun _ _ => True) Bep)
    (hme : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr msgEpoch) (fun _ _ => True) Bme)
    (hmi : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr msgIdx) (fun _ _ => True) Bmi) :
    KCOK S ℓ w cap MP hWin qc Q_dom P (liftDrC S ℓ MP (spqrRunRecvChainComp (drIe ℓ) vn? ch? epSec? msgEpoch msgIdx))
      (fun _ r => ∀ p, r = some p → ChainJoinK ℓ Pt p.1 ∧ Sat (aEnc ℓ Pt) (.opt BV256) (1, 256) p.2)
      (Bvn + Bch + Bep + Bme + Bmi + BqFromVn + BqAdd + 25000 * BqNk + BqNkF + 2 ^ 33 + 100000) := by
  unfold spqrRunRecvChainComp liftDrC; dsimp only [liftE2ECoinComp]
  refine KCOK.mono (B := ((Bvn + Bch) + (Bep + (Bme + Bmi))) +
      (20000 + ((0 + 0 + BqFromVn) + (0 + ((0 + 0 + BqAdd) + (0 + (0 + 20000 + 0 + 25000 * BqNk + BqNkF + 2 ^ 33)))))))
    ?_ (by omega)
  refine KCOK.bind (KCOK.ret (KEOK.pair (KEOK.pair hvn hch) (KEOK.pair hep (KEOK.pair hme hmi)))) ?_
  refine kcok_ite_true (KEOK.ofStatic_true hWin _ rfl (by decide)) kcok_ret_none ?_
  let Γ1 : List (Ty (e2eSig ℓ)) :=
    .prod (.prod (.opt Costed.spqrVnT) (.opt Costed.spqrChainT))
      (.prod (.opt (.prod Costed.U64 Costed.BV256)) (.prod Costed.U64 Costed.U32)) :: Γ
  refine kcok_bindOpt (spqrResolveChain_kcok hWin hℓ hcap hFromVn (Γ := Γ1) (.fst (.fst .v0)) (.snd (.fst .v0))
    (KEOK.struct _ rfl fun ρ h => by rcases ρ with _ | ⟨_, _⟩; exact h.2.1.1)
    (KEOK.struct _ rfl fun ρ h => by rcases ρ with _ | ⟨_, _⟩; exact h.2.1.2)) rfl rfl ?_
  refine kcok_bindOpt (spqrAddEpochOpt_kcok hWin hℓ hcap hAdd (Γ := Costed.spqrChainT :: .opt Costed.spqrChainT :: Γ1)
    .v0 (.fst (.snd .v2)) (KEOK.struct _ rfl fun ρ h => by rcases ρ with _ | ⟨c, _⟩; exact h.2 c rfl) (keokT _ rfl)) rfl rfl ?_
  exact chainRecvKey_kcok hWin hℓ hcap hNk hNkF
    (Γ := Costed.spqrChainT :: .opt Costed.spqrChainT :: Costed.spqrChainT :: .opt Costed.spqrChainT :: Γ1) .v0
    (e2ePureOp .u64Sub (.pair (.fst (.snd (.snd .v4))) (e2ePureOp (.u64Lit 1#64) .unit)))
    (.snd (.snd (.snd .v4))) (Bch := 0) (Bep := 20000) (Bi := 0)
    (KEOK.struct (B := 0) _ rfl fun ρ h => by rcases ρ with _ | ⟨c, _⟩; exact h.2 c rfl)
    (KEOK.ofStatic_true hWin _ rfl (by decide)) (keokT _ rfl)

omit [Inhabited Pt] [Zero Pt] in
private theorem keok_emptyRes {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop} :
    KEOK S ℓ w cap MP hWin qc Q_dom P
      (liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
        (.some (.pair (e2ePureOp (.bytesLit 32 []) .unit) (.none : Expr (drOO ℓ MP) Γ (.opt Costed.BV256)))))
      (fun _ y => Sat (aEnc ℓ Pt) (.opt (.prod (B 32) (.opt BV256))) ((11000, 9 * 352000 + 1), (1, 256)) y) 100000 :=
  ((PureBnd.ofStatic hWin _ rfl).mono (by decide)).toKEOK_post fun _ _ =>
    ⟨⟨by change (([] : List (BitVec 8)).length + 31) / 32 ≤ 11000; decide,
      by change (aEnc ℓ Pt (.bytes 32) []).length ≤ 9 * 352000 + 1; rw [aEnc_bytes_length, List.length_nil]; decide⟩, trivial⟩

private theorem greater_kcok (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30) {BqFromVn BqNk BqNkF : ℕ}
    (hFromVn : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainFromVn 6100000 BqFromVn)
    (hNk : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainNextKey 1024 BqNk)
    (hNkF : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainNextKey 6100000 BqNkF)
    {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (parts : Expr (drOO ℓ MP) Γ Costed.spqrStatePartsT) (msgIdx : Expr (drOO ℓ MP) Γ Costed.U32)
    {Bp Bmi : ℕ}
    (hp : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr parts) (fun _ p => PartsK ℓ Pt p) Bp)
    (hmi : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr msgIdx) (fun _ _ => True) Bmi) :
    KCOK S ℓ w cap MP hWin qc Q_dom P (liftDrC S ℓ MP (spqrRecvGreaterComp (drIe ℓ) parts msgIdx))
      (fun _ y => Sat (aEnc ℓ Pt) (.opt (.prod (B 32) (.opt BV256))) ((11000, 9 * 352000 + 1), (1, 256)) y)
      (Bp + Bmi + BqFromVn + 25000 * BqNk + BqNkF + 2 ^ 33 + 10200000000 + 20000) := by
  unfold spqrRecvGreaterComp liftDrC; dsimp only [liftE2ECoinComp]
  refine KCOK.mono (B := (Bp + Bmi) + ((0 + 0 + BqFromVn) +
      (0 + ((0 + 10000 + 0 + 25000 * BqNk + BqNkF + 2 ^ 33) + (0 + ((0 + 10200000000) + 0))))))
    ?_ (by omega)
  refine KCOK.bind (KCOK.ret (KEOK.pair hp hmi)) ?_
  let Γ1 : List (Ty (e2eSig ℓ)) := .prod Costed.spqrStatePartsT Costed.U32 :: Γ
  refine kcok_bindOpt_sat (spqrResolveChain_kcok hWin hℓ hcap hFromVn (Γ := Γ1) (.fst (.snd (.fst .v0))) (.snd (.snd (.fst .v0)))
    (KEOK.struct _ rfl fun ρ h => by rcases ρ with _ | ⟨⟨_, _⟩, _⟩; exact h.2.1.2.1)
    (KEOK.struct _ rfl fun ρ h => by rcases ρ with _ | ⟨⟨_, _⟩, _⟩; exact h.2.1.2.2)) rfl rfl ?_
  refine kcok_bindOpt_sat (chainRecvKey_kcok hWin hℓ hcap hNk hNkF
    (Γ := Costed.spqrChainT :: .opt Costed.spqrChainT :: Γ1) .v0 (e2ePureOp (.u64Lit 0#64) .unit) (.snd .v2)
    (KEOK.struct _ rfl fun ρ h => by rcases ρ with _ | ⟨c, _⟩; exact h.2 c rfl)
    (KEOK.ofStatic_true hWin _ rfl (by decide)) (keokT _ rfl)) rfl rfl ?_
  exact KCOK.ret (KEOK.conseq (KEOK.some (KEOK.pair (Qb := fun _ y => Sat (aEnc ℓ Pt) (.opt BV256) (1, 256) y)
    (KEOK.conseq (KEOK.spqrStateJoin hWin (ExprOps.mono (fun _ hf => hf.elim) _ (isStruct_noOps _ rfl))
      (KEOK.struct _ rfl fun ρ h => by
        rcases ρ with _ | ⟨r, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨p, _⟩, _⟩⟩⟩⟩⟩
        exact spqrStateParts_io_le_join ℓ Pt (p.1, (p.2.1, some r.1)) h.1.1.2.1.1 h.1.1.2.1.2.1
          fun c hc => Option.some.inj hc ▸ (h.2 r rfl).1))
      (fun _ h _ => h) (fun _ _ _ _ h => h.1) le_rfl)
    (KEOK.struct _ rfl fun ρ h => by rcases ρ with _ | ⟨r, _⟩; exact (h.2 r rfl).2)))
    (fun _ h _ => h) (fun _ _ _ _ ⟨_, heq, hv⟩ => heq ▸ hv) le_rfl)

private theorem v1Body_kcok (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30) {BqFromVn BqAdd BqNk BqNkF W BqBraidW : ℕ}
    (hBraid : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrBraidRecv (W + 2 ^ 21) BqBraidW)
    (hFromVn : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainFromVn 6100000 BqFromVn)
    (hAdd : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainAddEpoch 6100000 BqAdd)
    (hNk : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainNextKey 1024 BqNk)
    (hNkF : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainNextKey 6100000 BqNkF)
    {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (stateParts : Expr (drOO ℓ MP) Γ Costed.spqrStatePartsT) (msgEp : Expr (drOO ℓ MP) Γ Costed.U64)
    (msgIdx : Expr (drOO ℓ MP) Γ Costed.U32) (msgRem : Expr (drOO ℓ MP) Γ (Costed.B 32))
    {Bp Bme Bmi Bmr : ℕ}
    (hp : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr stateParts) (fun _ p => PartsK ℓ Pt p) Bp)
    (hme : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr msgEp) (fun _ _ => True) Bme)
    (hmi : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr msgIdx) (fun _ _ => True) Bmi)
    (hmr : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr msgRem) (fun _ r => bLen ℓ Pt r ≤ W) Bmr) :
    KCOK S ℓ w cap MP hWin qc Q_dom P (liftDrC S ℓ MP (spqrRecvV1BodyComp (drIe ℓ) stateParts msgEp msgIdx msgRem))
      (fun _ y => Sat (aEnc ℓ Pt) (.opt (.prod (B 32) (.opt BV256))) ((11000, 9 * 352000 + 1), (1, 256)) y)
      (Bp + Bme + Bmi + Bmr + BqBraidW + BqFromVn + BqAdd + 25000 * BqNk + BqNkF + 2 ^ 33 + 10200000000 + 200000) := by
  unfold spqrRecvV1BodyComp spqrBraidRecvC liftDrC; dsimp only [liftE2ECoinComp]
  refine KCOK.mono (B := (Bp + (Bme + (Bmi + Bmr))) +
      (0 + max 100000 ((0 + BqBraidW) + (0 + ((0 + 0 + 0 + 0 + 0 + BqFromVn + BqAdd + 25000 * BqNk + BqNkF + 2 ^ 33 + 100000) +
        (0 + ((0 + 10200000000) + 0))))))) ?_ (by omega)
  refine KCOK.bind (KCOK.ret (KEOK.pair hp (KEOK.pair hme (KEOK.pair hmi hmr)))) ?_
  refine KCOK.caseOpt (Qe := fun _ v1? => ∀ b, v1? = some b → bLen ℓ Pt b ≤ 2 ^ 20)
    (KEOK.struct _ rfl fun ρ h b hb => by rcases ρ with _ | ⟨⟨_, _⟩, _⟩; exact h.2.1.1 b hb)
    (KCOK.mono (B := 100000) (KCOK.ret (keok_emptyRes (S := S) (ℓ := ℓ) (cap := cap) (Pt := Pt)
      (MP := MP) (qc := qc) (Q_dom := Q_dom) (Γ := _ :: Γ) hWin)) (le_max_left _ _))
    (KCOK.mono (B := (0 + BqBraidW) + (0 + ((0 + 0 + 0 + 0 + 0 + BqFromVn + BqAdd + 25000 * BqNk + BqNkF + 2 ^ 33 + 100000) +
      (0 + ((0 + 10200000000) + 0))))) ?_ (le_max_right _ _))
  refine KCOK.bind (KCOK.ret (KEOK.spqrTabledD hWin hℓ hcap .spqrBraidRecv hBraid _
    (Qa := fun _ x => bLen ℓ Pt x.1 ≤ 2 ^ 20 ∧ bLen ℓ Pt x.2.2 ≤ W)
    (Q := fun _ y => ∀ (o : Option (BitVec 64 × BitVec 256) × List (BitVec 8)), y.2.2 = some o → bLen ℓ Pt o.2 ≤ 2 ^ 20)
    (KEOK.struct _ rfl fun ρ h => by
      rcases ρ with _ | ⟨v1, _ | ⟨⟨_, _, _, _⟩, _⟩⟩; exact ⟨h.2 v1 rfl, h.1.2.2.2.2⟩)
    (fun _ x _ hx => spqrBraidRecv_toQ_len_le x hx.1 hx.2)
    (fun _ _ y _ _ hsy o ho => by
      have h2 := hsy.2.2; rw [ho] at h2
      exact h2.2.2.trans (by unfold e2eOpGuardCap; dsimp only [ofCapAndNat]; exact le_rfl)))) ?_
  refine KCOK.caseOpt (Qe := fun _ y => ∀ (o : Option (BitVec 64 × BitVec 256) × List (BitVec 8)), y = some o → bLen ℓ Pt o.2 ≤ 2 ^ 20)
    (KEOK.struct _ rfl fun ρ h => by rcases ρ with _ | ⟨_, _⟩; exact h.2) kcok_ret_none_sat ?_
  let Γ' : List (Ty (e2eSig ℓ)) :=
    (.prod (.opt (.prod Costed.U64 Costed.BV256)) (Costed.B 32)) ::
    (.prod .bool (.prod .bool (.opt (.prod (.opt (.prod Costed.U64 Costed.BV256)) (Costed.B 32))))) ::
    (Costed.B 32) :: (.prod Costed.spqrStatePartsT (.prod Costed.U64 (.prod Costed.U32 (Costed.B 32)))) :: Γ
  refine kcok_bindOpt_sat (Qa := fun _ r? => ∀ (p : (spqrChainT (ℓ := ℓ) (Pt := Pt)).denote × Option (BitVec 256)),
      r? = some p → ChainJoinK ℓ Pt p.1 ∧ Sat (aEnc ℓ Pt) (.opt BV256) (1, 256) p.2)
    (liftDrC_kcok (Γ := Γ') (runRecvChain_kcok (Γ := Γ') hWin hℓ hcap hFromVn hAdd hNk hNkF
      (.fst (.snd (.fst .v3))) (.snd (.snd (.fst .v3))) (.fst .v0) (.fst (.snd .v3)) (.fst (.snd (.snd .v3)))
      (Bvn := 0) (Bch := 0) (Bep := 0) (Bme := 0) (Bmi := 0)
      (KEOK.struct _ rfl fun ρ h => by
        rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩; exact h.1.1.1.2.1.2.1)
      (KEOK.struct _ rfl fun ρ h => by
        rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩; exact h.1.1.1.2.1.2.2)
      (keokT _ rfl) (keokT _ rfl) (keokT _ rfl))) rfl rfl ?_
  exact KCOK.ret (KEOK.conseq (KEOK.some (KEOK.pair (Qb := fun _ y => Sat (aEnc ℓ Pt) (.opt BV256) (1, 256) y)
    (KEOK.conseq (KEOK.spqrStateJoin hWin (ExprOps.mono (fun _ hf => hf.elim) _ (isStruct_noOps _ rfl))
      (KEOK.struct _ rfl fun ρ h => by
        rcases ρ with _ | ⟨r, _ | ⟨_, _ | ⟨o, _⟩⟩⟩
        exact spqrStateParts_io_le_join ℓ Pt (some o.2, (none, some r.1))
          (fun b hb => Option.some.inj hb ▸ h.1.2 o rfl) trivial
          (fun c hc => Option.some.inj hc ▸ (h.2 r rfl).1)))
      (fun _ h _ => h) (fun _ _ _ _ h => h.1) le_rfl)
    (KEOK.struct _ rfl fun ρ h => by rcases ρ with _ | ⟨r, _⟩; exact (h.2 r rfl).2)))
    (fun _ h _ => h) (fun _ _ _ _ ⟨_, heq, hv⟩ => heq ▸ hv) le_rfl)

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
  unfold spqrRecvComp liftDrC; dsimp only [liftE2ECoinComp]
  have hFit32 : Fits w (16 * w * (W_msg + 32)) := lt_of_le_of_lt (Nat.mul_le_mul_left (16 * w) (by omega)) hWFit
  refine KCOK.mono
    (B := Be + ((0 + 12 * W_msg + 50000) + ((0 + 400000000) + (100000 +
      (20000 + (30000 + (20000 + (20000 +
        max (0 + 0 + BqFromVn + 25000 * BqNk + BqNkF + 2 ^ 33 + 10200000000 + 20000)
          ((0 + 0 + 0 + 0 + BqNeg + BqFromVn + 48000) +
            (0 + (0 + 0 + 0 + 0 + BqBraid W_msg + BqFromVn + BqAdd + 25000 * BqNk + BqNkF + 2 ^ 33 + 10200000000 + 200000)))))))))))
    ?_ (by
      unfold spqrRecvBudget spqrRecvSlope spqrRecvConstK spqrRecvJoinK spqrRecvGlueK
        spqrRecvResA spqrRecvAddA spqrRecvCrkA spqrRecvPrepA
      have h30 : (2 : ℕ) ^ 30 = 1073741824 := by decide
      have h33 : (2 : ℕ) ^ 33 = 8589934592 := by decide
      have h16 : (2 : ℕ) ^ 16 = 65536 := by decide
      omega)
  refine KCOK.bind (KCOK.ret he) ?_
  refine KCOK.caseOpt (KEOK.spqrParsePreamble hWin hFit32 (ExprOps.mono (fun _ hf => hf.elim) _ (isStruct_noOps _ rfl))
    (KEOK.struct _ rfl fun ρ h => by rcases ρ with _ | ⟨_, _⟩; exact h.2.2)) kcok_ret_none_sat ?_
  refine KCOK.caseOpt (Qe := fun _ o => ∀ p, o = some p → PartsK ℓ Pt p)
    (KEOK.conseq (KEOK.spqrStateSplit hWin hPt (ExprOps.mono (fun _ hf => hf.elim) _ (isStruct_noOps _ rfl))
      (KEOK.struct _ rfl fun ρ h => by
        rcases ρ with _ | ⟨_, _ | ⟨x, _⟩⟩
        have hb : 9 * x.1.length + 1 ≤ 2 ^ 25 := aEnc_bytes_length ℓ Pt 32 x.1 ▸ h.1.2.1
        have h25 : (2 : ℕ) ^ 25 = 33554432 := by decide
        have h22 : (2 : ℕ) ^ 22 = 4194304 := by decide
        change x.1.length ≤ 2 ^ 22; omega))
      (fun _ h _ => h) (fun _ y _ _ h p hp => by rw [hp] at h; exact partsKOfSplit h.1) le_rfl)
    kcok_ret_none_sat ?_
  refine kcok_bind_true (KCOK.ret (PureBnd.toKEOK_post ?hhdr fun _ _ => trivial)) ?_
  case hhdr =>
    dsimp only [liftE2EExpr, e2ePureOp, liftE2EOp, castExprTy]
    exact (PureBnd.letE (Ba := 30000) (Bb := 64000) ((PureBnd.ofStatic hWin _ rfl).mono (by decide))
      (PureBnd.pair (Ba := 0) (Bb := 64000) (PureBnd.zw hWin _ rfl)
        (PureBnd.caseOpt (Be := 0) (Bn := 30000) (Bs := 64000) (PureBnd.zw hWin _ rfl)
          ((PureBnd.ofStatic hWin _ rfl).mono (by decide))
          (PureBnd.pair (Ba := 64000) (Bb := 0)
            (PureBnd.u8OfNat hWin (PureBnd.ofStatic hWin _ rfl) fun ρ _ => by
              rcases ρ with _ | ⟨vn, _⟩; exact lt_trans vn.2.2.1.isLt lt64_2p32)
            (PureBnd.zw hWin _ rfl))))).mono (by decide)
  let Γ' : List (Ty (e2eSig ℓ)) :=
    (.prod Costed.U8 (.prod Costed.U8 .bool)) :: Costed.spqrStatePartsT ::
    (.prod Costed.U8 (.prod Costed.U64 (.prod Costed.U32 (Costed.B 32)))) ::
    (.prod (Costed.B 32) (Costed.B 32)) :: Γ
  refine kcok_ite_true (KEOK.ofStatic_true hWin _ rfl (by decide)) kcok_ret_none_sat ?_
  refine kcok_ite_true (KEOK.ofStatic_true hWin _ rfl (by decide)) kcok_ret_none_sat ?_
  refine kcok_ite_true (KEOK.ofStatic_true hWin _ rfl (by decide))
    (KCOK.mono (B := 100000) (KCOK.ret (keok_emptyRes (S := S) (ℓ := ℓ) (cap := cap) (Pt := Pt)
      (MP := MP) (qc := qc) (Q_dom := Q_dom) (Γ := Γ') hWin)) (by omega)) ?_
  refine kcok_ite_true (KEOK.ofStatic_true hWin _ rfl (by decide))
    (KCOK.mono (B := 0 + 0 + BqFromVn + 25000 * BqNk + BqNkF + 2 ^ 33 + 10200000000 + 20000)
      (liftDrC_kcok (Γ := Γ') (greater_kcok (Γ := Γ') hWin hℓ hcap hFromVn hNk hNkF .v1 (.fst (.snd (.snd .v2)))
        (Bp := 0) (Bmi := 0) (KEOK.struct _ rfl fun ρ h => by rcases ρ with _ | ⟨_, _ | ⟨p, _⟩⟩; exact h.2 p rfl) (keokT _ rfl)))
      (le_max_left _ _))
    (KCOK.mono (B := (0 + 0 + 0 + 0 + BqNeg + BqFromVn + 48000) +
        (0 + (0 + 0 + 0 + 0 + BqBraid W_msg + BqFromVn + BqAdd + 25000 * BqNk + BqNkF + 2 ^ 33 + 10200000000 + 200000)))
      ?_ (le_max_right _ _))
  refine kcok_bindOpt_sat (Qa := fun _ o => ∀ p, o = some p → PartsK ℓ Pt p)
    (liftDrC_kcok (Γ := Γ') (recvPrepState_kcok (Γ := Γ') hWin hℓ hcap hNeg hFromVn .v1 (.fst .v2) (.fst .v0) (.snd (.snd .v0))
      (Bp := 0) (Bmv := 0) (Bcv := 0) (Bsn := 0)
      (KEOK.struct _ rfl fun ρ h => by rcases ρ with _ | ⟨_, _ | ⟨p, _⟩⟩; exact h.2 p rfl)
      (keokT _ rfl) (keokT _ rfl) (keokT _ rfl))) rfl rfl ?_
  let Γ'' : List (Ty (e2eSig ℓ)) := Costed.spqrStatePartsT :: .opt Costed.spqrStatePartsT :: Γ'
  exact liftDrC_kcok (Γ := Γ'') (v1Body_kcok (Γ := Γ'') hWin hℓ hcap (hBraid W_msg) hFromVn hAdd hNk hNkF
    .v0 (.fst (.snd .v4)) (.fst (.snd (.snd .v4))) (.snd (.snd (.snd .v4)))
    (Bp := 0) (Bme := 0) (Bmi := 0) (Bmr := 0)
    (KEOK.struct _ rfl fun ρ h => by rcases ρ with _ | ⟨p, _⟩; exact h.2 p rfl) (keokT _ rfl) (keokT _ rfl)
    (KEOK.struct _ rfl fun ρ h => by
      rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨pre, _⟩⟩⟩⟩⟩; exact h.1.1.2 pre rfl))

/-! ## §6. Send Chain & `spqrSend_kcok_of` -/

section SpqrSend

variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
  {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w)
  {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}

private theorem spqrChainSendKey_kcok (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30) {BqNk : ℕ}
    (hNk : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainNextKey 6100000 BqNk)
    {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (ch : Expr (drOO ℓ MP) Γ Costed.spqrChainT) (epoch : Expr (drOO ℓ MP) Γ Costed.U64)
    {Bch Bep : ℕ}
    (hch : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr ch) (fun _ c => ChainK ℓ Pt c) Bch)
    (hep : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr epoch) (fun _ _ => True) Bep) :
    KCOK S ℓ w cap MP hWin qc Q_dom P (liftDrC S ℓ MP (spqrChainSendKeyComp (drIe ℓ) ch epoch))
      (fun _ y => ∀ v, y = some v → ChainJoinK ℓ Pt v.1) (Bch + Bep + 20000000 + BqNk) := by
  unfold spqrChainSendKeyComp spqrChainNextKeyC liftDrC; dsimp only [liftE2ECoinComp]
  refine KCOK.mono (B := (Bch + Bep) + (16000 + ((0 + 0 + 0 + 126400) +
      (300000 + ((0 + 0) + (0 + ((0 + BqNk) + (0 + (0 + 0 + 0))))))))) ?_ (by omega)
  refine KCOK.bind (KCOK.ret (KEOK.conseq (KEOK.pair hch hep) (fun _ h _ => h) (fun _ _ _ _ h => h.1) le_rfl)) ?_
  refine kcok_ite_true (KEOK.ofStatic_true hWin _ rfl (by decide)) kcok_ret_none ?_
  refine kcok_caseOpt_true
    (PureBnd.toKEOK_post (pureBnd_spqrEpochIdx hWin (Bc := 0) (Bl := 0) (Be := 0)
      (PureBnd.zw hWin _ rfl) (PureBnd.zw hWin _ rfl) (PureBnd.zw hWin _ rfl)) (fun _ _ => trivial))
    kcok_ret_none ?_
  refine KCOK.bind (KCOK.ret (PureBnd.toKEOK_post (B := 300000)
    (Q := fun (ρ : Env (liftCtx (Pt := Pt) (.nat :: .prod Costed.spqrChainT Costed.U64 :: Γ)))
      (res : BitVec 64 × List (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).denote × ℕ) =>
      LinkListOK ℓ Pt (envHd (envTl ρ)).1.2.2.1 res.2.1) ?hprep
    fun ρ h => by
      rcases ρ with _ | ⟨idx, _ | ⟨⟨c, ep⟩, ρ₀⟩⟩
      have hmem0 : ∀ lk ∈ c.2.2.1, ∀ d, lk.1 = some d → bLen ℓ Pt d.2.1 ≤ 6000000 :=
        fun lk hm d hd => (chain_link_dir_bounds c h.2 lk hm d (Or.inl hd)).1
      dsimp only [liftE2EExpr, Expr.v0, Expr.v1, liftVar, Expr.eval, envTl, envHd]
      simp only [Env.get]
      split_ifs
      · exact ⟨le_rfl, hmem0⟩
      · let ρd : Env (liftCtx (Pt := Pt) (.nat :: .nat :: .nat :: .prod Costed.spqrChainT Costed.U64 :: Γ)) :=
          .cons (idx - (idx - 1)) (.cons (idx - 1) (.cons idx (.cons (c, ep) ρ₀)))
        have hdrop_eq := eval_lift_listDrop4 (MP := MP)
          (Γ := .nat :: .nat :: .nat :: .prod Costed.spqrChainT Costed.U64 :: Γ)
          (.var (.succ .zero)) (.fst (.snd (.snd (.fst (.var (.succ (.succ (.succ .zero)))))))) ρd
        dsimp only [ρd, liftE2EExpr, liftVar, Expr.eval] at hdrop_eq
        simp only [Env.get] at hdrop_eq
        have hd_len : ((c.2.2.1.take 4).drop (idx - 1)).length ≤ 4 := by
          have := List.length_take_le 4 c.2.2.1; simp only [List.length_drop]; omega
        have hclr_eq := eval_lift_linksClearSendPrefix (MP := MP)
          (Γ := .nat :: .nat :: .nat :: .prod Costed.spqrChainT Costed.U64 :: Γ)
          (.var .zero) (listDropExpr 4 (.var (.succ .zero))
            (.fst (.snd (.snd (.fst (.var (.succ (.succ (.succ .zero))))))))) ρd
          (by dsimp only [ρd]; rw [hdrop_eq]; exact hd_len)
        dsimp only [ρd] at hclr_eq; rw [hdrop_eq] at hclr_eq
        dsimp only [Expr.v0, Expr.v1, Expr.v3]
        change LinkListOK ℓ Pt c.2.2.1 _; rw [hclr_eq]
        dsimp only [liftE2EExpr, liftVar, Expr.eval]; simp only [Env.get]
        have hclr := linkListOK_clearSendPrefix (ℓ := ℓ) (Pt := Pt) (idx - (idx - 1)) ((c.2.2.1.take 4).drop (idx - 1))
          fun lk hm => hmem0 lk (List.mem_of_mem_take (List.mem_of_mem_drop hm))
        exact ⟨hclr.1.trans ((list_io_drop _ _).trans (list_io_take _ _)), hclr.2⟩)) ?_
  case hprep =>
    dsimp only [liftE2EExpr]
    exact (PureBnd.ite (PureBnd.ofStatic hWin _ rfl) (PureBnd.zw hWin _ rfl)
      (PureBnd.letE_drop (PureBnd.ofStatic hWin _ rfl) (PureBnd.letE_drop (PureBnd.ofStatic hWin _ rfl)
        ((PureBnd.zw hWin _ rfl).pair
          ((pureBnd_linksClearSendPrefix hWin (PureBnd.zw hWin _ rfl)
            (pureBnd_listDrop hWin 4 (by decide) (PureBnd.zw hWin _ rfl) (PureBnd.zw hWin _ rfl))).pair
            (PureBnd.zw hWin _ rfl)))))).mono (by decide)
  refine KCOK.caseOpt
    (Qe := fun (ρ : Env (liftCtx (Pt := Pt) (.prod Costed.U64 (.prod (.list Costed.spqrEpochLinkT) .nat) ::
      .nat :: .prod Costed.spqrChainT Costed.U64 :: Γ))) o =>
      o = ((envHd ρ).2.1.take 4)[(envHd ρ).2.2]?)
    (PureBnd.toKEOK_post (pureBnd_listGet hWin 4 (by decide) (Bi := 0) (Bl := 0)
      (PureBnd.zw hWin _ rfl) (PureBnd.zw hWin _ rfl))
      fun ρ _ => by rcases ρ with _ | ⟨_, _⟩; exact eval_lift_listGet4 (MP := MP) (.snd (.snd .v0)) (.fst (.snd .v0)) _)
    kcok_ret_none ?_
  refine KCOK.caseOpt
    (Qe := fun (ρ : Env (liftCtx (Pt := Pt) (Costed.spqrEpochLinkT :: _))) o => o = (envHd ρ).1)
    (KEOK.struct _ rfl fun ρ _ => by rcases ρ with _ | ⟨_, _⟩; rfl) kcok_ret_none ?_
  refine KCOK.bind (KCOK.ret (nextKey_keok hWin hℓ hcap (L := 6000000) (N := 6100000) (by decide) hNk _
    (KEOK.struct _ rfl fun ρ h => by
      rcases ρ with _ | ⟨d, _ | ⟨lk, _ | ⟨_, _⟩⟩⟩
      exact h.1.1.2.2 lk (List.mem_of_mem_take (List.mem_of_getElem? h.1.2.symm)) d h.2.symm))) ?_
  refine KCOK.caseOpt (Qe := fun _ y => ∀ (o : List (BitVec 8) × BitVec 32 × BitVec 256), y = some o → bLen ℓ Pt o.1 ≤ 768)
    (KEOK.struct _ rfl fun ρ h => by rcases ρ with _ | ⟨_, _⟩; exact h.2) kcok_ret_none ?_
  refine KCOK.ret (PureBnd.toKEOK_post
    (PureBnd.some (PureBnd.pair (Ba := 0) (Bb := 0)
      (PureBnd.pair (Ba := 0) (Bb := 0) (PureBnd.zw hWin _ rfl)
        (PureBnd.pair (Ba := 0) (Bb := 0) (PureBnd.zw hWin _ rfl)
          (PureBnd.pair (Ba := 0) (Bb := 0)
            (pureBnd_listSet hWin 4 (by decide) (Bi := 0) (Bv := 0) (Bl := 0)
              (PureBnd.zw hWin _ rfl) (PureBnd.zw hWin _ rfl) (PureBnd.zw hWin _ rfl))
            (PureBnd.zw hWin _ rfl)))) (PureBnd.zw hWin _ rfl)))
    fun ρ h v hv => by
      rcases ρ with _ | ⟨nk, _ | ⟨_, _ | ⟨d, _ | ⟨lk, _ | ⟨res, _ | ⟨_, _ | ⟨⟨c, _⟩, _⟩⟩⟩⟩⟩⟩⟩
      simp only [envHd, envTl] at h
      injection hv with hv'; subst hv'
      have hcj := chain_set_send_joinK c h.1.1.1.1.1.2 res.2.1 h.1.1.1.1.2 res.2.2 lk h.1.1.1.2.symm
        d h.1.1.2.symm nk.2.1 nk.1 ((h.2 nk rfl).trans (by decide)) res.1
      dsimp only [liftE2EExpr, Expr.eval]; rw [eval_lift_listSet4]
      dsimp only [liftE2EExpr, Expr.v0, Expr.v2, Expr.v3, Expr.v4, Expr.v6, liftVar, Expr.eval]
      simp only [Env.get]; exact hcj)

private theorem spqrRunSendChain_kcok (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30) {BqFromVn BqAdd BqNk : ℕ}
    (hFromVn : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainFromVn 6100000 BqFromVn)
    (hAdd : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainAddEpoch 6100000 BqAdd)
    (hNk : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainNextKey 6100000 BqNk)
    {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (vn? : Expr (drOO ℓ MP) Γ (.opt Costed.spqrVnT)) (ch? : Expr (drOO ℓ MP) Γ (.opt Costed.spqrChainT))
    (epSec? : Expr (drOO ℓ MP) Γ (.opt (.prod Costed.U64 Costed.BV256)))
    (msgEpoch : Expr (drOO ℓ MP) Γ Costed.U64) {Bvn Bch Bep Bme : ℕ}
    (hvn : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr vn?) (fun _ v => Sat (aEnc ℓ Pt) (.opt spqrVnT) (spqrVnWorkShpK ℓ Pt) v) Bvn)
    (hch : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr ch?) (fun _ c => ∀ ch, c = some ch → ChainK ℓ Pt ch) Bch)
    (hep : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr epSec?) (fun _ _ => True) Bep)
    (hme : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr msgEpoch) (fun _ _ => True) Bme) :
    KCOK S ℓ w cap MP hWin qc Q_dom P (liftDrC S ℓ MP (spqrRunSendChainComp (drIe ℓ) vn? ch? epSec? msgEpoch))
      (fun _ y => ∀ v, y = some v → ChainJoinK ℓ Pt v.1) (Bvn + Bch + Bep + Bme + 25000000 + BqFromVn + BqAdd + BqNk) := by
  unfold spqrRunSendChainComp liftDrC; dsimp only [liftE2ECoinComp]
  refine KCOK.mono (B := ((Bvn + Bch) + (Bep + Bme)) +
      ((0 + 0 + BqFromVn) + (0 + ((0 + 0 + BqAdd) + (0 + (20000 + (0 + 20000 + 20000000 + BqNk))))))) ?_ (by omega)
  refine KCOK.bind (KCOK.ret (KEOK.pair (KEOK.pair hvn hch) (KEOK.pair hep hme))) ?_
  let Γ1 : List (Ty (e2eSig ℓ)) :=
    .prod (.prod (.opt Costed.spqrVnT) (.opt Costed.spqrChainT))
      (.prod (.opt (.prod Costed.U64 Costed.BV256)) Costed.U64) :: Γ
  refine kcok_bindOpt (spqrResolveChain_kcok hWin hℓ hcap hFromVn (Γ := Γ1) (.fst (.fst .v0)) (.snd (.fst .v0))
    (KEOK.struct _ rfl fun ρ h => by rcases ρ with _ | ⟨_, _⟩; exact h.2.1.1)
    (KEOK.struct _ rfl fun ρ h => by rcases ρ with _ | ⟨_, _⟩; exact h.2.1.2)) rfl rfl ?_
  refine kcok_bindOpt (spqrAddEpochOpt_kcok hWin hℓ hcap hAdd (Γ := Costed.spqrChainT :: .opt Costed.spqrChainT :: Γ1)
    .v0 (.fst (.snd .v2)) (KEOK.struct _ rfl fun ρ h => by rcases ρ with _ | ⟨c, _⟩; exact h.2 c rfl) (keokT _ rfl)) rfl rfl ?_
  refine kcok_ite_true (KEOK.ofStatic_true hWin _ rfl (by decide)) kcok_ret_none ?_
  exact spqrChainSendKey_kcok hWin hℓ hcap hNk
    (Γ := Costed.spqrChainT :: .opt Costed.spqrChainT :: Costed.spqrChainT :: .opt Costed.spqrChainT :: Γ1) .v0
    (e2ePureOp .u64Sub (.pair (.snd (.snd .v4)) (e2ePureOp (.u64Lit 1#64) .unit))) (Bch := 0) (Bep := 20000)
    (KEOK.struct (B := 0) _ rfl fun ρ h => by rcases ρ with _ | ⟨c, _⟩; exact h.2 c rfl)
    (KEOK.ofStatic_true hWin _ rfl (by decide))

end SpqrSend

/-- **`KCOK` certificate for `spqrSendComp`.** -/
theorem spqrSend_kcok_of {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [Zero Pt] {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w)
    (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {BqBraid BqFromVn BqAdd BqNk : ℕ}
    (hBraid : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrBraidSend 1050000 BqBraid)
    (hFromVn : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainFromVn 6100000 BqFromVn)
    (hAdd : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainAddEpoch 6100000 BqAdd)
    (hNk : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainNextKey 6100000 BqNk)
    {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (e : Expr (drOO ℓ MP) Γ (.prod (CryptoVerification.E2E.Costed.B 32) CryptoVerification.E2E.Costed.BV512))
    {Be : ℕ} (he : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr e) (fun _ x => bLen ℓ Pt x.1 ≤ 2 ^ 25) Be) :
    KCOK S ℓ w cap MP hWin qc Q_dom P (liftDrC S ℓ MP (spqrSendComp (drIe ℓ) e))
      (fun _ y => ∀ v, y = some v → Sat (aEnc ℓ Pt) (B 32) (11000, 9 * 352000 + 1) v.1 ∧ bLen ℓ Pt v.2.2 ≤ 865)
      (Be + 10700000000 + BqBraid + BqFromVn + BqAdd + BqNk) := by
  unfold spqrSendComp spqrBraidSendC liftDrC; dsimp only [liftE2ECoinComp]
  refine KCOK.mono (B := Be + ((0 + 400000000) +
      (0 + max 150000 ((0 + BqBraid) + (0 + ((0 + 0 + 0 + 0 + 25000000 + BqFromVn + BqAdd + BqNk) +
        (0 + ((0 + 10200000000) + (0 + (0 + 6000000)))))))))) ?_ (by omega)
  refine KCOK.bind (KCOK.ret he) ?_
  refine KCOK.caseOpt (Qe := fun _ o => ∀ p, o = some p → PartsK ℓ Pt p)
    (KEOK.conseq (KEOK.spqrStateSplit hWin hPt (ExprOps.mono (fun _ hf => hf.elim) _ (isStruct_noOps _ rfl))
      (KEOK.struct _ rfl fun ρ h => by
        rcases ρ with _ | ⟨x, _⟩
        have hb : 9 * x.1.length + 1 ≤ 2 ^ 25 := aEnc_bytes_length ℓ Pt 32 x.1 ▸ h.2
        have h25 : (2 : ℕ) ^ 25 = 33554432 := by decide
        have h22 : (2 : ℕ) ^ 22 = 4194304 := by decide
        change x.1.length ≤ 2 ^ 22; omega))
      (fun _ h _ => h) (fun _ y _ _ h p hp => by rw [hp] at h; exact partsKOfSplit h.1) le_rfl)
    kcok_ret_none ?_
  refine KCOK.caseOpt (Qe := fun _ o => ∀ v1, o = some v1 → bLen ℓ Pt v1 ≤ 2 ^ 20)
    (KEOK.struct _ rfl fun ρ h v1 hv1 => by
      rcases ρ with _ | ⟨p, _⟩; exact (h.2 p rfl).1 v1 hv1)
    (KCOK.mono (B := 150000) (KCOK.ret (((PureBnd.ofStatic hWin _ rfl).mono (by decide)).toKEOK_post fun _ _ v hv => by
      injection hv with hv'; subst hv'
      exact ⟨⟨by change (([] : List (BitVec 8)).length + 31) / 32 ≤ 11000; decide,
        by change (aEnc ℓ Pt (.bytes 32) []).length ≤ 9 * 352000 + 1; rw [aEnc_bytes_length, List.length_nil]; decide⟩,
        by change (aEnc ℓ Pt (.bytes 32) []).length ≤ 865; rw [aEnc_bytes_length, List.length_nil]; decide⟩))
      (le_max_left _ _))
    (KCOK.mono (B := (0 + BqBraid) + (0 + ((0 + 0 + 0 + 0 + 25000000 + BqFromVn + BqAdd + BqNk) +
      (0 + ((0 + 10200000000) + (0 + (0 + 6000000))))))) ?_ (le_max_right _ _))
  refine KCOK.bind (KCOK.ret (KEOK.spqrTabledD hWin hℓ hcap .spqrBraidSend hBraid _
    (Qa := fun _ x => bLen ℓ Pt x.1 ≤ 2 ^ 20)
    (Q := fun _ y => ∀ (br : List (BitVec 8) × BitVec 64 × Option (BitVec 64 × BitVec 256) × List (BitVec 8)),
      y.2 = some br → bLen ℓ Pt br.1 ≤ 2 ^ 20 ∧ (aEnc ℓ Pt (.bytes 64) br.2.2.2).length ≤ 2 ^ 20)
    (KEOK.struct _ rfl fun ρ h => by rcases ρ with _ | ⟨v1, _⟩; exact h.2 v1 rfl)
    (fun _ x _ hx => spqrBraidSend_toQ_len_le x hx)
    (fun _ _ y _ _ hsy br hbr => by
      rcases y with ⟨_, y2⟩; dsimp only at hbr; subst hbr
      have hcap_le : e2eOpGuardCap ℓ (spqrAOp ℓ MP .spqrBraidSend) ≤ 2 ^ 20 := le_rfl
      exact ⟨hsy.2.1.2.trans hcap_le, hsy.2.2.2.2.2.trans hcap_le⟩))) ?_
  refine KCOK.caseOpt (Qe := fun _ o => ∀ (br : List (BitVec 8) × BitVec 64 × Option (BitVec 64 × BitVec 256) × List (BitVec 8)),
      o = some br → bLen ℓ Pt br.1 ≤ 2 ^ 20 ∧ (aEnc ℓ Pt (.bytes 64) br.2.2.2).length ≤ 2 ^ 20)
    (KEOK.struct _ rfl fun ρ h => by rcases ρ with _ | ⟨_, _⟩; exact h.2) kcok_ret_none ?_
  refine kcok_bindOpt (Qa := fun _ y => ∀ (v : (spqrChainT (ℓ := ℓ) (Pt := Pt)).denote × BitVec 32 × BitVec 256),
      y = some v → ChainJoinK ℓ Pt v.1)
    (spqrRunSendChain_kcok hWin hℓ hcap hFromVn hAdd hNk
      (Γ := (.prod (Costed.B 32) (.prod Costed.U64 (.prod (.opt (.prod Costed.U64 Costed.BV256)) (Costed.B 64)))) ::
        (.prod .bool (.opt (.prod (Costed.B 32) (.prod Costed.U64 (.prod (.opt (.prod Costed.U64 Costed.BV256)) (Costed.B 64)))))) ::
        (Costed.B 32) :: Costed.spqrStatePartsT :: (.prod (Costed.B 32) Costed.BV512) :: Γ)
      (.fst (.snd .v3)) (.snd (.snd .v3)) (.fst (.snd (.snd .v0))) (.fst (.snd .v0)) (Bvn := 0) (Bch := 0) (Bep := 0) (Bme := 0)
      (KEOK.struct _ rfl fun ρ h => by
        rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨parts, _⟩⟩⟩⟩
        exact (h.1.1.1.2 parts rfl).2.1)
      (KEOK.struct _ rfl fun ρ h => by
        rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨parts, _⟩⟩⟩⟩
        exact (h.1.1.1.2 parts rfl).2.2) (keokT _ rfl) (keokT _ rfl)) rfl rfl ?_
  refine KCOK.ret (KEOK.conseq (KEOK.some (KEOK.pair
    (KEOK.conseq (KEOK.spqrStateJoin hWin (ExprOps.mono (fun _ hf => hf.elim) _ (isStruct_noOps _ rfl))
      (KEOK.struct _ rfl fun ρ h => by
        rcases ρ with _ | ⟨rc, _ | ⟨_, _ | ⟨br, _ | ⟨_, _ | ⟨_, _ | ⟨parts, _⟩⟩⟩⟩⟩⟩
        exact spqrStateParts_io_le_join ℓ Pt (some br.1, (parts.2.1, some rc.1))
          (fun b hb => Option.some.inj hb ▸ (h.1.2 br rfl).1) (h.1.1.1.1.2 parts rfl).2.1
          (fun c hc => Option.some.inj hc ▸ h.2 rc rfl)))
      (fun _ h _ => h) (fun _ _ _ _ h => h.1) le_rfl)
    (KEOK.pair (Qa := fun _ _ => True) (Qb := fun _ y => bLen ℓ Pt y ≤ 865) (keokT _ rfl) ?hasm)))
    (fun _ h _ => h) (fun _ _ _ _ ⟨_, heq, hv⟩ v hv' => by rw [heq] at hv'; cases hv'; exact ⟨hv.1, hv.2.2⟩) le_rfl)
  case hasm =>
    refine (pureBnd_spqrAssembleMsg hWin (PureBnd.zw hWin _ rfl) fun ρ h => by
      rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨br, _⟩⟩⟩
      exact (h.1.2 br rfl).2).toKEOK_post fun _ _ => by
      refine (le_of_eq (aEnc_bytes_length ℓ Pt 32 _)).trans ?_
      have h96 : ∀ x, 9 * (AtomicPureOp.eval ℓ Pt .spqrAssembleMsg x).length + 1 ≤ 865 := fun x => by
        have : (AtomicPureOp.eval ℓ Pt .spqrAssembleMsg x).length ≤ 96 := List.length_take_le (32 * 3) _; omega
      dsimp only [Expr.eval, atomicE2EOps, _root_.ReductionDsl.atomicAdapterOps, _root_.ReductionDsl.Ops.sum, Sum.elim]
      exact h96 _

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindV2Spqr
