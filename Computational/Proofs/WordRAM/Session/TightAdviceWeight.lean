/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.Dsl.DrSessionSim -- proof-setup: allow-public-import drTrArmC / drChArmC / drDlArmC / drIjArmC / drCrArmC / E2ECoinSamplers appear in exported weight bounds
public import Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping -- proof-setup: allow-public-import e2e bookkeeping helpers appear in exported weight bounds
public import Computational.Proofs.E2E.Dsl.DrSessionSimHooks -- proof-setup: allow-public-import e2e hooks helpers appear in exported weight bounds
public import Computational.Proofs.E2E.Dsl.DrSessionSimRecv -- proof-setup: allow-public-import drReceiveC appears in exported weight bounds
public import Computational.Proofs.E2E.Dsl.DrSessionSimSend -- proof-setup: allow-public-import drSendC appears in exported weight bounds
public import Computational.Proofs.E2E.Dsl.SpqrSim -- proof-setup: allow-public-import spqrDslHooks appears in exported weight bounds
public import Computational.Proofs.E2E.Dsl.SpqrSimRecv -- proof-setup: allow-public-import spqrRecvComp appears in exported weight bounds
public import Computational.Proofs.E2E.Dsl.SpqrSimSend -- proof-setup: allow-public-import spqrSendComp appears in exported weight bounds
public import Computational.Proofs.E2E.Dsl.TablesHonest -- proof-setup: allow-public-import e2ePureOp / e2eCurveOp / e2eCryptoOp appear in exported weight simp lemmas
public import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge -- proof-setup: allow-public-import liftExpr / liftCompEmpty / liftCompCoins / spqrSendAtomicC / spqrRecvAtomicC / drSendAtomicC / drReceiveAtomicC appear in exported weight bounds
public import Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub -- proof-setup: allow-public-import kemOnDeliverPostAtomicE / kemTrackDeliverAtomicE / findRevHonestIdxE / listNthOptB / b64Take48ToB32E appear in exported weight bounds
public import Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit -- proof-setup: allow-public-import initV1BraidStAtomicE / initKemTrackAtomicE appear in exported weight bounds
public import Computational.Proofs.Game.PromotedCostedReds.KemFailRedSendCorrSub -- proof-setup: allow-public-import stepKemFailSendAtomicC appears in exported weight bounds
public import Computational.Proofs.Game.PromotedCostedReds.SimFig8State -- proof-setup: allow-public-import sOp* wrappers appear in exported weight simp lemmas
public import Computational.Proofs.WordRAM.Session.TightAdviceCore -- proof-setup: allow-public-import sessOpLenTight / hop2OpLenTight / sessOpWTight / liftCompLen / compOpW appear in exported theorems
public import Computational.Proofs.WordRAM.Session.TightAdviceMacro -- proof-setup: allow-public-import macroExprLen / macroCompLen appear in exported weight definitions
public import Computational.Proofs.WordRAM.Session.TightAdviceQC -- proof-setup: allow-public-import sessBaseTagLen / sessPtTagLen / sessCoinTagLen appear in exported theorems
import Computational.Proofs.E2E.Dsl.SpqrSimChain
import Computational.Proofs.E2E.Dsl.SpqrSimHist

/-!
# Unified 1-Number Weight Engine, `elimDyn`→`instDyn`, `AtomicSessionBridge`, `SpqrSim`, `DrSessionSim`, and `KemFail` Bounds (`TightAdviceWeight`)

**Not trusted** (`Computational/Proofs/` only, `0` edits to `Specifications/` or `Theorems/`).

Combines `macroCompLen` (`qFree`-free upper bound on `liftCompLen`) and `compOpW` into a single
`ℓ`-independent, `bits`-free additive weight:

  `eWeight opM opW e := 434 * macroExprLen opM e + exprOpW opW e`
  `cWeight opM opW sW qW c := 434 * macroCompLen opM sW qW c + compOpW opW c`

so that a single bound `cWeight R.init + cWeight R.handle + cWeight R.finish ≤ M` simultaneously
discharges both the instruction-count bound (`L ≤ M / 434`) and the `(434 * L + Wop)` term of
`compileRedB_tight_cap` across all 8 `Sim` + `S1` reductions, with zero `qFree` branching and zero
`bits` arithmetic.

Sections:
1. **§1 `liftExprLen_le_macroExprLen` & `liftCompLen_le_macroCompLen`**:
   universal `qFree`-eliminating bridge from `liftExprLen`/`liftCompLen` to `macroExprLen`/`macroCompLen`.
2. **§2 `sessOpMacroLDyn`, `sessOpWCap`, `sessEW`, `sessCW`, `ewHide`/`cwHide`**:
   `ℓ`-independent session weights dominating `sessOpLenTight`, `hop2OpLenTight`, `sessOpWTight ℓ`
   (for `ℓ < 10 ^ 6`), and all Session tag tables (`sessBaseTagLen`, `sessPtTagLen`, `sessCoinTagLen`).
3. **§3 Exact `1×` `elimDyn` → `instDyn` transfer** for `atomicSessionOps`:
   `liftCompLen (elimDynComp ...) ≤ macroCompLen sessOpMacroLDyn ... (instDynComp ...)` and
   `compOpW (sessOpWTight ℓ) (elimDynComp ...) ≤ compOpW sessOpWCap (instDynComp ...)`.
4. **§4 Exact `1×` `AtomicSessionBridge` transfer** (`liftExpr`, `liftCompEmpty`, `liftCompCoins`).
5. **§5 `SpqrSim` & `DrSessionSim` weight bounds** (`spqrSendComp`, `spqrRecvComp`, `drSendC`,
   `drReceiveC`, `drTrArmC`, `drChArmC`, `drDlArmC`, `drIjArmC`, `drCrArmC`, plus lifted atomic
   wrappers `spqrSendAtomicC`, `spqrRecvAtomicC`, `drSendAtomicC`, `drReceiveAtomicC`).
6. **§6 Shared `KemFail` tracker weight bounds** (`initV1BraidStAtomicE`, `initKemTrackAtomicE`,
   `stepKemFailSendAtomicC`, `b64Take48ToB32E`, `listNthOptB`, `findRevHonestIdxE`,
   `kemTrackDeliverAtomicE`, `kemOnDeliverPostAtomicE`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.SM (posTy posSender posEpoch posIdx posEq orE boolEq leN maxN minN
  isSomeE otherE sendsInE pGet pSet maxAccGet maxAccSet healedByE maxOptE)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.Costed (e2eSig e2eOps E2EPureOp GhostStT PlainT B U32 BV256 BV512 PK
  IdKey drSenderChainT drRecvChainT ghostPartsT recvResultT smQT smRT)
open CryptoVerification.E2E.RAM (PtPrfG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open ReductionDsl (AtomicPureOp Comp Expr Iface Ops Sig Ty UniformSamplerTag Var atomicSamplers
  atomicSessionOps atomicSig coinOnlyIface extractPtPrfBaseIface)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.TightAdviceWeight

open Computational.Proofs.E2E.Dsl.DrSessionSim (E2ECoinSamplers drChArmC drCrArmC drDlArmC
  drIjArmC drTrArmC e2eSamIfNec512C)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (bytesEqE e2eAcceptE e2eAfterCorrAllowedE
  e2eChallContainsE e2eCompContainsE e2eCorrAllowedE e2eCorrOKE e2eDeleteE e2eEpMgmtE e2eGsB
  e2eGsChall e2eGsComp e2eGsCorrs e2eGsEpoch e2eGsIdx e2eGsLeaks e2eGsMaxAcc e2eGsMk e2eGsSetWin
  e2eGsSt e2eGsTL e2eGsTrans e2eGsTy e2eGsWin e2eInTransitE e2eInWindowE e2eInitGsE e2eLeakE
  e2eRecComp e2eRecCt e2eRecMk e2eRecMsg e2eRecPos e2eRecTy e2eRecordE e2eSafeChE e2eSafeInjE
  e2eSendOKE e2eTrivialE ratchetKeyAdmissibleE recvResultAccE recvResultRejE smRCorrE smRRecvE
  smRWireE)
open Computational.Proofs.E2E.Dsl.DrSessionSimHooks (advanceSingleChainC drop1BE expectedAddrsE
  findChainWithIdx5E getDZero5E gpCEps gpEp gpIsB gpLocId gpMk gpPend gpPqSt gpPrevCtr gpRcs
  gpRemId gpRk gpSc gpVer optBytes32LitE pushEvict5E replaceFirstChain5E sendAddrsE
  sessionVersionEffE takeSkippedFromListE)
open Computational.Proofs.E2E.Dsl.DrSessionSimRecv (drChainActiveT drRatchetMidT drReceiveC
  drRecvAfterAdvE drRecvChainSetupE drRecvConsumeC drRecvConsumeOutT drRecvDhStepE drRecvFinishE
  drRecvMsgT drRecvPreE drRecvTakeSkippedE)
open Computational.Proofs.E2E.Dsl.DrSessionSimSend (drSendC drSendPostE drSendPreE)
open Computational.Proofs.E2E.Dsl.SpqrSim (spqrDslHooks)
open Computational.Proofs.E2E.Dsl.SpqrSimChain (clearLinkSendNextExpr linksClearSendPrefixExpr
  listDropExpr listGetExpr listSetExpr spqrAddEpochOptComp spqrBraidRecvC spqrBraidSendC
  spqrChainAddEpochC spqrChainFromVnC spqrChainNextKeyC spqrChainSendKeyComp spqrEpochIdxExpr
  spqrNegotiateInitC spqrResolveChainComp)
open Computational.Proofs.E2E.Dsl.SpqrSimHist (spqrChainRecvKeyComp spqrDirKeyComp
  spqrDirKeyFwdComp spqrKeyAdvanceComp spqrKeyAdvanceFuelComp spqrKeyAdvanceStep spqrListRevExpr
  spqrPrevGcExpr spqrPrevGcFuelExpr spqrPrevGetExpr spqrPrevGetFuelExpr)
open Computational.Proofs.E2E.Dsl.SpqrSimRecv (spqrRecvComp spqrRecvGreaterComp
  spqrRecvPrepStateComp spqrRecvV1BodyComp spqrRunRecvChainComp)
open Computational.Proofs.E2E.Dsl.SpqrSimSend (spqrRunSendChainComp spqrSendComp)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (coinE2EIface
  drReceiveAtomicC drSendAtomicC emptyE2EIface liftCompCoins liftCompEmpty liftCryptoOpExpr
  liftCurveOpExpr liftExpr liftOpExpr liftPureOpExpr liftSampComp renComp renExpr sessCurveOp
  sessPureOp sessSpqrKemOp sessSymOp spqrRecvAtomicC spqrSendAtomicC wk1Comp wk1Expr zeroPqxdhPrims)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub (b64Take48ToB32E
  findRevHonestIdxE kemOnDeliverPostAtomicE kemSentEntryT kemTrackDeliverAtomicE listNthOptB)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit (initKemTrackAtomicE
  initV1BraidStAtomicE kemTrackT)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedSendCorrSub (boolEqE boolOrE
  bytes2EqLitE ekSideIsAE encRandBvAtomicE honestExchangeFailsAtomicC isHeaderReceivedV1E
  isKeysUnsampledV1E issue1275FixEsC issue1275ScanStepE nextKemCandAtomicC nextKemCoinsAtomicE
  stepKemFailSendAtomicC stepPostKemSendE swapPairsStepE trE_c trE_cand trE_e trE_sendCtr
  trE_sentB trE_st trMk)
open Computational.Proofs.E2E.Dsl.TablesHonest (e2eCryptoOp e2eCurveOp e2ePureOp)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8State (eLet sOpCurve sOpGrp sOpPtDec
  sOpPtEnc sOpPure sOpSpqr sOpSym)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl SampQTbl TEmbed qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTbl sessTblL)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (compOpW exprOpW)
open Computational.Proofs.WordRAM.Session.DynIdBase (IdsT botVar dynExtOps elimDynComp elimDynExpr
  instDynComp instDynExpr pureOpLiftSession)
open Computational.Proofs.WordRAM.Session.Fig8Compile (ptStbl sessBaseIface withAtomicSmp)
open Computational.Proofs.WordRAM.Session.TightAdviceCore (compOpW_mono compOpW_renameM
  exprOpW_mono exprOpW_renameM hop2OpLenTight liftCompLen liftExprLen liftExprLen_of_qFree
  pureOpLenTight pureOpWTight sessOpLenTight sessOpWTight tightExprLen)
open Computational.Proofs.WordRAM.Session.TightAdviceMacro (macroCompLen macroCompLen_mono
  macroCompLen_renameM macroExprLen macroExprLen_mono macroExprLen_renameM)
open Computational.Proofs.WordRAM.Session.TightAdviceQC (sessBaseTagLen sessCoinTagLen sessPtTagLen)

/-! ## §1. `qFree`-Free Upper Bound from `liftExprLen`/`liftCompLen` to `macroExprLen`/`macroCompLen` -/

section LiftToMacro

/-- Per-operator weight upper-bounding both `tightExprLen` (on `qFree` ops) and `liftExprLen`
(on tabled and non-tabled ops). -/
@[expose] def liftOpMacroL {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') (opL : O.Op → ℕ) (qL_op : {o : O.Op // (tbl o).isSome = true} → ℕ)
    (o : O.Op) : ℕ :=
  if h : (tbl o).isSome = true then qL_op ⟨o, h⟩ + 24 else opL o + 12

/-- Per-sampler weight upper-bounding `liftCompLen` on `.sample`. -/
@[expose] def liftSampMacroL {S : Sig} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    {I : Iface S T} (stbl : SampQTbl I T') (sL : ℕ)
    (qL_smp : {s : I.smp.Samp // (stbl s).isSome = true} → ℕ) (s : I.smp.Samp) : ℕ :=
  (if h : (stbl s).isSome = true then qL_smp ⟨s, h⟩ else sL) + 12

/-- Per-query weight upper-bounding `liftCompLen` on `.query`. -/
@[expose] def liftQueryMacroL {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (qL_q : I.Tag → ℕ) (g : I.Tag) : ℕ :=
  qL_q g + 12

theorem tightExprLen_le_macroExprLen_of_qFree {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') (opL : O.Op → ℕ) (qL_op : {o : O.Op // (tbl o).isSome = true} → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      qFree tbl e = true → tightExprLen opL e ≤ macroExprLen (liftOpMacroL tbl opL qL_op) e
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _
  | _, _, .none, _ | _, _, .nil, _ => le_rfl
  | _, _, .op o a, hq => by
      dsimp only [qFree] at hq
      have hnot : (tbl o).isSome = false := by
        cases h : tbl o with
        | none => rfl
        | some _ => simp [h] at hq
      have ha : qFree tbl a = true := by
        cases h : tbl o with
        | none => simpa [h] using hq
        | some _ => simp [h] at hq
      have iha := tightExprLen_le_macroExprLen_of_qFree tbl opL qL_op a ha
      dsimp only [tightExprLen, macroExprLen, liftOpMacroL]
      simp only [hnot, Bool.false_eq_true, ↓reduceDIte]
      omega
  | _, _, .mulK _ a, hq | _, _, .divK _ a, hq | _, _, .modK _ a, hq | _, _, .not a, hq
  | _, _, .fst a, hq | _, _, .snd a, hq | _, _, .inl a, hq | _, _, .inr a, hq
  | _, _, .some a, hq | _, _, .len a, hq | _, _, .tconst a, hq => by
      have iha := tightExprLen_le_macroExprLen_of_qFree tbl opL qL_op a hq
      dsimp only [tightExprLen, macroExprLen]; omega
  | _, _, .add a b, hq | _, _, .sub a b, hq | _, _, .lt a b, hq | _, _, .eqN a b, hq
  | _, _, .and a b, hq | _, _, .pair a b, hq | _, _, .cons a b, hq | _, _, .take a b, hq
  | _, _, .appendL _ a b, hq | _, _, .findB _ a b, hq | _, _, .anyB _ a b, hq
  | _, _, .mapB _ a b, hq | _, _, .tget a b, hq | _, _, .letE a b, hq => by
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hq
      have iha := tightExprLen_le_macroExprLen_of_qFree tbl opL qL_op a ha
      have ihb := tightExprLen_le_macroExprLen_of_qFree tbl opL qL_op b hb
      dsimp only [tightExprLen, macroExprLen]; omega
  | _, _, .ite a b c, hq | _, _, .caseOpt a b c, hq | _, _, .caseSum a b c, hq
  | _, _, .foldrB _ a b c, hq | _, _, .tset a b c, hq => by
      obtain ⟨hab, hc⟩ := Bool.and_eq_true_iff.mp hq
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hab
      have iha := tightExprLen_le_macroExprLen_of_qFree tbl opL qL_op a ha
      have ihb := tightExprLen_le_macroExprLen_of_qFree tbl opL qL_op b hb
      have ihc := tightExprLen_le_macroExprLen_of_qFree tbl opL qL_op c hc
      dsimp only [tightExprLen, macroExprLen]; omega

theorem liftExprLen_le_macroExprLen {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') (opL : O.Op → ℕ) (qL_op : {o : O.Op // (tbl o).isSome = true} → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      liftExprLen tbl opL qL_op e ≤ macroExprLen (liftOpMacroL tbl opL qL_op) e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => le_rfl
  | _, _, .op o a => by
      cases hq : qFree tbl (.op o a) with
      | true =>
        rw [liftExprLen_of_qFree tbl opL qL_op _ hq]
        exact tightExprLen_le_macroExprLen_of_qFree tbl opL qL_op _ hq
      | false =>
        have iha := liftExprLen_le_macroExprLen tbl opL qL_op a
        dsimp only [liftExprLen, macroExprLen, liftOpMacroL]
        simp only [hq, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> omega
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => by
      cases hq : qFree tbl _ with
      | true =>
        rw [liftExprLen_of_qFree tbl opL qL_op _ hq]
        exact tightExprLen_le_macroExprLen_of_qFree tbl opL qL_op _ hq
      | false =>
        have iha := liftExprLen_le_macroExprLen tbl opL qL_op a
        dsimp only [liftExprLen, macroExprLen]
        simp only [hq, Bool.false_eq_true, ↓reduceIte]; omega
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => by
      cases hq : qFree tbl _ with
      | true =>
        rw [liftExprLen_of_qFree tbl opL qL_op _ hq]
        exact tightExprLen_le_macroExprLen_of_qFree tbl opL qL_op _ hq
      | false =>
        have iha := liftExprLen_le_macroExprLen tbl opL qL_op a
        have ihb := liftExprLen_le_macroExprLen tbl opL qL_op b
        dsimp only [liftExprLen, macroExprLen]
        simp only [hq, Bool.false_eq_true, ↓reduceIte]; omega
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => by
      cases hq : qFree tbl _ with
      | true =>
        rw [liftExprLen_of_qFree tbl opL qL_op _ hq]
        exact tightExprLen_le_macroExprLen_of_qFree tbl opL qL_op _ hq
      | false =>
        have iha := liftExprLen_le_macroExprLen tbl opL qL_op a
        have ihb := liftExprLen_le_macroExprLen tbl opL qL_op b
        have ihc := liftExprLen_le_macroExprLen tbl opL qL_op c
        dsimp only [liftExprLen, macroExprLen]
        simp only [hq, Bool.false_eq_true, ↓reduceIte]; omega

theorem liftCompLen_le_macroCompLen {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι}
    {T' : OracleSpec ι'} (I : Iface S T) (E : TEmbed T T') (tbl : OpQTbl O T')
    (stbl : SampQTbl I T') (opL : O.Op → ℕ) (sL : ℕ) (qL : (withOpQ I E tbl stbl).Tag → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      liftCompLen I E tbl stbl opL sL qL c ≤
        macroCompLen (liftOpMacroL tbl opL (fun g => qL (.inl g)))
          (liftSampMacroL stbl sL (fun s => qL (.inr (.inl s))))
          (liftQueryMacroL (fun g => qL (.inr (.inr g)))) c
  | _, _, .ret e => liftExprLen_le_macroExprLen tbl opL (fun g => qL (.inl g)) e
  | _, _, .bind c k => by
      have hc := liftCompLen_le_macroCompLen I E tbl stbl opL sL qL c
      have hk := liftCompLen_le_macroCompLen I E tbl stbl opL sL qL k
      dsimp only [liftCompLen, macroCompLen]; omega
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      have hb := liftExprLen_le_macroExprLen tbl opL (fun g => qL (.inl g)) b
      have hc := liftCompLen_le_macroCompLen I E tbl stbl opL sL qL c
      have hd := liftCompLen_le_macroCompLen I E tbl stbl opL sL qL d
      dsimp only [liftCompLen, macroCompLen]; split_ifs <;> omega
  | _, _, .sample s e => by
      have he := liftExprLen_le_macroExprLen tbl opL (fun g => qL (.inl g)) e
      dsimp only [liftCompLen, macroCompLen, liftSampMacroL]
      split_ifs <;> omega
  | _, _, .query g e => by
      have he := liftExprLen_le_macroExprLen tbl opL (fun g => qL (.inl g)) e
      dsimp only [liftCompLen, macroCompLen, liftQueryMacroL]
      split_ifs <;> omega
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      have he := liftExprLen_le_macroExprLen tbl opL (fun g => qL (.inl g)) e
      have hb := liftCompLen_le_macroCompLen I E tbl stbl opL sL qL b
      dsimp only [liftCompLen, macroCompLen]; split_ifs <;> omega
  | _, _, .consumeFirstM _ l p mk => by
      have hl := liftExprLen_le_macroExprLen tbl opL (fun g => qL (.inl g)) l
      have hp := liftCompLen_le_macroCompLen I E tbl stbl opL sL qL p
      have hmk := liftExprLen_le_macroExprLen tbl opL (fun g => qL (.inl g)) mk
      dsimp only [liftCompLen, macroCompLen]; split_ifs <;> omega
  | _, _, .foldM _ l z f => by
      have hl := liftExprLen_le_macroExprLen tbl opL (fun g => qL (.inl g)) l
      have hz := liftExprLen_le_macroExprLen tbl opL (fun g => qL (.inl g)) z
      have hf := liftCompLen_le_macroCompLen I E tbl stbl opL sL qL f
      dsimp only [liftCompLen, macroCompLen]; split_ifs <;> omega

end LiftToMacro

/-! ## §2. Unified 1-Number Weight (`eWeight`/`cWeight`) & Session-Wide `ℓ`-Independent Caps -/

section WeightCore

/-- Combined `(434 * macroExprLen + exprOpW)` weight (zero `bits`, zero `qFree`). -/
@[expose] def eWeight {S : Sig} {O : Ops S} (opM opW : O.Op → ℕ)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) : ℕ :=
  434 * macroExprLen opM e + exprOpW opW e

/-- Combined `(434 * macroCompLen + compOpW)` weight (zero `bits`, zero `qFree`). -/
@[expose] def cWeight {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (opM opW : O.Op → ℕ) (sW : I.smp.Samp → ℕ) (qW : I.Tag → ℕ)
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) : ℕ :=
  434 * macroCompLen opM sW qW c + compOpW opW c

/-- `min`-wrapper for hiding intermediate `eWeight` subtrees from `simp`/`omega` blowup. -/
@[expose] def ewHide {S : Sig} {O : Ops S} (opM opW : O.Op → ℕ)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (ub : ℕ) : ℕ :=
  min (eWeight opM opW e) ub

/-- `min`-wrapper for hiding intermediate `cWeight` subtrees from `simp`/`omega` blowup. -/
@[expose] def cwHide {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (opM opW : O.Op → ℕ) (sW : I.smp.Samp → ℕ) (qW : I.Tag → ℕ)
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ub : ℕ) : ℕ :=
  min (cWeight opM opW sW qW c) ub

theorem eWeight_eq_hide {S : Sig} {O : Ops S} {opM opW : O.Op → ℕ}
    {Γ : List (Ty S)} {t : Ty S} {e : Expr O Γ t} {ub : ℕ}
    (h : eWeight opM opW e ≤ ub) : eWeight opM opW e = ewHide opM opW e ub :=
  (Nat.min_eq_left h).symm

theorem cWeight_eq_hide {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {opM opW : O.Op → ℕ} {sW : I.smp.Samp → ℕ} {qW : I.Tag → ℕ}
    {Γ : List (Ty S)} {t : Ty S} {c : Comp O I Γ t} {ub : ℕ}
    (h : cWeight opM opW sW qW c ≤ ub) : cWeight opM opW sW qW c = cwHide opM opW sW qW c ub :=
  (Nat.min_eq_left h).symm

theorem ewHide_def {S : Sig} {O : Ops S} (opM opW : O.Op → ℕ)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (ub : ℕ) :
    ewHide opM opW e ub = min (eWeight opM opW e) ub := rfl

theorem cwHide_def {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (opM opW : O.Op → ℕ) (sW : I.smp.Samp → ℕ) (qW : I.Tag → ℕ)
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ub : ℕ) :
    cwHide opM opW sW qW c ub = min (cWeight opM opW sW qW c) ub := rfl

theorem eWeight_mono {S : Sig} {O : Ops S} {opM₁ opM₂ opW₁ opW₂ : O.Op → ℕ}
    (hM : ∀ o, opM₁ o ≤ opM₂ o) (hW : ∀ o, opW₁ o ≤ opW₂ o)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    eWeight opM₁ opW₁ e ≤ eWeight opM₂ opW₂ e := by
  have h1 := macroExprLen_mono hM e
  have h2 := exprOpW_mono hW e
  dsimp only [eWeight]; omega

theorem cWeight_mono {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {opM₁ opM₂ opW₁ opW₂ : O.Op → ℕ} {sW₁ sW₂ : I.smp.Samp → ℕ} {qW₁ qW₂ : I.Tag → ℕ}
    (hM : ∀ o, opM₁ o ≤ opM₂ o) (hW : ∀ o, opW₁ o ≤ opW₂ o)
    (hs : ∀ s, sW₁ s ≤ sW₂ s) (hq : ∀ g, qW₁ g ≤ qW₂ g)
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    cWeight opM₁ opW₁ sW₁ qW₁ c ≤ cWeight opM₂ opW₂ sW₂ qW₂ c := by
  have h1 := macroCompLen_mono hM hs hq c
  have h2 := compOpW_mono hW c
  dsimp only [cWeight]; omega

@[simp] theorem eWeight_renameM {S : Sig} {O : Ops S} (opM opW : O.Op → ℕ)
    {Γ Δ : List (Ty S)} {t : Ty S} (ρ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (e : Expr O Γ t) :
    eWeight opM opW (Expr.renameM ρ e) = eWeight opM opW e := by
  simp only [eWeight, macroExprLen_renameM, exprOpW_renameM]

@[simp] theorem cWeight_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (opM opW : O.Op → ℕ) (sW : I.smp.Samp → ℕ) (qW : I.Tag → ℕ)
    {Γ Δ : List (Ty S)} {t : Ty S} (ρ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t) :
    cWeight opM opW sW qW (Comp.renameM ρ c) = cWeight opM opW sW qW c := by
  simp only [cWeight, macroCompLen_renameM, compOpW_renameM]

@[simp] theorem macroExprLen_renExpr {S : Sig} {O : Ops S} (opM : O.Op → ℕ) :
    ∀ {Γ₁ Γ₂ : List (Ty S)} {t : Ty S} (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u) (e : Expr O Γ₁ t),
      macroExprLen opM (renExpr f e) = macroExprLen opM e
  | _, _, _, _, .var _ | _, _, _, _, .unit | _, _, _, _, .bool _ | _, _, _, _, .nat _
  | _, _, _, _, .none | _, _, _, _, .nil => rfl
  | _, _, _, f, .op _ a | _, _, _, f, .mulK _ a | _, _, _, f, .divK _ a | _, _, _, f, .modK _ a
  | _, _, _, f, .not a | _, _, _, f, .fst a | _, _, _, f, .snd a | _, _, _, f, .inl a
  | _, _, _, f, .inr a | _, _, _, f, .some a | _, _, _, f, .len a | _, _, _, f, .tconst a => by
      dsimp only [renExpr, macroExprLen]; rw [macroExprLen_renExpr opM f a]
  | _, _, _, f, .add a b | _, _, _, f, .sub a b | _, _, _, f, .lt a b | _, _, _, f, .eqN a b
  | _, _, _, f, .and a b | _, _, _, f, .pair a b | _, _, _, f, .cons a b | _, _, _, f, .take a b
  | _, _, _, f, .appendL _ a b | _, _, _, f, .tget a b => by
      dsimp only [renExpr, macroExprLen]
      rw [macroExprLen_renExpr opM f a, macroExprLen_renExpr opM f b]
  | _, _, _, f, .letE a b | _, _, _, f, .findB _ a b | _, _, _, f, .anyB _ a b
  | _, _, _, f, .mapB _ a b => by
      dsimp only [renExpr, macroExprLen]
      rw [macroExprLen_renExpr opM f a, macroExprLen_renExpr opM _ b]
  | _, _, _, f, .ite a b c | _, _, _, f, .tset a b c => by
      dsimp only [renExpr, macroExprLen]
      rw [macroExprLen_renExpr opM f a, macroExprLen_renExpr opM f b, macroExprLen_renExpr opM f c]
  | _, _, _, f, .caseOpt a b c => by
      dsimp only [renExpr, macroExprLen]
      rw [macroExprLen_renExpr opM f a, macroExprLen_renExpr opM f b, macroExprLen_renExpr opM _ c]
  | _, _, _, f, .caseSum a b c | _, _, _, f, .foldrB _ a b c => by
      dsimp only [renExpr, macroExprLen]
      rw [macroExprLen_renExpr opM f a, macroExprLen_renExpr opM _ b, macroExprLen_renExpr opM _ c]

@[simp] theorem exprOpW_renExpr {S : Sig} {O : Ops S} (opW : O.Op → ℕ) :
    ∀ {Γ₁ Γ₂ : List (Ty S)} {t : Ty S} (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u) (e : Expr O Γ₁ t),
      exprOpW opW (renExpr f e) = exprOpW opW e
  | _, _, _, _, .var _ | _, _, _, _, .unit | _, _, _, _, .bool _ | _, _, _, _, .nat _
  | _, _, _, _, .none | _, _, _, _, .nil => rfl
  | _, _, _, f, .op _ a | _, _, _, f, .mulK _ a | _, _, _, f, .divK _ a | _, _, _, f, .modK _ a
  | _, _, _, f, .not a | _, _, _, f, .fst a | _, _, _, f, .snd a | _, _, _, f, .inl a
  | _, _, _, f, .inr a | _, _, _, f, .some a | _, _, _, f, .len a | _, _, _, f, .tconst a => by
      dsimp only [renExpr, exprOpW]; rw [exprOpW_renExpr opW f a]
  | _, _, _, f, .add a b | _, _, _, f, .sub a b | _, _, _, f, .lt a b | _, _, _, f, .eqN a b
  | _, _, _, f, .and a b | _, _, _, f, .pair a b | _, _, _, f, .cons a b | _, _, _, f, .take a b
  | _, _, _, f, .appendL _ a b | _, _, _, f, .tget a b => by
      dsimp only [renExpr, exprOpW]
      rw [exprOpW_renExpr opW f a, exprOpW_renExpr opW f b]
  | _, _, _, f, .letE a b | _, _, _, f, .findB _ a b | _, _, _, f, .anyB _ a b
  | _, _, _, f, .mapB _ a b => by
      dsimp only [renExpr, exprOpW]
      rw [exprOpW_renExpr opW f a, exprOpW_renExpr opW _ b]
  | _, _, _, f, .ite a b c | _, _, _, f, .tset a b c => by
      dsimp only [renExpr, exprOpW]
      rw [exprOpW_renExpr opW f a, exprOpW_renExpr opW f b, exprOpW_renExpr opW f c]
  | _, _, _, f, .caseOpt a b c => by
      dsimp only [renExpr, exprOpW]
      rw [exprOpW_renExpr opW f a, exprOpW_renExpr opW f b, exprOpW_renExpr opW _ c]
  | _, _, _, f, .caseSum a b c | _, _, _, f, .foldrB _ a b c => by
      dsimp only [renExpr, exprOpW]
      rw [exprOpW_renExpr opW f a, exprOpW_renExpr opW _ b, exprOpW_renExpr opW _ c]

@[simp] theorem macroCompLen_renComp {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (opM : O.Op → ℕ) (sW : I.smp.Samp → ℕ) (qW : I.Tag → ℕ) :
    ∀ {Γ₁ Γ₂ : List (Ty S)} {t : Ty S} (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u) (c : Comp O I Γ₁ t),
      macroCompLen opM sW qW (renComp f c) = macroCompLen opM sW qW c
  | _, _, _, f, .ret e | _, _, _, f, .sample _ e | _, _, _, f, .query _ e => by
      dsimp only [renComp, macroCompLen]; rw [macroExprLen_renExpr]
  | _, _, _, f, .bind c k => by
      dsimp only [renComp, macroCompLen]
      rw [macroCompLen_renComp opM sW qW f c, macroCompLen_renComp opM sW qW _ k]
  | _, _, _, f, .ite b c d => by
      dsimp only [renComp, macroCompLen]
      rw [macroExprLen_renExpr, macroCompLen_renComp opM sW qW f c,
        macroCompLen_renComp opM sW qW f d]
  | _, _, _, f, .caseOpt b c d => by
      dsimp only [renComp, macroCompLen]
      rw [macroExprLen_renExpr, macroCompLen_renComp opM sW qW f c,
        macroCompLen_renComp opM sW qW _ d]
  | _, _, _, f, .caseSum b c d => by
      dsimp only [renComp, macroCompLen]
      rw [macroExprLen_renExpr, macroCompLen_renComp opM sW qW _ c,
        macroCompLen_renComp opM sW qW _ d]
  | _, _, _, f, .iter _ e b | _, _, _, f, .findM _ e b | _, _, _, f, .anyM _ e b
  | _, _, _, f, .mapM _ e b => by
      dsimp only [renComp, macroCompLen]
      rw [macroExprLen_renExpr, macroCompLen_renComp opM sW qW _ b]
  | _, _, _, f, .consumeFirstM _ l p mk => by
      dsimp only [renComp, macroCompLen]
      rw [macroExprLen_renExpr, macroExprLen_renExpr, macroCompLen_renComp opM sW qW _ p]
  | _, _, _, f, .foldM _ l z fn => by
      dsimp only [renComp, macroCompLen]
      rw [macroExprLen_renExpr, macroExprLen_renExpr, macroCompLen_renComp opM sW qW _ fn]

@[simp] theorem compOpW_renComp {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (opW : O.Op → ℕ) :
    ∀ {Γ₁ Γ₂ : List (Ty S)} {t : Ty S} (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u) (c : Comp O I Γ₁ t),
      compOpW opW (renComp f c) = compOpW opW c
  | _, _, _, f, .ret e | _, _, _, f, .sample _ e | _, _, _, f, .query _ e => by
      dsimp only [renComp, compOpW]; rw [exprOpW_renExpr]
  | _, _, _, f, .bind c k => by
      dsimp only [renComp, compOpW]
      rw [compOpW_renComp opW f c, compOpW_renComp opW _ k]
  | _, _, _, f, .ite b c d => by
      dsimp only [renComp, compOpW]
      rw [exprOpW_renExpr, compOpW_renComp opW f c, compOpW_renComp opW f d]
  | _, _, _, f, .caseOpt b c d => by
      dsimp only [renComp, compOpW]
      rw [exprOpW_renExpr, compOpW_renComp opW f c, compOpW_renComp opW _ d]
  | _, _, _, f, .caseSum b c d => by
      dsimp only [renComp, compOpW]
      rw [exprOpW_renExpr, compOpW_renComp opW _ c, compOpW_renComp opW _ d]
  | _, _, _, f, .iter _ e b | _, _, _, f, .findM _ e b | _, _, _, f, .anyM _ e b
  | _, _, _, f, .mapM _ e b => by
      dsimp only [renComp, compOpW]
      rw [exprOpW_renExpr, compOpW_renComp opW _ b]
  | _, _, _, f, .consumeFirstM _ l p mk => by
      dsimp only [renComp, compOpW]
      rw [exprOpW_renExpr, exprOpW_renExpr, compOpW_renComp opW _ p]
  | _, _, _, f, .foldM _ l z fn => by
      dsimp only [renComp, compOpW]
      rw [exprOpW_renExpr, exprOpW_renExpr, compOpW_renComp opW _ fn]

@[simp] theorem eWeight_renExpr {S : Sig} {O : Ops S} (opM opW : O.Op → ℕ)
    {Γ₁ Γ₂ : List (Ty S)} {t : Ty S} (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u) (e : Expr O Γ₁ t) :
    eWeight opM opW (renExpr f e) = eWeight opM opW e := by
  simp only [eWeight, macroExprLen_renExpr, exprOpW_renExpr]

@[simp] theorem cWeight_renComp {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (opM opW : O.Op → ℕ) (sW : I.smp.Samp → ℕ) (qW : I.Tag → ℕ)
    {Γ₁ Γ₂ : List (Ty S)} {t : Ty S} (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u) (c : Comp O I Γ₁ t) :
    cWeight opM opW sW qW (renComp f c) = cWeight opM opW sW qW c := by
  simp only [cWeight, macroCompLen_renComp, compOpW_renComp]

@[simp] theorem eWeight_wk1Expr {S : Sig} {O : Ops S} (opM opW : O.Op → ℕ)
    {a b : Ty S} {Γ : List (Ty S)} (e : Expr O [a] b) :
    eWeight opM opW (wk1Expr (Γ := Γ) e) = eWeight opM opW e :=
  eWeight_renExpr opM opW _ e

@[simp] theorem cWeight_wk1Comp {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (opM opW : O.Op → ℕ) (sW : I.smp.Samp → ℕ) (qW : I.Tag → ℕ)
    {a b : Ty S} {Γ : List (Ty S)} (c : Comp O I [a] b) :
    cWeight opM opW sW qW (wk1Comp (Γ := Γ) c) = cWeight opM opW sW qW c :=
  cWeight_renComp opM opW sW qW _ c

section WeightSimp
variable {S : Sig} {O : Ops S} (opM opW : O.Op → ℕ)

@[simp] theorem eWeight_var {Γ : List (Ty S)} {t : Ty S} (v : Var Γ t) :
    eWeight opM opW (.var v) = 2604 := rfl
@[simp] theorem eWeight_unit {Γ : List (Ty S)} : eWeight opM opW (.unit : Expr O Γ .unit) = 1736 := rfl
@[simp] theorem eWeight_bool {Γ : List (Ty S)} (b : Bool) : eWeight opM opW (.bool b : Expr O Γ .bool) = 1736 := rfl
@[simp] theorem eWeight_nat {Γ : List (Ty S)} (n : ℕ) : eWeight opM opW (.nat n : Expr O Γ .nat) = 1736 := rfl
@[simp] theorem eWeight_none {Γ : List (Ty S)} {t : Ty S} : eWeight opM opW (.none : Expr O Γ (.opt t)) = 1736 := rfl
@[simp] theorem eWeight_nil {Γ : List (Ty S)} {t : Ty S} : eWeight opM opW (.nil : Expr O Γ (.list t)) = 4774 := rfl
@[simp] theorem eWeight_op {Γ : List (Ty S)} (o : O.Op) (a : Expr O Γ (O.dom o)) :
    eWeight opM opW (.op o a) = eWeight opM opW a + (434 * opM o + opW o) := by
  dsimp only [eWeight, macroExprLen, exprOpW]; omega
@[simp] theorem eWeight_add {Γ : List (Ty S)} (a b : Expr O Γ .nat) :
    eWeight opM opW (.add a b) = eWeight opM opW a + eWeight opM opW b + 14756 := by
  dsimp only [eWeight, macroExprLen, exprOpW]; omega
@[simp] theorem eWeight_sub {Γ : List (Ty S)} (a b : Expr O Γ .nat) :
    eWeight opM opW (.sub a b) = eWeight opM opW a + eWeight opM opW b + 14756 := by
  dsimp only [eWeight, macroExprLen, exprOpW]; omega
@[simp] theorem eWeight_and {Γ : List (Ty S)} (a b : Expr O Γ .bool) :
    eWeight opM opW (.and a b) = eWeight opM opW a + eWeight opM opW b + 14756 := by
  dsimp only [eWeight, macroExprLen, exprOpW]; omega
@[simp] theorem eWeight_mulK {Γ : List (Ty S)} (k : ℕ) (a : Expr O Γ .nat) :
    eWeight opM opW (.mulK k a) = eWeight opM opW a + 8680 := by
  dsimp only [eWeight, macroExprLen, exprOpW]; omega
@[simp] theorem eWeight_divK {Γ : List (Ty S)} (k : ℕ) (a : Expr O Γ .nat) :
    eWeight opM opW (.divK k a) = eWeight opM opW a + 8680 := by
  dsimp only [eWeight, macroExprLen, exprOpW]; omega
@[simp] theorem eWeight_modK {Γ : List (Ty S)} (k : ℕ) (a : Expr O Γ .nat) :
    eWeight opM opW (.modK k a) = eWeight opM opW a + 8680 := by
  dsimp only [eWeight, macroExprLen, exprOpW]; omega
@[simp] theorem eWeight_not {Γ : List (Ty S)} (a : Expr O Γ .bool) :
    eWeight opM opW (.not a) = eWeight opM opW a + 8680 := by
  dsimp only [eWeight, macroExprLen, exprOpW]; omega
@[simp] theorem eWeight_lt {Γ : List (Ty S)} (a b : Expr O Γ .nat) :
    eWeight opM opW (.lt a b) = eWeight opM opW a + eWeight opM opW b + 15190 := by
  dsimp only [eWeight, macroExprLen, exprOpW]; omega
@[simp] theorem eWeight_eqN {Γ : List (Ty S)} (a b : Expr O Γ .nat) :
    eWeight opM opW (.eqN a b) = eWeight opM opW a + eWeight opM opW b + 16926 := by
  dsimp only [eWeight, macroExprLen, exprOpW]; omega
@[simp] theorem eWeight_ite {Γ : List (Ty S)} {t : Ty S} (c : Expr O Γ .bool) (a b : Expr O Γ t) :
    eWeight opM opW (.ite c a b) = eWeight opM opW c + eWeight opM opW a + eWeight opM opW b + 7812 := by
  dsimp only [eWeight, macroExprLen, exprOpW]; omega
@[simp] theorem eWeight_pair {Γ : List (Ty S)} {t u : Ty S} (a : Expr O Γ t) (b : Expr O Γ u) :
    eWeight opM opW (.pair a b) = eWeight opM opW a + eWeight opM opW b + 18228 := by
  dsimp only [eWeight, macroExprLen, exprOpW]; omega
@[simp] theorem eWeight_fst {Γ : List (Ty S)} {t u : Ty S} (a : Expr O Γ (.prod t u)) :
    eWeight opM opW (.fst a) = eWeight opM opW a + 9114 := by
  dsimp only [eWeight, macroExprLen, exprOpW]; omega
@[simp] theorem eWeight_snd {Γ : List (Ty S)} {t u : Ty S} (a : Expr O Γ (.prod t u)) :
    eWeight opM opW (.snd a) = eWeight opM opW a + 9114 := by
  dsimp only [eWeight, macroExprLen, exprOpW]; omega
@[simp] theorem eWeight_inl {Γ : List (Ty S)} {t u : Ty S} (a : Expr O Γ t) :
    eWeight opM opW (.inl a : Expr O Γ (.sum t u)) = eWeight opM opW a + 12152 := by
  dsimp only [eWeight, macroExprLen, exprOpW]; omega
@[simp] theorem eWeight_inr {Γ : List (Ty S)} {t u : Ty S} (a : Expr O Γ u) :
    eWeight opM opW (.inr a : Expr O Γ (.sum t u)) = eWeight opM opW a + 12152 := by
  dsimp only [eWeight, macroExprLen, exprOpW]; omega
@[simp] theorem eWeight_some {Γ : List (Ty S)} {t : Ty S} (a : Expr O Γ t) :
    eWeight opM opW (.some a) = eWeight opM opW a + 12152 := by
  dsimp only [eWeight, macroExprLen, exprOpW]; omega
@[simp] theorem eWeight_caseOpt {Γ : List (Ty S)} {t u : Ty S}
    (e : Expr O Γ (.opt t)) (n : Expr O Γ u) (s : Expr O (t :: Γ) u) :
    eWeight opM opW (.caseOpt e n s) =
      eWeight opM opW e + eWeight opM opW n + eWeight opM opW s + 14322 := by
  dsimp only [eWeight, macroExprLen, exprOpW]; omega
@[simp] theorem eWeight_caseSum {Γ : List (Ty S)} {t₁ t₂ u : Ty S}
    (e : Expr O Γ (.sum t₁ t₂)) (l : Expr O (t₁ :: Γ) u) (r : Expr O (t₂ :: Γ) u) :
    eWeight opM opW (.caseSum e l r) =
      eWeight opM opW e + eWeight opM opW l + eWeight opM opW r + 22134 := by
  dsimp only [eWeight, macroExprLen, exprOpW]; omega
@[simp] theorem eWeight_letE {Γ : List (Ty S)} {t u : Ty S} (x : Expr O Γ t) (b : Expr O (t :: Γ) u) :
    eWeight opM opW (.letE x b) = eWeight opM opW x + eWeight opM opW b + 2604 := by
  dsimp only [eWeight, macroExprLen, exprOpW]; omega
@[simp] theorem eWeight_cons {Γ : List (Ty S)} {t : Ty S} (x : Expr O Γ t) (l : Expr O Γ (.list t)) :
    eWeight opM opW (.cons x l) = eWeight opM opW x + eWeight opM opW l + 22568 := by
  dsimp only [eWeight, macroExprLen, exprOpW]; omega
@[simp] theorem eWeight_len {Γ : List (Ty S)} {t : Ty S} (l : Expr O Γ (.list t)) :
    eWeight opM opW (.len l) = eWeight opM opW l + 7378 := by
  dsimp only [eWeight, macroExprLen, exprOpW]; omega
@[simp] theorem eWeight_take {Γ : List (Ty S)} {t : Ty S} (n : Expr O Γ .nat) (l : Expr O Γ (.list t)) :
    eWeight opM opW (.take n l) = eWeight opM opW n + eWeight opM opW l + 18662 := by
  dsimp only [eWeight, macroExprLen, exprOpW]; omega
@[simp] theorem eWeight_appendL {Γ : List (Ty S)} {t : Ty S} (K : ℕ) (a b : Expr O Γ (.list t)) :
    eWeight opM opW (.appendL K a b) = eWeight opM opW a + eWeight opM opW b + 26474 := by
  dsimp only [eWeight, macroExprLen, exprOpW]; omega
@[simp] theorem eWeight_findB {Γ : List (Ty S)} {t : Ty S} (K : ℕ) (l : Expr O Γ (.list t)) (p : Expr O (t :: Γ) .bool) :
    eWeight opM opW (.findB K l p) = eWeight opM opW l + eWeight opM opW p + 25606 := by
  dsimp only [eWeight, macroExprLen, exprOpW]; omega
@[simp] theorem eWeight_anyB {Γ : List (Ty S)} {t : Ty S} (K : ℕ) (l : Expr O Γ (.list t)) (p : Expr O (t :: Γ) .bool) :
    eWeight opM opW (.anyB K l p) = eWeight opM opW l + eWeight opM opW p + 25606 := by
  dsimp only [eWeight, macroExprLen, exprOpW]; omega
@[simp] theorem eWeight_mapB {Γ : List (Ty S)} {t u : Ty S} (K : ℕ) (l : Expr O Γ (.list t)) (f : Expr O (t :: Γ) u) :
    eWeight opM opW (.mapB K l f) = eWeight opM opW l + eWeight opM opW f + 27776 := by
  dsimp only [eWeight, macroExprLen, exprOpW]; omega
@[simp] theorem eWeight_foldrB {Γ : List (Ty S)} {t u : Ty S} (K : ℕ)
    (l : Expr O Γ (.list t)) (z : Expr O Γ u) (f : Expr O (t :: u :: Γ) u) :
    eWeight opM opW (.foldrB K l z f) =
      eWeight opM opW l + eWeight opM opW z + eWeight opM opW f + 78554 := by
  dsimp only [eWeight, macroExprLen, exprOpW]; omega
@[simp] theorem eWeight_tconst {Γ : List (Ty S)} {t : Ty S} (a : Expr O Γ t) :
    eWeight opM opW (.tconst a) = eWeight opM opW a + 10850 := by
  dsimp only [eWeight, macroExprLen, exprOpW]; omega
@[simp] theorem eWeight_tget {Γ : List (Ty S)} {t : Ty S} (m : Expr O Γ (.tbl t)) (i : Expr O Γ .nat) :
    eWeight opM opW (.tget m i) = eWeight opM opW m + eWeight opM opW i + 21700 := by
  dsimp only [eWeight, macroExprLen, exprOpW]; omega
@[simp] theorem eWeight_tset {Γ : List (Ty S)} {t : Ty S}
    (m : Expr O Γ (.tbl t)) (i : Expr O Γ .nat) (a : Expr O Γ t) :
    eWeight opM opW (.tset m i a) =
      eWeight opM opW m + eWeight opM opW i + eWeight opM opW a + 38192 := by
  dsimp only [eWeight, macroExprLen, exprOpW]; omega

variable {ι : Type} {T : OracleSpec ι} {I : Iface S T} (sW : I.smp.Samp → ℕ) (qW : I.Tag → ℕ)

@[simp] theorem cWeight_ret {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    cWeight opM opW sW qW (.ret e) = eWeight opM opW e := rfl
@[simp] theorem cWeight_bind {Γ : List (Ty S)} {t u : Ty S} (c : Comp O I Γ t) (k : Comp O I (t :: Γ) u) :
    cWeight opM opW sW qW (.bind c k) =
      cWeight opM opW sW qW c + cWeight opM opW sW qW k + 2604 := by
  dsimp only [cWeight, macroCompLen, compOpW]; omega
@[simp] theorem cWeight_ite {Γ : List (Ty S)} {t : Ty S} (b : Expr O Γ .bool) (c d : Comp O I Γ t) :
    cWeight opM opW sW qW (.ite b c d) =
      eWeight opM opW b + cWeight opM opW sW qW c + cWeight opM opW sW qW d + 7812 := by
  dsimp only [cWeight, eWeight, macroCompLen, compOpW]; omega
@[simp] theorem cWeight_caseOpt {Γ : List (Ty S)} {t u : Ty S}
    (e : Expr O Γ (.opt t)) (n : Comp O I Γ u) (s : Comp O I (t :: Γ) u) :
    cWeight opM opW sW qW (.caseOpt e n s) =
      eWeight opM opW e + cWeight opM opW sW qW n + cWeight opM opW sW qW s + 14322 := by
  dsimp only [cWeight, eWeight, macroCompLen, compOpW]; omega
@[simp] theorem cWeight_caseSum {Γ : List (Ty S)} {t₁ t₂ u : Ty S}
    (e : Expr O Γ (.sum t₁ t₂)) (l : Comp O I (t₁ :: Γ) u) (r : Comp O I (t₂ :: Γ) u) :
    cWeight opM opW sW qW (.caseSum e l r) =
      eWeight opM opW e + cWeight opM opW sW qW l + cWeight opM opW sW qW r + 22134 := by
  dsimp only [cWeight, eWeight, macroCompLen, compOpW]; omega
@[simp] theorem cWeight_sample {Γ : List (Ty S)} (s : I.smp.Samp) (e : Expr O Γ (I.smp.sDom s)) :
    cWeight opM opW sW qW (.sample s e) = eWeight opM opW e + 434 * sW s := by
  dsimp only [cWeight, eWeight, macroCompLen, compOpW]; omega
@[simp] theorem cWeight_query {Γ : List (Ty S)} (g : I.Tag) (e : Expr O Γ (I.dom g)) :
    cWeight opM opW sW qW (.query g e) = eWeight opM opW e + 434 * qW g := by
  dsimp only [cWeight, eWeight, macroCompLen, compOpW]; omega
@[simp] theorem cWeight_iter {Γ : List (Ty S)} {t : Ty S} (n : ℕ) (e : Expr O Γ t) (b : Comp O I (t :: Γ) t) :
    cWeight opM opW sW qW (.iter n e b) =
      eWeight opM opW e + cWeight opM opW sW qW b + 17360 := by
  dsimp only [cWeight, eWeight, macroCompLen, compOpW]; omega
@[simp] theorem cWeight_findM {Γ : List (Ty S)} {t : Ty S} (K : ℕ)
    (l : Expr O Γ (.list t)) (p : Comp O I (t :: Γ) .bool) :
    cWeight opM opW sW qW (.findM K l p) =
      eWeight opM opW l + cWeight opM opW sW qW p + 25606 := by
  dsimp only [cWeight, eWeight, macroCompLen, compOpW]; omega
@[simp] theorem cWeight_anyM {Γ : List (Ty S)} {t : Ty S} (K : ℕ)
    (l : Expr O Γ (.list t)) (p : Comp O I (t :: Γ) .bool) :
    cWeight opM opW sW qW (.anyM K l p) =
      eWeight opM opW l + cWeight opM opW sW qW p + 25606 := by
  dsimp only [cWeight, eWeight, macroCompLen, compOpW]; omega
@[simp] theorem cWeight_mapM {Γ : List (Ty S)} {t u : Ty S} (K : ℕ)
    (l : Expr O Γ (.list t)) (f : Comp O I (t :: Γ) u) :
    cWeight opM opW sW qW (.mapM K l f) =
      eWeight opM opW l + cWeight opM opW sW qW f + 27776 := by
  dsimp only [cWeight, eWeight, macroCompLen, compOpW]; omega
@[simp] theorem cWeight_consumeFirstM {Γ : List (Ty S)} {t : Ty S} (K : ℕ)
    (l : Expr O Γ (.list t)) (p : Comp O I (t :: Γ) .bool) (mk : Expr O (t :: Γ) t) :
    cWeight opM opW sW qW (.consumeFirstM K l p mk) =
      eWeight opM opW l + cWeight opM opW sW qW p + eWeight opM opW mk + 176204 := by
  dsimp only [cWeight, eWeight, macroCompLen, compOpW]; omega
@[simp] theorem cWeight_foldM {Γ : List (Ty S)} {t u : Ty S} (K : ℕ)
    (l : Expr O Γ (.list t)) (z : Expr O Γ u) (f : Comp O I (t :: u :: Γ) u) :
    cWeight opM opW sW qW (.foldM K l z f) =
      eWeight opM opW l + eWeight opM opW z + cWeight opM opW sW qW f + 30814 := by
  dsimp only [cWeight, eWeight, macroCompLen, compOpW]; omega

end WeightSimp

/-- Pure-op macro length cap covering both regular pure ops (`pureOpLenTight o + 12`) and
`elimDyn` of `.lIds66` via `instDyn`'s `.bytesLit 66 _` (`348 = 336 + 12`). -/
@[expose] def pureOpMacroLDyn : AtomicPureOp → ℕ
  | .bytesLit _ _ => 348
  | o => pureOpLenTight o + 12

/-- Session-wide `ℓ`-independent per-operator macro length cap (works for both `sessOpLenTight`
and `hop2OpLenTight`, and covers `elimDyn`→`instDyn` at `1×`). -/
@[expose] def sessOpMacroLDyn {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op → ℕ
  | .inl (.inl (.inl (.inl p))) => pureOpMacroLDyn p
  | .inr .spqrChainFromVn => 1674
  | .inr .spqrChainAddEpoch => 2874
  | _ => 1124

/-- `ℓ`-independent upper bound on `pureOpWTight ℓ` for all `ℓ < 10 ^ 6` (with `21100` on
byte literals so `elimDyn` of `.lIds66` → `bytesCat 33 33 + 2 * idKeySerialize` fits at `1×`). -/
@[expose] def pureOpWCap : AtomicPureOp → ℕ
  | .bytesLit _ _ => 21100
  | o => pureOpWTight 999999 o

/-- `ℓ`-independent upper bound on `sessOpWTight ℓ` for all `ℓ < 10 ^ 6`. -/
@[expose] def sessOpWCap {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op → ℕ
  | .inl (.inl (.inl (.inl p))) => pureOpWCap p
  | _ => 0

/-- Per-sampler macro length cap on `atomicSamplers ℓ Pt` (`1112` on `.base .pt`, `87` on coins). -/
@[expose] def sessSampM {ℓ : ℕ} {Pt : Type} [SampleableType Pt] :
    (atomicSamplers ℓ Pt).Samp → ℕ
  | .base .pt => 1112
  | _ => 87

/-- Shorthand `eWeight` for `atomicSessionOps`. -/
@[expose, reducible] def sessEW {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t) : ℕ :=
  eWeight sessOpMacroLDyn sessOpWCap e

/-- Shorthand `cWeight` for `atomicSessionOps`. -/
@[expose, reducible] def sessCW {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (sW : I.smp.Samp → ℕ) (qW : I.Tag → ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) I Γ t) : ℕ :=
  cWeight sessOpMacroLDyn sessOpWCap sW qW c

theorem pureOpLenTight_add12_le_dyn (p : AtomicPureOp) :
    pureOpLenTight p + 12 ≤ pureOpMacroLDyn p := by
  cases p with
  | bytesLit w v =>
    dsimp only [pureOpLenTight, pureOpMacroLDyn,
      Computational.Proofs.WordRAM.Session.TightAdviceCore.isCompMFTbl0Op]
    simp only [Bool.false_eq_true, ↓reduceIte]
    omega
  | _ => exact le_rfl

theorem pureOpWTight_le_cap {ℓ : ℕ} (hℓ : ℓ < 10 ^ 6) (p : AtomicPureOp) :
    pureOpWTight ℓ p ≤ pureOpWCap p := by
  cases p <;> (dsimp only [pureOpWCap, pureOpWTight, AtomicPureOp.cost]; omega)

theorem sessOpWTight_le_cap {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hℓ : ℓ < 10 ^ 6) (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op) :
    sessOpWTight ℓ o ≤ sessOpWCap o := by
  rcases o with ((((p | _) | _) | _) | _)
  · exact pureOpWTight_le_cap hℓ p
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl

theorem liftOpMacroL_sessBase_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (qChal : I.Tag → ℕ)
    (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op) :
    liftOpMacroL (sessTblL ℓ Pt W C K Dh encPt encT decT lam) sessOpLenTight
        (fun g => sessBaseTagLen qChal (.inl g)) o ≤
      sessOpMacroLDyn o := by
  rcases o with ((((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o)
  · exact pureOpLenTight_add12_le_dyn p
  · exact le_rfl
  · cases o <;> exact le_rfl
  · cases o <;> exact le_rfl
  · exact le_rfl
  · cases o <;> exact le_rfl
  · cases o <;> exact le_rfl

theorem liftOpMacroL_sessPt_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hop2 : Bool) (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op) :
    liftOpMacroL
        (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
        (if hop2 then hop2OpLenTight else sessOpLenTight)
        (fun g => sessPtTagLen (.inl g)) o ≤
      sessOpMacroLDyn o := by
  rcases o with ((((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o)
  · cases hop2 <;> exact pureOpLenTight_add12_le_dyn p
  · exact le_rfl
  · cases o <;> exact le_rfl
  · cases o <;> exact le_rfl
  · exact le_rfl
  · cases o <;> exact le_rfl
  · cases o <;> exact le_rfl

theorem liftOpMacroL_sessCoin_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hop2 : Bool) (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op) :
    liftOpMacroL
        (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.sessTblC ℓ Pt
          C K Dh encPt encT decT lam)
        (if hop2 then hop2OpLenTight else sessOpLenTight)
        (fun g => sessCoinTagLen (.inl g)) o ≤
      sessOpMacroLDyn o := by
  rcases o with ((((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o)
  · cases hop2 <;> exact pureOpLenTight_add12_le_dyn p
  · exact le_rfl
  · cases o <;> exact le_rfl
  · cases o <;> exact le_rfl
  · exact le_rfl
  · cases o <;> exact le_rfl
  · cases o <;> exact le_rfl

theorem liftSampMacroL_ptStbl_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (qChal : I.Tag → ℕ)
    (s : (withAtomicSmp I).smp.Samp) :
    liftSampMacroL (ptStbl ℓ Pt W I) 75
        (fun s' => sessBaseTagLen (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) qChal (.inr (.inl s'))) s ≤
      sessSampM s := by
  rcases s with _ | _ | (_ | _ | _ | _) <;> exact le_rfl

theorem liftSampMacroL_ptStblPt_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (s : (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.withAtomicSmp
      (extractPtPrfBaseIface ℓ Pt)).smp.Samp) :
    liftSampMacroL
        (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.ptStbl ℓ Pt (PtPrfG Pt)
          (extractPtPrfBaseIface ℓ Pt)) 75
        (fun s' => sessPtTagLen (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) (.inr (.inl s'))) s ≤
      sessSampM s := by
  rcases s with _ | _ | (_ | _ | _ | _) <;> exact le_rfl

theorem liftSampMacroL_ptStblCoin_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (s : (coinOnlyIface ℓ Pt).smp.Samp) :
    liftSampMacroL
        (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.ptStblC ℓ Pt) 75
        (fun s' => sessCoinTagLen (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) (.inr (.inl s'))) s ≤
      sessSampM s := by
  rcases s with _ | _ | (_ | _ | _ | _) <;> exact le_rfl

end WeightCore

/-! ## §3. Exact `1×` `elimDyn` → `instDyn` Weight Transfer on `atomicSessionOps` -/

section ElimDynInstTransfer

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "PL" => pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam

omit [SampleableType Pt] in
theorem liftExprLen_elimDynExpr_le_macro_instDyn {ι' : Type} {T' : OracleSpec ι'}
    (pe : TEmbed (sessPrimSpec ℓ Pt) T')
    (qL_op : {o : (AOps).Op // (sessTbl ℓ Pt pe C K Dh encPt encT decT lam o).isSome = true} → ℕ)
    (hqOp : ∀ o, liftOpMacroL (sessTbl ℓ Pt pe C K Dh encPt encT decT lam) sessOpLenTight qL_op o ≤
      sessOpMacroLDyn o)
    (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr (dynExtOps AOps) Γ t),
      liftExprLen (sessTbl ℓ Pt pe C K Dh encPt encT decT lam) sessOpLenTight qL_op
          (elimDynExpr PL e) ≤
        macroExprLen sessOpMacroLDyn (instDynExpr PL idA idB e)
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => le_rfl
  | _, _, .op (Sum.inl o) a => by
      have iha := liftExprLen_elimDynExpr_le_macro_instDyn pe qL_op hqOp idA idB a
      have hop := hqOp o
      have h1 := liftExprLen_le_macroExprLen (sessTbl ℓ Pt pe C K Dh encPt encT decT lam)
        sessOpLenTight qL_op (.op o (elimDynExpr PL a))
      dsimp only [elimDynExpr, instDynExpr, macroExprLen] at h1 ⊢
      cases hq : qFree (sessTbl ℓ Pt pe C K Dh encPt encT decT lam) (.op o (elimDynExpr PL a)) with
      | true =>
        rw [liftExprLen_of_qFree _ _ _ _ hq]
        have h2 := tightExprLen_le_macroExprLen_of_qFree (sessTbl ℓ Pt pe C K Dh encPt encT decT lam)
          sessOpLenTight qL_op (.op o (elimDynExpr PL a)) hq
        have hnot : (sessTbl ℓ Pt pe C K Dh encPt encT decT lam o).isSome = false := by
          dsimp only [qFree] at hq
          cases h : sessTbl ℓ Pt pe C K Dh encPt encT decT lam o <;> simp_all
        have hqa : qFree (sessTbl ℓ Pt pe C K Dh encPt encT decT lam) (elimDynExpr PL a) = true := by
          dsimp only [qFree] at hq
          cases h : sessTbl ℓ Pt pe C K Dh encPt encT decT lam o <;> simp_all
        rw [liftExprLen_of_qFree _ _ _ _ hqa] at iha
        dsimp only [tightExprLen, liftOpMacroL] at h2 hop ⊢
        simp only [hnot, Bool.false_eq_true, ↓reduceDIte] at hop
        omega
      | false =>
        dsimp only [liftExprLen]
        simp only [hq, Bool.false_eq_true, ↓reduceIte]
        dsimp only [liftOpMacroL] at hop
        by_cases h : (sessTbl ℓ Pt pe C K Dh encPt encT decT lam o).isSome = true
        · simp only [h, ↓reduceDIte] at hop ⊢; omega
        · have hf : (sessTbl ℓ Pt pe C K Dh encPt encT decT lam o).isSome = false :=
            Bool.eq_false_iff.mpr h
          simp only [hf, Bool.false_eq_true, ↓reduceDIte] at hop ⊢; omega
  | Γ, _, .op (Sum.inr (.idKey isB)) a => by
      have iha := liftExprLen_elimDynExpr_le_macro_instDyn pe qL_op hqOp idA idB a
      dsimp only [elimDynExpr, instDynExpr]
      refine le_trans (le_of_eq (Computational.Proofs.WordRAM.Session.TightAdviceMacro.liftExprLen_letE _ _ _ _ _)) ?_
      refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right iha _) 6) ?_
      rw [Nat.add_assoc]
      cases isB <;>
        (dsimp only [pureOpLiftSession, macroExprLen]
         rw [Nat.add_assoc]
         exact Nat.add_le_add_left (Nat.le_of_ble_eq_true rfl) _)
  | Γ, _, .op (Sum.inr (.lIds66 odd)) a => by
      have iha := liftExprLen_elimDynExpr_le_macro_instDyn pe qL_op hqOp idA idB a
      dsimp only [elimDynExpr, instDynExpr]
      refine le_trans (le_of_eq (Computational.Proofs.WordRAM.Session.TightAdviceMacro.liftExprLen_letE _ _ _ _ _)) ?_
      refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right iha _) 6) ?_
      rw [Nat.add_assoc]
      cases odd <;>
        (dsimp only [pureOpLiftSession, macroExprLen]
         exact Nat.add_le_add_left (Nat.le_of_ble_eq_true rfl) _)
  | _, _, .mulK k a => by
      have iha := liftExprLen_elimDynExpr_le_macro_instDyn pe qL_op hqOp idA idB a
      dsimp only [elimDynExpr, instDynExpr]
      cases hq : qFree (sessTbl ℓ Pt pe C K Dh encPt encT decT lam) (.mulK k (elimDynExpr PL a)) with
      | true =>
        rw [liftExprLen_of_qFree _ _ _ _ hq]
        have hqa : qFree (sessTbl ℓ Pt pe C K Dh encPt encT decT lam) (elimDynExpr PL a) = true := hq
        rw [liftExprLen_of_qFree _ _ _ _ hqa] at iha
        dsimp only [tightExprLen, macroExprLen]; omega
      | false =>
        dsimp only [liftExprLen, macroExprLen]
        simp only [hq, Bool.false_eq_true, ↓reduceIte]; omega
  | _, _, .divK k a => by
      have iha := liftExprLen_elimDynExpr_le_macro_instDyn pe qL_op hqOp idA idB a
      dsimp only [elimDynExpr, instDynExpr]
      cases hq : qFree (sessTbl ℓ Pt pe C K Dh encPt encT decT lam) (.divK k (elimDynExpr PL a)) with
      | true =>
        rw [liftExprLen_of_qFree _ _ _ _ hq]
        have hqa : qFree (sessTbl ℓ Pt pe C K Dh encPt encT decT lam) (elimDynExpr PL a) = true := hq
        rw [liftExprLen_of_qFree _ _ _ _ hqa] at iha
        dsimp only [tightExprLen, macroExprLen]; omega
      | false =>
        dsimp only [liftExprLen, macroExprLen]
        simp only [hq, Bool.false_eq_true, ↓reduceIte]; omega
  | _, _, .modK k a => by
      have iha := liftExprLen_elimDynExpr_le_macro_instDyn pe qL_op hqOp idA idB a
      dsimp only [elimDynExpr, instDynExpr]
      cases hq : qFree (sessTbl ℓ Pt pe C K Dh encPt encT decT lam) (.modK k (elimDynExpr PL a)) with
      | true =>
        rw [liftExprLen_of_qFree _ _ _ _ hq]
        have hqa : qFree (sessTbl ℓ Pt pe C K Dh encPt encT decT lam) (elimDynExpr PL a) = true := hq
        rw [liftExprLen_of_qFree _ _ _ _ hqa] at iha
        dsimp only [tightExprLen, macroExprLen]; omega
      | false =>
        dsimp only [liftExprLen, macroExprLen]
        simp only [hq, Bool.false_eq_true, ↓reduceIte]; omega
  | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a
  | _, _, .len a | _, _, .tconst a => by
      have iha := liftExprLen_elimDynExpr_le_macro_instDyn pe qL_op hqOp idA idB a
      cases hq : qFree (sessTbl ℓ Pt pe C K Dh encPt encT decT lam) (elimDynExpr PL _) with
      | true =>
        rw [liftExprLen_of_qFree _ _ _ _ hq]
        have hqa : qFree (sessTbl ℓ Pt pe C K Dh encPt encT decT lam) (elimDynExpr PL a) = true := hq
        rw [liftExprLen_of_qFree _ _ _ _ hqa] at iha
        dsimp only [elimDynExpr, instDynExpr, tightExprLen, macroExprLen]; omega
      | false =>
        dsimp only [elimDynExpr, instDynExpr, liftExprLen, macroExprLen] at hq ⊢
        simp only [hq, Bool.false_eq_true, ↓reduceIte]; omega
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => by
      have iha := liftExprLen_elimDynExpr_le_macro_instDyn pe qL_op hqOp idA idB a
      have ihb := liftExprLen_elimDynExpr_le_macro_instDyn pe qL_op hqOp idA idB b
      cases hq : qFree (sessTbl ℓ Pt pe C K Dh encPt encT decT lam) (elimDynExpr PL _) with
      | true =>
        rw [liftExprLen_of_qFree _ _ _ _ hq]
        obtain ⟨hqa, hqb⟩ := Bool.and_eq_true_iff.mp hq
        rw [liftExprLen_of_qFree _ _ _ _ hqa] at iha
        rw [liftExprLen_of_qFree _ _ _ _ hqb] at ihb
        dsimp only [elimDynExpr, instDynExpr, tightExprLen, macroExprLen]; omega
      | false =>
        dsimp only [elimDynExpr, instDynExpr, liftExprLen, macroExprLen] at hq ⊢
        simp only [hq, Bool.false_eq_true, ↓reduceIte]; omega
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => by
      have iha := liftExprLen_elimDynExpr_le_macro_instDyn pe qL_op hqOp idA idB a
      have ihb := liftExprLen_elimDynExpr_le_macro_instDyn pe qL_op hqOp idA idB b
      have ihc := liftExprLen_elimDynExpr_le_macro_instDyn pe qL_op hqOp idA idB c
      cases hq : qFree (sessTbl ℓ Pt pe C K Dh encPt encT decT lam) (elimDynExpr PL _) with
      | true =>
        rw [liftExprLen_of_qFree _ _ _ _ hq]
        obtain ⟨hqab, hqc⟩ := Bool.and_eq_true_iff.mp hq
        obtain ⟨hqa, hqb⟩ := Bool.and_eq_true_iff.mp hqab
        rw [liftExprLen_of_qFree _ _ _ _ hqa] at iha
        rw [liftExprLen_of_qFree _ _ _ _ hqb] at ihb
        rw [liftExprLen_of_qFree _ _ _ _ hqc] at ihc
        dsimp only [elimDynExpr, instDynExpr, tightExprLen, macroExprLen]; omega
      | false =>
        dsimp only [elimDynExpr, instDynExpr, liftExprLen, macroExprLen] at hq ⊢
        simp only [hq, Bool.false_eq_true, ↓reduceIte]; omega

omit [SampleableType Pt] in
theorem liftCompLen_elimDynComp_le_macro_instDyn {ι ι' : Type} {T : OracleSpec ι}
    {T' : OracleSpec ι'} (I : Iface (atomicSig ℓ Pt) T) (E : TEmbed T T')
    (pe : TEmbed (sessPrimSpec ℓ Pt) T')
    (stbl : SampQTbl I T') (sL : ℕ)
    (qL : (withOpQ I E (sessTbl ℓ Pt pe C K Dh encPt encT decT lam) stbl).Tag → ℕ)
    (sW : I.smp.Samp → ℕ) (qW : I.Tag → ℕ)
    (hqOp : ∀ o, liftOpMacroL (sessTbl ℓ Pt pe C K Dh encPt encT decT lam) sessOpLenTight
        (fun g => qL (.inl g)) o ≤ sessOpMacroLDyn o)
    (hsW : ∀ s, liftSampMacroL stbl sL (fun s' => qL (.inr (.inl s'))) s ≤ sW s)
    (hqW : ∀ g, liftQueryMacroL (fun g' => qL (.inr (.inr g'))) g ≤ qW g)
    (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (dynExtOps AOps) I Γ t),
      liftCompLen I E (sessTbl ℓ Pt pe C K Dh encPt encT decT lam) stbl sessOpLenTight sL qL
          (elimDynComp PL c) ≤
        macroCompLen sessOpMacroLDyn sW qW (instDynComp PL idA idB c)
  | _, _, .ret e => liftExprLen_elimDynExpr_le_macro_instDyn pe _ hqOp idA idB e
  | _, _, .bind c k => by
      have hc := liftCompLen_elimDynComp_le_macro_instDyn I E pe stbl sL qL sW qW hqOp hsW hqW idA idB c
      have hk := liftCompLen_elimDynComp_le_macro_instDyn I E pe stbl sL qL sW qW hqOp hsW hqW idA idB k
      dsimp only [elimDynComp, instDynComp, liftCompLen, macroCompLen]; omega
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      have hb := liftExprLen_elimDynExpr_le_macro_instDyn pe _ hqOp idA idB b
      have hc := liftCompLen_elimDynComp_le_macro_instDyn I E pe stbl sL qL sW qW hqOp hsW hqW idA idB c
      have hd := liftCompLen_elimDynComp_le_macro_instDyn I E pe stbl sL qL sW qW hqOp hsW hqW idA idB d
      dsimp only [elimDynComp, instDynComp, liftCompLen, macroCompLen]; split_ifs <;> omega
  | _, _, .sample s e => by
      have he := liftExprLen_elimDynExpr_le_macro_instDyn pe _ hqOp idA idB e
      have hs := hsW s
      dsimp only [elimDynComp, instDynComp, liftCompLen, macroCompLen, liftSampMacroL] at hs ⊢
      by_cases h : (stbl s).isSome = true
      · simp only [h, ↓reduceDIte] at hs ⊢; split_ifs <;> omega
      · have hf : (stbl s).isSome = false := Bool.eq_false_iff.mpr h
        simp only [hf, Bool.false_eq_true, ↓reduceDIte] at hs ⊢; split_ifs <;> omega
  | _, _, .query g e => by
      have he := liftExprLen_elimDynExpr_le_macro_instDyn pe _ hqOp idA idB e
      have hg := hqW g
      dsimp only [elimDynComp, instDynComp, liftCompLen, macroCompLen, liftQueryMacroL] at hg ⊢
      split_ifs <;> omega
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      have he := liftExprLen_elimDynExpr_le_macro_instDyn pe _ hqOp idA idB e
      have hb := liftCompLen_elimDynComp_le_macro_instDyn I E pe stbl sL qL sW qW hqOp hsW hqW idA idB b
      dsimp only [elimDynComp, instDynComp, liftCompLen, macroCompLen]; split_ifs <;> omega
  | _, _, .consumeFirstM _ l p mk => by
      have hl := liftExprLen_elimDynExpr_le_macro_instDyn pe _ hqOp idA idB l
      have hp := liftCompLen_elimDynComp_le_macro_instDyn I E pe stbl sL qL sW qW hqOp hsW hqW idA idB p
      have hmk := liftExprLen_elimDynExpr_le_macro_instDyn pe _ hqOp idA idB mk
      dsimp only [elimDynComp, instDynComp, liftCompLen, macroCompLen]; split_ifs <;> omega
  | _, _, .foldM _ l z f => by
      have hl := liftExprLen_elimDynExpr_le_macro_instDyn pe _ hqOp idA idB l
      have hz := liftExprLen_elimDynExpr_le_macro_instDyn pe _ hqOp idA idB z
      have hf := liftCompLen_elimDynComp_le_macro_instDyn I E pe stbl sL qL sW qW hqOp hsW hqW idA idB f
      dsimp only [elimDynComp, instDynComp, liftCompLen, macroCompLen]; split_ifs <;> omega

omit [SampleableType Pt] in
theorem exprOpW_elimDynExpr_le_instDyn (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr (dynExtOps AOps) Γ t),
      exprOpW sessOpWCap (elimDynExpr PL e) ≤ exprOpW sessOpWCap (instDynExpr PL idA idB e)
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => le_rfl
  | _, _, .op (Sum.inl _) a => Nat.add_le_add_left (exprOpW_elimDynExpr_le_instDyn idA idB a) _
  | _, _, .op (Sum.inr (.idKey isB)) a => by
      have iha := exprOpW_elimDynExpr_le_instDyn idA idB a
      cases isB <;>
        exact (Nat.add_le_add_right iha _).trans
          ((Nat.add_zero _).le.trans ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _)))
  | _, _, .op (Sum.inr (.lIds66 odd)) a => by
      have iha := exprOpW_elimDynExpr_le_instDyn idA idB a
      cases odd <;>
        exact (Nat.add_le_add_right iha _).trans
          ((Nat.add_comm _ _).le.trans (Nat.add_le_add_right (Nat.le_of_ble_eq_true rfl) _))
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => exprOpW_elimDynExpr_le_instDyn idA idB a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b =>
      Nat.add_le_add (exprOpW_elimDynExpr_le_instDyn idA idB a)
        (exprOpW_elimDynExpr_le_instDyn idA idB b)
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c =>
      Nat.add_le_add
        (Nat.add_le_add (exprOpW_elimDynExpr_le_instDyn idA idB a)
          (exprOpW_elimDynExpr_le_instDyn idA idB b))
        (exprOpW_elimDynExpr_le_instDyn idA idB c)

omit [SampleableType Pt] in
theorem compOpW_elimDynComp_le_instDyn {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp (dynExtOps AOps) I Γ t),
      compOpW sessOpWCap (elimDynComp PL c) ≤ compOpW sessOpWCap (instDynComp PL idA idB c)
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => exprOpW_elimDynExpr_le_instDyn idA idB e
  | _, _, .bind c k =>
      Nat.add_le_add (compOpW_elimDynComp_le_instDyn idA idB c)
        (compOpW_elimDynComp_le_instDyn idA idB k)
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
      Nat.add_le_add
        (Nat.add_le_add (exprOpW_elimDynExpr_le_instDyn idA idB b)
          (compOpW_elimDynComp_le_instDyn idA idB c))
        (compOpW_elimDynComp_le_instDyn idA idB d)
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b =>
      Nat.add_le_add (exprOpW_elimDynExpr_le_instDyn idA idB e)
        (compOpW_elimDynComp_le_instDyn idA idB b)
  | _, _, .consumeFirstM _ l p mk =>
      Nat.add_le_add
        (Nat.add_le_add (exprOpW_elimDynExpr_le_instDyn idA idB l)
          (compOpW_elimDynComp_le_instDyn idA idB p))
        (exprOpW_elimDynExpr_le_instDyn idA idB mk)
  | _, _, .foldM _ l z f =>
      Nat.add_le_add
        (Nat.add_le_add (exprOpW_elimDynExpr_le_instDyn idA idB l)
          (exprOpW_elimDynExpr_le_instDyn idA idB z))
        (compOpW_elimDynComp_le_instDyn idA idB f)

end ElimDynInstTransfer

/-! ## §4. Exact `1×` `AtomicSessionBridge` Weight Transfer (`e2eOps` → `atomicSessionOps`) -/

section E2EBridge

/-- Map an `E2EPureOp` to the matching `AtomicPureOp` produced by `liftPureOpExpr`. -/
@[expose] def e2eToAtomicPureOp : E2EPureOp → AtomicPureOp
  | .pbytesLit w v => .pbytesLit w v
  | .pbytesCat m n => .pbytesCat m n
  | .pbytesCons b w => .pbytesCons b w
  | .pbytesWiden w d => .pbytesWiden w d
  | .pbytesTakeK w k => .pbytesTakeK w k
  | .pbytesTake w => .pbytesTake w
  | .pbytesDrop w => .pbytesDrop w
  | .pbytesLen w => .pbytesLen w
  | .pbytesEq m n => .pbytesEq m n
  | .bytesLit w v => .bytesLit w v
  | .bytesCat m n => .bytesCat m n
  | .bytesCons b w => .bytesCons b w
  | .bytesWiden w d => .bytesWiden w d
  | .bytesTakeK w k => .bytesTakeK w k
  | .bytesTake w => .bytesTake w
  | .bytesDrop w => .bytesDrop w
  | .bytesLen w => .bytesLen w
  | .bytesEq m n => .bytesEq m n
  | .bytesLtOp m n => .bytesLtOp m n
  | .pbytesToBytes w => .pbytesToBytes w
  | .bytesToPbytes w => .bytesToPbytes w
  | .pu32Lit k => .pu32Lit k
  | .pu32OfNat => .pu32OfNat
  | .pu32ToNat => .pu32ToNat
  | .pu32Eq => .pu32Eq
  | .pu32ToU32 => .pu32ToU32
  | .u32ToPu32 => .u32ToPu32
  | .u8Lit v => .u8Lit v
  | .u8OfNat => .u8OfNat
  | .u8ToNat => .u8ToNat
  | .u8Eq => .u8Eq
  | .u8Lt => .u8Lt
  | .u32Lit v => .u32Lit v
  | .u32OfNat => .u32OfNat
  | .u32ToNat => .u32ToNat
  | .u32Eq => .u32Eq
  | .u32Lt => .u32Lt
  | .u32Add => .u32Add
  | .u32Sub => .u32Sub
  | .u32BeBytes => .u32BeBytes
  | .u64Lit v => .u64Lit v
  | .u64OfNat => .u64OfNat
  | .u64ToNat => .u64ToNat
  | .u64Eq => .u64Eq
  | .u64Lt => .u64Lt
  | .u64Add => .u64Add
  | .u64Sub => .u64Sub
  | .u64Trunc8 => .u64Trunc8
  | .finVal n => .finVal n
  | .finEq n => .finEq n
  | .bv128Eq => .bv128Eq
  | .bv256Lit v => .bv256Lit v
  | .bv256Eq => .bv256Eq
  | .bv256ToPbytes32 => .bv256ToPbytes32
  | .pbytesToBv256 => .pbytesToBv256
  | .bv256ToBytes32 => .bv256ToBytes32
  | .bytesToBv256 => .bytesToBv256
  | .bv512Lit v => .bv512Lit v
  | .bv512ToBytes64 => .bv512ToBytes64
  | .idKeyOfPbytes => .idKeyOfPbytes
  | .idKeySerialize => .idKeySerialize
  | .idKeyEq => .idKeyEq
  | .pkOfPbytes => .pkOfPbytes
  | .pkDeserialize => .pkDeserialize
  | .pkSerialize => .pkSerialize
  | .pkEq => .pkEq
  | .plainDefault => .plainDefault
  | .plainToBytes => .plainToBytes
  | .bytesToPlain => .bytesToPlain
  | .plainEq => .plainEq
  | .checkShortCiphertext => .checkShortCiphertext
  | .parsePreKeyWire => .parsePreKeyWire
  | .partneredInnerBytes => .partneredInnerBytes
  | .wireInnerBytes => .wireInnerBytes
  | .splitWhisperWire => .splitWhisperWire
  | .isValidSignalWire => .isValidSignalWire
  | .signalMsgParse => .signalMsgParse
  | .wrapWhisperWire => .wrapWhisperWire
  | .wrapPreKeyWire => .wrapPreKeyWire
  | .spqrParsePreamble => .spqrParsePreamble
  | .spqrAssembleMsg => .spqrAssembleMsg
  | .spqrStateSplit => .spqrStateSplit
  | .spqrStateJoin => .spqrStateJoin
  | .ghostStateSplit => .ghostStateSplit
  | .ghostStateJoin => .ghostStateJoin
  | .encodeSessionRecord => .encodeSessionRecord

/-- Exact macro length of each `e2eOps` operator under `AtomicSessionBridge.liftOpExpr`. -/
@[expose] def e2eOpMacroLDyn {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    (e2eOps ℓ P C K decT encT).Op → ℕ
  | .inl p => pureOpMacroLDyn (e2eToAtomicPureOp p)
  | .inr (.inl _) => 1124
  | .inr (.inr .x25519) | .inr (.inr .x25519Base) | .inr (.inr .pow8) | .inr (.inr .sigSign) => 116
  | .inr (.inr .isCanonical) | .inr (.inr .sigVerify)
  | .inr (.inr .kemEncaps) | .inr (.inr .kemDecaps) => 10
  | .inr (.inr .kemKeyGen) => 268
  | .inr (.inr .hkdfDerive96) => 420
  | .inr (.inr .spqrChainFromVn) => 1674
  | .inr (.inr .spqrChainAddEpoch) => 2874
  | .inr (.inr _) => 1124

/-- Exact `sessOpWCap` wide-bit weight of each `e2eOps` operator under `liftOpExpr`. -/
@[expose] def e2eOpWCap {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    (e2eOps ℓ P C K decT encT).Op → ℕ
  | .inl p => pureOpWCap (e2eToAtomicPureOp p)
  | .inr (.inl _) => 0
  | .inr (.inr .x25519) | .inr (.inr .x25519Base) | .inr (.inr .pow8) | .inr (.inr .sigSign) => 6922
  | .inr (.inr .kemKeyGen) => 13844
  | .inr (.inr .hkdfDerive96) => 20766
  | .inr (.inr _) => 0

/-- Shorthand `eWeight` for `e2eOps`. -/
@[expose, reducible] def e2eEW {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (e : Expr (e2eOps ℓ P C K decT encT) Γ t) : ℕ :=
  eWeight e2eOpMacroLDyn e2eOpWCap e

/-- Shorthand `cWeight` for `e2eOps`. -/
@[expose, reducible] def e2eCW {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : Iface (e2eSig ℓ) T}
    (sW : I.smp.Samp → ℕ) (qW : I.Tag → ℕ)
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (c : Comp (e2eOps ℓ P C K decT encT) I Γ t) : ℕ :=
  cWeight e2eOpMacroLDyn e2eOpWCap sW qW c

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

@[simp] theorem sessEW_sessPureOp {Γ : List (Ty (atomicSig ℓ Pt))} (o : AtomicPureOp)
    (a : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (o.dom ℓ Pt)) :
    eWeight sessOpMacroLDyn sessOpWCap (sessPureOp (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) o a) =
      eWeight sessOpMacroLDyn sessOpWCap a + (434 * pureOpMacroLDyn o + pureOpWCap o) :=
  eWeight_op sessOpMacroLDyn sessOpWCap (.inl (.inl (.inl (.inl o)))) a

@[simp] theorem sessEW_sessPtEncOp {Γ : List (Ty (atomicSig ℓ Pt))}
    (o : ReductionDsl.AtomicPtEncOp)
    (a : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ
      ((ReductionDsl.atomicPtEncOps ℓ encT).dom o)) :
    eWeight sessOpMacroLDyn sessOpWCap
      (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.sessPtEncOp
        (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) o a) =
      eWeight sessOpMacroLDyn sessOpWCap a + 434 * 1124 :=
  (eWeight_op sessOpMacroLDyn sessOpWCap (.inl (.inl (.inl (.inr (.inl o))))) a).trans
    (congrArg (eWeight sessOpMacroLDyn sessOpWCap a + ·) (Nat.add_zero _))

@[simp] theorem sessEW_sessSymOp {Γ : List (Ty (atomicSig ℓ Pt))}
    (o : ReductionDsl.AtomicSymOp)
    (a : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (o.dom ℓ Pt)) :
    eWeight sessOpMacroLDyn sessOpWCap (sessSymOp (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) o a) =
      eWeight sessOpMacroLDyn sessOpWCap a + 434 * 1124 :=
  (eWeight_op sessOpMacroLDyn sessOpWCap (.inl (.inl (.inl (.inr (.inr o))))) a).trans
    (congrArg (eWeight sessOpMacroLDyn sessOpWCap a + ·) (Nat.add_zero _))

@[simp] theorem sessEW_sessGroupOp {Γ : List (Ty (atomicSig ℓ Pt))}
    (o : ReductionDsl.AtomicGroupOp)
    (a : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (o.dom ℓ Pt)) :
    eWeight sessOpMacroLDyn sessOpWCap
      (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.sessGroupOp
        (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) o a) =
      eWeight sessOpMacroLDyn sessOpWCap a + 434 * 1124 :=
  (eWeight_op sessOpMacroLDyn sessOpWCap (.inl (.inl (.inr o))) a).trans
    (congrArg (eWeight sessOpMacroLDyn sessOpWCap a + ·) (Nat.add_zero _))

@[simp] theorem sessEW_sessPtDecOp {Γ : List (Ty (atomicSig ℓ Pt))}
    (o : ReductionDsl.AtomicPtDecOp)
    (a : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ
      ((ReductionDsl.atomicPtDecOps ℓ decT).dom o)) :
    eWeight sessOpMacroLDyn sessOpWCap
      (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.sessPtDecOp
        (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) o a) =
      eWeight sessOpMacroLDyn sessOpWCap a + 434 * 1124 :=
  (eWeight_op sessOpMacroLDyn sessOpWCap (.inl (.inr (.inl o))) a).trans
    (congrArg (eWeight sessOpMacroLDyn sessOpWCap a + ·) (Nat.add_zero _))

@[simp] theorem sessEW_sessCurveOp {Γ : List (Ty (atomicSig ℓ Pt))}
    (o : ReductionDsl.AtomicCurveCheckOp)
    (a : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ
      ((ReductionDsl.atomicCurveCheckOps ℓ decT encT).dom o)) :
    eWeight sessOpMacroLDyn sessOpWCap (sessCurveOp (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) o a) =
      eWeight sessOpMacroLDyn sessOpWCap a + 434 * 1124 :=
  (eWeight_op sessOpMacroLDyn sessOpWCap (.inl (.inr (.inr o))) a).trans
    (congrArg (eWeight sessOpMacroLDyn sessOpWCap a + ·) (Nat.add_zero _))

@[simp] theorem sessEW_sessSpqrKemOp {Γ : List (Ty (atomicSig ℓ Pt))}
    (o : ReductionDsl.AtomicSpqrKemOp)
    (a : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (o.dom ℓ Pt)) :
    eWeight sessOpMacroLDyn sessOpWCap (sessSpqrKemOp (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) o a) =
      eWeight sessOpMacroLDyn sessOpWCap a +
        434 * sessOpMacroLDyn (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
          (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (.inr o) :=
  (eWeight_op sessOpMacroLDyn sessOpWCap (.inr o) a).trans
    (congrArg (eWeight sessOpMacroLDyn sessOpWCap a + ·) (Nat.add_zero _))

@[simp] theorem sessEW_sOpPure {Γ : List (Ty (atomicSig ℓ Pt))} (o : AtomicPureOp)
    (a : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (o.dom ℓ Pt)) :
    eWeight sessOpMacroLDyn sessOpWCap (sOpPure (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) o a) =
      eWeight sessOpMacroLDyn sessOpWCap a + (434 * pureOpMacroLDyn o + pureOpWCap o) :=
  sessEW_sessPureOp o a

@[simp] theorem sessEW_sOpPtEnc {Γ : List (Ty (atomicSig ℓ Pt))}
    (o : ReductionDsl.AtomicPtEncOp)
    (a : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ
      ((ReductionDsl.atomicPtEncOps ℓ encT).dom o)) :
    eWeight sessOpMacroLDyn sessOpWCap (sOpPtEnc (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) o a) =
      eWeight sessOpMacroLDyn sessOpWCap a + 434 * 1124 :=
  sessEW_sessPtEncOp o a

@[simp] theorem sessEW_sOpSym {Γ : List (Ty (atomicSig ℓ Pt))}
    (o : ReductionDsl.AtomicSymOp)
    (a : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (o.dom ℓ Pt)) :
    eWeight sessOpMacroLDyn sessOpWCap (sOpSym (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) o a) =
      eWeight sessOpMacroLDyn sessOpWCap a + 434 * 1124 :=
  sessEW_sessSymOp o a

@[simp] theorem sessEW_sOpGrp {Γ : List (Ty (atomicSig ℓ Pt))}
    (o : ReductionDsl.AtomicGroupOp)
    (a : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (o.dom ℓ Pt)) :
    eWeight sessOpMacroLDyn sessOpWCap (sOpGrp (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) o a) =
      eWeight sessOpMacroLDyn sessOpWCap a + 434 * 1124 :=
  sessEW_sessGroupOp o a

@[simp] theorem sessEW_sOpPtDec {Γ : List (Ty (atomicSig ℓ Pt))}
    (o : ReductionDsl.AtomicPtDecOp)
    (a : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ
      ((ReductionDsl.atomicPtDecOps ℓ decT).dom o)) :
    eWeight sessOpMacroLDyn sessOpWCap (sOpPtDec (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) o a) =
      eWeight sessOpMacroLDyn sessOpWCap a + 434 * 1124 :=
  sessEW_sessPtDecOp o a

@[simp] theorem sessEW_sOpCurve {Γ : List (Ty (atomicSig ℓ Pt))}
    (o : ReductionDsl.AtomicCurveCheckOp)
    (a : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ
      ((ReductionDsl.atomicCurveCheckOps ℓ decT encT).dom o)) :
    eWeight sessOpMacroLDyn sessOpWCap (sOpCurve (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) o a) =
      eWeight sessOpMacroLDyn sessOpWCap a + 434 * 1124 :=
  sessEW_sessCurveOp o a

@[simp] theorem sessEW_sOpSpqr {Γ : List (Ty (atomicSig ℓ Pt))}
    (o : ReductionDsl.AtomicSpqrKemOp)
    (a : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (o.dom ℓ Pt)) :
    eWeight sessOpMacroLDyn sessOpWCap (sOpSpqr (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) o a) =
      eWeight sessOpMacroLDyn sessOpWCap a +
        434 * sessOpMacroLDyn (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
          (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (.inr o) :=
  sessEW_sessSpqrKemOp o a

omit [DecidableEq Pt] [Zero Pt] in
@[simp] theorem e2eEW_e2ePureOp {P : SignalPqxdh.Primitives} {Γ : List (Ty (e2eSig ℓ))}
    (o : E2EPureOp) (a : Expr (e2eOps ℓ P C K decT encT) Γ (o.dom ℓ)) :
    eWeight e2eOpMacroLDyn e2eOpWCap (e2ePureOp (P := P) (C := C) (K := K) (decT := decT)
      (encT := encT) o a) =
      eWeight e2eOpMacroLDyn e2eOpWCap a +
        (434 * pureOpMacroLDyn (e2eToAtomicPureOp o) + pureOpWCap (e2eToAtomicPureOp o)) :=
  eWeight_op e2eOpMacroLDyn e2eOpWCap (.inl o) a

omit [DecidableEq Pt] [Zero Pt] in
@[simp] theorem e2eEW_e2eCurveOp {P : SignalPqxdh.Primitives} {Γ : List (Ty (e2eSig ℓ))}
    (o : Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.E2ECurveCheckOp)
    (a : Expr (e2eOps ℓ P C K decT encT) Γ
      ((Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eCurveCheckOps ℓ
        decT encT).dom o)) :
    eWeight e2eOpMacroLDyn e2eOpWCap (e2eCurveOp (P := P) (C := C) (K := K) (decT := decT)
      (encT := encT) o a) =
      eWeight e2eOpMacroLDyn e2eOpWCap a + 434 * 1124 :=
  (eWeight_op e2eOpMacroLDyn e2eOpWCap (.inr (.inl o)) a).trans
    (congrArg (eWeight e2eOpMacroLDyn e2eOpWCap a + ·) (Nat.add_zero _))

omit [DecidableEq Pt] [Zero Pt] in
@[simp] theorem e2eEW_e2eCryptoOp {P : SignalPqxdh.Primitives} {Γ : List (Ty (e2eSig ℓ))}
    (o : CryptoVerification.E2E.Costed.E2ECryptoOp)
    (a : Expr (e2eOps ℓ P C K decT encT) Γ (o.dom ℓ)) :
    eWeight e2eOpMacroLDyn e2eOpWCap (e2eCryptoOp (P := P) (C := C) (K := K) (decT := decT)
      (encT := encT) o a) =
      eWeight e2eOpMacroLDyn e2eOpWCap a +
        (434 * e2eOpMacroLDyn (ℓ := ℓ) (Pt := Pt) (P := P) (C := C) (K := K)
          (decT := decT) (encT := encT) (.inr (.inr o)) +
          e2eOpWCap (ℓ := ℓ) (Pt := Pt) (P := P) (C := C) (K := K)
            (decT := decT) (encT := encT) (.inr (.inr o))) :=
  eWeight_op e2eOpMacroLDyn e2eOpWCap (.inr (.inr o)) a

private theorem sessEW_liftPureOpExpr {Γ : List (Ty (atomicSig ℓ Pt))} (p : E2EPureOp)
    (a : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ
      (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftTy (Pt := Pt) (p.dom ℓ))) :
    sessEW (liftPureOpExpr (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (Γ := Γ) p a) =
      sessEW a + (434 * pureOpMacroLDyn (e2eToAtomicPureOp p) + pureOpWCap (e2eToAtomicPureOp p)) := by
  cases p <;> apply sessEW_sessPureOp

private theorem sessEW_liftCurveOpExpr {Γ : List (Ty (atomicSig ℓ Pt))}
    (cc : Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.E2ECurveCheckOp)
    (a : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ
      (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftTy (Pt := Pt)
        ((Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eCurveCheckOps ℓ decT encT).dom cc))) :
    sessEW (liftCurveOpExpr (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (Γ := Γ) cc a) = sessEW a + 434 * 1124 := by
  cases cc <;> apply sessEW_sessCurveOp

private theorem sessEW_liftCryptoOpExpr {Γ : List (Ty (atomicSig ℓ Pt))}
    (c : Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.E2ECryptoOp)
    (a : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ
      (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftTy (Pt := Pt) (c.dom ℓ))) :
    sessEW (liftCryptoOpExpr (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (Γ := Γ) c a) =
      sessEW a + (434 * e2eOpMacroLDyn (ℓ := ℓ) (Pt := Pt) (P := zeroPqxdhPrims) (C := C) (K := K)
        (decT := decT) (encT := encT) (.inr (.inr c)) +
        e2eOpWCap (ℓ := ℓ) (Pt := Pt) (P := zeroPqxdhPrims) (C := C) (K := K)
          (decT := decT) (encT := encT) (.inr (.inr c))) := by
  cases c <;>
    (dsimp only [liftCryptoOpExpr]
     simp only [sessEW_sessPureOp, sessEW_sessSymOp, sessEW_sessSpqrKemOp,
       sessEW, eWeight_letE, eWeight_unit, eWeight_bool, eWeight_none, eWeight_pair,
       sessOpMacroLDyn, pureOpMacroLDyn, pureOpLenTight,
       Computational.Proofs.WordRAM.Session.TightAdviceCore.isCompMFTbl0Op,
       pureOpWCap, pureOpWTight, e2eOpMacroLDyn, e2eOpWCap,
       Bool.false_eq_true, ↓reduceIte])

theorem sessEW_liftExpr_eq :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
      (e : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ t),
      sessEW (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) e) = e2eEW e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op (Sum.inl p) a =>
      (sessEW_liftPureOpExpr p (liftExpr a)).trans
        ((congrArg (· + _) (sessEW_liftExpr_eq a)).trans
          (eWeight_op e2eOpMacroLDyn e2eOpWCap (Sum.inl p) a).symm)
  | _, _, .op (Sum.inr (Sum.inl cc)) a =>
      (sessEW_liftCurveOpExpr cc (liftExpr a)).trans
        ((congrArg (· + _) (sessEW_liftExpr_eq a)).trans
          ((congrArg (eWeight e2eOpMacroLDyn e2eOpWCap a + ·) (Nat.add_zero _).symm).trans
            (eWeight_op e2eOpMacroLDyn e2eOpWCap (Sum.inr (Sum.inl cc)) a).symm))
  | _, _, .op (Sum.inr (Sum.inr c)) a =>
      (sessEW_liftCryptoOpExpr c (liftExpr a)).trans
        ((congrArg (· + _) (sessEW_liftExpr_eq a)).trans
          (eWeight_op e2eOpMacroLDyn e2eOpWCap (Sum.inr (Sum.inr c)) a).symm)
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => by
      have iha := sessEW_liftExpr_eq a
      dsimp only [liftExpr, sessEW, e2eEW] at iha ⊢
      simp only [eWeight_mulK, eWeight_divK, eWeight_modK, eWeight_not, eWeight_fst, eWeight_snd,
        eWeight_inl, eWeight_inr, eWeight_some, eWeight_len, eWeight_tconst, iha]
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => by
      have iha := sessEW_liftExpr_eq a
      have ihb := sessEW_liftExpr_eq b
      dsimp only [liftExpr, sessEW, e2eEW] at iha ihb ⊢
      simp only [eWeight_add, eWeight_sub, eWeight_lt, eWeight_eqN, eWeight_and, eWeight_pair,
        eWeight_cons, eWeight_take, eWeight_appendL, eWeight_findB, eWeight_anyB, eWeight_mapB,
        eWeight_tget, eWeight_letE, iha, ihb]
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => by
      have iha := sessEW_liftExpr_eq a
      have ihb := sessEW_liftExpr_eq b
      have ihc := sessEW_liftExpr_eq c
      dsimp only [liftExpr, sessEW, e2eEW] at iha ihb ihc ⊢
      simp only [eWeight_ite, eWeight_caseOpt, eWeight_caseSum, eWeight_foldrB, eWeight_tset,
        iha, ihb, ihc]

theorem sessCW_liftCompEmpty_eq {ι : Type} {T : OracleSpec ι} {I' : Iface (atomicSig ℓ Pt) T}
    (sW : I'.smp.Samp → ℕ) (qW : I'.Tag → ℕ)
    (sE : (emptyE2EIface I').smp.Samp → ℕ) (qE : (emptyE2EIface I').Tag → ℕ) :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
      (c : Comp (e2eOps ℓ zeroPqxdhPrims C K decT encT) (emptyE2EIface I') Γ t),
      sessCW sW qW (liftCompEmpty (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) (I' := I') c) =
        e2eCW sE qE c
  | _, _, .ret e => sessEW_liftExpr_eq e
  | _, _, .sample s _ => s.elim
  | _, _, .query g _ => g.elim
  | _, _, .bind c k => by
      have hc := sessCW_liftCompEmpty_eq sW qW sE qE c
      have hk := sessCW_liftCompEmpty_eq sW qW sE qE k
      dsimp only [liftCompEmpty, sessCW, e2eCW] at hc hk ⊢
      simp only [cWeight_bind, hc, hk]
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      have hb := sessEW_liftExpr_eq (Pt := Pt) (Dh := Dh) (encPt := encPt) (lam := lam) b
      have hc := sessCW_liftCompEmpty_eq sW qW sE qE c
      have hd := sessCW_liftCompEmpty_eq sW qW sE qE d
      dsimp only [liftCompEmpty, sessCW, e2eCW, sessEW, e2eEW] at hb hc hd ⊢
      simp only [cWeight_ite, cWeight_caseOpt, cWeight_caseSum, hb, hc, hd]
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      have he := sessEW_liftExpr_eq (Pt := Pt) (Dh := Dh) (encPt := encPt) (lam := lam) e
      have hb := sessCW_liftCompEmpty_eq sW qW sE qE b
      dsimp only [liftCompEmpty, sessCW, e2eCW, sessEW, e2eEW] at he hb ⊢
      simp only [cWeight_iter, cWeight_findM, cWeight_anyM, cWeight_mapM, he, hb]
  | _, _, .consumeFirstM _ l p mk => by
      have hl := sessEW_liftExpr_eq (Pt := Pt) (Dh := Dh) (encPt := encPt) (lam := lam) l
      have hp := sessCW_liftCompEmpty_eq sW qW sE qE p
      have hmk := sessEW_liftExpr_eq (Pt := Pt) (Dh := Dh) (encPt := encPt) (lam := lam) mk
      dsimp only [liftCompEmpty, sessCW, e2eCW, sessEW, e2eEW] at hl hp hmk ⊢
      simp only [cWeight_consumeFirstM, hl, hp, hmk]
  | _, _, .foldM _ l z f => by
      have hl := sessEW_liftExpr_eq (Pt := Pt) (Dh := Dh) (encPt := encPt) (lam := lam) l
      have hz := sessEW_liftExpr_eq (Pt := Pt) (Dh := Dh) (encPt := encPt) (lam := lam) z
      have hf := sessCW_liftCompEmpty_eq sW qW sE qE f
      dsimp only [liftCompEmpty, sessCW, e2eCW, sessEW, e2eEW] at hl hz hf ⊢
      simp only [cWeight_foldM, hl, hz, hf]

private theorem sessCW_liftSampComp_le [SampleableType Pt] {ι : Type} {T : OracleSpec ι}
    {I' : Iface (atomicSig ℓ Pt) T} (hsmp : I'.smp = atomicSamplers ℓ Pt)
    (sW : I'.smp.Samp → ℕ) (qW : I'.Tag → ℕ)
    (hs87 : ∀ (s : (atomicSamplers ℓ Pt).Samp), s ≠ .base .pt → sW (hsmp.symm ▸ s) ≤ 87)
    {Γ : List (Ty (atomicSig ℓ Pt))} (s : (CryptoVerification.E2E.Costed.e2eSamplers ℓ).Samp)
    (a : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .unit) :
    sessCW sW qW (liftSampComp (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) I' hsmp s a) ≤
      sessEW a + 434 * 87 := by
  rcases I' with ⟨fwdU, uCost, Tag, dom, cod, enc, dec, qCost, smp⟩
  dsimp only at hsmp; subst hsmp
  rcases s with _ | N | (_ | _)
  · exact (cWeight_sample sessOpMacroLDyn sessOpWCap sW qW .bool a).le.trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left 434 (hs87 .bool (by intro h; cases h))) _)
  · exact (cWeight_sample sessOpMacroLDyn sessOpWCap sW qW (.index N) a).le.trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left 434 (hs87 (.index N) (by intro h; cases h))) _)
  · exact (cWeight_sample sessOpMacroLDyn sessOpWCap sW qW (.base .bv256) a).le.trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left 434 (hs87 (.base .bv256) (by intro h; cases h))) _)
  · exact (cWeight_sample sessOpMacroLDyn sessOpWCap sW qW (.base .bv512) a).le.trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left 434 (hs87 (.base .bv512) (by intro h; cases h))) _)

theorem sessCW_liftCompCoins_le [SampleableType Pt] {ι : Type} {T : OracleSpec ι}
    {I' : Iface (atomicSig ℓ Pt) T} (hsmp : I'.smp = atomicSamplers ℓ Pt)
    (sW : I'.smp.Samp → ℕ) (qW : I'.Tag → ℕ)
    (hs87 : ∀ (s : (atomicSamplers ℓ Pt).Samp), s ≠ .base .pt → sW (hsmp.symm ▸ s) ≤ 87)
    (qE : (coinE2EIface I').Tag → ℕ) :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
      (c : Comp (e2eOps ℓ zeroPqxdhPrims C K decT encT) (coinE2EIface I') Γ t),
      sessCW sW qW (liftCompCoins (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) (I' := I') hsmp c) ≤
        e2eCW (fun _ => 87) qE c
  | _, _, .ret e => le_of_eq (sessEW_liftExpr_eq e)
  | _, _, .sample s a => by
      have hs := sessCW_liftSampComp_le (Pt := Pt) (Dh := Dh) (encPt := encPt) (lam := lam) hsmp
        sW qW hs87 s (liftExpr a)
      have ha := sessEW_liftExpr_eq (Pt := Pt) (Dh := Dh) (encPt := encPt) (lam := lam) a
      dsimp only [liftCompCoins, sessCW, e2eCW, sessEW, e2eEW] at hs ha ⊢
      rw [cWeight_sample, ← ha]
      exact hs
  | _, _, .query g _ => g.elim
  | _, _, .bind c k => by
      have hc := sessCW_liftCompCoins_le hsmp sW qW hs87 qE c
      have hk := sessCW_liftCompCoins_le hsmp sW qW hs87 qE k
      dsimp only [liftCompCoins, sessCW, e2eCW] at hc hk ⊢
      simp only [cWeight_bind]; omega
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      have hb := sessEW_liftExpr_eq (Pt := Pt) (Dh := Dh) (encPt := encPt) (lam := lam) b
      have hc := sessCW_liftCompCoins_le hsmp sW qW hs87 qE c
      have hd := sessCW_liftCompCoins_le hsmp sW qW hs87 qE d
      dsimp only [liftCompCoins, sessCW, e2eCW, sessEW, e2eEW] at hb hc hd ⊢
      simp only [cWeight_ite, cWeight_caseOpt, cWeight_caseSum, hb]; omega
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      have he := sessEW_liftExpr_eq (Pt := Pt) (Dh := Dh) (encPt := encPt) (lam := lam) e
      have hb := sessCW_liftCompCoins_le hsmp sW qW hs87 qE b
      dsimp only [liftCompCoins, sessCW, e2eCW, sessEW, e2eEW] at he hb ⊢
      simp only [cWeight_iter, cWeight_findM, cWeight_anyM, cWeight_mapM, he]; omega
  | _, _, .consumeFirstM _ l p mk => by
      have hl := sessEW_liftExpr_eq (Pt := Pt) (Dh := Dh) (encPt := encPt) (lam := lam) l
      have hp := sessCW_liftCompCoins_le hsmp sW qW hs87 qE p
      have hmk := sessEW_liftExpr_eq (Pt := Pt) (Dh := Dh) (encPt := encPt) (lam := lam) mk
      dsimp only [liftCompCoins, sessCW, e2eCW, sessEW, e2eEW] at hl hp hmk ⊢
      simp only [cWeight_consumeFirstM, hl, hmk]; omega
  | _, _, .foldM _ l z f => by
      have hl := sessEW_liftExpr_eq (Pt := Pt) (Dh := Dh) (encPt := encPt) (lam := lam) l
      have hz := sessEW_liftExpr_eq (Pt := Pt) (Dh := Dh) (encPt := encPt) (lam := lam) z
      have hf := sessCW_liftCompCoins_le hsmp sW qW hs87 qE f
      dsimp only [liftCompCoins, sessCW, e2eCW, sessEW, e2eEW] at hl hz hf ⊢
      simp only [cWeight_foldM, hl, hz]; omega

end E2EBridge

/-! ## §5. `SpqrSim` and `DrSessionSim` Weight Bounds -/

section SpqrAndDrWeights

attribute [local irreducible] ewHide cwHide

local macro "e2e_wsimp" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [e2eEW, e2eCW, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6,
    eWeight_var, eWeight_unit, eWeight_bool, eWeight_nat, eWeight_none, eWeight_nil, eWeight_op,
    eWeight_add, eWeight_sub, eWeight_and, eWeight_mulK, eWeight_divK, eWeight_modK, eWeight_not,
    eWeight_lt, eWeight_eqN, eWeight_ite, eWeight_pair, eWeight_fst, eWeight_snd, eWeight_inl,
    eWeight_inr, eWeight_some, eWeight_caseOpt, eWeight_caseSum, eWeight_letE, eWeight_cons,
    eWeight_len, eWeight_take, eWeight_appendL, eWeight_findB, eWeight_anyB, eWeight_mapB,
    eWeight_foldrB, eWeight_tconst, eWeight_tget, eWeight_tset, eWeight_wk1Expr,
    cWeight_ret, cWeight_bind, cWeight_ite, cWeight_caseOpt, cWeight_caseSum, cWeight_sample,
    cWeight_query, cWeight_iter, cWeight_findM, cWeight_anyM, cWeight_mapM, cWeight_consumeFirstM,
    cWeight_foldM, cWeight_wk1Comp,
    e2eEW_e2ePureOp, e2eEW_e2eCurveOp, e2eEW_e2eCryptoOp,
    e2eOpMacroLDyn, e2eOpWCap, e2eToAtomicPureOp, pureOpMacroLDyn, pureOpLenTight,
    Computational.Proofs.WordRAM.Session.TightAdviceCore.isCompMFTbl0Op,
    pureOpWCap, pureOpWTight, AtomicPureOp.cost, Bool.false_eq_true, ↓reduceIte,
    PNat.val_ofNat, PNat.one_coe, PNat.mk_coe,
    $xs,*])

local macro "e2e_wsimp" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" loc:Lean.Parser.Tactic.location : tactic =>
  `(tactic| simp only [e2eEW, e2eCW, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6,
    eWeight_var, eWeight_unit, eWeight_bool, eWeight_nat, eWeight_none, eWeight_nil, eWeight_op,
    eWeight_add, eWeight_sub, eWeight_and, eWeight_mulK, eWeight_divK, eWeight_modK, eWeight_not,
    eWeight_lt, eWeight_eqN, eWeight_ite, eWeight_pair, eWeight_fst, eWeight_snd, eWeight_inl,
    eWeight_inr, eWeight_some, eWeight_caseOpt, eWeight_caseSum, eWeight_letE, eWeight_cons,
    eWeight_len, eWeight_take, eWeight_appendL, eWeight_findB, eWeight_anyB, eWeight_mapB,
    eWeight_foldrB, eWeight_tconst, eWeight_tget, eWeight_tset, eWeight_wk1Expr,
    cWeight_ret, cWeight_bind, cWeight_ite, cWeight_caseOpt, cWeight_caseSum, cWeight_sample,
    cWeight_query, cWeight_iter, cWeight_findM, cWeight_anyM, cWeight_mapM, cWeight_consumeFirstM,
    cWeight_foldM, cWeight_wk1Comp,
    e2eEW_e2ePureOp, e2eEW_e2eCurveOp, e2eEW_e2eCryptoOp,
    e2eOpMacroLDyn, e2eOpWCap, e2eToAtomicPureOp, pureOpMacroLDyn, pureOpLenTight,
    Computational.Proofs.WordRAM.Session.TightAdviceCore.isCompMFTbl0Op,
    pureOpWCap, pureOpWTight, AtomicPureOp.cost, Bool.false_eq_true, ↓reduceIte,
    PNat.val_ofNat, PNat.one_coe, PNat.mk_coe,
    $xs,*] $loc)

section SpqrWeights
variable {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
  {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
  {ι : Type} {T : OracleSpec ι} (I : Iface (e2eSig ℓ) T)
  (sW : I.smp.Samp → ℕ) (qW : I.Tag → ℕ)

private theorem cw_spqrNegotiateInitC {Γ} (a) :
    e2eCW (P := P) (C := C) (K := K) (decT := decT) (encT := encT) sW qW
      (spqrNegotiateInitC (P := P) (C := C) (K := K) (decT := decT) (encT := encT) I (Γ := Γ) a) =
      cwHide e2eOpMacroLDyn e2eOpWCap sW qW
        (spqrNegotiateInitC (P := P) (C := C) (K := K) (decT := decT) (encT := encT) I (Γ := Γ) a)
        (e2eEW a + 500000) :=
  cWeight_eq_hide (by e2e_wsimp [spqrNegotiateInitC]; omega)

private theorem cw_spqrBraidSendC {Γ} (a) :
    e2eCW (P := P) (C := C) (K := K) (decT := decT) (encT := encT) sW qW
      (spqrBraidSendC (P := P) (C := C) (K := K) (decT := decT) (encT := encT) I (Γ := Γ) a) =
      cwHide e2eOpMacroLDyn e2eOpWCap sW qW
        (spqrBraidSendC (P := P) (C := C) (K := K) (decT := decT) (encT := encT) I (Γ := Γ) a)
        (e2eEW a + 500000) :=
  cWeight_eq_hide (by e2e_wsimp [spqrBraidSendC]; omega)

private theorem cw_spqrBraidRecvC {Γ} (a) :
    e2eCW (P := P) (C := C) (K := K) (decT := decT) (encT := encT) sW qW
      (spqrBraidRecvC (P := P) (C := C) (K := K) (decT := decT) (encT := encT) I (Γ := Γ) a) =
      cwHide e2eOpMacroLDyn e2eOpWCap sW qW
        (spqrBraidRecvC (P := P) (C := C) (K := K) (decT := decT) (encT := encT) I (Γ := Γ) a)
        (e2eEW a + 500000) :=
  cWeight_eq_hide (by e2e_wsimp [spqrBraidRecvC]; omega)

private theorem cw_spqrChainFromVnC {Γ} (a) :
    e2eCW (P := P) (C := C) (K := K) (decT := decT) (encT := encT) sW qW
      (spqrChainFromVnC (P := P) (C := C) (K := K) (decT := decT) (encT := encT) I (Γ := Γ) a) =
      cwHide e2eOpMacroLDyn e2eOpWCap sW qW
        (spqrChainFromVnC (P := P) (C := C) (K := K) (decT := decT) (encT := encT) I (Γ := Γ) a)
        (e2eEW a + 750000) :=
  cWeight_eq_hide (by e2e_wsimp [spqrChainFromVnC]; omega)

private theorem cw_spqrChainAddEpochC {Γ} (a) :
    e2eCW (P := P) (C := C) (K := K) (decT := decT) (encT := encT) sW qW
      (spqrChainAddEpochC (P := P) (C := C) (K := K) (decT := decT) (encT := encT) I (Γ := Γ) a) =
      cwHide e2eOpMacroLDyn e2eOpWCap sW qW
        (spqrChainAddEpochC (P := P) (C := C) (K := K) (decT := decT) (encT := encT) I (Γ := Γ) a)
        (e2eEW a + 1260000) :=
  cWeight_eq_hide (by e2e_wsimp [spqrChainAddEpochC]; omega)

private theorem cw_spqrChainNextKeyC {Γ} (a) :
    e2eCW (P := P) (C := C) (K := K) (decT := decT) (encT := encT) sW qW
      (spqrChainNextKeyC (P := P) (C := C) (K := K) (decT := decT) (encT := encT) I (Γ := Γ) a) =
      cwHide e2eOpMacroLDyn e2eOpWCap sW qW
        (spqrChainNextKeyC (P := P) (C := C) (K := K) (decT := decT) (encT := encT) I (Γ := Γ) a)
        (e2eEW a + 500000) :=
  cWeight_eq_hide (by e2e_wsimp [spqrChainNextKeyC]; omega)

private theorem ew_clearLinkSendNextExpr {Γ} (lk) :
    e2eEW (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      (clearLinkSendNextExpr (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
        (Γ := Γ) lk) =
      ewHide e2eOpMacroLDyn e2eOpWCap
        (clearLinkSendNextExpr (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
          (Γ := Γ) lk) (e2eEW lk + 400000) :=
  eWeight_eq_hide (by e2e_wsimp [clearLinkSendNextExpr]; omega)

private theorem cw_spqrChainSendKeyComp {Γ} (ch epoch) :
    e2eCW (P := P) (C := C) (K := K) (decT := decT) (encT := encT) sW qW
      (spqrChainSendKeyComp (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
        I (Γ := Γ) ch epoch) =
      cwHide e2eOpMacroLDyn e2eOpWCap sW qW
        (spqrChainSendKeyComp (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
          I (Γ := Γ) ch epoch) (e2eEW ch + e2eEW epoch + 5000000) :=
  cWeight_eq_hide (by
    e2e_wsimp [spqrChainSendKeyComp, spqrEpochIdxExpr, linksClearSendPrefixExpr,
      listDropExpr, listGetExpr, listSetExpr, cw_spqrChainNextKeyC, ew_clearLinkSendNextExpr]
    simp only [ewHide_def, cwHide_def]; omega)

private theorem ew_spqrListRevExpr {Γ} {t : Ty (e2eSig ℓ)} (cap : ℕ)
    (dflt : Expr (e2eOps ℓ P C K decT encT) Γ t)
    (l : Expr (e2eOps ℓ P C K decT encT) Γ (.list t)) :
    e2eEW (spqrListRevExpr cap dflt l) =
      ewHide e2eOpMacroLDyn e2eOpWCap (spqrListRevExpr cap dflt l)
        (e2eEW dflt + e2eEW l + 600000) :=
  eWeight_eq_hide (by e2e_wsimp [spqrListRevExpr]; omega)

private theorem ew_spqrPrevGetExpr {Γ} (entries tail atIdx curCtr maxOoo) :
    e2eEW (spqrPrevGetExpr (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
        (Γ := Γ) entries tail atIdx curCtr maxOoo) =
      ewHide e2eOpMacroLDyn e2eOpWCap
        (spqrPrevGetExpr (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
          (Γ := Γ) entries tail atIdx curCtr maxOoo)
        (e2eEW entries + e2eEW tail + e2eEW atIdx + e2eEW curCtr + e2eEW maxOoo + 2500000) :=
  eWeight_eq_hide (by
    e2e_wsimp [spqrPrevGetExpr, spqrPrevGetFuelExpr, listGetExpr, listSetExpr]
    omega)

private theorem ew_spqrPrevGcExpr {Γ} (entries curKey maxOoo trimSize) :
    e2eEW (spqrPrevGcExpr (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
        (Γ := Γ) entries curKey maxOoo trimSize) =
      ewHide e2eOpMacroLDyn e2eOpWCap
        (spqrPrevGcExpr (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
          (Γ := Γ) entries curKey maxOoo trimSize)
        (e2eEW entries + e2eEW curKey + e2eEW maxOoo + e2eEW trimSize + 2500000) :=
  eWeight_eq_hide (by e2e_wsimp [spqrPrevGcExpr, spqrPrevGcFuelExpr]; omega)

private theorem cw_spqrKeyAdvanceComp {Γ} (ctr0 next0 entries0 atIdx maxOoo) :
    e2eCW (P := P) (C := C) (K := K) (decT := decT) (encT := encT) sW qW
      (spqrKeyAdvanceComp (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
        I (Γ := Γ) ctr0 next0 entries0 atIdx maxOoo) =
      cwHide e2eOpMacroLDyn e2eOpWCap sW qW
        (spqrKeyAdvanceComp (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
          I (Γ := Γ) ctr0 next0 entries0 atIdx maxOoo)
        (e2eEW ctr0 + e2eEW next0 + e2eEW entries0 + e2eEW atIdx + e2eEW maxOoo + 3500000) :=
  cWeight_eq_hide (by
    e2e_wsimp [spqrKeyAdvanceComp, spqrKeyAdvanceFuelComp, spqrKeyAdvanceStep,
      cw_spqrChainNextKeyC, ew_spqrListRevExpr]
    simp only [ewHide_def, cwHide_def]; omega)

private theorem cw_spqrDirKeyComp {Γ} (recvDir atIdx maxJump maxOoo trimSize) :
    e2eCW (P := P) (C := C) (K := K) (decT := decT) (encT := encT) sW qW
      (spqrDirKeyComp (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
        I (Γ := Γ) recvDir atIdx maxJump maxOoo trimSize) =
      cwHide e2eOpMacroLDyn e2eOpWCap sW qW
        (spqrDirKeyComp (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
          I (Γ := Γ) recvDir atIdx maxJump maxOoo trimSize)
        (e2eEW recvDir + e2eEW atIdx + e2eEW maxJump + e2eEW maxOoo + e2eEW trimSize + 11500000) :=
  cWeight_eq_hide (by
    e2e_wsimp [spqrDirKeyComp, spqrDirKeyFwdComp, cw_spqrChainNextKeyC,
      ew_spqrPrevGetExpr, ew_spqrPrevGcExpr, cw_spqrKeyAdvanceComp]
    simp only [ewHide_def, cwHide_def]; omega)

private theorem cw_spqrChainRecvKeyComp {Γ} (ch epoch index) :
    e2eCW (P := P) (C := C) (K := K) (decT := decT) (encT := encT) sW qW
      (spqrChainRecvKeyComp (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
        I (Γ := Γ) ch epoch index) =
      cwHide e2eOpMacroLDyn e2eOpWCap sW qW
        (spqrChainRecvKeyComp (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
          I (Γ := Γ) ch epoch index)
        (e2eEW ch + e2eEW epoch + e2eEW index + 15500000) :=
  cWeight_eq_hide (by
    e2e_wsimp [spqrChainRecvKeyComp, spqrEpochIdxExpr, listGetExpr, listSetExpr, cw_spqrDirKeyComp]
    simp only [cwHide_def]; omega)

private theorem cw_spqrResolveChainComp {Γ} (vn? ch?) :
    e2eCW (P := P) (C := C) (K := K) (decT := decT) (encT := encT) sW qW
      (spqrResolveChainComp (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
        I (Γ := Γ) vn? ch?) =
      cwHide e2eOpMacroLDyn e2eOpWCap sW qW
        (spqrResolveChainComp (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
          I (Γ := Γ) vn? ch?)
        (e2eEW vn? + e2eEW ch? + 900000) :=
  cWeight_eq_hide (by
    e2e_wsimp [spqrResolveChainComp, cw_spqrChainFromVnC]
    simp only [cwHide_def]; omega)

private theorem cw_spqrAddEpochOptComp {Γ} (ch epSec?) :
    e2eCW (P := P) (C := C) (K := K) (decT := decT) (encT := encT) sW qW
      (spqrAddEpochOptComp (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
        I (Γ := Γ) ch epSec?) =
      cwHide e2eOpMacroLDyn e2eOpWCap sW qW
        (spqrAddEpochOptComp (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
          I (Γ := Γ) ch epSec?)
        (e2eEW ch + e2eEW epSec? + 1400000) :=
  cWeight_eq_hide (by
    e2e_wsimp [spqrAddEpochOptComp, cw_spqrChainAddEpochC]
    simp only [cwHide_def]; omega)

private theorem cw_spqrRunSendChainComp {Γ} (vn? ch? epSec? epoch) :
    e2eCW (P := P) (C := C) (K := K) (decT := decT) (encT := encT) sW qW
      (spqrRunSendChainComp (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
        I (Γ := Γ) vn? ch? epSec? epoch) =
      cwHide e2eOpMacroLDyn e2eOpWCap sW qW
        (spqrRunSendChainComp (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
          I (Γ := Γ) vn? ch? epSec? epoch)
        (e2eEW vn? + e2eEW ch? + e2eEW epSec? + e2eEW epoch + 7800000) :=
  cWeight_eq_hide (by
    e2e_wsimp [spqrRunSendChainComp, cw_spqrResolveChainComp, cw_spqrAddEpochOptComp,
      cw_spqrChainSendKeyComp]
    simp only [cwHide_def]; omega)

theorem spqrSendComp_cw_le {Γ}
    (e : Expr (e2eOps ℓ P C K decT encT) Γ (.prod (B 32) BV512)) :
    e2eCW sW qW (spqrSendComp I e) ≤ e2eEW e + 15000000 := by
  e2e_wsimp [spqrSendComp, cw_spqrNegotiateInitC, cw_spqrBraidSendC, cw_spqrRunSendChainComp]
  simp only [cwHide_def]; omega

private theorem cw_spqrRecvGreaterComp {Γ} (parts msgIdx) :
    e2eCW (P := P) (C := C) (K := K) (decT := decT) (encT := encT) sW qW
      (spqrRecvGreaterComp (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
        I (Γ := Γ) parts msgIdx) =
      cwHide e2eOpMacroLDyn e2eOpWCap sW qW
        (spqrRecvGreaterComp (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
          I (Γ := Γ) parts msgIdx)
        (e2eEW parts + e2eEW msgIdx + 18700000) :=
  cWeight_eq_hide (by
    e2e_wsimp [spqrRecvGreaterComp, cw_spqrResolveChainComp, cw_spqrChainRecvKeyComp]
    simp only [cwHide_def]; omega)

private theorem cw_spqrRecvPrepStateComp {Γ} (parts msgVer curVer stillNeg) :
    e2eCW (P := P) (C := C) (K := K) (decT := decT) (encT := encT) sW qW
      (spqrRecvPrepStateComp (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
        I (Γ := Γ) parts msgVer curVer stillNeg) =
      cwHide e2eOpMacroLDyn e2eOpWCap sW qW
        (spqrRecvPrepStateComp (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
          I (Γ := Γ) parts msgVer curVer stillNeg)
        (e2eEW parts + e2eEW msgVer + e2eEW curVer + e2eEW stillNeg + 2200000) :=
  cWeight_eq_hide (by
    e2e_wsimp [spqrRecvPrepStateComp, cw_spqrNegotiateInitC, cw_spqrResolveChainComp]
    simp only [cwHide_def]; omega)

private theorem cw_spqrRunRecvChainComp {Γ} (vn? ch? epSec? msgEpoch msgIdx) :
    e2eCW (P := P) (C := C) (K := K) (decT := decT) (encT := encT) sW qW
      (spqrRunRecvChainComp (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
        I (Γ := Γ) vn? ch? epSec? msgEpoch msgIdx) =
      cwHide e2eOpMacroLDyn e2eOpWCap sW qW
        (spqrRunRecvChainComp (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
          I (Γ := Γ) vn? ch? epSec? msgEpoch msgIdx)
        (e2eEW vn? + e2eEW ch? + e2eEW epSec? + e2eEW msgEpoch + e2eEW msgIdx + 18500000) :=
  cWeight_eq_hide (by
    e2e_wsimp [spqrRunRecvChainComp, cw_spqrResolveChainComp, cw_spqrAddEpochOptComp,
      cw_spqrChainRecvKeyComp]
    simp only [cwHide_def]; omega)

private theorem cw_spqrRecvV1BodyComp {Γ} (stateParts msgEp msgIdx msgRem) :
    e2eCW (P := P) (C := C) (K := K) (decT := decT) (encT := encT) sW qW
      (spqrRecvV1BodyComp (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
        I (Γ := Γ) stateParts msgEp msgIdx msgRem) =
      cwHide e2eOpMacroLDyn e2eOpWCap sW qW
        (spqrRecvV1BodyComp (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
          I (Γ := Γ) stateParts msgEp msgIdx msgRem)
        (e2eEW stateParts + e2eEW msgEp + e2eEW msgIdx + e2eEW msgRem + 21700000) :=
  cWeight_eq_hide (by
    e2e_wsimp [spqrRecvV1BodyComp, cw_spqrBraidRecvC, cw_spqrRunRecvChainComp]
    simp only [cwHide_def]; omega)

theorem spqrRecvComp_cw_le {Γ}
    (e : Expr (e2eOps ℓ P C K decT encT) Γ (.prod (B 32) (B 32))) :
    e2eCW sW qW (spqrRecvComp I e) ≤ e2eEW e + 47500000 := by
  e2e_wsimp [spqrRecvComp, isSomeE, cw_spqrRecvGreaterComp, cw_spqrRecvPrepStateComp,
    cw_spqrRecvV1BodyComp]
  simp only [cwHide_def]; omega

end SpqrWeights

section DrWeights
variable {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
  {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}

theorem ew_optBytes32LitE_le {Γ : List (Ty (e2eSig ℓ))} (opt : Option Bytes) :
    e2eEW (optBytes32LitE (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      (Γ := Γ) opt) ≤ 200000 := by
  cases opt <;> (e2e_wsimp [optBytes32LitE]; omega)

private theorem ew_sendAddrsE {Γ : List (Ty (e2eSig ℓ))}
    (isB : Expr (e2eOps ℓ P C K decT encT) Γ .bool) :
    e2eEW (sendAddrsE isB) = ewHide e2eOpMacroLDyn e2eOpWCap (sendAddrsE isB) (e2eEW isB + 450000) :=
  eWeight_eq_hide (by
    have h1 := ew_optBytes32LitE_le (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      (Γ := Γ) (CryptoVerification.E2E.serializedPartyAddresses
        CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse .A .B)
    have h2 := ew_optBytes32LitE_le (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      (Γ := Γ) (CryptoVerification.E2E.serializedPartyAddresses
        CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse .B .A)
    dsimp only [sendAddrsE, e2eEW] at h1 h2 ⊢
    rw [eWeight_ite]
    omega)

theorem ew_sendAddrsE_le {Γ : List (Ty (e2eSig ℓ))}
    (isB : Expr (e2eOps ℓ P C K decT encT) Γ .bool) :
    e2eEW (sendAddrsE isB) ≤ e2eEW isB + 450000 := by
  rw [ew_sendAddrsE, ewHide_def]; omega

private theorem ew_expectedAddrsE {Γ : List (Ty (e2eSig ℓ))}
    (isB : Expr (e2eOps ℓ P C K decT encT) Γ .bool) :
    e2eEW (expectedAddrsE isB) =
      ewHide e2eOpMacroLDyn e2eOpWCap (expectedAddrsE isB) (e2eEW isB + 450000) :=
  eWeight_eq_hide (by
    have h1 := ew_optBytes32LitE_le (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      (Γ := Γ) (CryptoVerification.E2E.serializedPartyAddresses
        CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse .A .B)
    have h2 := ew_optBytes32LitE_le (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      (Γ := Γ) (CryptoVerification.E2E.serializedPartyAddresses
        CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse .B .A)
    dsimp only [expectedAddrsE, e2eEW] at h1 h2 ⊢
    rw [eWeight_ite]
    omega)

theorem ew_expectedAddrsE_le {Γ : List (Ty (e2eSig ℓ))}
    (isB : Expr (e2eOps ℓ P C K decT encT) Γ .bool) :
    e2eEW (expectedAddrsE isB) ≤ e2eEW isB + 450000 := by
  rw [ew_expectedAddrsE, ewHide_def]; omega

private theorem ew_pushEvict5E {O' : Ops (e2eSig ℓ)} (opM opW : O'.Op → ℕ) {Γ t}
    (xs : Expr O' Γ (.list t)) (x : Expr O' Γ t) :
    eWeight opM opW (pushEvict5E xs x) =
      ewHide opM opW (pushEvict5E xs x) (eWeight opM opW xs + eWeight opM opW x + 400000) :=
  eWeight_eq_hide (by e2e_wsimp [pushEvict5E, drop1BE]; omega)

private theorem ew_getDZero5E {O' : Ops (e2eSig ℓ)} (opM opW : O'.Op → ℕ) {Γ}
    (cEps : Expr O' Γ (.list .nat)) (idx : Expr O' Γ .nat) :
    eWeight opM opW (getDZero5E cEps idx) =
      ewHide opM opW (getDZero5E cEps idx) (eWeight opM opW cEps + eWeight opM opW idx + 400000) :=
  eWeight_eq_hide (by e2e_wsimp [getDZero5E]; omega)

private theorem ew_findChainWithIdx5E {Γ}
    (rcs : Expr (e2eOps ℓ P C K decT encT) Γ (.list drRecvChainT))
    (their : Expr (e2eOps ℓ P C K decT encT) Γ PK) :
    e2eEW (findChainWithIdx5E rcs their) =
      ewHide e2eOpMacroLDyn e2eOpWCap (findChainWithIdx5E rcs their)
        (e2eEW rcs + e2eEW their + 500000) :=
  eWeight_eq_hide (by e2e_wsimp [findChainWithIdx5E]; omega)

private theorem ew_replaceFirstChain5E {Γ}
    (rcs : Expr (e2eOps ℓ P C K decT encT) Γ (.list drRecvChainT))
    (their : Expr (e2eOps ℓ P C K decT encT) Γ PK)
    (newRc : Expr (e2eOps ℓ P C K decT encT) Γ drRecvChainT) :
    e2eEW (replaceFirstChain5E rcs their newRc) =
      ewHide e2eOpMacroLDyn e2eOpWCap (replaceFirstChain5E rcs their newRc)
        (e2eEW rcs + e2eEW their + e2eEW newRc + 700000) :=
  eWeight_eq_hide (by e2e_wsimp [replaceFirstChain5E]; omega)

private theorem ew_takeSkippedFromListE {Γ}
    (mks : Expr (e2eOps ℓ P C K decT encT) Γ (.list (.prod BV256 U32)))
    (targetCtr : Expr (e2eOps ℓ P C K decT encT) Γ U32) :
    e2eEW (takeSkippedFromListE mks targetCtr) =
      ewHide e2eOpMacroLDyn e2eOpWCap (takeSkippedFromListE mks targetCtr)
        (e2eEW mks + e2eEW targetCtr + 800000) :=
  eWeight_eq_hide (by e2e_wsimp [takeSkippedFromListE]; omega)

private theorem cw_advanceSingleChainC {ι : Type} {T : OracleSpec ι}
    (I : Iface (e2eSig ℓ) T) (sW : I.smp.Samp → ℕ) (qW : I.Tag → ℕ) {Γ}
    (ckInit : Expr (e2eOps ℓ P C K decT encT) Γ (.prod BV256 U32))
    (mksInit : Expr (e2eOps ℓ P C K decT encT) Γ (.list (.prod BV256 U32)))
    (targetCtr : Expr (e2eOps ℓ P C K decT encT) Γ U32) :
    e2eCW sW qW (advanceSingleChainC I ckInit mksInit targetCtr) =
      cwHide e2eOpMacroLDyn e2eOpWCap sW qW (advanceSingleChainC I ckInit mksInit targetCtr)
        (e2eEW ckInit + e2eEW mksInit + e2eEW targetCtr + 2000000) :=
  cWeight_eq_hide (by e2e_wsimp [advanceSingleChainC]; omega)

private theorem ew_drSendPreE {Γ}
    (gE : Expr (e2eOps ℓ P C K decT encT) Γ GhostStT) :
    e2eEW (drSendPreE gE) = ewHide e2eOpMacroLDyn e2eOpWCap (drSendPreE gE) (e2eEW gE + 2500000) :=
  eWeight_eq_hide (by e2e_wsimp [drSendPreE, gpSc, gpVer, gpRemId, sessionVersionEffE]; omega)

private theorem ew_drSendPostE {Γ}
    (gE : Expr (e2eOps ℓ P C K decT encT) Γ GhostStT)
    (mE : Expr (e2eOps ℓ P C K decT encT) Γ PlainT)
    (partsE : Expr (e2eOps ℓ P C K decT encT) Γ ghostPartsT)
    (scE : Expr (e2eOps ℓ P C K decT encT) Γ drSenderChainT)
    (remIdE : Expr (e2eOps ℓ P C K decT encT) Γ IdKey)
    (pqOutE : Expr (e2eOps ℓ P C K decT encT) Γ (.prod (B 32) (.prod (.opt BV256) (B 32)))) :
    e2eEW (drSendPostE gE mE partsE scE remIdE pqOutE) =
      ewHide e2eOpMacroLDyn e2eOpWCap (drSendPostE gE mE partsE scE remIdE pqOutE)
        (e2eEW gE + e2eEW mE + e2eEW partsE + e2eEW scE + e2eEW remIdE + e2eEW pqOutE + 9000000) :=
  eWeight_eq_hide (by
    e2e_wsimp [drSendPostE, sendsInE, gpIsB, gpVer, gpLocId, gpRemId, gpRk, gpPrevCtr, gpPend,
      gpEp, gpCEps, gpRcs, gpMk, sessionVersionEffE, ew_sendAddrsE]
    simp only [ewHide_def]; omega)

theorem drSendC_spqr_cw_le {ι : Type} {T : OracleSpec ι} (I : Iface (e2eSig ℓ) T)
    (sW : I.smp.Samp → ℕ) (qW : I.Tag → ℕ) {Γ}
    (e : Expr (e2eOps ℓ P C K decT encT) Γ (.prod GhostStT (.prod PlainT BV512))) :
    e2eCW sW qW (drSendC (spqrDslHooks ℓ P C K decT encT) I e) ≤ e2eEW e + 27500000 := by
  have hspqr := spqrSendComp_cw_le (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT)
    (encT := encT) I sW qW
    (.pair (gpPqSt (.fst .v0)) (.snd (.snd .v1)) :
      Expr (e2eOps ℓ P C K decT encT)
        (.prod ghostPartsT (.prod drSenderChainT IdKey) ::
          .prod GhostStT (.prod PlainT BV512) :: Γ) (.prod (B 32) BV512))
  e2e_wsimp [drSendC, spqrDslHooks, gpPqSt, ew_drSendPreE, ew_drSendPostE] at hspqr ⊢
  simp only [ewHide_def]; omega

private theorem ew_drRecvPreE {Γ}
    (gE : Expr (e2eOps ℓ P C K decT encT) Γ GhostStT)
    (cE : Expr (e2eOps ℓ P C K decT encT) Γ (B 32)) :
    e2eEW (drRecvPreE gE cE) =
      ewHide e2eOpMacroLDyn e2eOpWCap (drRecvPreE gE cE) (e2eEW gE + e2eEW cE + 2500000) :=
  eWeight_eq_hide (by e2e_wsimp [drRecvPreE, gpVer, gpRemId, sessionVersionEffE]; omega)

private theorem ew_drRecvDhStepE {Γ}
    (partsE : Expr (e2eOps ℓ P C K decT encT) Γ ghostPartsT)
    (theirE : Expr (e2eOps ℓ P C K decT encT) Γ PK)
    (rcCoinsE : Expr (e2eOps ℓ P C K decT encT) Γ BV256) :
    e2eEW (drRecvDhStepE partsE theirE rcCoinsE) =
      ewHide e2eOpMacroLDyn e2eOpWCap (drRecvDhStepE partsE theirE rcCoinsE)
        (e2eEW partsE + e2eEW theirE + e2eEW rcCoinsE + 5000000) :=
  eWeight_eq_hide (by
    e2e_wsimp [drRecvDhStepE, gpSc, gpRk, gpRcs, gpEp, gpCEps, ew_pushEvict5E, ew_getDZero5E]
    simp only [ewHide_def]; omega)

private theorem ew_drRecvChainSetupE {Γ}
    (partsE : Expr (e2eOps ℓ P C K decT encT) Γ ghostPartsT)
    (theirE : Expr (e2eOps ℓ P C K decT encT) Γ PK)
    (rcCoinsE : Expr (e2eOps ℓ P C K decT encT) Γ BV256) :
    e2eEW (drRecvChainSetupE partsE theirE rcCoinsE) =
      ewHide e2eOpMacroLDyn e2eOpWCap (drRecvChainSetupE partsE theirE rcCoinsE)
        (e2eEW partsE + e2eEW theirE + e2eEW rcCoinsE + 8000000) :=
  eWeight_eq_hide (by
    e2e_wsimp [drRecvChainSetupE, gpRk, gpPrevCtr, gpSc, gpRcs, gpEp, gpCEps,
      ew_findChainWithIdx5E, ew_drRecvDhStepE, ew_getDZero5E]
    simp only [ewHide_def]; omega)

private theorem ew_drRecvTakeSkippedE {Γ} (theirE msgCtrE rcs1E activeE) :
    e2eEW (drRecvTakeSkippedE (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
        (Γ := Γ) theirE msgCtrE rcs1E activeE) =
      ewHide e2eOpMacroLDyn e2eOpWCap
        (drRecvTakeSkippedE (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
          (Γ := Γ) theirE msgCtrE rcs1E activeE)
        (e2eEW theirE + e2eEW msgCtrE + e2eEW rcs1E + e2eEW activeE + 2500000) :=
  eWeight_eq_hide (by
    e2e_wsimp [drRecvTakeSkippedE, ew_takeSkippedFromListE, ew_replaceFirstChain5E]
    simp only [ewHide_def]; omega)

private theorem ew_drRecvAfterAdvE {Γ} (theirE rcs1E advPairE) :
    e2eEW (drRecvAfterAdvE (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
        (Γ := Γ) theirE rcs1E advPairE) =
      ewHide e2eOpMacroLDyn e2eOpWCap
        (drRecvAfterAdvE (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
          (Γ := Γ) theirE rcs1E advPairE)
        (e2eEW theirE + e2eEW rcs1E + e2eEW advPairE + 1600000) :=
  eWeight_eq_hide (by
    e2e_wsimp [drRecvAfterAdvE, ew_replaceFirstChain5E]
    simp only [ewHide_def]; omega)

private theorem cw_drRecvConsumeC {ι : Type} {T : OracleSpec ι}
    (I : Iface (e2eSig ℓ) T) (sW : I.smp.Samp → ℕ) (qW : I.Tag → ℕ) {Γ}
    (theirE msgCtrE rcs1E activeE) :
    e2eCW sW qW (drRecvConsumeC (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
        I (Γ := Γ) theirE msgCtrE rcs1E activeE) =
      cwHide e2eOpMacroLDyn e2eOpWCap sW qW
        (drRecvConsumeC (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
          I (Γ := Γ) theirE msgCtrE rcs1E activeE)
        (e2eEW theirE + e2eEW msgCtrE + e2eEW rcs1E + e2eEW activeE + 6800000) :=
  cWeight_eq_hide (by
    e2e_wsimp [drRecvConsumeC, ew_drRecvTakeSkippedE, cw_advanceSingleChainC, ew_drRecvAfterAdvE]
    simp only [ewHide_def, cwHide_def]; omega)

private theorem ew_drRecvFinishE {Γ}
    (cE partsE remIdE msgCtrE msgCtE midE consOutE pqOutE) :
    e2eEW (drRecvFinishE (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
        (Γ := Γ) cE partsE remIdE msgCtrE msgCtE midE consOutE pqOutE) =
      ewHide e2eOpMacroLDyn e2eOpWCap
        (drRecvFinishE (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
          (Γ := Γ) cE partsE remIdE msgCtrE msgCtE midE consOutE pqOutE)
        (e2eEW cE + e2eEW partsE + e2eEW remIdE + e2eEW msgCtrE + e2eEW msgCtE +
          e2eEW midE + e2eEW consOutE + e2eEW pqOutE + 6500000) :=
  eWeight_eq_hide (by
    e2e_wsimp [drRecvFinishE, gpIsB, gpVer, gpLocId, gpRemId, gpMk,
      ew_expectedAddrsE, ew_pushEvict5E, ew_getDZero5E]
    simp only [ewHide_def]; omega)

theorem drReceiveC_spqr_cw_le {ι : Type} {T : OracleSpec ι}
    (I : Iface (e2eSig ℓ) T) (sW : I.smp.Samp → ℕ) (qW : I.Tag → ℕ) {Γ}
    (e : Expr (e2eOps ℓ P C K decT encT) Γ (.prod GhostStT (.prod (B 32) BV256))) :
    e2eCW sW qW (drReceiveC (spqrDslHooks ℓ P C K decT encT) I e) ≤ e2eEW e + 75000000 := by
  let tIn : Ty (e2eSig ℓ) := .prod GhostStT (.prod (B 32) BV256)
  let tPreVal : Ty (e2eSig ℓ) := .prod ghostPartsT (.prod IdKey (drRecvMsgT ℓ))
  let tSetVal : Ty (e2eSig ℓ) := .prod (drRatchetMidT ℓ) (drChainActiveT ℓ)
  let tConsVal : Ty (e2eSig ℓ) := .prod (.prod BV256 U32) (.list drRecvChainT)
  have hspqr := spqrRecvComp_cw_le (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT)
    (encT := encT) I sW qW
    (.pair (gpPqSt (.fst .v3)) (.snd (.snd (.snd (.snd (.snd .v3))))) :
      Expr (e2eOps ℓ P C K decT encT)
        (tConsVal :: drRecvConsumeOutT ℓ :: tSetVal :: tPreVal :: tIn :: Γ)
        (.prod (B 32) (B 32)))
  e2e_wsimp [drReceiveC, spqrDslHooks, gpPqSt, ew_drRecvPreE, ew_drRecvChainSetupE,
    cw_drRecvConsumeC, ew_drRecvFinishE] at hspqr ⊢
  simp only [ewHide_def, cwHide_def]; omega

theorem ew_ratchetKeyAdmissibleE {Γ : List (Ty (e2eSig ℓ))}
    (c : Expr (e2eOps ℓ P C K decT encT) Γ (B 32)) :
    e2eEW (ratchetKeyAdmissibleE c) = e2eEW c + 487816 :=
  e2eEW_e2eCurveOp .checkRatchetKeyOnCurve c

@[simp] theorem ew_recvResultRejE {O' : Ops (e2eSig ℓ)} (opM opW : O'.Op → ℕ)
    {Γ : List (Ty (e2eSig ℓ))} :
    eWeight opM opW (recvResultRejE (ℓ := ℓ) (O' := O') (Γ := Γ)) = 13888 := rfl

theorem ew_recvResultAccE_le {O' : Ops (e2eSig ℓ)} (opM opW : O'.Op → ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (t i : Expr O' Γ .nat) (m? : Expr O' Γ (.opt PlainT)) :
    eWeight opM opW (recvResultAccE t i m?) ≤
      eWeight opM opW t + eWeight opM opW i + eWeight opM opW m? + 50000 := by
  e2e_wsimp [recvResultAccE]; omega

theorem ew_smRWireE_le {O' : Ops (e2eSig ℓ)} (opM opW : O'.Op → ℕ) {stT : Ty (e2eSig ℓ)}
    {Γ : List (Ty (e2eSig ℓ))} (w? : Expr O' Γ (.opt (B 32))) :
    eWeight opM opW (smRWireE (stT := stT) w?) ≤ eWeight opM opW w? + 40000 := by
  e2e_wsimp [smRWireE]; omega

theorem ew_smRRecvE_le {O' : Ops (e2eSig ℓ)} (opM opW : O'.Op → ℕ) {stT : Ty (e2eSig ℓ)}
    {Γ : List (Ty (e2eSig ℓ))} (rr? : Expr O' Γ (.opt recvResultT)) :
    eWeight opM opW (smRRecvE (stT := stT) rr?) ≤ eWeight opM opW rr? + 50000 := by
  e2e_wsimp [smRRecvE]; omega

theorem ew_smRCorrE_le {O' : Ops (e2eSig ℓ)} (opM opW : O'.Op → ℕ) {stT : Ty (e2eSig ℓ)}
    {Γ : List (Ty (e2eSig ℓ))} (st? : Expr O' Γ (.opt stT)) :
    eWeight opM opW (smRCorrE st?) ≤ eWeight opM opW st? + 50000 := by
  e2e_wsimp [smRCorrE]; omega

private theorem ew_e2eInitGsE {O' : Ops (e2eSig ℓ)} (opM opW : O'.Op → ℕ) {Γ}
    (stA stB : Expr O' Γ GhostStT) (b : Expr O' Γ .bool) :
    eWeight opM opW (e2eInitGsE stA stB b) =
      ewHide opM opW (e2eInitGsE stA stB b)
        (eWeight opM opW stA + eWeight opM opW stB + eWeight opM opW b + 350000) :=
  eWeight_eq_hide (by e2e_wsimp [e2eInitGsE, e2eGsMk]; omega)

theorem ew_e2eInitGsE_le {O' : Ops (e2eSig ℓ)} (opM opW : O'.Op → ℕ) {Γ}
    (stA stB : Expr O' Γ GhostStT) (b : Expr O' Γ .bool) :
    eWeight opM opW (e2eInitGsE stA stB b) ≤
      eWeight opM opW stA + eWeight opM opW stB + eWeight opM opW b + 350000 := by
  rw [ew_e2eInitGsE, ewHide_def]; omega

private theorem ew_e2eGsSetWin {O' : Ops (e2eSig ℓ)} (opM opW : O'.Op → ℕ) {Γ}
    (s : Expr O' Γ (e2eGsTy ℓ)) (w : Expr O' Γ .bool) :
    eWeight opM opW (e2eGsSetWin s w) =
      ewHide opM opW (e2eGsSetWin s w) (eWeight opM opW s + eWeight opM opW w + 1200000) :=
  eWeight_eq_hide (by
    e2e_wsimp [e2eGsSetWin, e2eGsMk, e2eGsSt, e2eGsB, e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans,
      e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs]; omega)

theorem ew_e2eGsSetWin_le {O' : Ops (e2eSig ℓ)} (opM opW : O'.Op → ℕ) {Γ}
    (s : Expr O' Γ (e2eGsTy ℓ)) (w : Expr O' Γ .bool) :
    eWeight opM opW (e2eGsSetWin s w) ≤ eWeight opM opW s + eWeight opM opW w + 1200000 := by
  rw [ew_e2eGsSetWin, ewHide_def]; omega

private theorem ew_e2eSafeChE {O' : Ops (e2eSig ℓ)} (opM opW : O'.Op → ℕ) {Γ} (Δ : ℕ)
    (s : Expr O' Γ (e2eGsTy ℓ)) (p : Expr O' Γ .bool) :
    eWeight opM opW (e2eSafeChE Δ s p) =
      ewHide opM opW (e2eSafeChE Δ s p) (eWeight opM opW s + eWeight opM opW p + 400000) :=
  eWeight_eq_hide (by e2e_wsimp [e2eSafeChE, healedByE, leN, e2eGsTL, e2eGsEpoch, pGet]; omega)

theorem ew_e2eSafeChE_le {O' : Ops (e2eSig ℓ)} (opM opW : O'.Op → ℕ) {Γ} (Δ : ℕ)
    (s : Expr O' Γ (e2eGsTy ℓ)) (p : Expr O' Γ .bool) :
    eWeight opM opW (e2eSafeChE Δ s p) ≤ eWeight opM opW s + eWeight opM opW p + 400000 := by
  rw [ew_e2eSafeChE, ewHide_def]; omega

private theorem ew_e2eSafeInjE {O' : Ops (e2eSig ℓ)} (opM opW : O'.Op → ℕ) {Γ} (Δ : ℕ)
    (s : Expr O' Γ (e2eGsTy ℓ)) :
    eWeight opM opW (e2eSafeInjE Δ s) =
      ewHide opM opW (e2eSafeInjE Δ s) (eWeight opM opW s + 450000) :=
  eWeight_eq_hide (by e2e_wsimp [e2eSafeInjE, healedByE, leN, minN, e2eGsTL, e2eGsEpoch]; omega)

theorem ew_e2eSafeInjE_le {O' : Ops (e2eSig ℓ)} (opM opW : O'.Op → ℕ) {Γ} (Δ : ℕ)
    (s : Expr O' Γ (e2eGsTy ℓ)) :
    eWeight opM opW (e2eSafeInjE Δ s) ≤ eWeight opM opW s + 450000 := by
  rw [ew_e2eSafeInjE, ewHide_def]; omega

private theorem ew_e2eLeakE {O' : Ops (e2eSig ℓ)} (opM opW : O'.Op → ℕ) {Γ}
    (s : Expr O' Γ (e2eGsTy ℓ)) (l : Expr O' Γ .nat) :
    eWeight opM opW (e2eLeakE s l) =
      ewHide opM opW (e2eLeakE s l) (eWeight opM opW s + eWeight opM opW l + 1600000) :=
  eWeight_eq_hide (by
    e2e_wsimp [e2eLeakE, maxOptE, maxN, leN, e2eGsMk, e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch,
      e2eGsIdx, e2eGsTL, e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks,
      e2eGsCorrs]; omega)

theorem ew_e2eLeakE_le {O' : Ops (e2eSig ℓ)} (opM opW : O'.Op → ℕ) {Γ}
    (s : Expr O' Γ (e2eGsTy ℓ)) (l : Expr O' Γ .nat) :
    eWeight opM opW (e2eLeakE s l) ≤ eWeight opM opW s + eWeight opM opW l + 1600000 := by
  rw [ew_e2eLeakE, ewHide_def]; omega

private theorem ew_e2eEpMgmtE {O' : Ops (e2eSig ℓ)} (opM opW : O'.Op → ℕ) {Γ}
    (Δ qep : ℕ) (s : Expr O' Γ (e2eGsTy ℓ)) (p bad : Expr O' Γ .bool) :
    eWeight opM opW (e2eEpMgmtE Δ qep s p bad) =
      ewHide opM opW (e2eEpMgmtE Δ qep s p bad)
        (eWeight opM opW s + eWeight opM opW p + eWeight opM opW bad + 5000000) :=
  eWeight_eq_hide (by
    e2e_wsimp [e2eEpMgmtE, sendsInE, pGet, pSet, e2eGsMk, e2eGsSt, e2eGsB, e2eGsWin,
      e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsMaxAcc,
      e2eGsLeaks, e2eGsCorrs, ew_e2eLeakE, ew_e2eSafeChE]
    simp only [ewHide_def]; omega)

theorem ew_e2eEpMgmtE_le {O' : Ops (e2eSig ℓ)} (opM opW : O'.Op → ℕ) {Γ}
    (Δ qep : ℕ) (s : Expr O' Γ (e2eGsTy ℓ)) (p bad : Expr O' Γ .bool) :
    eWeight opM opW (e2eEpMgmtE Δ qep s p bad) ≤
      eWeight opM opW s + eWeight opM opW p + eWeight opM opW bad + 5000000 := by
  rw [ew_e2eEpMgmtE, ewHide_def]; omega

private theorem ew_e2eCompContainsE {O' : Ops (e2eSig ℓ)} (opM opW : O'.Op → ℕ) {Γ}
    (q : ℕ) (s : Expr O' Γ (e2eGsTy ℓ)) (pos : Expr O' Γ posTy) :
    eWeight opM opW (e2eCompContainsE q s pos) =
      ewHide opM opW (e2eCompContainsE q s pos)
        (eWeight opM opW s + eWeight opM opW pos + 600000) :=
  eWeight_eq_hide (by
    e2e_wsimp [e2eCompContainsE, e2eGsComp, posEq, posSender, posEpoch, posIdx, boolEq]; omega)

theorem ew_e2eCompContainsE_le {O' : Ops (e2eSig ℓ)} (opM opW : O'.Op → ℕ) {Γ}
    (q : ℕ) (s : Expr O' Γ (e2eGsTy ℓ)) (pos : Expr O' Γ posTy) :
    eWeight opM opW (e2eCompContainsE q s pos) ≤
      eWeight opM opW s + eWeight opM opW pos + 600000 := by
  rw [ew_e2eCompContainsE, ewHide_def]; omega

private theorem ew_e2eChallContainsE {O' : Ops (e2eSig ℓ)} (opM opW : O'.Op → ℕ) {Γ}
    (q : ℕ) (s : Expr O' Γ (e2eGsTy ℓ)) (pos : Expr O' Γ posTy) :
    eWeight opM opW (e2eChallContainsE q s pos) =
      ewHide opM opW (e2eChallContainsE q s pos)
        (eWeight opM opW s + eWeight opM opW pos + 600000) :=
  eWeight_eq_hide (by
    e2e_wsimp [e2eChallContainsE, e2eGsChall, posEq, posSender, posEpoch, posIdx, boolEq]; omega)

theorem ew_e2eChallContainsE_le {O' : Ops (e2eSig ℓ)} (opM opW : O'.Op → ℕ) {Γ}
    (q : ℕ) (s : Expr O' Γ (e2eGsTy ℓ)) (pos : Expr O' Γ posTy) :
    eWeight opM opW (e2eChallContainsE q s pos) ≤
      eWeight opM opW s + eWeight opM opW pos + 600000 := by
  rw [ew_e2eChallContainsE, ewHide_def]; omega

private theorem ew_e2eRecordE {O' : Ops (e2eSig ℓ)} (opM opW : O'.Op → ℕ) {Γ}
    (q Δ : ℕ) (s : Expr O' Γ (e2eGsTy ℓ)) (p : Expr O' Γ .bool) (st' : Expr O' Γ GhostStT)
    (pos : Expr O' Γ posTy) (msg : Expr O' Γ PlainT) (ct : Expr O' Γ (B 32))
    (isChall : Expr O' Γ .bool) :
    eWeight opM opW (e2eRecordE q Δ s p st' pos msg ct isChall) =
      ewHide opM opW (e2eRecordE q Δ s p st' pos msg ct isChall)
        (eWeight opM opW s + eWeight opM opW p + eWeight opM opW st' + eWeight opM opW pos +
          eWeight opM opW msg + eWeight opM opW ct + eWeight opM opW isChall + 4900000) :=
  eWeight_eq_hide (by
    e2e_wsimp [e2eRecordE, e2eGsMk, e2eRecMk, e2eRecPos, e2eRecMsg, e2eRecCt, e2eRecComp,
      e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans, e2eGsChall,
      e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs, pSet, posEq, posSender, posEpoch,
      posIdx, boolEq, orE, ew_e2eCompContainsE, ew_e2eChallContainsE, ew_e2eSafeChE]
    simp only [ewHide_def]; omega)

theorem ew_e2eRecordE_le {O' : Ops (e2eSig ℓ)} (opM opW : O'.Op → ℕ) {Γ}
    (q Δ : ℕ) (s : Expr O' Γ (e2eGsTy ℓ)) (p : Expr O' Γ .bool) (st' : Expr O' Γ GhostStT)
    (pos : Expr O' Γ posTy) (msg : Expr O' Γ PlainT) (ct : Expr O' Γ (B 32))
    (isChall : Expr O' Γ .bool) :
    eWeight opM opW (e2eRecordE q Δ s p st' pos msg ct isChall) ≤
      eWeight opM opW s + eWeight opM opW p + eWeight opM opW st' + eWeight opM opW pos +
        eWeight opM opW msg + eWeight opM opW ct + eWeight opM opW isChall + 4900000 := by
  rw [ew_e2eRecordE, ewHide_def]; omega

private theorem ew_e2eDeleteE {O' : Ops (e2eSig ℓ)} (opM opW : O'.Op → ℕ) {Γ}
    (q : ℕ) (s : Expr O' Γ (e2eGsTy ℓ)) (pos : Expr O' Γ posTy) :
    eWeight opM opW (e2eDeleteE q s pos) =
      ewHide opM opW (e2eDeleteE q s pos)
        (eWeight opM opW s + eWeight opM opW pos + 2500000) :=
  eWeight_eq_hide (by
    e2e_wsimp [e2eDeleteE, e2eGsMk, e2eRecPos, e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx,
      e2eGsTL, e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs,
      posEq, posSender, posEpoch, posIdx, boolEq]; omega)

theorem ew_e2eDeleteE_le {O' : Ops (e2eSig ℓ)} (opM opW : O'.Op → ℕ) {Γ}
    (q : ℕ) (s : Expr O' Γ (e2eGsTy ℓ)) (pos : Expr O' Γ posTy) :
    eWeight opM opW (e2eDeleteE q s pos) ≤ eWeight opM opW s + eWeight opM opW pos + 2500000 := by
  rw [ew_e2eDeleteE, ewHide_def]; omega

private theorem ew_e2eTrivialE {O' : Ops (e2eSig ℓ)} (opM opW : O'.Op → ℕ) {Γ}
    (q Δ : ℕ) (s : Expr O' Γ (e2eGsTy ℓ)) (pos : Expr O' Γ posTy) :
    eWeight opM opW (e2eTrivialE q Δ s pos) =
      ewHide opM opW (e2eTrivialE q Δ s pos)
        (eWeight opM opW s + eWeight opM opW pos + 1900000) :=
  eWeight_eq_hide (by
    e2e_wsimp [e2eTrivialE, e2eGsTrans, e2eGsTL, e2eRecPos, healedByE, leN, posEq, posSender,
      posEpoch, posIdx, boolEq, orE, ew_e2eCompContainsE, ew_e2eChallContainsE]
    simp only [ewHide_def]; omega)

theorem ew_e2eTrivialE_le {O' : Ops (e2eSig ℓ)} (opM opW : O'.Op → ℕ) {Γ}
    (q Δ : ℕ) (s : Expr O' Γ (e2eGsTy ℓ)) (pos : Expr O' Γ posTy) :
    eWeight opM opW (e2eTrivialE q Δ s pos) ≤
      eWeight opM opW s + eWeight opM opW pos + 1900000 := by
  rw [ew_e2eTrivialE, ewHide_def]; omega

private theorem ew_e2eAcceptE {O' : Ops (e2eSig ℓ)} (opM opW : O'.Op → ℕ) {Γ}
    (q : ℕ) (s : Expr O' Γ (e2eGsTy ℓ)) (p : Expr O' Γ .bool) (st' : Expr O' Γ GhostStT)
    (pos : Expr O' Γ posTy) :
    eWeight opM opW (e2eAcceptE q s p st' pos) =
      ewHide opM opW (e2eAcceptE q s p st' pos)
        (eWeight opM opW s + eWeight opM opW p + eWeight opM opW st' + 2 * eWeight opM opW pos +
          5900000) :=
  eWeight_eq_hide (by
    e2e_wsimp [e2eAcceptE, e2eGsMk, e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL,
      e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs, pSet, pGet,
      maxAccSet, maxAccGet, maxN, leN, posEpoch, posIdx, ew_e2eDeleteE, ew_e2eTrivialE]
    simp only [ewHide_def]; omega)

theorem ew_e2eAcceptE_le {O' : Ops (e2eSig ℓ)} (opM opW : O'.Op → ℕ) {Γ}
    (q : ℕ) (s : Expr O' Γ (e2eGsTy ℓ)) (p : Expr O' Γ .bool) (st' : Expr O' Γ GhostStT)
    (pos : Expr O' Γ posTy) :
    eWeight opM opW (e2eAcceptE q s p st' pos) ≤
      eWeight opM opW s + eWeight opM opW p + eWeight opM opW st' + 2 * eWeight opM opW pos +
        5900000 := by
  rw [ew_e2eAcceptE, ewHide_def]; omega

private theorem ew_e2eCorrAllowedE {O' : Ops (e2eSig ℓ)} (opM opW : O'.Op → ℕ) {Γ}
    (q : ℕ) (s : Expr O' Γ (e2eGsTy ℓ)) (p : Expr O' Γ .bool) :
    eWeight opM opW (e2eCorrAllowedE q s p) =
      ewHide opM opW (e2eCorrAllowedE q s p)
        (eWeight opM opW s + eWeight opM opW p + 1200000) :=
  eWeight_eq_hide (by
    e2e_wsimp [e2eCorrAllowedE, e2eGsChall, e2eGsTrans, e2eRecPos, e2eRecComp, posSender,
      otherE, boolEq]; omega)

theorem ew_e2eCorrAllowedE_le {O' : Ops (e2eSig ℓ)} (opM opW : O'.Op → ℕ) {Γ}
    (q : ℕ) (s : Expr O' Γ (e2eGsTy ℓ)) (p : Expr O' Γ .bool) :
    eWeight opM opW (e2eCorrAllowedE q s p) ≤ eWeight opM opW s + eWeight opM opW p + 1200000 := by
  rw [ew_e2eCorrAllowedE, ewHide_def]; omega

private theorem ew_e2eAfterCorrAllowedE {O' : Ops (e2eSig ℓ)} (opM opW : O'.Op → ℕ) {Γ}
    (s : Expr O' Γ (e2eGsTy ℓ)) (p : Expr O' Γ .bool) :
    eWeight opM opW (e2eAfterCorrAllowedE s p) =
      ewHide opM opW (e2eAfterCorrAllowedE s p)
        (eWeight opM opW s + eWeight opM opW p + 4000000) :=
  eWeight_eq_hide (by
    e2e_wsimp [e2eAfterCorrAllowedE, maxN, leN, pGet, e2eGsMk, e2eGsSt, e2eGsB, e2eGsWin,
      e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsMaxAcc,
      e2eGsLeaks, e2eGsCorrs, ew_e2eLeakE, ew_e2eCorrAllowedE]
    simp only [ewHide_def]; omega)

theorem ew_e2eAfterCorrAllowedE_le {O' : Ops (e2eSig ℓ)} (opM opW : O'.Op → ℕ) {Γ}
    (s : Expr O' Γ (e2eGsTy ℓ)) (p : Expr O' Γ .bool) :
    eWeight opM opW (e2eAfterCorrAllowedE s p) ≤
      eWeight opM opW s + eWeight opM opW p + 4000000 := by
  rw [ew_e2eAfterCorrAllowedE, ewHide_def]; omega

private theorem ew_e2eInWindowE {O' : Ops (e2eSig ℓ)} (opM opW : O'.Op → ℕ) {Γ}
    (s : Expr O' Γ (e2eGsTy ℓ)) (p : Expr O' Γ .bool) :
    eWeight opM opW (e2eInWindowE s p) =
      ewHide opM opW (e2eInWindowE s p) (eWeight opM opW s + eWeight opM opW p + 400000) :=
  eWeight_eq_hide (by e2e_wsimp [e2eInWindowE, sendsInE, pGet, e2eGsEpoch]; omega)

theorem ew_e2eInWindowE_le {O' : Ops (e2eSig ℓ)} (opM opW : O'.Op → ℕ) {Γ}
    (s : Expr O' Γ (e2eGsTy ℓ)) (p : Expr O' Γ .bool) :
    eWeight opM opW (e2eInWindowE s p) ≤ eWeight opM opW s + eWeight opM opW p + 400000 := by
  rw [ew_e2eInWindowE, ewHide_def]; omega

private theorem ew_e2eSendOKE {O' : Ops (e2eSig ℓ)} (opM opW : O'.Op → ℕ) {Γ}
    (s : Expr O' Γ (e2eGsTy ℓ)) (p : Expr O' Γ .bool) :
    eWeight opM opW (e2eSendOKE s p) =
      ewHide opM opW (e2eSendOKE s p) (eWeight opM opW s + eWeight opM opW p + 300000) :=
  eWeight_eq_hide (by e2e_wsimp [e2eSendOKE, e2eGsEpoch]; omega)

theorem ew_e2eSendOKE_le {O' : Ops (e2eSig ℓ)} (opM opW : O'.Op → ℕ) {Γ}
    (s : Expr O' Γ (e2eGsTy ℓ)) (p : Expr O' Γ .bool) :
    eWeight opM opW (e2eSendOKE s p) ≤ eWeight opM opW s + eWeight opM opW p + 300000 := by
  rw [ew_e2eSendOKE, ewHide_def]; omega

private theorem ew_e2eCorrOKE {O' : Ops (e2eSig ℓ)} (opM opW : O'.Op → ℕ) {Γ}
    (s : Expr O' Γ (e2eGsTy ℓ)) (p : Expr O' Γ .bool) :
    eWeight opM opW (e2eCorrOKE s p) =
      ewHide opM opW (e2eCorrOKE s p) (eWeight opM opW s + eWeight opM opW p + 700000) :=
  eWeight_eq_hide (by e2e_wsimp [e2eCorrOKE, e2eGsEpoch]; omega)

theorem ew_e2eCorrOKE_le {O' : Ops (e2eSig ℓ)} (opM opW : O'.Op → ℕ) {Γ}
    (s : Expr O' Γ (e2eGsTy ℓ)) (p : Expr O' Γ .bool) :
    eWeight opM opW (e2eCorrOKE s p) ≤ eWeight opM opW s + eWeight opM opW p + 700000 := by
  rw [ew_e2eCorrOKE, ewHide_def]; omega

private theorem ew_e2eInTransitE {Γ} (q : ℕ)
    (s : Expr (e2eOps ℓ P C K decT encT) Γ (e2eGsTy ℓ))
    (qParty : Expr (e2eOps ℓ P C K decT encT) Γ .bool)
    (c : Expr (e2eOps ℓ P C K decT encT) Γ (B 32)) :
    e2eEW (e2eInTransitE q s qParty c) =
      ewHide e2eOpMacroLDyn e2eOpWCap (e2eInTransitE q s qParty c)
        (e2eEW s + e2eEW qParty + e2eEW c + 800000) :=
  eWeight_eq_hide (by
    e2e_wsimp [e2eInTransitE, e2eGsTrans, e2eRecPos, e2eRecCt, posSender, boolEq, bytesEqE]; omega)

theorem ew_e2eInTransitE_le {Γ} (q : ℕ)
    (s : Expr (e2eOps ℓ P C K decT encT) Γ (e2eGsTy ℓ))
    (qParty : Expr (e2eOps ℓ P C K decT encT) Γ .bool)
    (c : Expr (e2eOps ℓ P C K decT encT) Γ (B 32)) :
    e2eEW (e2eInTransitE q s qParty c) ≤ e2eEW s + e2eEW qParty + e2eEW c + 800000 := by
  rw [ew_e2eInTransitE, ewHide_def]; omega

local macro "dr_arm_wsimp" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" loc:Lean.Parser.Tactic.location : tactic =>
  `(tactic| e2e_wsimp [ew_ratchetKeyAdmissibleE, ew_recvResultRejE, ew_e2eInitGsE, ew_e2eGsSetWin,
    ew_e2eSafeChE, ew_e2eSafeInjE, ew_e2eLeakE, ew_e2eEpMgmtE, ew_e2eCompContainsE,
    ew_e2eChallContainsE, ew_e2eRecordE, ew_e2eDeleteE, ew_e2eAcceptE, ew_e2eTrivialE,
    ew_e2eCorrAllowedE, ew_e2eAfterCorrAllowedE, ew_e2eInWindowE, ew_e2eSendOKE, ew_e2eCorrOKE,
    ew_e2eInTransitE, $xs,*] $loc)

theorem drTrArmC_spqr_cw_le {ι : Type} {T : OracleSpec ι} {I : Iface (e2eSig ℓ) T}
    (sW : I.smp.Samp → ℕ) (qW : I.Tag → ℕ)
    (coins : E2ECoinSamplers ℓ P C K decT encT I)
    (h512 : ∀ {Γ}, e2eCW sW qW (coins.draw512 (Γ := Γ)) ≤ 50000)
    (q Δ qep : ℕ) {Γ}
    (gsE : Expr (e2eOps ℓ P C K decT encT) Γ (e2eGsTy ℓ))
    (trArg : Expr (e2eOps ℓ P C K decT encT) Γ (.prod .bool (.prod PlainT (.opt BV512)))) :
    e2eCW sW qW (drTrArmC (spqrDslHooks ℓ P C K decT encT) coins q Δ qep gsE trArg) ≤
      e2eEW gsE + e2eEW trArg + 43000000 := by
  let t0 : Ty (e2eSig ℓ) := .prod (e2eGsTy ℓ) (.prod .bool (.prod PlainT (.opt BV512)))
  let t1 : Ty (e2eSig ℓ) := .prod BV512 .bool
  have hd := h512 (Γ := t0 :: Γ)
  have hsend := drSendC_spqr_cw_le (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT)
    (encT := encT) I sW qW
    (.pair (pGet (e2eGsSt .v0) (.fst (.snd .v2))) (.pair (.fst (.snd (.snd .v2))) (.fst .v1)) :
      Expr (e2eOps ℓ P C K decT encT) (e2eGsTy ℓ :: t1 :: t0 :: Γ)
        (.prod GhostStT (.prod PlainT BV512)))
  dr_arm_wsimp [drTrArmC, e2eSamIfNec512C, orE, e2eGsWin, smRWireE, pGet, e2eGsSt, e2eGsEpoch,
    e2eGsIdx] at hsend hd ⊢
  simp only [ewHide_def]; omega

theorem drChArmC_spqr_cw_le {ι : Type} {T : OracleSpec ι} {I : Iface (e2eSig ℓ) T}
    (sW : I.smp.Samp → ℕ) (qW : I.Tag → ℕ)
    (coins : E2ECoinSamplers ℓ P C K decT encT I)
    (h512 : ∀ {Γ}, e2eCW sW qW (coins.draw512 (Γ := Γ)) ≤ 50000)
    (q Δ qep : ℕ) {Γ}
    (gsE : Expr (e2eOps ℓ P C K decT encT) Γ (e2eGsTy ℓ))
    (chArg : Expr (e2eOps ℓ P C K decT encT) Γ
      (.prod .bool (.prod PlainT (.prod PlainT (.opt BV512))))) :
    e2eCW sW qW (drChArmC (spqrDslHooks ℓ P C K decT encT) coins q Δ qep gsE chArg) ≤
      e2eEW gsE + e2eEW chArg + 44000000 := by
  let t0 : Ty (e2eSig ℓ) :=
    .prod (e2eGsTy ℓ) (.prod .bool (.prod PlainT (.prod PlainT (.opt BV512))))
  let t1 : Ty (e2eSig ℓ) := .prod BV512 .bool
  have hd := h512 (Γ := t0 :: Γ)
  have hsend := drSendC_spqr_cw_le (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT)
    (encT := encT) I sW qW
    (.pair (pGet (e2eGsSt .v0) (.fst (.snd .v2)))
      (.pair (.ite (e2eGsB (.fst .v2)) (.fst (.snd (.snd (.snd .v2)))) (.fst (.snd (.snd .v2))))
        (.fst .v1)) :
      Expr (e2eOps ℓ P C K decT encT) (e2eGsTy ℓ :: t1 :: t0 :: Γ)
        (.prod GhostStT (.prod PlainT BV512)))
  dr_arm_wsimp [drChArmC, e2eSamIfNec512C, orE, e2eGsWin, e2eGsB, smRWireE, pGet, e2eGsSt,
    e2eGsEpoch, e2eGsIdx] at hsend hd ⊢
  simp only [ewHide_def]; omega

theorem drDlArmC_spqr_cw_le {ι : Type} {T : OracleSpec ι} {I : Iface (e2eSig ℓ) T}
    (sW : I.smp.Samp → ℕ) (qW : I.Tag → ℕ)
    (coins : E2ECoinSamplers ℓ P C K decT encT I)
    (h256 : ∀ {Γ}, e2eCW sW qW (coins.draw256 (Γ := Γ)) ≤ 50000)
    (q : ℕ) {Γ}
    (gsE : Expr (e2eOps ℓ P C K decT encT) Γ (e2eGsTy ℓ))
    (dlArg : Expr (e2eOps ℓ P C K decT encT) Γ (.prod .bool (B 32))) :
    e2eCW sW qW (drDlArmC (spqrDslHooks ℓ P C K decT encT) coins q gsE dlArg) ≤
      e2eEW gsE + e2eEW dlArg + 90000000 := by
  have hd := h256 (Γ := e2eRecTy ℓ :: .prod (e2eGsTy ℓ) (.prod .bool (B 32)) :: Γ)
  have hrecv := drReceiveC_spqr_cw_le (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT)
    (encT := encT) I sW qW
    (.pair (pGet (e2eGsSt (.fst .v2)) (.fst (.snd .v2))) (.pair (.snd (.snd .v2)) .v0) :
      Expr (e2eOps ℓ P C K decT encT)
        (BV256 :: e2eRecTy ℓ :: .prod (e2eGsTy ℓ) (.prod .bool (B 32)) :: Γ)
        (.prod GhostStT (.prod (B 32) BV256)))
  dr_arm_wsimp [drDlArmC, e2eGsWin, otherE, smRRecvE, recvResultRejE, recvResultAccE, e2eRecPos,
    pGet, e2eGsSt] at hrecv hd ⊢
  simp only [ewHide_def]; omega

theorem drIjArmC_spqr_cw_le {ι : Type} {T : OracleSpec ι} {I : Iface (e2eSig ℓ) T}
    (sW : I.smp.Samp → ℕ) (qW : I.Tag → ℕ)
    (coins : E2ECoinSamplers ℓ P C K decT encT I)
    (h256 : ∀ {Γ}, e2eCW sW qW (coins.draw256 (Γ := Γ)) ≤ 50000)
    (q Δ qep : ℕ) {Γ}
    (gsE : Expr (e2eOps ℓ P C K decT encT) Γ (e2eGsTy ℓ))
    (ijArg : Expr (e2eOps ℓ P C K decT encT) Γ (.prod .bool (B 32))) :
    e2eCW sW qW (drIjArmC (spqrDslHooks ℓ P C K decT encT) coins q Δ qep gsE ijArg) ≤
      e2eEW gsE + e2eEW ijArg + 93000000 := by
  have hd := h256 (Γ := .prod (e2eGsTy ℓ) (.prod .bool (B 32)) :: Γ)
  have hrecv := drReceiveC_spqr_cw_le (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT)
    (encT := encT) I sW qW
    (.pair (pGet (e2eGsSt (.fst .v1)) (.fst (.snd .v1))) (.pair (.snd (.snd .v1)) .v0) :
      Expr (e2eOps ℓ P C K decT encT)
        (BV256 :: .prod (e2eGsTy ℓ) (.prod .bool (B 32)) :: Γ)
        (.prod GhostStT (.prod (B 32) BV256)))
  dr_arm_wsimp [drIjArmC, orE, isSomeE, otherE, e2eGsWin, smRRecvE, recvResultRejE, recvResultAccE,
    pGet, e2eGsSt] at hrecv hd ⊢
  simp only [ewHide_def]; omega

theorem drCrArmC_cw_le {ι : Type} {T : OracleSpec ι} {I : Iface (e2eSig ℓ) T}
    (sW : I.smp.Samp → ℕ) (qW : I.Tag → ℕ)
    (q : ℕ) {Γ}
    (gsE : Expr (e2eOps ℓ P C K decT encT) Γ (e2eGsTy ℓ))
    (crArg : Expr (e2eOps ℓ P C K decT encT) Γ .bool) :
    e2eCW sW qW (drCrArmC (I := I) q gsE crArg) ≤ e2eEW gsE + e2eEW crArg + 7500000 := by
  dr_arm_wsimp [drCrArmC, orE, e2eGsWin, smRCorrE, pGet, e2eGsSt] at ⊢
  simp only [ewHide_def]; omega

end DrWeights

section AtomicBridgeSimWeights

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

theorem spqrSendAtomicC_cw_le {ι : Type} {T : OracleSpec ι} (I' : Iface (atomicSig ℓ Pt) T)
    (sW : I'.smp.Samp → ℕ) (qW : I'.Tag → ℕ) {Γ}
    (inpE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.prod (ReductionDsl.B 32) ReductionDsl.BV512)) :
    sessCW sW qW (spqrSendAtomicC I' inpE) ≤ sessEW inpE + 15100000 := by
  have h1 := spqrSendComp_cw_le (ℓ := ℓ) (P := zeroPqxdhPrims) (C := C) (K := K) (decT := decT)
    (encT := encT) (emptyE2EIface I') (fun _ => 0) (fun _ => 0)
    (.v0 : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) [.prod (B 32) BV512] (.prod (B 32) BV512))
  have h2 := sessCW_liftCompEmpty_eq (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) sW qW (fun _ => 0) (fun _ => 0)
    (spqrSendComp (P := zeroPqxdhPrims) (C := C) (K := K) (decT := decT) (encT := encT)
      (emptyE2EIface I') (Γ := [.prod (B 32) BV512]) .v0)
  dsimp only [spqrSendAtomicC, sessCW, sessEW, e2eCW, e2eEW] at h1 h2 ⊢
  rw [cWeight_bind, cWeight_ret, cWeight_wk1Comp, h2]
  simp only [Expr.v0, eWeight_var] at h1 ⊢
  omega

theorem spqrRecvAtomicC_cw_le {ι : Type} {T : OracleSpec ι} (I' : Iface (atomicSig ℓ Pt) T)
    (sW : I'.smp.Samp → ℕ) (qW : I'.Tag → ℕ) {Γ}
    (inpE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.prod (ReductionDsl.B 32) (ReductionDsl.B 32))) :
    sessCW sW qW (spqrRecvAtomicC I' inpE) ≤ sessEW inpE + 47600000 := by
  have h1 := spqrRecvComp_cw_le (ℓ := ℓ) (P := zeroPqxdhPrims) (C := C) (K := K) (decT := decT)
    (encT := encT) (emptyE2EIface I') (fun _ => 0) (fun _ => 0)
    (.v0 : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) [.prod (B 32) (B 32)] (.prod (B 32) (B 32)))
  have h2 := sessCW_liftCompEmpty_eq (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) sW qW (fun _ => 0) (fun _ => 0)
    (spqrRecvComp (P := zeroPqxdhPrims) (C := C) (K := K) (decT := decT) (encT := encT)
      (emptyE2EIface I') (Γ := [.prod (B 32) (B 32)]) .v0)
  dsimp only [spqrRecvAtomicC, sessCW, sessEW, e2eCW, e2eEW] at h1 h2 ⊢
  rw [cWeight_bind, cWeight_ret, cWeight_wk1Comp, h2]
  simp only [Expr.v0, eWeight_var] at h1 ⊢
  omega

theorem drSendAtomicC_cw_le {ι : Type} {T : OracleSpec ι} (I' : Iface (atomicSig ℓ Pt) T)
    (sW : I'.smp.Samp → ℕ) (qW : I'.Tag → ℕ) {Γ}
    (inpE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ
      (.prod ReductionDsl.GhostStT (.prod ReductionDsl.PlainT ReductionDsl.BV512))) :
    sessCW sW qW (drSendAtomicC I' inpE) ≤ sessEW inpE + 27600000 := by
  have h1 := drSendC_spqr_cw_le (ℓ := ℓ) (P := zeroPqxdhPrims) (C := C) (K := K) (decT := decT)
    (encT := encT) (emptyE2EIface I') (fun _ => 0) (fun _ => 0)
    (.v0 : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT)
      [.prod GhostStT (.prod PlainT BV512)] (.prod GhostStT (.prod PlainT BV512)))
  have h2 := sessCW_liftCompEmpty_eq (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) sW qW (fun _ => 0) (fun _ => 0)
    (drSendC (spqrDslHooks ℓ zeroPqxdhPrims C K decT encT) (emptyE2EIface I')
      (Γ := [.prod GhostStT (.prod PlainT BV512)]) .v0)
  dsimp only [drSendAtomicC, sessCW, sessEW, e2eCW, e2eEW] at h1 h2 ⊢
  rw [cWeight_bind, cWeight_ret, cWeight_wk1Comp, h2]
  simp only [Expr.v0, eWeight_var] at h1 ⊢
  omega

theorem drReceiveAtomicC_cw_le {ι : Type} {T : OracleSpec ι} (I' : Iface (atomicSig ℓ Pt) T)
    (sW : I'.smp.Samp → ℕ) (qW : I'.Tag → ℕ) {Γ}
    (inpE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ
      (.prod ReductionDsl.GhostStT (.prod (ReductionDsl.B 32) ReductionDsl.BV256))) :
    sessCW sW qW (drReceiveAtomicC I' inpE) ≤ sessEW inpE + 75100000 := by
  have h1 := drReceiveC_spqr_cw_le (ℓ := ℓ) (P := zeroPqxdhPrims) (C := C) (K := K) (decT := decT)
    (encT := encT) (emptyE2EIface I') (fun _ => 0) (fun _ => 0)
    (.v0 : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT)
      [.prod GhostStT (.prod (B 32) BV256)] (.prod GhostStT (.prod (B 32) BV256)))
  have h2 := sessCW_liftCompEmpty_eq (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) sW qW (fun _ => 0) (fun _ => 0)
    (drReceiveC (spqrDslHooks ℓ zeroPqxdhPrims C K decT encT) (emptyE2EIface I')
      (Γ := [.prod GhostStT (.prod (B 32) BV256)]) .v0)
  dsimp only [drReceiveAtomicC, sessCW, sessEW, e2eCW, e2eEW] at h1 h2 ⊢
  rw [cWeight_bind, cWeight_ret, cWeight_wk1Comp, h2]
  simp only [Expr.v0, eWeight_var] at h1 ⊢
  omega

end AtomicBridgeSimWeights

end SpqrAndDrWeights

/-! ## §6. Shared `KemFail` Tracker Weight Bounds -/

section KemFailWeights

attribute [local irreducible] ewHide cwHide

local macro "sess_wsimp" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [sessEW, sessCW, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6,
    eWeight_var, eWeight_unit, eWeight_bool, eWeight_nat, eWeight_none, eWeight_nil, eWeight_op,
    eWeight_add, eWeight_sub, eWeight_and, eWeight_mulK, eWeight_divK, eWeight_modK, eWeight_not,
    eWeight_lt, eWeight_eqN, eWeight_ite, eWeight_pair, eWeight_fst, eWeight_snd, eWeight_inl,
    eWeight_inr, eWeight_some, eWeight_caseOpt, eWeight_caseSum, eWeight_letE, eWeight_cons,
    eWeight_len, eWeight_take, eWeight_appendL, eWeight_findB, eWeight_anyB, eWeight_mapB,
    eWeight_foldrB, eWeight_tconst, eWeight_tget, eWeight_tset, eWeight_wk1Expr,
    cWeight_ret, cWeight_bind, cWeight_ite, cWeight_caseOpt, cWeight_caseSum, cWeight_sample,
    cWeight_query, cWeight_iter, cWeight_findM, cWeight_anyM, cWeight_mapM, cWeight_consumeFirstM,
    cWeight_foldM, cWeight_wk1Comp,
    sessEW_sessPureOp, sessEW_sessPtEncOp, sessEW_sessSymOp, sessEW_sessGroupOp,
    sessEW_sessPtDecOp, sessEW_sessCurveOp, sessEW_sessSpqrKemOp,
    sessEW_sOpPure, sessEW_sOpPtEnc, sessEW_sOpSym, sessEW_sOpGrp,
    sessEW_sOpPtDec, sessEW_sOpCurve, sessEW_sOpSpqr,
    sessOpMacroLDyn, pureOpMacroLDyn, pureOpLenTight,
    Computational.Proofs.WordRAM.Session.TightAdviceCore.isCompMFTbl0Op,
    sessOpWCap, pureOpWCap, pureOpWTight, AtomicPureOp.cost, Bool.false_eq_true, ↓reduceIte,
    PNat.val_ofNat, PNat.one_coe, PNat.mk_coe,
    $xs,*])

local macro "sess_wsimp" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" loc:Lean.Parser.Tactic.location : tactic =>
  `(tactic| simp only [sessEW, sessCW, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6,
    eWeight_var, eWeight_unit, eWeight_bool, eWeight_nat, eWeight_none, eWeight_nil, eWeight_op,
    eWeight_add, eWeight_sub, eWeight_and, eWeight_mulK, eWeight_divK, eWeight_modK, eWeight_not,
    eWeight_lt, eWeight_eqN, eWeight_ite, eWeight_pair, eWeight_fst, eWeight_snd, eWeight_inl,
    eWeight_inr, eWeight_some, eWeight_caseOpt, eWeight_caseSum, eWeight_letE, eWeight_cons,
    eWeight_len, eWeight_take, eWeight_appendL, eWeight_findB, eWeight_anyB, eWeight_mapB,
    eWeight_foldrB, eWeight_tconst, eWeight_tget, eWeight_tset, eWeight_wk1Expr,
    cWeight_ret, cWeight_bind, cWeight_ite, cWeight_caseOpt, cWeight_caseSum, cWeight_sample,
    cWeight_query, cWeight_iter, cWeight_findM, cWeight_anyM, cWeight_mapM, cWeight_consumeFirstM,
    cWeight_foldM, cWeight_wk1Comp,
    sessEW_sessPureOp, sessEW_sessPtEncOp, sessEW_sessSymOp, sessEW_sessGroupOp,
    sessEW_sessPtDecOp, sessEW_sessCurveOp, sessEW_sessSpqrKemOp,
    sessEW_sOpPure, sessEW_sOpPtEnc, sessEW_sOpSym, sessEW_sOpGrp,
    sessEW_sOpPtDec, sessEW_sOpCurve, sessEW_sOpSpqr,
    sessOpMacroLDyn, pureOpMacroLDyn, pureOpLenTight,
    Computational.Proofs.WordRAM.Session.TightAdviceCore.isCompMFTbl0Op,
    sessOpWCap, pureOpWCap, pureOpWTight, AtomicPureOp.cost, Bool.false_eq_true, ↓reduceIte,
    PNat.val_ofNat, PNat.one_coe, PNat.mk_coe,
    $xs,*] $loc)

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam

omit [SampleableType Pt] in
theorem initV1BraidStAtomicE_ew_le (isAlice : Bool) {Γ : List (Ty ASig)}
    (pqrKeyE : Expr AOps Γ ReductionDsl.BV256) :
    sessEW (initV1BraidStAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) isAlice pqrKeyE) ≤ sessEW pqrKeyE + 1200000 := by
  cases isAlice <;>
    (sess_wsimp [initV1BraidStAtomicE]; omega)

omit [SampleableType Pt] in
theorem initKemTrackAtomicE_ew_le {Γ : List (Ty ASig)}
    (pqrKeyE : Expr AOps Γ ReductionDsl.BV256) :
    sessEW (initKemTrackAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) pqrKeyE) ≤ sessEW pqrKeyE + 2700000 := by
  have hA := initV1BraidStAtomicE_ew_le (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) true (Γ := ReductionDsl.BV256 :: Γ) .v0
  have hB := initV1BraidStAtomicE_ew_le (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) false (Γ := ReductionDsl.BV256 :: Γ) .v0
  dsimp only [initKemTrackAtomicE, eLet, Expr.v0] at hA hB ⊢
  generalize initV1BraidStAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) true (.var .zero : Expr AOps (ReductionDsl.BV256 :: Γ) _) = eA at hA ⊢
  generalize initV1BraidStAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) false (.var .zero : Expr AOps (ReductionDsl.BV256 :: Γ) _) = eB at hB ⊢
  sess_wsimp [] at hA hB ⊢
  omega

omit [SampleableType Pt] in
theorem b64Take48ToB32E_ew_le {Γ : List (Ty ASig)} (suf : Expr AOps Γ (ReductionDsl.B 64)) :
    sessEW (b64Take48ToB32E (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) suf) ≤ sessEW suf + 300000 := by
  sess_wsimp [b64Take48ToB32E]; omega

omit [SampleableType Pt] in
theorem listNthOptB_ew_le (L : ℕ) {t : Ty ASig} {Γ : List (Ty ASig)}
    (xsE : Expr AOps Γ (.list t)) (jE : Expr AOps Γ .nat) :
    sessEW (listNthOptB (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) L xsE jE) ≤ sessEW xsE + sessEW jE + 600000 := by
  sess_wsimp [listNthOptB, eLet]; omega

omit [SampleableType Pt] in
theorem findRevHonestIdxE_ew_le (L : ℕ) {Γ : List (Ty ASig)}
    (honestE : Expr AOps Γ (.list (.prod (ReductionDsl.B 32) (ReductionDsl.fig8CtT (ℓ := ℓ) (Pt := Pt)))))
    (qBE : Expr AOps Γ .bool) (wE : Expr AOps Γ (ReductionDsl.B 32)) :
    sessEW (findRevHonestIdxE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) L honestE qBE wE) ≤
      sessEW honestE + sessEW qBE + sessEW wE + 800000 := by
  sess_wsimp [findRevHonestIdxE, eLet, otherE, sendsInE]; omega

omit [SampleableType Pt] in
theorem kemTrackDeliverAtomicE_ew_le (L : ℕ) {Γ : List (Ty ASig)}
    (trE : Expr AOps Γ (kemTrackT ℓ Pt)) (qBE : Expr AOps Γ .bool) (jE : Expr AOps Γ .nat) :
    sessEW (kemTrackDeliverAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) L trE qBE jE) ≤
      sessEW trE + sessEW qBE + sessEW jE + 4000000 := by
  let Γ0 : List (Ty ASig) := .prod (kemTrackT ℓ Pt) (.prod .bool .nat) :: Γ
  let Γ1 : List (Ty ASig) := kemSentEntryT ℓ Pt :: Γ0
  let Γ2 : List (Ty ASig) :=
    .prod (.opt (.prod (ReductionDsl.U64 (ℓ := ℓ) (Pt := Pt)) (ReductionDsl.BV256 (ℓ := ℓ) (Pt := Pt))))
      (ReductionDsl.B (ℓ := ℓ) (Pt := Pt) 32) :: Γ1
  have hnth := listNthOptB_ew_le (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) L (t := kemSentEntryT ℓ Pt) (Γ := Γ0)
    (.fst (.snd (.snd (.snd (.fst .v0))))) (.snd (.snd .v0))
  have hsuf1 := b64Take48ToB32E_ew_le (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (Γ := Γ1) (.snd (.fst .v0))
  have hsuf2 := b64Take48ToB32E_ew_le (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (Γ := Γ2) (.snd (.fst .v1))
  dsimp only [kemTrackDeliverAtomicE, Γ0, Γ1, Γ2] at hnth hsuf1 hsuf2 ⊢
  generalize listNthOptB (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) L _ _ = eNth at hnth ⊢
  generalize b64Take48ToB32E (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (.snd (.fst .v0)) = eSuf1 at hsuf1 ⊢
  generalize b64Take48ToB32E (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (.snd (.fst .v1)) = eSuf2 at hsuf2 ⊢
  sess_wsimp [eLet] at hnth hsuf1 hsuf2 ⊢
  omega

omit [SampleableType Pt] in
theorem kemOnDeliverPostAtomicE_ew_le (L : ℕ) {Γ : List (Ty ASig)}
    (qBE : Expr AOps Γ .bool) (jOptE : Expr AOps Γ (.opt .nat))
    (rrOptE : Expr AOps Γ (.opt (ReductionDsl.recvResultT (ℓ := ℓ) (Pt := Pt))))
    (trE : Expr AOps Γ (kemTrackT ℓ Pt)) :
    sessEW (kemOnDeliverPostAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) L qBE jOptE rrOptE trE) ≤
      sessEW qBE + sessEW jOptE + sessEW rrOptE + sessEW trE + 4500000 := by
  let Γ0 : List (Ty ASig) :=
    .prod .bool (.prod (.opt .nat)
      (.prod (.opt (ReductionDsl.recvResultT (ℓ := ℓ) (Pt := Pt))) (kemTrackT ℓ Pt))) :: Γ
  let Γ3 : List (Ty ASig) :=
    .nat :: .prod .nat (.prod .nat (.opt (ReductionDsl.PlainT (ℓ := ℓ) (Pt := Pt)))) ::
      ReductionDsl.recvResultT (ℓ := ℓ) (Pt := Pt) :: Γ0
  have hdel := kemTrackDeliverAtomicE_ew_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) L (Γ := Γ3)
    (.snd (.snd (.snd .v3))) (.fst .v3) .v0
  dsimp only [kemOnDeliverPostAtomicE, Γ0, Γ3] at hdel ⊢
  generalize kemTrackDeliverAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) L _ _ _ = eDel at hdel ⊢
  sess_wsimp [eLet] at hdel ⊢
  omega

theorem stepKemFailSendAtomicC_cw_le (sW : (coinOnlyIface ℓ Pt).smp.Samp → ℕ)
    (qW : (coinOnlyIface ℓ Pt).Tag → ℕ) (q : ℕ) {Γ : List (Ty ASig)}
    (trE : Expr AOps Γ (kemTrackT ℓ Pt)) (qBE : Expr AOps Γ .bool)
    (rqE : Expr AOps Γ ReductionDsl.BV512) :
    sessCW sW qW (stepKemFailSendAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) q trE qBE rqE) ≤
      sessEW trE + sessEW qBE + sessEW rqE + 21000000 := by
  have h1 : ∀ {Δ} (esE : Expr AOps Δ (ReductionDsl.B 2080)),
      cWeight sessOpMacroLDyn sessOpWCap sW qW
        (issue1275FixEsC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) esE) =
      cwHide sessOpMacroLDyn sessOpWCap sW qW
        (issue1275FixEsC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) esE)
        (eWeight sessOpMacroLDyn sessOpWCap esE + 4500000) := by
    intro Δ esE
    refine cWeight_eq_hide ?_
    dsimp only [cWeight, eWeight, issue1275FixEsC, issue1275ScanStepE,
      swapPairsStepE, bytes2EqLitE, boolOrE, eLet, sOpPure, sessPureOp, Expr.v0, Expr.v1, Expr.v2,
      macroCompLen, macroExprLen, compOpW, exprOpW, sessOpMacroLDyn, pureOpMacroLDyn,
      pureOpLenTight, Computational.Proofs.WordRAM.Session.TightAdviceCore.isCompMFTbl0Op,
      sessOpWCap, pureOpWCap, pureOpWTight, AtomicPureOp.cost]
    simp only [Bool.false_eq_true, ↓reduceIte, PNat.val_ofNat]
    omega
  have h2 : ∀ {Δ} (seedE : Expr AOps Δ ReductionDsl.BV512) (randE : Expr AOps Δ ReductionDsl.BV256),
      cWeight sessOpMacroLDyn sessOpWCap sW qW
        (honestExchangeFailsAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) seedE randE) =
      cwHide sessOpMacroLDyn sessOpWCap sW qW
        (honestExchangeFailsAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) seedE randE)
        (eWeight sessOpMacroLDyn sessOpWCap seedE + eWeight sessOpMacroLDyn sessOpWCap randE + 7500000) := by
    intro Δ seedE randE
    refine cWeight_eq_hide ?_
    sess_wsimp [honestExchangeFailsAtomicC, h1]
    simp only [cwHide_def]
    omega
  have h3 : ∀ {Δ} (tr0 : Expr AOps Δ (kemTrackT ℓ Pt)) (q0 : Expr AOps Δ .bool)
      (rq0 : Expr AOps Δ ReductionDsl.BV512),
      cWeight sessOpMacroLDyn sessOpWCap sW qW
        (nextKemCandAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) tr0 q0 rq0) =
      cwHide sessOpMacroLDyn sessOpWCap sW qW
        (nextKemCandAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) tr0 q0 rq0)
        (eWeight sessOpMacroLDyn sessOpWCap tr0 + eWeight sessOpMacroLDyn sessOpWCap q0 +
          eWeight sessOpMacroLDyn sessOpWCap rq0 + 9000000) := by
    intro Δ tr0 q0 rq0
    refine cWeight_eq_hide ?_
    sess_wsimp [nextKemCandAtomicC, h2, trE_e, trE_c, trE_st, trE_cand, pGet, boolEqE, ekSideIsAE,
      isHeaderReceivedV1E, encRandBvAtomicE]
    simp only [cwHide_def]
    omega
  have h4 : ∀ {Δ} (tr0 : Expr AOps Δ (kemTrackT ℓ Pt)) (q0 : Expr AOps Δ .bool)
      (rq0 : Expr AOps Δ ReductionDsl.BV512) (cand0 : Expr AOps Δ (.opt (.prod ReductionDsl.BV512 ReductionDsl.BV256))),
      eWeight sessOpMacroLDyn sessOpWCap
        (stepPostKemSendE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) q tr0 q0 rq0 cand0) =
      ewHide sessOpMacroLDyn sessOpWCap
        (stepPostKemSendE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) q tr0 q0 rq0 cand0)
        (eWeight sessOpMacroLDyn sessOpWCap tr0 + eWeight sessOpMacroLDyn sessOpWCap q0 +
          eWeight sessOpMacroLDyn sessOpWCap rq0 + eWeight sessOpMacroLDyn sessOpWCap cand0 + 11000000) := by
    intro Δ tr0 q0 rq0 cand0
    refine eWeight_eq_hide ?_
    sess_wsimp [stepPostKemSendE, nextKemCoinsAtomicE, isKeysUnsampledV1E, isHeaderReceivedV1E,
      encRandBvAtomicE, trE_e, trE_c, trE_st, trE_sentB, trE_sendCtr, trE_cand, trMk,
      pGet, pSet, eLet]
    omega
  sess_wsimp [stepKemFailSendAtomicC, h3, h4]
  simp only [cwHide_def, ewHide_def]
  omega

end KemFailWeights

end Computational.Proofs.WordRAM.Session.TightAdviceWeight
