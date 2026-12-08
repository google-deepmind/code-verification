/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`e2eSamIfNec512C`, `e2eStepACoinSamplers` in exported statements)
public import Computational.Proofs.E2E.Dsl.DrSessionSim
-- proof-setup: allow-public-import (`e2eGsTy`, `e2eSafeChE`, `e2eRecordE`, `e2eGsB` in exported statements)
public import Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping
-- proof-setup: allow-public-import (`drRatchetMidT` in exported `DrMidWFK`)
public import Computational.Proofs.E2E.Dsl.DrSessionSimRecv
-- proof-setup: allow-public-import (`liftE2EExpr` in exported statements)
public import Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter
-- proof-setup: allow-public-import (`drTrSendStageC`, `drChSendStageC`, `drSendStageCallC` in exported statements)
public import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimStepsAux
-- proof-setup: allow-public-import (`liftCtx`, `liftVar` in exported statements)
public import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
-- proof-setup: allow-public-import (`e2eOpGuardCap` in exported `KEOK.symTabledD`)
public import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
-- proof-setup: allow-public-import (`drIe`, `drOO`, `liftDrC`, `bLen` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvKCOK
-- proof-setup: allow-public-import (`DrSendKCOK` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSendKCOK
-- proof-setup: allow-public-import (`KCOK.ret` result in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
-- proof-setup: allow-public-import (`gsShpK`, `KEOK`, `KCOK` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindIjArmKCOK
-- proof-setup: allow-public-import (`FinishSendKCOK` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSendArmKCOK
-- proof-setup: allow-public-import (`KEOK`, `KCOK` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr
-- proof-setup: allow-public-import (`ChArmKCOK` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepKCOK
-- proof-setup: allow-public-import (`gsShpK` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShp
-- proof-setup: allow-public-import (`PureBnd` in exported hook lemmas)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindV2Spqr
-- proof-setup: allow-public-import (`envHd`, `envTl` in exported statements)
public import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
-- proof-setup: allow-public-import (`ofCapAndNat` in exported `KEOK.symTabledD`)
public import Computational.Proofs.WordRAM.Session.SessLiftSOK
-- proof-setup: allow-public-import (`GhostSnapWFW`, `ghostSnapPartsShpW` in exported signatures)
public import Computational.Proofs.WordRAM.Session.SpkSessOKLib
import Computational.Proofs.E2E.Dsl.DrSessionSimHooks
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps
import Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl
import Computational.Proofs.E2E.Dsl.SmReachInvParty
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompCompileOpsOn
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindAExprDep
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvTailSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindInTransitKCOK
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppLift
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKiQueryOkKEOKRo
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSendStageLeaves
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExprNqAnd
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindV2Base
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Native.SessQuerySer

/-!
# V2 Double Ratchet Receive, Send/Tr/Ch Stage & Ch-Arm Certificates (`HaltedKindV2Dr`)

Untrusted, proofs only (`std3`, zero option raises). Supersedes `AutoCompHaltedKindDrRecv`,
`AutoCompHaltedKindStageAux`, and `HaltedKindChArmKCOK`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindV2Dr

open _root_.CryptoGames.SM (boolEq healedByE leN orE pGet pSet posEpoch posEq posIdx posSender)
open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.ReductionDsl (AtomicPureOp AtomicSymOp B BV256 BV512 Env Expr Ops PK Ty U32
  atomicE2EOps atomicPureOps atomicSig drRecvChainT drSenderChainT e2eKeyIndTargetIface
  ghostPartsT)
open _root_.SignalPqxdh (Setup keyIndSpec)
open CryptoGames.LibsignalSession (IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.Costed (e2eSig)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open Computational.Proofs.E2E.Dsl.DrSessionSim (e2eSamIfNec512C e2eStepACoinSamplers)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (e2eCompContainsE e2eEpMgmtE e2eGsB
  e2eGsChall e2eGsComp e2eGsCorrs e2eGsEpoch e2eGsIdx e2eGsLeaks e2eGsMaxAcc e2eGsMk e2eGsSt
  e2eGsTL e2eGsTrans e2eGsTy e2eGsWin e2eRecComp e2eRecCt e2eRecMk e2eRecMsg e2eRecPos e2eRecordE
  e2eSafeChE e2eSendOKE)
open Computational.Proofs.E2E.Dsl.DrSessionSimHooks (advanceSingleChainC drop1BE expectedAddrsE
  findChainWithIdx5E getDZero5E gpCEps gpEp gpIsB gpLocId gpMk gpRcs gpRemId gpVer optBytes32LitE
  pushEvict5E replaceFirstChain5E sessionVersionEffE takeSkippedFromListE)
open Computational.Proofs.E2E.Dsl.DrSessionSimRecv (drChainActiveT drRatchetMidT drRecvAfterAdvE
  drRecvChainSetupE drRecvConsumeC drRecvDhStepE drRecvFinishE drRecvPreE drRecvTakeSkippedE)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (castExprTy emptyTargetE2EIface
  liftE2ECoinComp liftE2EExpr liftE2EExpr_cost liftE2EOp liftPureOp)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch (chArgAtomicTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps (gsAtomicTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimStepsAux (drChSendStageC drSendStageCallC
  drTrSendStageC e2eChInTy e2eCoinsBadT e2eSendCallInTy e2eSendStageOutTy e2eTrInTy)
open Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl (sessHTy)
open Computational.Proofs.E2E.Dsl.SmReachInvParty (serializedPartyAddresses_length_le_128)
open Computational.Proofs.E2E.Dsl.TablesHonest (e2ePureOp)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftTy liftVar
  renExpr wk1Comp)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (modelRawTbl)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_identityKey_len)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (ExprOps.mono)
open Computational.Proofs.WordRAM.Compile.CompMFTable (encode_publicKey_length)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv AEnv.get_succ AEnv.get_zero EnvSat
  OpHooks Sat Shp aExpr)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (e2eOpGuardCap e2eOpSer_bits
  isNonHmacSessOp sessOpTagBits_len_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit (compPureCw
  compPureGateHooks)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindAExprDep (KEOK.pure_aExpr_cost_dep
  sat_shpOf shpOf)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvSem (bLen drIe drOO liftDrC)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvTailSem (GsWFW)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSendKCOK (DrSendKCOK
  wk1_drSendStageCallC_kcok_of)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (IsInlE2EOp KCOK.bind
  KCOK.conseq KCOK.iter_pure KCOK.ret KCOK.sample_bv512 KEOK.conseq KEOK.ghostStateJoin
  KEOK.ghostStateSplit KEOK.ite KEOK.renExpr KEOK.signalMsgParse isPure_liftE2E liftPureAtomicExpr
  pureifyExpr_liftE2EExpr)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishSendKCOK (FinishSendKCOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindIjArmKCOK (keok_orE)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindInTransitKCOK
  (keok_liftPure_aExpr_dyn)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppLift (liftE2EExpr_renExpr)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKiQueryOkKEOKRo (KEOK.mono
  KEOK.struct isStruct isStruct_noOps)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi
  (exprFitsW_pureifyExpr exprOps_noOps_pureifyExpr exprWork_eq_zero_of_noOps)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSendArmKCOK (chArmKCOK_of_stage
  sendArmKCOK_of_finishSend)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSendStageLeaves (epMgmt_keok)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (rkPureOpW_le_1600)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KCOK KCOK.caseOpt KCOK.ite
  KEOK KEOK.caseOpt KEOK.letE KEOK.pair KEOK.tabledOp kindUniformShp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepKCOK (ChArmKCOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShp (ArmShpIn gsShpK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindV2Base (KEOK.some fits_of_lt64
  isZeroWork isZeroWork_fits isZeroWork_noOps)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindV2Spqr (KCOK.mono KEOK.ofStatic_true
  PureBnd foldr_inv_len)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindBij compKindIface
  e2eKeyIndTargetIfaceR e2eKeyIndWireBijR hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (isNonHmacE2EOp)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsPureE2EOp)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessQuerySer (prefixedFlatSer_bits regQ_ge13 sessDomTy
  sessDom_noTbl sessOpTagBits tyFlat)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length ofCapAndNat
  sessPureHooks sessPureHooks_sound)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (GhostSnapWFW ghostJoinPartsShpW
  ghostSnapPartsShpW)

private abbrev Costed.B {ℓ : ℕ} (k : ℕ+) := CryptoVerification.E2E.Costed.B (ℓ := ℓ) k
private abbrev Costed.BV256 {ℓ : ℕ} := CryptoVerification.E2E.Costed.BV256 (ℓ := ℓ)
private abbrev Costed.BV512 {ℓ : ℕ} := CryptoVerification.E2E.Costed.BV512 (ℓ := ℓ)
private abbrev Costed.U32 {ℓ : ℕ} := CryptoVerification.E2E.Costed.U32 (ℓ := ℓ)
private abbrev Costed.PK {ℓ : ℕ} := CryptoVerification.E2E.Costed.PK (ℓ := ℓ)
private abbrev Costed.IdKey {ℓ : ℕ} := CryptoVerification.E2E.Costed.IdKey (ℓ := ℓ)
private abbrev Costed.PlainT {ℓ : ℕ} := CryptoVerification.E2E.Costed.PlainT (ℓ := ℓ)
private abbrev Costed.GhostStT {ℓ : ℕ} := CryptoVerification.E2E.Costed.GhostStT (ℓ := ℓ)
private abbrev Costed.ghostPartsT {ℓ : ℕ} := CryptoVerification.E2E.Costed.ghostPartsT (ℓ := ℓ)
private abbrev Costed.drRecvChainT {ℓ : ℕ} := CryptoVerification.E2E.Costed.drRecvChainT (ℓ := ℓ)
private abbrev Costed.drSenderChainT {ℓ : ℕ} := CryptoVerification.E2E.Costed.drSenderChainT (ℓ := ℓ)

private theorem pbZ {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}
    (hWin : RAMWordWindow w) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t)
    (hz : isZeroWork e = true) : PureBnd ℓ w Pt MP e P 0 := by
  have h0 := isZeroWork_noOps e hz
  have hp : ExprOps IsPureE2EOp e := ExprOps.mono (fun _ hf => hf.elim) e h0
  exact ⟨hp, fun ρ _ => ⟨by rw [exprFitsW_pureifyExpr]; exact isZeroWork_fits w (fits_of_lt64 hWin (by decide)) (aEnc ℓ Pt) e ρ hz,
    by rw [exprWork_eq_zero_of_noOps _ _ ρ (exprOps_noOps_pureifyExpr _ hp h0)]⟩⟩

private abbrev AExpr (ℓ : ℕ) {Pt : Type} (MP : ModelPrimArgs ℓ Pt) :=
  Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)

/-! ## §1. Symmetric Op Premises, Shapes, Wire-Length Bounds & `DrSessionSimHooks` -/

abbrev symAOp (ℓ : ℕ) {Pt : Type} (MP : ModelPrimArgs ℓ Pt) (op : AtomicSymOp) :
    (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op :=
  .inr (.inr (.inl op))

theorem symAOp_tabled (S : Setup) (ℓ : ℕ) (Pt : Type) (MP : ModelPrimArgs ℓ Pt)
    (op : AtomicSymOp) :
    (modelRawTbl ℓ Pt (keyIndSpec S) MP (symAOp ℓ MP op)).isSome = true := rfl

abbrev symKTag (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt)
    (w : ℕ) (hWin : RAMWordWindow w) (op : AtomicSymOp) :
    (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag :=
  .inl (.inl ⟨symAOp ℓ MP op, symAOp_tabled S ℓ Pt MP op⟩)

section QueryPremises

variable (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
  (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
  (qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin)))
  (Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop)

@[expose] def SymQryOK (op : AtomicSymOp) (N Bq : ℕ) : Prop :=
  ∀ x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom (symKTag S ℓ Pt MP w hWin op)).denote,
    (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (symKTag S ℓ Pt MP w hWin op) x)).length ≤ N →
    qc.XQ (symKTag S ℓ Pt MP w hWin op) x + 6 ≤ Bq ∧ Q_dom (symKTag S ℓ Pt MP w hWin op) x

@[expose] def DrSymQry (BqRoot BqKpg BqCs BqDmk : ℕ) (BqMac BqDec : ℕ → ℕ) : Prop :=
  SymQryOK S ℓ w Pt MP hWin qc Q_dom .sessionRootCreateChain 2048 BqRoot ∧
  SymQryOK S ℓ w Pt MP hWin qc Q_dom .sessionKeyPairGen 1024 BqKpg ∧
  SymQryOK S ℓ w Pt MP hWin qc Q_dom .chainStep 1024 BqCs ∧
  SymQryOK S ℓ w Pt MP hWin qc Q_dom .deriveMsgKeys 1024 BqDmk ∧
  (∀ W : ℕ, SymQryOK S ℓ w Pt MP hWin qc Q_dom .signalMsgVerifyMac (W + 4096) (BqMac W)) ∧
  (∀ W : ℕ, SymQryOK S ℓ w Pt MP hWin qc Q_dom .aes256CbcDec (W + 1024) (BqDec W))

end QueryPremises

@[expose, reducible] def drRcShpK (ℓ : ℕ) (Pt : Type) :
    Shp (_root_.ReductionDsl.drRecvChainT (ℓ := ℓ) (Pt := Pt)) :=
  ((2, 256), (((1, 256), (1, 32)), (2000, ((1, 256), (1, 32)))))

@[expose] def DrMidWFK (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (epMax1 : ℕ)
    (mid : (liftTy (Pt := Pt) (drRatchetMidT ℓ)).denote) : Prop :=
  Sat (aEnc ℓ Pt) (.list _root_.ReductionDsl.drRecvChainT) (5, drRcShpK ℓ Pt) mid.2.2.2.1 ∧
  mid.2.2.2.2.1 ≤ epMax1 ∧
  mid.2.2.2.2.2.1 ≤ epMax1 ∧
  Sat (aEnc ℓ Pt) (.list .nat) (5, epMax1) mid.2.2.2.2.2.2

private theorem sat_bv256_any {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (v : BitVec 256) :
    Sat (aEnc ℓ Pt) BV256 (1, 256) v :=
  ⟨le_rfl, by change (BitCodec.encode v).length ≤ 256; rw [encode_bv_length]⟩

private theorem sat_u32_any {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (v : BitVec 32) :
    Sat (aEnc ℓ Pt) U32 (1, 32) v :=
  ⟨le_rfl, by change (BitCodec.encode v).length ≤ 32; rw [encode_bv_length]⟩

private theorem sat_pk_any {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (v : PublicKey) :
    Sat (aEnc ℓ Pt) PK (2, 256) v :=
  ⟨le_rfl, by change (BitCodec.encode v).length ≤ 256; rw [encode_publicKey_length]⟩

private theorem sat_drRc_of_len {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (rc : (drRecvChainT (ℓ := ℓ) (Pt := Pt)).denote) (hlen : rc.2.2.length ≤ 2000) :
    Sat (aEnc ℓ Pt) drRecvChainT (drRcShpK ℓ Pt) rc :=
  ⟨sat_pk_any rc.1, match rc.2.1 with | none => trivial | some ck => ⟨sat_bv256_any ck.1, sat_u32_any ck.2⟩,
    hlen, fun mk _ => ⟨sat_bv256_any mk.1, sat_u32_any mk.2⟩⟩

theorem KEOK.symTabledD {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [Zero Pt] {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hcap : cap ≤ 2 ^ 30)
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (op : AtomicSymOp) (hnh : isNonHmacE2EOp (symAOp ℓ MP op) = true)
    {N Bq Ba : ℕ}
    (hQry : SymQryOK S ℓ w Pt MP hWin qc Q_dom op N Bq)
    (a : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      ((atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).dom (symAOp ℓ MP op)))
    {P : Env Γ → Prop}
    {Qa : Env Γ →
      ((atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).dom (symAOp ℓ MP op)).denote →
        Prop}
    {Q : Env Γ →
      ((atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).cod (symAOp ℓ MP op)).denote →
        Prop}
    (ha : KEOK S ℓ w cap MP hWin qc Q_dom P a Qa Ba)
    (hqlen : ∀ ρ x, P ρ → Qa ρ x →
      (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
        (symKTag S ℓ Pt MP w hWin op) x)).length ≤ N)
    (hQ : ∀ ρ x y, P ρ → Qa ρ x →
      let codT := (compKindIface S ℓ Pt MP w (hwPos hWin)).cod (symKTag S ℓ Pt MP w hWin op)
      Sat (aEnc ℓ Pt) codT (ofCapAndNat (e2eOpGuardCap ℓ (symAOp ℓ MP op)) 0 codT) y →
      Q ρ y) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (.op (symAOp ℓ MP op) a) Q (Ba + Bq) :=
  KEOK.mono
    (KEOK.tabledOp hWin hℓ hcap (symAOp ℓ MP op) (symAOp_tabled S ℓ Pt MP op) hnh a
      (Ba := Ba) (Bq := Bq) (Bpost := 0) ha
      (fun ρ x hP hx => hQry x (hqlen ρ x hP hx))
      (fun ρ x y hP _ hx _ _ hsy => ⟨trivial, hQ ρ x y hP hx hsy, le_rfl⟩))
    (by omega)

theorem toQ_sym_le (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) (op : AtomicSymOp)
    (hnh : isNonHmacE2EOp (symAOp ℓ MP op) = true)
    (hnhS : isNonHmacSessOp (.sym op) = true)
    (hflat : tyFlat (sessDomTy ℓ Pt (.sym op)) = true) (N : ℕ)
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom (symKTag S ℓ Pt MP w hWin op)).denote)
    (hdom :
      (((sessDomTy ℓ Pt (.sym op)).bitCodec (sessDom_noTbl (.sym op))).encode x).length + 22 ≤ N) :
    (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (symKTag S ℓ Pt MP w hWin op) x)).length ≤ N := by
  have hb := congrArg List.length (e2eOpSer_bits MP
    (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) (e2eKeyIndWireBijR S ℓ Pt w (hwPos hWin)) w
    (symAOp ℓ MP op) (symAOp_tabled S ℓ Pt MP op) hnh x)
  change (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
    (symKTag S ℓ Pt MP w hWin op) x)).length ≤ N
  refine (le_of_eq hb.symm).trans ((le_of_eq (congrArg List.length (prefixedFlatSer_bits (w := w)
    regQ_ge13 ([false, true] ++ sessOpTagBits (.sym op)) (sessDomTy ℓ Pt (.sym op)) hflat x))).trans ?_)
  have ht := sessOpTagBits_len_le (.sym op) hnhS
  rw [List.length_append, List.length_append]; show 2 + _ + _ ≤ N; omega

private theorem toQ_root_le (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) (x) :
    (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (symKTag S ℓ Pt MP w hWin .sessionRootCreateChain) x)).length ≤ 2048 :=
  toQ_sym_le S ℓ w Pt MP hWin .sessionRootCreateChain rfl rfl rfl 2048 x (by
    let x0 : BitVec 256 × PublicKey × BitVec 256 := x
    change (BitCodec.encode x0.1 ++ (BitCodec.encode x0.2.1 ++ BitCodec.encode x0.2.2)).length + 22 ≤ 2048
    simp only [List.length_append, encode_bv_length, encode_publicKey_length]; decide)

private theorem toQ_kpg_le (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) (x) :
    (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (symKTag S ℓ Pt MP w hWin .sessionKeyPairGen) x)).length ≤ 1024 :=
  toQ_sym_le S ℓ w Pt MP hWin .sessionKeyPairGen rfl rfl rfl 1024 x (by
    let x0 : BitVec 256 := x
    change (BitCodec.encode x0).length + 22 ≤ 1024; rw [encode_bv_length]; decide)

private theorem toQ_cs_le (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) (x) :
    (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (symKTag S ℓ Pt MP w hWin .chainStep) x)).length ≤ 1024 :=
  toQ_sym_le S ℓ w Pt MP hWin .chainStep rfl rfl rfl 1024 x (by
    let x0 : BitVec 256 × BitVec 32 := x
    change (BitCodec.encode x0.1 ++ BitCodec.encode x0.2).length + 22 ≤ 1024
    simp only [List.length_append, encode_bv_length]; decide)

private theorem toQ_dmk_le (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) (x) :
    (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (symKTag S ℓ Pt MP w hWin .deriveMsgKeys) x)).length ≤ 1024 :=
  toQ_sym_le S ℓ w Pt MP hWin .deriveMsgKeys rfl rfl rfl 1024 x (by
    let x0 : BitVec 256 × BitVec 32 × Option (BitVec 256) := x
    have ho : (((Ty.opt (BV256 (ℓ := ℓ) (Pt := Pt))).bitCodec trivial).encode x0.2.2).length ≤ 257 := by
      cases x0.2.2 with
      | none => change ([false] : List Bool).length ≤ 257; decide
      | some k => change (true :: BitCodec.encode k).length ≤ 257; rw [List.length_cons, encode_bv_length]
    change (BitCodec.encode x0.1 ++ (BitCodec.encode x0.2.1 ++
      ((Ty.opt (BV256 (ℓ := ℓ) (Pt := Pt))).bitCodec trivial).encode x0.2.2)).length + 22 ≤ 1024
    simp only [List.length_append, encode_bv_length]; omega)

private theorem toQ_mac_le (S : Setup) (ℓ w W : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) (x)
    (hc : bLen ℓ Pt x.1 ≤ W) (had : ∀ bs, x.2.1 = some bs → bLen ℓ Pt bs ≤ 1153) :
    (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (symKTag S ℓ Pt MP w hWin .signalMsgVerifyMac) x)).length ≤ W + 4096 :=
  toQ_sym_le S ℓ w Pt MP hWin .signalMsgVerifyMac rfl rfl rfl (W + 4096) x (by
    let x0 : Bytes × Option Bytes × IdentityKey × IdentityKey × BitVec 256 := x
    have ho : (((Ty.opt (B (ℓ := ℓ) (Pt := Pt) 32)).bitCodec trivial).encode x0.2.1).length ≤ 1154 := by
      cases h21 : x0.2.1 with
      | none => change ([false] : List Bool).length ≤ 1154; decide
      | some bs =>
          change (true :: aEnc ℓ Pt (.bytes 32) bs).length ≤ 1154
          rw [List.length_cons]; exact Nat.succ_le_succ (had bs h21)
    change (aEnc ℓ Pt (.bytes 32) x0.1 ++ (((Ty.opt (B (ℓ := ℓ) (Pt := Pt) 32)).bitCodec trivial).encode x0.2.1 ++
      (BitCodec.encode x0.2.2.1 ++ (BitCodec.encode x0.2.2.2.1 ++ BitCodec.encode x0.2.2.2.2)))).length + 22 ≤ W + 4096
    simp only [List.length_append, encode_identityKey_len, encode_bv_length]
    change bLen ℓ Pt x0.1 ≤ W at hc; dsimp only [bLen] at hc; omega)

private theorem toQ_dec_le (S : Setup) (ℓ w W : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) (x) (hct : bLen ℓ Pt x.2.2 ≤ W) :
    (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (symKTag S ℓ Pt MP w hWin .aes256CbcDec) x)).length ≤ W + 1024 :=
  toQ_sym_le S ℓ w Pt MP hWin .aes256CbcDec rfl rfl rfl (W + 1024) x (by
    let x0 : BitVec 256 × BitVec 128 × Bytes := x
    change (BitCodec.encode x0.1 ++ (BitCodec.encode x0.2.1 ++ aEnc ℓ Pt (.bytes 32) x0.2.2)).length + 22 ≤ W + 1024
    simp only [List.length_append, encode_bv_length]
    change bLen ℓ Pt x0.2.2 ≤ W at hct; dsimp only [bLen] at hct; omega)

section Hooks

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}

theorem pureBnd_optBytes32Lit (hWin : RAMWordWindow w)
    {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (opt : Option Bytes) (hopt : ∀ bs ∈ opt, bs.length ≤ 128) :
    PureBnd ℓ w Pt MP
      (liftE2EExpr (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
        (encT := MP.sp.encT) (Γ := Γ) (optBytes32LitE opt)) P 300000 := by
  cases opt with
  | none =>
      unfold optBytes32LitE; dsimp only [liftE2EExpr]
      exact (pbZ hWin _ rfl).mono (by decide)
  | some bs =>
      have hbs := hopt bs rfl
      unfold optBytes32LitE; dsimp only [e2ePureOp, liftE2EExpr, castExprTy]
      refine PureBnd.some ((PureBnd.atomicOp hWin (Bo := 300000) (.bytesLit 32 bs) _ (pbZ hWin _ rfl)
        (fun _ _ => fits_of_lt64 hWin (by
          change (aEnc ℓ Pt (.bytes 32) bs).length < 2 ^ 64; rw [aEnc_bytes_length]; omega))
        (fun _ _ => by change 1 + ((bs.length + 31) / 32 + 1) ≤ 2 ^ 40; omega)
        (fun _ _ => (rkPureOpW_le_1600 ℓ Pt w _ _).trans (by
          change 1600 * (32 + bs.length) + 1600 * (1 + ((bs.length + 31) / 32 + 1)) ≤ 300000; omega))).mono
        (by omega))

theorem eval_optBytes32Lit_le {Γ : List (Ty (e2eSig ℓ))} (opt : Option Bytes)
    (hopt : ∀ bs ∈ opt, bs.length ≤ 128) (ρ : Env (liftCtx (Pt := Pt) Γ)) :
    ∀ bs, (liftE2EExpr (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
      (encT := MP.sp.encT) (Γ := Γ) (optBytes32LitE opt)).eval ρ = some bs →
      bLen ℓ Pt bs ≤ 1153 := by
  cases opt with
  | none => intro _ h; cases h
  | some bs0 =>
      intro bs h
      dsimp only [optBytes32LitE, e2ePureOp, liftE2EExpr, liftE2EOp, liftPureOp, castExprTy,
        Expr.eval, atomicE2EOps, _root_.ReductionDsl.atomicAdapterOps, Ops.sum, Sum.elim,
        atomicPureOps, AtomicPureOp.eval] at h
      cases h
      have hbs := hopt bs0 rfl
      dsimp only [bLen]; rw [aEnc_bytes_length]; omega

private theorem foldr_mem_inv {α β : Type} (f : α → β → β) (z : β) (Q : α → Prop)
    (Inv : ℕ → β → Prop) (hz : Inv 0 z)
    (hstep : ∀ x m acc, Q x → Inv m acc → Inv (m + 1) (f x acc)) :
    ∀ xs : List α, (∀ x ∈ xs, Q x) → Inv xs.length (xs.foldr f z)
  | [], _ => hz
  | x :: xs, hq =>
      hstep x xs.length (xs.foldr f z) (hq x List.mem_cons_self)
        (foldr_mem_inv f z Q Inv hz hstep xs fun y hy => hq y (List.mem_cons_of_mem x hy))

private theorem fits_of_le_lt (hWin : RAMWordWindow w) {n m K : ℕ}
    (h1 : n ≤ m) (h2 : m < K) (hK : K < 2 ^ 63) : Fits w (n + 1) :=
  fits_of_lt64 hWin (by omega)

private theorem pureBnd_drop1B5 (hWin : RAMWordWindow w)
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    {xs : Expr (drOO ℓ MP) Γ (.list t)} {Bxs : ℕ}
    (hxs : PureBnd ℓ w Pt MP (liftE2EExpr xs) P Bxs) :
    PureBnd ℓ w Pt MP (liftE2EExpr (drop1BE 5 xs)) P Bxs := by
  unfold drop1BE; dsimp only [liftE2EExpr]
  refine (PureBnd.snd (PureBnd.foldrB_inv 5 (fits_of_lt64 hWin (by decide))
    (Inv := fun _ m (acc : List (liftTy (Pt := Pt) t).denote × List (liftTy (Pt := Pt) t).denote) =>
      acc.1.length ≤ m ∧ acc.2.length ≤ m)
    hxs (pbZ hWin _ rfl) (fun _ _ => ⟨le_rfl, le_rfl⟩)
    (fun _ _ m acc _ _ ⟨h1, _⟩ => ⟨Nat.succ_le_succ h1, h1.trans (Nat.le_succ m)⟩)
    (PureBnd.pair
      (PureBnd.cons (pbZ hWin _ rfl) (pbZ hWin _ rfl) fun ρ h => by
        rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; obtain ⟨m, hm, _, hi⟩ := h
        exact fits_of_le_lt hWin hi.1 hm (by decide))
      (pbZ hWin _ rfl)))).mono (by omega)

private theorem pureBnd_pushEvict5 (hWin : RAMWordWindow w)
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    {xs : Expr (drOO ℓ MP) Γ (.list t)} {x : Expr (drOO ℓ MP) Γ t} {Bxs Bx : ℕ}
    (hxs : PureBnd ℓ w Pt MP (liftE2EExpr xs) P Bxs)
    (hx : PureBnd ℓ w Pt MP (liftE2EExpr x) P Bx) :
    PureBnd ℓ w Pt MP (liftE2EExpr (pushEvict5E xs x)) P (Bxs + Bx) := by
  unfold pushEvict5E; dsimp only [liftE2EExpr]
  refine (PureBnd.letE (PureBnd.pair hxs hx)
    (PureBnd.appendL 5 (fits_of_lt64 hWin (by decide))
      (PureBnd.ite (PureBnd.ofStatic hWin _ rfl) (pbZ hWin _ rfl)
        (pureBnd_drop1B5 hWin (pbZ hWin _ rfl)))
      (PureBnd.cons (pbZ hWin _ rfl) (pbZ hWin _ rfl)
        (fun _ _ => fits_of_lt64 hWin (by change 0 + 1 < 2 ^ 64; decide))))).mono (by omega)

omit [BitCodec Pt] in
private theorem eval_pushEvict5_inv {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (xs : Expr (drOO ℓ MP) Γ (.list t)) (x : Expr (drOO ℓ MP) Γ t)
    (Q : (liftTy (Pt := Pt) t).denote → Prop) (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hxs : ∀ z ∈ (liftE2EExpr xs).eval ρ, Q z) (hx : Q ((liftE2EExpr x).eval ρ)) :
    ((liftE2EExpr (pushEvict5E xs x)).eval ρ).length ≤ 5 ∧
    ∀ y ∈ (liftE2EExpr (pushEvict5E xs x)).eval ρ, Q y := by
  simp only [pushEvict5E, drop1BE, liftE2EExpr, liftVar, Expr.v0, Expr.v1, Expr.eval, Env.get]
  refine ⟨List.length_take_le 5 _, fun y hy => ?_⟩
  rcases List.mem_append.1 (List.mem_of_mem_take hy) with h1 | h2
  · split at h1
    · exact hxs y h1
    · exact (foldr_mem_inv (fun a (acc : List _ × List _) => (a :: acc.1, acc.1)) ([], []) Q
        (fun _ acc => (∀ z ∈ acc.1, Q z) ∧ (∀ z ∈ acc.2, Q z))
        ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
        (fun a _ acc ha ⟨h1, _⟩ =>
          ⟨fun z hz => by rcases List.mem_cons.1 hz with rfl | hz'; exact ha; exact h1 z hz', h1⟩)
        (((liftE2EExpr xs).eval ρ).take 5) (fun z hz => hxs z (List.mem_of_mem_take hz))).2 y h1
  · rcases List.mem_cons.1 h2 with rfl | h2'; exact hx; exact nomatch h2'

private theorem pureBnd_getDZero5 (hWin : RAMWordWindow w)
    {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    {cEps : Expr (drOO ℓ MP) Γ (.list .nat)} {idx : Expr (drOO ℓ MP) Γ .nat} {Bc Bi : ℕ}
    (hc : PureBnd ℓ w Pt MP (liftE2EExpr cEps) P Bc)
    (hi : PureBnd ℓ w Pt MP (liftE2EExpr idx) P Bi)
    (hi5 : ∀ ρ, P ρ → (liftE2EExpr idx).eval ρ ≤ 5) :
    PureBnd ℓ w Pt MP (liftE2EExpr (getDZero5E cEps idx)) P (Bc + Bi) := by
  unfold getDZero5E; dsimp only [liftE2EExpr]
  refine (PureBnd.letE (PureBnd.pair hc hi)
    (PureBnd.ite (PureBnd.ofStatic hWin _ rfl)
      (PureBnd.snd (PureBnd.foldrB_inv 5 (fits_of_lt64 hWin (by decide)) (Inv := fun _ _ _ => True)
        (PureBnd.take
          (PureBnd.add (pbZ hWin _ rfl) (PureBnd.ofStatic hWin _ rfl) fun ρ ⟨hP, hEq⟩ => by
            have h5 := hi5 _ hP; rcases ρ with _ | ⟨⟨_, i⟩, ρ0⟩
            simp only [Expr.v0, liftE2EExpr, liftVar, Expr.eval, Env.get, envHd, envTl] at h5 hEq ⊢
            have hi5' : i ≤ 5 := by cases hEq; exact h5
            exact fits_of_lt64 hWin (lt_of_le_of_lt (Nat.add_le_add_right hi5' 1) (by omega)))
          (pbZ hWin _ rfl))
        (pbZ hWin _ rfl) (fun _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial)
        (pbZ hWin _ rfl)))
      (pbZ hWin _ rfl))).mono (by omega)

omit [BitCodec Pt] in
private theorem eval_getDZero5_le {epMax : ℕ} {Γ : List (Ty (e2eSig ℓ))}
    (cEps : Expr (drOO ℓ MP) Γ (.list .nat)) (idx : Expr (drOO ℓ MP) Γ .nat)
    (ρ : Env (liftCtx (Pt := Pt) Γ)) (hc : ∀ e ∈ (liftE2EExpr cEps).eval ρ, e ≤ epMax) :
    (liftE2EExpr (getDZero5E cEps idx)).eval ρ ≤ epMax := by
  simp only [getDZero5E, liftE2EExpr, liftVar, Expr.v0, Expr.v1, Expr.eval, Env.get]
  split
  · exact foldr_mem_inv (fun x (acc : Bool × ℕ) => if acc.1 then acc else (true, x)) (false, 0)
      (fun e => e ≤ epMax) (fun _ acc => acc.2 ≤ epMax) (Nat.zero_le _)
      (fun x _ acc hx hacc => by split; exact hacc; exact hx)
      (((liftE2EExpr cEps).eval ρ).take ((liftE2EExpr idx).eval ρ + 1) |>.take 5)
      (fun e he => hc e (List.mem_of_mem_take (List.mem_of_mem_take he)))
  · exact Nat.zero_le _

private theorem pureBnd_findChainWithIdx5 (hWin : RAMWordWindow w)
    {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    {rcs : Expr (drOO ℓ MP) Γ (.list Costed.drRecvChainT)}
    {their : Expr (drOO ℓ MP) Γ Costed.PK} {Brcs Bth : ℕ}
    (hrcs : PureBnd ℓ w Pt MP (liftE2EExpr rcs) P Brcs)
    (hth : PureBnd ℓ w Pt MP (liftE2EExpr their) P Bth) :
    PureBnd ℓ w Pt MP (liftE2EExpr (findChainWithIdx5E rcs their)) P (Brcs + Bth + 100000) := by
  unfold findChainWithIdx5E; dsimp only [liftE2EExpr]
  refine (PureBnd.letE (PureBnd.pair hrcs hth)
    (PureBnd.foldrB_inv 5 (fits_of_lt64 hWin (by decide))
      (Inv := fun _ m (acc : ℕ × Option (drRecvChainT (ℓ := ℓ) (Pt := Pt)).denote) => acc.1 ≤ m)
      (pbZ hWin _ rfl) (pbZ hWin _ rfl) (fun _ _ => le_rfl)
      (fun _ _ m acc _ _ hacc => by
        dsimp only [Expr.eval, Env.get]
        split
        · exact Nat.zero_le _
        · exact Nat.succ_le_succ hacc)
      (PureBnd.ite (PureBnd.ofStatic hWin _ rfl) (pbZ hWin _ rfl)
        (PureBnd.pair
          (PureBnd.add (pbZ hWin _ rfl) (PureBnd.ofStatic hWin _ rfl) fun ρ h => by
            rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; obtain ⟨m, hm, _, hi⟩ := h
            exact fits_of_le_lt hWin hi hm (by decide))
          (pbZ hWin _ rfl))))).mono (by omega)

private theorem eval_findChainWithIdx5_inv {Γ : List (Ty (e2eSig ℓ))}
    (rcs : Expr (drOO ℓ MP) Γ (.list Costed.drRecvChainT))
    (their : Expr (drOO ℓ MP) Γ Costed.PK) (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hrcs : Sat (aEnc ℓ Pt) (.list drRecvChainT) (5, drRcShpK ℓ Pt) ((liftE2EExpr rcs).eval ρ)) :
    ((liftE2EExpr (findChainWithIdx5E rcs their)).eval ρ).1 ≤ 5 ∧
    ∀ rc, ((liftE2EExpr (findChainWithIdx5E rcs their)).eval ρ).2 = some rc →
      Sat (aEnc ℓ Pt) drRecvChainT (drRcShpK ℓ Pt) rc := by
  dsimp only [findChainWithIdx5E, liftE2EExpr, liftVar, Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get]
  have hf := foldr_mem_inv
    (fun x (acc : ℕ × Option (drRecvChainT (ℓ := ℓ) (Pt := Pt)).denote) =>
      if (x.1 == (liftE2EExpr their).eval ρ) = true then (0, some x) else (acc.1 + 1, acc.2))
    (0, none) (fun rc => Sat (aEnc ℓ Pt) drRecvChainT (drRcShpK ℓ Pt) rc)
    (fun m acc => acc.1 ≤ m ∧ ∀ rc, acc.2 = some rc → Sat (aEnc ℓ Pt) drRecvChainT (drRcShpK ℓ Pt) rc)
    ⟨le_rfl, fun _ h => by cases h⟩
    (fun x m acc hx ⟨hm, hrc⟩ => by
      split
      · exact ⟨Nat.zero_le _, fun rc h => by cases h; exact hx⟩
      · exact ⟨Nat.succ_le_succ hm, hrc⟩)
    (((liftE2EExpr rcs).eval ρ).take 5) (fun rc hrc => hrcs.2 rc (List.mem_of_mem_take hrc))
  exact ⟨hf.1.trans (List.length_take_le 5 _), hf.2⟩

private theorem pureBnd_replaceFirstChain5 (hWin : RAMWordWindow w)
    {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    {rcs : Expr (drOO ℓ MP) Γ (.list Costed.drRecvChainT)}
    {their : Expr (drOO ℓ MP) Γ Costed.PK}
    {newRc : Expr (drOO ℓ MP) Γ Costed.drRecvChainT} {Brcs Bth Bnew : ℕ}
    (hrcs : PureBnd ℓ w Pt MP (liftE2EExpr rcs) P Brcs)
    (hth : PureBnd ℓ w Pt MP (liftE2EExpr their) P Bth)
    (hnew : PureBnd ℓ w Pt MP (liftE2EExpr newRc) P Bnew) :
    PureBnd ℓ w Pt MP (liftE2EExpr (replaceFirstChain5E rcs their newRc)) P
      (Brcs + Bth + Bnew + 100000) := by
  unfold replaceFirstChain5E; dsimp only [liftE2EExpr]
  refine (PureBnd.letE (PureBnd.pair hrcs (PureBnd.pair hth hnew))
    (PureBnd.snd (PureBnd.foldrB_inv 5 (fits_of_lt64 hWin (by decide))
      (Inv := fun _ m (acc : List (drRecvChainT (ℓ := ℓ) (Pt := Pt)).denote ×
          List (drRecvChainT (ℓ := ℓ) (Pt := Pt)).denote) =>
        acc.1.length ≤ m ∧ acc.2.length ≤ m)
      (pbZ hWin _ rfl) (pbZ hWin _ rfl) (fun _ _ => ⟨le_rfl, le_rfl⟩)
      (fun _ _ m acc _ _ ⟨h1, h2⟩ => by
        dsimp only [Expr.eval, Env.get]; refine ⟨Nat.succ_le_succ h1, ?_⟩
        split; exact Nat.succ_le_succ h1; exact Nat.succ_le_succ h2)
      (PureBnd.pair
        (PureBnd.cons (pbZ hWin _ rfl) (pbZ hWin _ rfl) fun ρ h => by
          rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; obtain ⟨m, hm, _, hi⟩ := h
          exact fits_of_le_lt hWin hi.1 hm (by decide))
        (PureBnd.ite (PureBnd.ofStatic hWin _ rfl)
          (PureBnd.cons (pbZ hWin _ rfl) (pbZ hWin _ rfl) fun ρ h => by
            rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; obtain ⟨m, hm, _, hi⟩ := h
            exact fits_of_le_lt hWin hi.1 hm (by decide))
          (PureBnd.cons (pbZ hWin _ rfl) (pbZ hWin _ rfl) fun ρ h => by
            rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; obtain ⟨m, hm, _, hi⟩ := h
            exact fits_of_le_lt hWin hi.2 hm (by decide))))))).mono (by omega)

private theorem eval_replaceFirstChain5_sat {Γ : List (Ty (e2eSig ℓ))}
    (rcs : Expr (drOO ℓ MP) Γ (.list Costed.drRecvChainT))
    (their : Expr (drOO ℓ MP) Γ Costed.PK)
    (newRc : Expr (drOO ℓ MP) Γ Costed.drRecvChainT) (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hrcs : Sat (aEnc ℓ Pt) (.list drRecvChainT) (5, drRcShpK ℓ Pt) ((liftE2EExpr rcs).eval ρ))
    (hnew : Sat (aEnc ℓ Pt) drRecvChainT (drRcShpK ℓ Pt) ((liftE2EExpr newRc).eval ρ)) :
    Sat (aEnc ℓ Pt) (.list drRecvChainT) (5, drRcShpK ℓ Pt)
      ((liftE2EExpr (replaceFirstChain5E rcs their newRc)).eval ρ) := by
  dsimp only [replaceFirstChain5E, liftE2EExpr, liftVar, Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get]
  have hf := foldr_mem_inv
    (fun x (acc : List (drRecvChainT (ℓ := ℓ) (Pt := Pt)).denote ×
        List (drRecvChainT (ℓ := ℓ) (Pt := Pt)).denote) =>
      (x :: acc.1, if (x.1 == (liftE2EExpr their).eval ρ) = true then (liftE2EExpr newRc).eval ρ :: acc.1 else x :: acc.2))
    ([], []) (fun rc => Sat (aEnc ℓ Pt) drRecvChainT (drRcShpK ℓ Pt) rc)
    (fun m acc => acc.1.length ≤ m ∧ acc.2.length ≤ m ∧
      (∀ rc ∈ acc.1, Sat (aEnc ℓ Pt) drRecvChainT (drRcShpK ℓ Pt) rc) ∧
      (∀ rc ∈ acc.2, Sat (aEnc ℓ Pt) drRecvChainT (drRcShpK ℓ Pt) rc))
    ⟨le_rfl, le_rfl, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
    (fun x m acc hx ⟨h1, h2, hq1, hq2⟩ => by
      refine ⟨Nat.succ_le_succ h1, ?_,
        fun c hc => by rcases List.mem_cons.1 hc with rfl | hc'; exact hx; exact hq1 c hc', ?_⟩
      · split; exact Nat.succ_le_succ h1; exact Nat.succ_le_succ h2
      · split
        · intro c hc
          rcases List.mem_cons.1 hc with rfl | hc'
          · exact hnew
          · exact hq1 c hc'
        · intro c hc
          rcases List.mem_cons.1 hc with rfl | hc'
          · exact hx
          · exact hq2 c hc')
    (((liftE2EExpr rcs).eval ρ).take 5) (fun rc hrc => hrcs.2 rc (List.mem_of_mem_take hrc))
  exact ⟨hf.2.1.trans (List.length_take_le 5 _), hf.2.2.2⟩

private theorem pureBnd_takeSkippedFromList (hWin : RAMWordWindow w)
    {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    {mks : Expr (drOO ℓ MP) Γ (.list (.prod Costed.BV256 Costed.U32))}
    {targetCtr : Expr (drOO ℓ MP) Γ Costed.U32} {Bmks Bctr : ℕ}
    (hmks : PureBnd ℓ w Pt MP (liftE2EExpr mks) P Bmks)
    (hctr : PureBnd ℓ w Pt MP (liftE2EExpr targetCtr) P Bctr) :
    PureBnd ℓ w Pt MP (liftE2EExpr (takeSkippedFromListE mks targetCtr)) P
      (Bmks + Bctr + 40000000) := by
  unfold takeSkippedFromListE; dsimp only [liftE2EExpr]
  refine (PureBnd.letE (PureBnd.pair hmks hctr)
    (PureBnd.letE
      (PureBnd.foldrB_inv 2000 (fits_of_lt64 hWin (by decide))
        (Inv := fun _ m (acc : Option (BitVec 256 × BitVec 32) ×
            List (BitVec 256 × BitVec 32) × List (BitVec 256 × BitVec 32)) =>
          acc.2.1.length ≤ m ∧ acc.2.2.length ≤ m)
        (pbZ hWin _ rfl) (pbZ hWin _ rfl) (fun _ _ => ⟨le_rfl, le_rfl⟩)
        (fun _ _ m acc _ _ ⟨h1, h2⟩ => by
          dsimp only [Expr.eval, Env.get]; split
          · exact ⟨Nat.succ_le_succ h1, h1.trans (Nat.le_succ m)⟩
          · exact ⟨Nat.succ_le_succ h1, Nat.succ_le_succ h2⟩)
        (PureBnd.ite (PureBnd.ofStatic hWin _ rfl)
          (PureBnd.pair (pbZ hWin _ rfl)
            (PureBnd.pair
              (PureBnd.cons (pbZ hWin _ rfl) (pbZ hWin _ rfl) fun ρ h => by
                rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; obtain ⟨m, hm, _, hi⟩ := h
                exact fits_of_le_lt hWin hi.1 hm (by decide))
              (pbZ hWin _ rfl)))
          (PureBnd.pair (pbZ hWin _ rfl)
            (PureBnd.pair
              (PureBnd.cons (pbZ hWin _ rfl) (pbZ hWin _ rfl) fun ρ h => by
                rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; obtain ⟨m, hm, _, hi⟩ := h
                exact fits_of_le_lt hWin hi.1 hm (by decide))
              (PureBnd.cons (pbZ hWin _ rfl) (pbZ hWin _ rfl) fun ρ h => by
                rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; obtain ⟨m, hm, _, hi⟩ := h
                exact fits_of_le_lt hWin hi.2 hm (by decide))))))
      (pbZ hWin _ rfl))).mono (by omega)

omit [BitCodec Pt] in
private theorem eval_takeSkippedFromList_len {Γ : List (Ty (e2eSig ℓ))}
    (mks : Expr (drOO ℓ MP) Γ (.list (.prod Costed.BV256 Costed.U32)))
    (targetCtr : Expr (drOO ℓ MP) Γ Costed.U32) (ρ : Env (liftCtx (Pt := Pt) Γ)) :
    ((liftE2EExpr (takeSkippedFromListE mks targetCtr)).eval ρ).2.length ≤ 2000 := by
  dsimp only [takeSkippedFromListE, liftE2EExpr, liftVar, Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get]
  exact (foldr_inv_len
    (fun (x : BitVec 256 × BitVec 32)
        (acc : Option (BitVec 256 × BitVec 32) × List (BitVec 256 × BitVec 32) × List (BitVec 256 × BitVec 32)) =>
      if (x.2 == (liftE2EExpr targetCtr).eval ρ) = true then (some x, x :: acc.2.1, acc.2.1)
      else (acc.1, x :: acc.2.1, x :: acc.2.2))
    (none, [], []) (fun m acc => acc.2.1.length ≤ m ∧ acc.2.2.length ≤ m) ⟨le_rfl, le_rfl⟩
    (fun _ m acc ⟨h1, h2⟩ => by
      split; exact ⟨Nat.succ_le_succ h1, h1.trans (Nat.le_succ m)⟩; exact ⟨Nat.succ_le_succ h1, Nat.succ_le_succ h2⟩)
    (((liftE2EExpr mks).eval ρ).take 2000)).2.trans (List.length_take_le 2000 _)

end Hooks

/-! ## §2. `drReceiveC` Stage `KEOK` / `KCOK` Certificates -/

@[expose] def drGlueSlope : ℕ := 23
@[expose] def drGhostSplitK : ℕ := 6800000000
@[expose] def drGhostJoinK : ℕ := 1700000000
@[expose] def drPrePureK : ℕ := 1000000
@[expose] def drSetupPureK : ℕ := 10000000
@[expose] def drConsumePureK : ℕ := 2000000000
@[expose] def drFinishPureK : ℕ := 2000000

@[expose] def drGlueConstK : ℕ :=
  drGhostSplitK + drGhostJoinK + drPrePureK + drSetupPureK + drConsumePureK + drFinishPureK

section StageProofs

variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
  {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
  {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}

private theorem keokT {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (e : AExpr ℓ MP Γ t) (hs : isStruct e = true) :
    KEOK S ℓ w cap MP hWin qc Q_dom P e (fun _ _ => True) 0 :=
  KEOK.struct e hs fun _ _ => trivial

private theorem keokNone {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Q : Env Γ → a.denote → Prop} {B : ℕ} :
    KEOK S ℓ w cap MP hWin qc Q_dom P (.none : AExpr ℓ MP Γ (.opt a))
      (fun ρ y => ∀ v, y = some v → Q ρ v) B :=
  KEOK.mono (KEOK.struct _ rfl fun _ _ _ h => nomatch h) (Nat.zero_le B)

private theorem kcokNone {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Q : Env Γ → a.denote → Prop} {B : ℕ} :
    KCOK S ℓ w cap MP hWin qc Q_dom P (.ret (.none : AExpr ℓ MP Γ (.opt a)))
      (fun ρ y => ∀ v, y = some v → Q ρ v) B :=
  KCOK.mono (B := 0) (KCOK.ret (KEOK.struct _ rfl fun _ _ _ h => nomatch h)) (Nat.zero_le B)

private theorem symSimple_keok [Inhabited Pt] [Zero Pt] (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30)
    (op : AtomicSymOp) (hnh : isNonHmacE2EOp (symAOp ℓ MP op) = true) {N Bq : ℕ}
    (hQry : SymQryOK S ℓ w Pt MP hWin qc Q_dom op N Bq)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (a : AExpr ℓ MP Γ ((atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).dom (symAOp ℓ MP op)))
    (hs : isStruct a = true)
    (hq : ∀ x, (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (symKTag S ℓ Pt MP w hWin op) x)).length ≤ N) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (.op (symAOp ℓ MP op) a) (fun _ _ => True) Bq :=
  KEOK.mono (KEOK.symTabledD hWin hℓ hcap op hnh hQry a (Qa := fun _ _ => True) (Ba := 0)
    (KEOK.struct a hs fun _ _ => trivial) (fun _ x _ _ => hq x) (fun _ _ _ _ _ _ => trivial)) (by omega)

theorem drRecvPre_keok {epMax W_c : ℕ}
    (hepFit : Fits w epMax) (hep144 : epMax ≤ 2 ^ 144) (hWFit : Fits w (16 * w * (W_c + 64)))
    {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (gE : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.GhostStT)
    (cE : Expr (drOO ℓ MP) Γ (CryptoVerification.E2E.Costed.B 32)) {Bg Bc : ℕ}
    (hg : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr gE)
      (fun _ g => GhostSnapWFW epMax g) Bg)
    (hc : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr cE)
      (fun _ c => bLen ℓ Pt c ≤ W_c) Bc) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr (drRecvPreE gE cE))
      (fun _ y => ∀ v, y = some v →
        Sat (aEnc ℓ Pt) ghostPartsT (ghostSnapPartsShpW epMax) v.1 ∧
        bLen ℓ Pt v.2.2.2.2.1 ≤ W_c ∧ bLen ℓ Pt v.2.2.2.2.2 ≤ W_c)
      (Bg + Bc + (drGlueSlope * W_c + 64 * ℓ + drGhostSplitK + drPrePureK)) := by
  have hWFit32 : Fits w (16 * w * (W_c + 32)) := lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hWFit
  unfold drRecvPreE; dsimp only [liftE2EExpr]
  refine KEOK.mono (KEOK.letE (Ba := Bg + Bc) (Bb := (23 * W_c + 64 * ℓ + 100000) + (6800000000 + 130000))
    (KEOK.pair hg hc) ?_) (by unfold drGlueSlope drGhostSplitK drPrePureK; omega)
  refine KEOK.caseOpt (a := liftTy (Pt := Pt) CryptoVerification.E2E.Costed.signalParsedT)
    (Qe := fun _ y => ∀ p, y = some p → bLen ℓ Pt p.2.1 ≤ W_c ∧ bLen ℓ Pt p.2.2.1 ≤ W_c)
    (Be := 23 * W_c + 64 * ℓ + 100000) (Bbody := 6800000000 + 130000)
    (KEOK.conseq (KEOK.signalMsgParse hWin hWFit32 (Lbit := W_c) (Ba := 0) (by exact trivial)
      (KEOK.struct _ rfl fun (.cons ⟨_, _⟩ _) h => h.2.2))
      (fun _ h _ => h) (fun _ _ _ _ hy p hp => ⟨(hy p hp).2.1, (hy p hp).2.2.1⟩) (by omega))
    keokNone ?_
  refine KEOK.letE (Qa := fun _ parts => Sat (aEnc ℓ Pt) ghostPartsT (ghostSnapPartsShpW epMax) parts)
    (Ba := 6800000000) (Bb := 130000)
    (KEOK.mono (KEOK.ghostStateSplit hWin hep144 hepFit (Ba := 0) (by exact trivial)
      (KEOK.struct _ rfl fun (.cons _ (.cons ⟨_, _⟩ _)) h => h.1.2.1)) (by omega)) ?_
  refine KEOK.ite (Bc := 130000) (Bbody := 0)
    (by dsimp only [sessionVersionEffE, gpVer, liftE2EExpr]; exact KEOK.ofStatic_true hWin _ rfl (by decide))
    (KEOK.caseOpt (Qe := fun _ _ => True) (Be := 0) (Bbody := 0) (keokT _ rfl) keokNone
      (KEOK.struct _ rfl fun (.cons _ (.cons _ (.cons parsed _))) h v hv => by
        obtain ⟨⟨⟨_, hp0⟩, hparts⟩, _⟩ := h
        have hp' := hp0 parsed rfl; cases hv
        exact ⟨hparts, hp'.1, hp'.2⟩))
    keokNone (fun _ _ _ => ⟨fun _ h => h, fun _ h => h⟩)

private theorem drRecvDhStep_keok [Inhabited Pt] [Zero Pt]
    (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30) {epMax BqRoot BqKpg : ℕ}
    (hepFit1 : Fits w (epMax + 1))
    (hRoot : SymQryOK S ℓ w Pt MP hWin qc Q_dom .sessionRootCreateChain 2048 BqRoot)
    (hKpg : SymQryOK S ℓ w Pt MP hWin qc Q_dom .sessionKeyPairGen 1024 BqKpg)
    {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (partsE : Expr (drOO ℓ MP) Γ Costed.ghostPartsT)
    (theirE : Expr (drOO ℓ MP) Γ Costed.PK)
    (rcCoinsE : Expr (drOO ℓ MP) Γ Costed.BV256) {Bp Bth Brc : ℕ}
    (hp : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr partsE)
      (fun _ p => Sat (aEnc ℓ Pt) ghostPartsT (ghostSnapPartsShpW epMax) p) Bp)
    (hth : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr theirE) (fun _ _ => True) Bth)
    (hrc : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr rcCoinsE) (fun _ _ => True) Brc) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr (drRecvDhStepE partsE theirE rcCoinsE))
      (fun _ y => ∀ v, y = some v → DrMidWFK ℓ Pt (epMax + 1) v.1 ∧ v.2.2.length ≤ 2000)
      (Bp + Bth + Brc + (2 * BqRoot + BqKpg + 5000000)) := by
  unfold drRecvDhStepE; dsimp only [liftE2EExpr]
  refine KEOK.mono (KEOK.letE (Ba := Bp + (Bth + Brc)) (Bb := 0 + (BqRoot + (BqKpg + (BqRoot + 100000))))
    (KEOK.pair hp (KEOK.pair hth hrc)) ?_) (by omega)
  refine KEOK.caseOpt (Qe := fun _ _ => True) (Be := 0) (Bbody := BqRoot + (BqKpg + (BqRoot + 100000)))
    (keokT _ rfl) keokNone ?_
  refine KEOK.caseOpt (Qe := fun _ _ => True) (Be := BqRoot) (Bbody := BqKpg + (BqRoot + 100000))
    (symSimple_keok hℓ hcap .sessionRootCreateChain rfl hRoot _ rfl (toQ_root_le S ℓ w Pt MP hWin))
    keokNone ?_
  refine KEOK.letE (Qa := fun _ _ => True) (Ba := BqKpg) (Bb := BqRoot + 100000)
    (symSimple_keok hℓ hcap .sessionKeyPairGen rfl hKpg _ rfl (toQ_kpg_le S ℓ w Pt MP hWin)) ?_
  refine KEOK.caseOpt (Qe := fun _ _ => True) (Be := BqRoot) (Bbody := 100000)
    (symSimple_keok hℓ hcap .sessionRootCreateChain rfl hRoot _ rfl (toQ_root_le S ℓ w Pt MP hWin))
    keokNone ?_
  let Γ5 : List (Ty (e2eSig ℓ)) :=
    .prod Costed.BV256 Costed.BV256 :: .prod Costed.PK Costed.BV256 ::
    .prod Costed.BV256 Costed.BV256 :: Costed.drSenderChainT ::
    .prod Costed.ghostPartsT (.prod Costed.PK Costed.BV256) :: Γ
  let topE : Expr (drOO ℓ MP) Γ5 _ := .var (.succ (.succ (.succ (.succ .zero))))
  let zeroE : Expr (drOO ℓ MP) Γ5 _ := e2ePureOp (.u32Lit 0#32) .unit
  refine PureBnd.toKEOK_post ?hpb ?hpost
  case hpb =>
    have hEpAdd : PureBnd ℓ w Pt MP (liftE2EExpr (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) (Γ := Γ5) (.add (gpEp (.fst topE)) (.nat 1)))
        (fun ρ5 : Env (liftCtx (Pt := Pt) Γ5) =>
          Sat (aEnc ℓ Pt) ghostPartsT (ghostSnapPartsShpW epMax)
            (envHd (envTl (envTl (envTl (envTl ρ5))))).1) 0 := by
      dsimp only [gpEp, topE, liftE2EExpr, liftVar]
      refine PureBnd.add (pbZ hWin _ rfl) (PureBnd.nat 1 (fits_of_lt64 hWin (by decide))) fun ρ5 h => ?_
      rcases ρ5 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨x4, _⟩⟩⟩⟩⟩
      exact lt_of_le_of_lt (Nat.succ_le_succ (h.2.2.2.2.2.2.2.1 : x4.1.2.2.2.2.2.2.2.1 ≤ epMax)) hepFit1
    refine (PureBnd.some (PureBnd.pair
      (PureBnd.pair (pbZ hWin _ rfl) (PureBnd.pair (PureBnd.ofStatic hWin _ rfl)
        (PureBnd.pair (PureBnd.ofStatic hWin _ rfl) (PureBnd.pair
          (pureBnd_pushEvict5 hWin (Γ := Γ5) (xs := gpRcs (.fst topE))
            (x := .pair (.fst (.snd topE)) (.pair (.some (.pair (.snd .v2) zeroE)) .nil))
            (by dsimp only [gpRcs, topE, liftE2EExpr, liftVar]; exact pbZ hWin _ rfl)
            (by dsimp only [topE, zeroE, e2ePureOp, liftE2EExpr, liftVar, castExprTy]; exact PureBnd.ofStatic hWin _ rfl))
          (PureBnd.pair (hEpAdd.conseq (fun _ h => h.1.1.1.1.2.1) le_rfl)
            (PureBnd.pair (hEpAdd.conseq (fun _ h => h.1.1.1.1.2.1) le_rfl)
              (pureBnd_pushEvict5 hWin (Γ := Γ5) (xs := gpCEps (.fst topE))
                (x := .add (gpEp (.fst topE)) (.nat 1))
                (by dsimp only [gpCEps, topE, liftE2EExpr, liftVar]; exact pbZ hWin _ rfl)
                (hEpAdd.conseq (fun _ h => h.1.1.1.1.2.1) le_rfl))))))))
      (PureBnd.ofStatic hWin _ rfl))).mono (by omega)
  case hpost =>
    intro ρ5 h v hv
    dsimp only [Expr.eval] at hv; cases hv
    dsimp only [DrMidWFK]
    rcases ρ5 with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨⟨parts, rest⟩, ρ0⟩⟩⟩⟩⟩
    have hp := h.1.1.1.1.2.1
    have hep1 : parts.2.2.2.2.2.2.2.1 + 1 ≤ epMax + 1 := Nat.succ_le_succ hp.2.2.2.2.2.2.2.1
    refine ⟨⟨?_, ?_, ?_, ?_⟩, Nat.zero_le 2000⟩
    · exact eval_pushEvict5_inv (MP := MP) (Γ := Γ5) (gpRcs (.fst topE))
        (.pair (.fst (.snd topE)) (.pair (.some (.pair (.snd .v2) zeroE)) .nil))
        (fun rc => Sat (aEnc ℓ Pt) drRecvChainT (drRcShpK ℓ Pt) rc) _ hp.2.2.2.2.2.2.2.2.2.2.1.2
        (sat_drRc_of_len _ (by dsimp only [liftE2EExpr, Expr.eval]; exact Nat.zero_le _))
    · simpa only [gpEp, liftE2EExpr, liftVar, Expr.eval, Env.get] using hep1
    · simpa only [gpEp, liftE2EExpr, liftVar, Expr.eval, Env.get] using hep1
    · exact eval_pushEvict5_inv (MP := MP) (Γ := Γ5) (gpCEps (.fst topE))
        (.add (gpEp (.fst topE)) (.nat 1)) (fun e => e ≤ epMax + 1) _
        (fun e he => (hp.2.2.2.2.2.2.2.2.1.2 e he).trans (Nat.le_succ epMax))
        (by simpa only [gpEp, topE, liftE2EExpr, liftVar, Expr.eval, Env.get] using hep1)

theorem drRecvChainSetup_keok [Inhabited Pt] [Zero Pt]
    (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30) {epMax BqRoot BqKpg : ℕ}
    (hepFit1 : Fits w (epMax + 1))
    (hRoot : SymQryOK S ℓ w Pt MP hWin qc Q_dom .sessionRootCreateChain 2048 BqRoot)
    (hKpg : SymQryOK S ℓ w Pt MP hWin qc Q_dom .sessionKeyPairGen 1024 BqKpg)
    {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (partsE : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.ghostPartsT)
    (theirE : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.PK)
    (rcCoinsE : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.BV256) {Bp Bth Brc : ℕ}
    (hp : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr partsE)
      (fun _ p => Sat (aEnc ℓ Pt) ghostPartsT (ghostSnapPartsShpW epMax) p) Bp)
    (hth : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr theirE) (fun _ _ => True) Bth)
    (hrc : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr rcCoinsE) (fun _ _ => True) Brc) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr (drRecvChainSetupE partsE theirE rcCoinsE))
      (fun _ y => ∀ v, y = some v → DrMidWFK ℓ Pt (epMax + 1) v.1 ∧ v.2.2.length ≤ 2000)
      (Bp + Bth + Brc + (2 * BqRoot + BqKpg + drSetupPureK)) := by
  unfold drRecvChainSetupE; dsimp only [liftE2EExpr]
  refine KEOK.mono (KEOK.letE (Ba := Bp + (Bth + Brc))
    (Bb := 100000 + (0 + (0 + (2 * BqRoot + BqKpg + 5000000))))
    (KEOK.pair hp (KEOK.pair hth hrc)) ?_) (by unfold drSetupPureK; omega)
  let Γ1 : List (Ty (e2eSig ℓ)) := .prod Costed.ghostPartsT (.prod Costed.PK Costed.BV256) :: Γ
  refine KEOK.letE (a := liftTy (Pt := Pt) (.prod .nat (.opt Costed.drRecvChainT)))
    (Qa := fun _ found => found.1 ≤ 5 ∧ ∀ rc, found.2 = some rc → Sat (aEnc ℓ Pt) drRecvChainT (drRcShpK ℓ Pt) rc)
    (Ba := 100000) (Bb := 0 + (0 + (2 * BqRoot + BqKpg + 5000000)))
    ((pureBnd_findChainWithIdx5 hWin (Γ := Γ1) (pbZ hWin _ rfl) (pbZ hWin _ rfl)).mono (by omega)
      |>.toKEOK_post fun (.cons ⟨parts, _⟩ _) h =>
      eval_findChainWithIdx5_inv (MP := MP) (Γ := Γ1) (gpRcs (.fst .v0)) (.fst (.snd .v0)) _
        h.2.1.2.2.2.2.2.2.2.2.2.2.1) ?_
  refine KEOK.caseOpt (a := liftTy (Pt := Pt) Costed.drRecvChainT)
    (Qe := fun _ y => ∀ rc, y = some rc → Sat (aEnc ℓ Pt) drRecvChainT (drRcShpK ℓ Pt) rc)
    (Be := 0) (Bbody := 0 + (2 * BqRoot + BqKpg + 5000000))
    (KEOK.struct _ rfl fun (.cons _ _) h => h.2.2)
    (KEOK.mono (drRecvDhStep_keok hℓ hcap hepFit1 hRoot hKpg
      (Γ := .prod .nat (.opt Costed.drRecvChainT) :: Γ1)
      (.fst .v1) (.fst (.snd .v1)) (.snd (.snd .v1)) (Bp := 0) (Bth := 0) (Brc := 0)
      (KEOK.struct _ rfl fun (.cons _ (.cons ⟨_, _⟩ _)) h => h.1.1.2.1) (keokT _ rfl) (keokT _ rfl)) (by omega)) ?_
  refine KEOK.caseOpt (Qe := fun _ _ => True) (Be := 0) (Bbody := 2 * BqRoot + BqKpg + 5000000)
    (keokT _ rfl) keokNone ?_
  let Γ4 : List (Ty (e2eSig ℓ)) :=
    .prod Costed.BV256 Costed.U32 :: Costed.drRecvChainT :: .prod .nat (.opt Costed.drRecvChainT) :: Γ1
  refine PureBnd.toKEOK_post ?hpb ?hpost
  case hpb =>
    refine (PureBnd.some (PureBnd.pair
      (PureBnd.pair (pbZ hWin _ rfl) (PureBnd.pair (pbZ hWin _ rfl) (PureBnd.pair (pbZ hWin _ rfl)
        (PureBnd.pair (pbZ hWin _ rfl) (PureBnd.pair (pbZ hWin _ rfl) (PureBnd.pair
          (pureBnd_getDZero5 hWin (Γ := Γ4) (cEps := gpCEps (.fst .v3)) (idx := .fst .v2)
            (by dsimp only [gpCEps, Expr.v3, liftE2EExpr, liftVar]; exact pbZ hWin _ rfl)
            (by dsimp only [Expr.v2, liftE2EExpr, liftVar]; exact pbZ hWin _ rfl)
            fun ρ4 h => by rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨found, _⟩⟩⟩; exact h.1.1.2.1)
          (pbZ hWin _ rfl))))))) (pbZ hWin _ rfl))).mono (by omega)
  case hpost =>
    intro ρ4 h v hv
    dsimp only [Expr.eval] at hv; cases hv
    dsimp only [DrMidWFK]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨parts, _⟩, _⟩⟩⟩⟩
      simp only [gpRcs, Expr.v3, liftE2EExpr, liftVar, Expr.eval, Env.get]
      exact h.1.1.1.2.1.2.2.2.2.2.2.2.2.2.2.1
    · rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨parts, _⟩, _⟩⟩⟩⟩
      simp only [gpEp, Expr.v3, liftE2EExpr, liftVar, Expr.eval, Env.get]
      exact (h.1.1.1.2.1.2.2.2.2.2.2.2.1 : parts.2.2.2.2.2.2.2.1 ≤ epMax).trans (Nat.le_succ epMax)
    · exact (eval_getDZero5_le (MP := MP) (Γ := Γ4) (gpCEps (.fst .v3)) (.fst .v2) ρ4
        (by rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨parts, _⟩, _⟩⟩⟩⟩
            exact h.1.1.1.2.1.2.2.2.2.2.2.2.2.1.2)).trans (Nat.le_succ epMax)
    · rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨parts, _⟩, _⟩⟩⟩⟩
      simp only [gpCEps, Expr.v3, liftE2EExpr, liftVar, Expr.eval, Env.get]
      have hc0 := h.1.1.1.2.1.2.2.2.2.2.2.2.2.1
      exact ⟨hc0.1, fun e he => (hc0.2 e he).trans (Nat.le_succ epMax)⟩
    · rcases ρ4 with _ | ⟨_, _ | ⟨rc, _ | ⟨_, _⟩⟩⟩
      simp only [Expr.v1, liftE2EExpr, liftVar, Expr.eval, Env.get]
      exact (h.1.2 rc rfl).2.2.1

private theorem drRecvTakeSkipped_keok {Γ : List (Ty (e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (theirE : Expr (drOO ℓ MP) Γ Costed.PK) (msgCtrE : Expr (drOO ℓ MP) Γ Costed.U32)
    (rcs1E : Expr (drOO ℓ MP) Γ (.list Costed.drRecvChainT))
    (activeE : Expr (drOO ℓ MP) Γ (drChainActiveT ℓ)) :
    (∀ ρ, P ρ → Sat (aEnc ℓ Pt) (.list drRecvChainT) (5, drRcShpK ℓ Pt) ((liftE2EExpr rcs1E).eval ρ)) →
    PureBnd ℓ w Pt MP (liftE2EExpr theirE) P 0 → PureBnd ℓ w Pt MP (liftE2EExpr msgCtrE) P 0 →
    PureBnd ℓ w Pt MP (liftE2EExpr rcs1E) P 0 → PureBnd ℓ w Pt MP (liftE2EExpr activeE) P 0 →
    KEOK S ℓ w cap MP hWin qc Q_dom P
      (liftE2EExpr (drRecvTakeSkippedE theirE msgCtrE rcs1E activeE))
      (fun _ y => ∀ p, y = some p → Sat (aEnc ℓ Pt) (.list drRecvChainT) (5, drRcShpK ℓ Pt) p.2)
      50000000 := by
  intro hP hth hctr hrcs hact
  let Γ1 : List (Ty (e2eSig ℓ)) :=
    .prod (.prod Costed.PK Costed.U32) (.prod (.list Costed.drRecvChainT) (drChainActiveT ℓ)) :: Γ
  let Γ3 : List (Ty (e2eSig ℓ)) :=
    .prod Costed.BV256 Costed.U32 ::
    .prod (.opt (.prod Costed.BV256 Costed.U32)) (.list (.prod Costed.BV256 Costed.U32)) :: Γ1
  refine PureBnd.toKEOK_post ?hpb ?hpost
  case hpb =>
    unfold drRecvTakeSkippedE; dsimp only [liftE2EExpr]
    refine (PureBnd.letE (PureBnd.pair (PureBnd.pair hth hctr) (PureBnd.pair hrcs hact))
      (PureBnd.letE (pureBnd_takeSkippedFromList hWin (Γ := Γ1) (pbZ hWin _ rfl) (pbZ hWin _ rfl))
        (PureBnd.caseOpt (pbZ hWin _ rfl) (pbZ hWin _ rfl)
          (PureBnd.some (PureBnd.pair (pbZ hWin _ rfl)
            (pureBnd_replaceFirstChain5 hWin (Γ := Γ3) (pbZ hWin _ rfl) (pbZ hWin _ rfl) (pbZ hWin _ rfl))))))).mono (by omega)
  case hpost =>
    intro ρ hPρ p hp; unfold drRecvTakeSkippedE at hp
    simp only [liftE2EExpr, liftVar, Expr.v0, Expr.eval, Env.get] at hp
    let ρ1 : Env (liftCtx (Pt := Pt) Γ1) :=
      .cons (((liftE2EExpr theirE).eval ρ, (liftE2EExpr msgCtrE).eval ρ),
        ((liftE2EExpr rcs1E).eval ρ, (liftE2EExpr activeE).eval ρ)) ρ
    let sk := (liftE2EExpr (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
      (takeSkippedFromListE (Γ := Γ1) (.snd (.snd (.snd .v0))) (.snd (.fst .v0)))).eval ρ1
    have hsk_len : sk.2.length ≤ 2000 :=
      eval_takeSkippedFromList_len (MP := MP) (Γ := Γ1) (.snd (.snd (.snd .v0))) (.snd (.fst .v0)) ρ1
    have hsk_eq : ((liftE2EExpr (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
      (takeSkippedFromListE (Γ := Γ1) (.snd (.snd (.snd .v0))) (.snd (.fst .v0)))).eval ρ1) = sk := rfl
    dsimp only [Expr.v0, ρ1] at hsk_eq; rw [hsk_eq] at hp
    cases hsk1 : sk.1 with
    | none => simp only [hsk1] at hp; cases hp
    | some k =>
        simp only [hsk1] at hp; cases hp
        exact eval_replaceFirstChain5_sat (MP := MP) (Γ := Γ3) (.fst (.snd .v2)) (.fst (.fst .v2))
          (.pair (.fst (.fst .v2)) (.pair (.some (.fst (.snd (.snd .v2)))) (.snd .v1)))
          (.cons k (.cons sk ρ1)) (hP ρ hPρ) (sat_drRc_of_len _ hsk_len)

private theorem advanceSingleChain_kcok [Inhabited Pt] [Zero Pt]
    (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30) {BqCs : ℕ}
    (hCs : SymQryOK S ℓ w Pt MP hWin qc Q_dom .chainStep 1024 BqCs)
    {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (ckInit : Expr (drOO ℓ MP) Γ (.prod Costed.BV256 Costed.U32))
    (mksInit : Expr (drOO ℓ MP) Γ (.list (.prod Costed.BV256 Costed.U32)))
    (targetCtr : Expr (drOO ℓ MP) Γ Costed.U32)
    (hck : PureBnd ℓ w Pt MP (liftE2EExpr ckInit) P 0)
    (hmks : PureBnd ℓ w Pt MP (liftE2EExpr mksInit) P 0)
    (hctr : PureBnd ℓ w Pt MP (liftE2EExpr targetCtr) P 0)
    (hmks_len : ∀ ρ, P ρ → ((liftE2EExpr mksInit).eval ρ).length ≤ 2000) :
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (liftDrC S ℓ MP (advanceSingleChainC (drIe ℓ) ckInit mksInit targetCtr))
      (fun _ y => ∀ p, y = some p → p.2.length ≤ 2000) (25000 * (BqCs + 20000)) := by
  dsimp only [advanceSingleChainC, liftDrC, liftE2ECoinComp, liftE2EExpr]
  refine KCOK.mono (KCOK.bind
    (a := liftTy (Pt := Pt) (.prod .nat (.prod Costed.U32 (.opt (drChainActiveT ℓ)))))
    (Qa := fun _ x => x.1 = 2000 ∧ ∀ (p : (liftTy (Pt := Pt) (drChainActiveT ℓ)).denote),
      x.2.2 = some p → p.2.length ≤ 2000) (Bc := 0) (Bk := 0 + 25000 * (BqCs + 20000))
    (KCOK.ret ((PureBnd.pair (PureBnd.ofStatic hWin _ rfl) (PureBnd.pair hctr (PureBnd.some (PureBnd.pair hck hmks)))).mono (by omega)
      |>.toKEOK_post fun ρ hP => ⟨rfl, fun p hp => by cases hp; exact hmks_len ρ hP⟩)) ?_) (by omega)
  let tInit := Ty.prod .nat (.prod (Costed.U32 (ℓ := ℓ)) (.opt (drChainActiveT ℓ)))
  let initE := liftE2EExpr (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
    (encT := MP.sp.encT) (Γ := tInit :: Γ) (.snd (.snd .v0))
  refine KCOK.iter_pure 25000 (e := initE) (hpe := trivial)
    (Inv := fun _ _ acc => ∀ (p : (liftTy (Pt := Pt) (drChainActiveT ℓ)).denote),
      acc = some p → p.2.length ≤ 2000) (Be := 0) (Bb := BqCs + 20000) (fits_of_lt64 hWin (by decide))
    (KEOK.struct initE rfl fun (.cons _ _) h => h.2.2)
    (fun _ _ => KCOK.ret (KEOK.mono (KEOK.caseOpt (a := liftTy (Pt := Pt) (drChainActiveT ℓ))
      (Qe := fun _ acc => ∀ p, acc = some p → p.2.length ≤ 2000) (Be := 0) (Bbody := 20000 + BqCs)
      (KEOK.struct _ rfl fun (.cons _ _) h => h.2) keokNone
      (KEOK.ite (Bc := 20000) (Bbody := BqCs) (KEOK.ofStatic_true hWin _ rfl (by decide))
        (KEOK.mono (KEOK.caseOpt (Qe := fun _ _ => True) (Be := BqCs) (Bbody := 0)
          (symSimple_keok hℓ hcap .chainStep rfl hCs _ rfl (toQ_cs_le S ℓ w Pt MP hWin)) keokNone
          (PureBnd.toKEOK_post
            ((PureBnd.some (PureBnd.pair (pbZ hWin _ rfl) (PureBnd.take (pbZ hWin _ rfl)
              (PureBnd.cons (pbZ hWin _ rfl) (pbZ hWin _ rfl) fun ρ4 h => by
                rcases ρ4 with _ | ⟨_, _ | ⟨p0, _⟩⟩
                simp only [Expr.v1, liftE2EExpr, liftVar, Expr.eval, Env.get, envHd, envTl] at h ⊢
                exact fits_of_lt64 hWin (by have := h.1.2 p0 rfl; omega))))).mono (by omega))
            fun ρ4 h p hp => by
              rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨x0, _⟩⟩⟩⟩; cases hp
              simp only [Expr.v0, Expr.v1, Expr.v3, liftE2EExpr, liftVar, Expr.eval, Env.get, envHd, envTl] at h ⊢
              rw [h.1.1.1.2.1]; exact List.length_take_le 2000 _)) (by omega))
        (KEOK.struct _ rfl fun (.cons p0 _) h p hp => by cases hp; exact h.2 p0 rfl)
        (fun _ _ _ => ⟨fun _ h => h, fun _ h => h⟩))) (by omega)))

private theorem drRecvAfterAdv_keok [Inhabited Pt] [Zero Pt]
    (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30) {BqCs : ℕ}
    (hCs : SymQryOK S ℓ w Pt MP hWin qc Q_dom .chainStep 1024 BqCs)
    {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (theirE : Expr (drOO ℓ MP) Γ Costed.PK)
    (rcs1E : Expr (drOO ℓ MP) Γ (.list Costed.drRecvChainT))
    (advPairE : Expr (drOO ℓ MP) Γ (drChainActiveT ℓ)) {Bth Brcs Badv : ℕ}
    (hth : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr theirE) (fun _ _ => True) Bth)
    (hrcs : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr rcs1E)
      (fun _ rcs => Sat (aEnc ℓ Pt) (.list drRecvChainT) (5, drRcShpK ℓ Pt) rcs) Brcs)
    (hadv : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr advPairE) (fun _ p => p.2.length ≤ 2000) Badv) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr (drRecvAfterAdvE theirE rcs1E advPairE))
      (fun _ y => ∀ p, y = some p → Sat (aEnc ℓ Pt) (.list drRecvChainT) (5, drRcShpK ℓ Pt) p.2)
      (Bth + Brcs + Badv + (BqCs + 200000)) := by
  unfold drRecvAfterAdvE; dsimp only [liftE2EExpr]
  refine KEOK.mono (KEOK.letE (Ba := Bth + (Brcs + Badv)) (Bb := BqCs + 100000)
    (KEOK.pair hth (KEOK.pair hrcs hadv)) ?_) (by omega)
  refine KEOK.caseOpt (Qe := fun _ _ => True) (Be := BqCs) (Bbody := 100000)
    (symSimple_keok hℓ hcap .chainStep rfl hCs _ rfl (toQ_cs_le S ℓ w Pt MP hWin)) keokNone ?_
  let Γ2 : List (Ty (e2eSig ℓ)) :=
    .prod (.prod Costed.BV256 Costed.U32) Costed.BV256 ::
    .prod Costed.PK (.prod (.list Costed.drRecvChainT) (drChainActiveT ℓ)) :: Γ
  exact (PureBnd.some (PureBnd.pair (pbZ hWin _ rfl)
    (pureBnd_replaceFirstChain5 hWin (Γ := Γ2) (pbZ hWin _ rfl) (pbZ hWin _ rfl) (pbZ hWin _ rfl)))).mono (by omega)
    |>.toKEOK_post fun (.cons _ (.cons ⟨_, rcs, act⟩ _)) h p hp => by
      cases hp
      exact eval_replaceFirstChain5_sat (MP := MP) (Γ := Γ2) (.fst (.snd .v1)) (.fst .v1)
        (.pair (.fst .v1) (.pair (.some (.fst .v0)) (.snd (.snd (.snd .v1))))) _
        h.1.2.2.1 (sat_drRc_of_len _ h.1.2.2.2)

theorem drRecvConsume_kcok [Inhabited Pt] [Zero Pt]
    (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30) {BqCs : ℕ}
    (hCs : SymQryOK S ℓ w Pt MP hWin qc Q_dom .chainStep 1024 BqCs)
    {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (theirE : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.PK)
    (msgCtrE : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.U32)
    (rcs1E : Expr (drOO ℓ MP) Γ (.list CryptoVerification.E2E.Costed.drRecvChainT))
    (activeE : Expr (drOO ℓ MP) Γ (drChainActiveT ℓ)) {Bth Bctr Brcs Bact : ℕ}
    (hth : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr theirE) (fun _ _ => True) Bth)
    (hctr : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr msgCtrE) (fun _ _ => True) Bctr)
    (hrcs : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr rcs1E)
      (fun _ rcs => Sat (aEnc ℓ Pt) (.list drRecvChainT) (5, drRcShpK ℓ Pt) rcs) Brcs)
    (hact : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr activeE)
      (fun _ act => act.2.length ≤ 2000) Bact) :
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (liftDrC S ℓ MP (drRecvConsumeC (drIe ℓ) theirE msgCtrE rcs1E activeE))
      (fun _ y => ∀ p, y = some p → Sat (aEnc ℓ Pt) (.list drRecvChainT) (5, drRcShpK ℓ Pt) p.2)
      (Bth + Bctr + Brcs + Bact + (25001 * BqCs + drConsumePureK)) := by
  dsimp only [drRecvConsumeC, liftDrC, liftE2ECoinComp]
  let Γ1 : List (Ty (e2eSig ℓ)) :=
    .prod (.prod Costed.PK Costed.U32) (.prod (.list Costed.drRecvChainT) (drChainActiveT ℓ)) :: Γ
  refine KCOK.mono (KCOK.bind (Bc := (Bth + Bctr) + (Brcs + Bact))
    (Bk := 20000 + (80000 + (25000 * (BqCs + 20000) + (0 + (BqCs + 50000000)))))
    (KCOK.ret (KEOK.pair (KEOK.pair hth hctr) (KEOK.pair hrcs hact))) ?_) (by unfold drConsumePureK; omega)
  refine KCOK.ite (Qb := fun _ _ => True) (Bb := 20000)
    (Bbody := 80000 + (25000 * (BqCs + 20000) + (0 + (BqCs + 50000000))))
    (by dsimp only [e2ePureOp, liftE2EExpr]; exact KEOK.ofStatic_true hWin _ rfl (by decide))
    (KCOK.mono (KCOK.ret (drRecvTakeSkipped_keok (Γ := Γ1)
      (.fst (.fst .v0)) (.snd (.fst .v0)) (.fst (.snd .v0)) (.snd (.snd .v0))
      (fun (.cons ⟨_, rcs, _⟩ _) h => h.1.2.2.1)
      (pbZ hWin _ rfl) (pbZ hWin _ rfl) (pbZ hWin _ rfl) (pbZ hWin _ rfl))) (by omega)) ?_
  refine KCOK.ite (Qb := fun _ _ => True) (Bb := 80000)
    (Bbody := 25000 * (BqCs + 20000) + (0 + (BqCs + 50000000)))
    (by dsimp only [e2ePureOp, liftE2EExpr]; exact KEOK.ofStatic_true hWin _ rfl (by decide)) kcokNone ?_
  refine KCOK.bind (a := liftTy (Pt := Pt) (.opt (drChainActiveT ℓ)))
    (Qa := fun _ y => ∀ (p : (liftTy (Pt := Pt) (drChainActiveT ℓ)).denote), y = some p → p.2.length ≤ 2000)
    (Bc := 25000 * (BqCs + 20000)) (Bk := 0 + (BqCs + 50000000))
    (advanceSingleChain_kcok hℓ hcap hCs (Γ := Γ1)
      (.fst (.snd (.snd .v0))) (.snd (.snd (.snd .v0))) (.snd (.fst .v0))
      (pbZ hWin _ rfl) (pbZ hWin _ rfl) (pbZ hWin _ rfl) fun (.cons ⟨_, _, act⟩ _) h => h.1.1.2.2.2)
    (KCOK.caseOpt (a := liftTy (Pt := Pt) (drChainActiveT ℓ))
      (Qe := fun _ y => ∀ p, y = some p → p.2.length ≤ 2000) (Be := 0) (Bbody := BqCs + 50000000)
      (KEOK.struct _ rfl fun (.cons _ _) h => h.2) kcokNone
      (KCOK.mono (KCOK.ret (drRecvAfterAdv_keok hℓ hcap hCs
        (Γ := drChainActiveT ℓ :: .opt (drChainActiveT ℓ) :: Γ1)
        (.fst (.fst .v2)) (.fst (.snd .v2)) .v0 (Bth := 0) (Brcs := 0) (Badv := 0)
        (keokT _ rfl)
        (KEOK.struct _ rfl fun (.cons _ (.cons _ (.cons ⟨_, rcs, _⟩ _))) h => h.1.1.1.1.2.2.1)
        (KEOK.struct _ rfl fun (.cons adv _) h => h.2 adv rfl))) (by omega)))

private theorem sat_join_of_parts {epMax : ℕ}
    (p : (_root_.ReductionDsl.ghostPartsT (ℓ := ℓ) (Pt := Pt)).denote)
    (m : (liftTy (Pt := Pt) (drRatchetMidT ℓ)).denote)
    (rcs : List (_root_.ReductionDsl.drRecvChainT (ℓ := ℓ) (Pt := Pt)).denote)
    (pq : (B (ℓ := ℓ) (Pt := Pt) 32).denote)
    (hp : Sat (aEnc ℓ Pt) ghostPartsT (ghostSnapPartsShpW epMax) p)
    (hm : DrMidWFK ℓ Pt (epMax + 1) m)
    (hrcs : Sat (aEnc ℓ Pt) (.list drRecvChainT) (5, drRcShpK ℓ Pt) rcs)
    (hpq : Sat (aEnc ℓ Pt) (B 32) (11000, 9 * 352000 + 1) pq) :
    Sat (aEnc ℓ Pt) ghostPartsT (ghostJoinPartsShpW (epMax + 1))
      (p.1, p.2.1, p.2.2.1, p.2.2.2.1, m.1, m.2.1, false,
       m.2.2.2.2.1, m.2.2.2.2.2.2, m.2.2.1, rcs, pq) :=
  ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, sat_bv256_any _, sat_u32_any _, trivial, hm.2.1, hm.2.2.2,
    match m.2.2.1 with
    | none => trivial
    | some sc => ⟨⟨sat_pk_any sc.1.1, sat_bv256_any sc.1.2⟩, ⟨sat_bv256_any sc.2.1, sat_u32_any sc.2.2⟩⟩,
    hrcs, hpq⟩

theorem drRecvFinish_keok [Inhabited Pt] [Zero Pt]
    (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30) {epMax W_c BqDmk : ℕ} {BqMac BqDec : ℕ → ℕ}
    (hep144 : epMax + 1 ≤ 2 ^ 144)
    (hDmk : SymQryOK S ℓ w Pt MP hWin qc Q_dom .deriveMsgKeys 1024 BqDmk)
    (hMac : SymQryOK S ℓ w Pt MP hWin qc Q_dom .signalMsgVerifyMac (W_c + 4096) (BqMac W_c))
    (hDec : SymQryOK S ℓ w Pt MP hWin qc Q_dom .aes256CbcDec (W_c + 1024) (BqDec W_c))
    {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (cE : Expr (drOO ℓ MP) Γ (CryptoVerification.E2E.Costed.B 32))
    (partsE : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.ghostPartsT)
    (remIdE : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.IdKey)
    (msgCtrE : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.U32)
    (msgCtE : Expr (drOO ℓ MP) Γ (CryptoVerification.E2E.Costed.B 32))
    (midE : Expr (drOO ℓ MP) Γ (drRatchetMidT ℓ))
    (consOutE : Expr (drOO ℓ MP) Γ
      (.prod (.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.U32)
        (.list CryptoVerification.E2E.Costed.drRecvChainT)))
    (pqOutE : Expr (drOO ℓ MP) Γ
      (.prod (CryptoVerification.E2E.Costed.B 32) (.opt CryptoVerification.E2E.Costed.BV256)))
    {Bc Bp Brem Bctr Bct Bmid Bcons Bpq : ℕ}
    (hc : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr cE) (fun _ c => bLen ℓ Pt c ≤ W_c) Bc)
    (hp : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr partsE)
      (fun _ p => Sat (aEnc ℓ Pt) ghostPartsT (ghostSnapPartsShpW epMax) p) Bp)
    (hrem : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr remIdE) (fun _ _ => True) Brem)
    (hctr : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr msgCtrE) (fun _ _ => True) Bctr)
    (hct : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr msgCtE)
      (fun _ ct => bLen ℓ Pt ct ≤ W_c) Bct)
    (hmid : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr midE)
      (fun _ m => DrMidWFK ℓ Pt (epMax + 1) m) Bmid)
    (hcons : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr consOutE)
      (fun _ co => Sat (aEnc ℓ Pt) (.list drRecvChainT) (5, drRcShpK ℓ Pt) co.2) Bcons)
    (hpq : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr pqOutE)
      (fun _ pq => Sat (aEnc ℓ Pt) (B 32) (11000, 9 * 352000 + 1) pq.1) Bpq) :
    KEOK S ℓ w cap MP hWin qc Q_dom P
      (liftE2EExpr (drRecvFinishE cE partsE remIdE msgCtrE msgCtE midE consOutE pqOutE))
      (fun _ y => ∀ v, y = some v →
        GhostSnapWFW (epMax + 1) v.1 ∧ v.2.1 ≤ epMax + 1 ∧ v.2.2.1 ≤ 2 ^ 32)
      (Bc + Bp + Brem + Bctr + Bct + Bmid + Bcons + Bpq +
        (BqDmk + BqMac W_c + BqDec W_c + drGhostJoinK + drFinishPureK)) := by
  unfold drRecvFinishE; dsimp only [liftE2EExpr]
  refine KEOK.mono (KEOK.letE (Ba := (Bc + Bp) + ((Brem + (Bctr + Bct)) + (Bmid + (Bcons + Bpq))))
    (Bb := BqDmk + ((300000 + BqMac W_c) + (BqDec W_c + (1700000000 + 60000))))
    (KEOK.pair (KEOK.pair hc hp)
      (KEOK.pair (KEOK.pair hrem (KEOK.pair hctr hct)) (KEOK.pair hmid (KEOK.pair hcons hpq)))) ?_)
    (by unfold drGhostJoinK drFinishPureK; omega)
  refine KEOK.letE (Qa := fun _ _ => True) (Ba := BqDmk)
    (Bb := (300000 + BqMac W_c) + (BqDec W_c + (1700000000 + 60000)))
    (symSimple_keok hℓ hcap .deriveMsgKeys rfl hDmk _ rfl (toQ_dmk_le S ℓ w Pt MP hWin)) ?_
  refine KEOK.ite (Bc := 300000 + BqMac W_c) (Bbody := BqDec W_c + (1700000000 + 60000))
    (KEOK.symTabledD hWin hℓ hcap .signalMsgVerifyMac rfl hMac _
      (Qa := fun _ x => bLen ℓ Pt x.1 ≤ W_c ∧ ∀ bs, x.2.1 = some bs → bLen ℓ Pt bs ≤ 1153) (Ba := 300000)
      (PureBnd.toKEOK_post (by
        dsimp only [expectedAddrsE, liftE2EExpr]
        exact (PureBnd.pair (pbZ hWin _ rfl) (PureBnd.pair
          (PureBnd.ite (pbZ hWin _ rfl)
            (pureBnd_optBytes32Lit hWin _ (serializedPartyAddresses_length_le_128 uuidTryParse .A .B))
            (pureBnd_optBytes32Lit hWin _ (serializedPartyAddresses_length_le_128 uuidTryParse .B .A)))
          (pbZ hWin _ rfl))).mono (by omega))
        fun (.cons mks0 (.cons ⟨⟨c0, parts0⟩, rest0⟩ ρ0)) h => by
          refine ⟨h.1.2.1.1, fun bs hbs => ?_⟩
          dsimp only [expectedAddrsE, gpIsB, Expr.v1, liftE2EExpr, liftVar, castExprTy, Expr.eval] at hbs
          simp only [Env.get] at hbs
          cases hb : parts0.1 <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hbs
          · exact eval_optBytes32Lit_le (MP := MP) _ (serializedPartyAddresses_length_le_128 uuidTryParse .B .A) _ bs hbs
          · exact eval_optBytes32Lit_le (MP := MP) _ (serializedPartyAddresses_length_le_128 uuidTryParse .A .B) _ bs hbs)
      (fun _ x _ ⟨hc0, had0⟩ => toQ_mac_le S ℓ w W_c Pt MP hWin x hc0 had0) (fun _ _ _ _ _ _ => trivial))
    ?_ keokNone (fun _ _ _ => ⟨fun _ h => h, fun _ h => h⟩)
  refine KEOK.caseOpt (Qe := fun _ _ => True) (Be := BqDec W_c) (Bbody := 1700000000 + 60000)
    (KEOK.mono (KEOK.symTabledD hWin hℓ hcap .aes256CbcDec rfl hDec _
      (Qa := fun _ x => bLen ℓ Pt x.2.2 ≤ W_c) (Ba := 0)
      (KEOK.struct _ rfl fun (.cons _ (.cons ⟨_, ⟨_, _, ct0⟩, _⟩ _)) h => h.1.2.2.1.2.2)
      (fun _ x _ hct0 => toQ_dec_le S ℓ w W_c Pt MP hWin x hct0) (fun _ _ _ _ _ _ => trivial)) (by omega))
    keokNone ?_
  refine KEOK.conseq (KEOK.some (KEOK.pair (Qa := fun _ g => GhostSnapWFW (epMax + 1) g)
      (Qb := fun _ (y : ℕ × ℕ × (_root_.ReductionDsl.PlainT (ℓ := ℓ) (Pt := Pt)).denote) =>
        y.1 ≤ epMax + 1 ∧ y.2.1 ≤ 2 ^ 32) (Ba := 1700000000) (Bb := 60000) ?hJoin ?hTail))
    (fun _ h _ => h) (fun _ _ _ _ ⟨_, hEq, hp⟩ v hv => by rw [hEq] at hv; cases hv; exact ⟨hp.1, hp.2.1, hp.2.2⟩) (by omega)
  case hJoin =>
    exact KEOK.conseq (KEOK.ghostStateJoin hWin hep144
      (ExprOps.mono (fun _ hf => hf.elim) _ (isStruct_noOps _ rfl)) (Ba := 0)
      (KEOK.struct _ rfl fun (.cons _ (.cons _ (.cons vtop _))) h => by
        obtain ⟨⟨_, hparts0⟩, _, hmid0, hcons0, hpq0⟩ := h.1.1.2
        dsimp only [gpMk, gpIsB, gpVer, gpLocId, gpRemId, Expr.v2, liftE2EExpr, liftVar, Expr.eval, Env.get]
        exact sat_join_of_parts vtop.1.2 vtop.2.2.1 vtop.2.2.2.1.2 vtop.2.2.2.2.1 hparts0 hmid0 hcons0 hpq0))
      (fun _ h _ => h) (fun _ _ _ _ hg => hg.1) (by omega)
  case hTail =>
    refine PureBnd.toKEOK_post ?_ fun (.cons _ (.cons _ (.cons vtop _))) h =>
      ⟨h.1.1.2.2.2.1.2.2.1, vtop.2.1.2.1.isLt⟩
    refine (PureBnd.pair (pbZ hWin _ rfl) (PureBnd.pair
      (PureBnd.add (PureBnd.ofStatic hWin _ rfl) (PureBnd.ofStatic hWin _ rfl) fun ρ _ => by
        rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨vtop, _⟩⟩⟩
        exact fits_of_lt64 hWin (by change vtop.2.1.2.1.toNat + 1 < 2 ^ 64; have := vtop.2.1.2.1.isLt; omega))
      (pbZ hWin _ rfl))).mono (by decide)

end StageProofs

/-! ## §3. Send/Tr/Ch Stage Guard, Leaves, Stage `KCOK`s & Ch-Arm `KCOK` -/

section StageAux

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hWin : RAMWordWindow w} {cap : ℕ}
  {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}

abbrev sendInCtx (ℓ : ℕ) (X : Ty (e2eSig ℓ)) (Γ' : List (Ty (e2eSig ℓ))) : List (Ty (e2eSig ℓ)) :=
  .prod (e2eGsTy ℓ) (.prod .bool X) :: Γ'

@[expose] def SendGuardPre {X : Ty (e2eSig ℓ)} {Γ' : List (Ty (e2eSig ℓ))} (k : ℕ)
    (εR : Env (liftCtx (Pt := Pt) (sendInCtx ℓ X Γ')) → Shp (liftTy (Pt := Pt) (.prod .bool X)))
    (εT : Env (liftCtx (Pt := Pt) Γ') → AEnv (liftCtx (Pt := Pt) Γ'))
    (ρ : Env (liftCtx (Pt := Pt) (sendInCtx ℓ X Γ'))) : Prop :=
  Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt k) (envHd ρ).1 ∧ Sat (aEnc ℓ Pt) _ (εR ρ) (envHd ρ).2 ∧
    EnvSat (aEnc ℓ Pt) (εT (envTl ρ)) (envTl ρ)

private theorem sendGuard_keok {X : Ty (e2eSig ℓ)} {Γ' : List (Ty (e2eSig ℓ))} (k L : ℕ)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) (hF33 : Fits w (k + 2 ^ 33))
    (εR : Env (liftCtx (Pt := Pt) (sendInCtx ℓ X Γ')) → Shp (liftTy (Pt := Pt) (.prod .bool X)))
    (εT : Env (liftCtx (Pt := Pt) Γ') → AEnv (liftCtx (Pt := Pt) Γ'))
    {P : Env (liftCtx (Pt := Pt) (sendInCtx ℓ X Γ')) → Prop}
    (hP : ∀ ρ, P ρ → SendGuardPre k εR εT ρ) :
    KEOK S ℓ w cap MP hWin qc Q_dom P
      (liftE2EExpr (Pt := Pt) (orE
        (.not (e2eSendOKE (.fst (.v0 : Expr (drOO ℓ MP) (sendInCtx ℓ X Γ') _)) (.fst (.snd .v0))))
        (e2eGsWin (.fst (.v0 : Expr (drOO ℓ MP) (sendInCtx ℓ X Γ') _)))))
      (fun _ _ => True) 0 := by
  refine keok_orE (Pt := Pt) (Qa := fun _ _ => True) (Qb := fun _ _ => True) (Ba := 0) (Bb := 0)
    _ _ ?nok (KEOK.struct _ rfl fun _ _ => trivial)
  refine HaltedKindSimExprNqAnd.KEOK.not (Qa := fun _ _ => True) (Q := fun _ _ => True) ?_
    fun _ _ _ _ => trivial
  refine keok_liftPure_aExpr_dyn (Q := fun _ _ => True) (B := 0) L 0 3839 0
    (sessPureHooks ℓ Pt) (sessPureHooks_sound ℓ Pt hPt)
    (fun ρ => .cons (gsShpK ℓ Pt k, εR ρ) (εT (envTl ρ)))
    (e2eSendOKE (.fst (.v0 : Expr (drOO ℓ MP) (sendInCtx ℓ X Γ') _)) (.fst (.snd .v0)))
    (by simp only [ExprOps, e2eSendOKE, e2eGsEpoch, Expr.v0, and_self])
    (fun ρ hp _ => by match ρ, hP ρ hp with | .cons _ _, ⟨hg, hR, hT⟩ => exact ⟨⟨hg, hR⟩, hT⟩)
    (fun _ _ _ => by
      dsimp only [e2eSendOKE, e2eGsEpoch, Expr.v0, liftPureAtomicExpr,
        HaltedKindDrSimSOKD.liftPureAtomicOp, HaltedKindDrSimSOKD.mkPureOp, aExpr, AEnv.get,
        gsShpK, kindUniformShp, liftVar, liftTy]
      simp only [Fits] at hF33 ⊢; and_intros <;> first | trivial | omega)
    (fun _ _ _ => by
      dsimp only [e2eSendOKE, e2eGsEpoch, Expr.v0, liftPureAtomicExpr,
        HaltedKindDrSimSOKD.liftPureAtomicOp, HaltedKindDrSimSOKD.mkPureOp]
      simp only [Computational.Proofs.ReductionDsl.CostAlg.Work.exprWork, Nat.add_zero, le_refl])
    (fun _ _ _ _ => trivial)

private abbrev CoinsBadD (ℓ : ℕ) (Pt : Type) : Type :=
  (liftTy (Pt := Pt) (.prod Costed.BV512 .bool : Ty (e2eSig ℓ))).denote

omit [DecidableEq Pt] [Zero Pt] in
private theorem sat_bv512 (y : BitVec 512) : Sat (aEnc ℓ Pt) BV512 (2, 512) y :=
  ⟨le_rfl, by change (BitCodec.encode y).length ≤ 512; rw [encode_bv_length]⟩

omit [DecidableEq Pt] [Zero Pt] in
private theorem samIfNec512_kcok {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (optR : Expr (drOO ℓ MP) Γ (.opt Costed.BV512))
    {Qe : Env (liftCtx (Pt := Pt) Γ) → Option (liftTy (Pt := Pt) Costed.BV512).denote → Prop} {Be : ℕ}
    (hopt : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr (Pt := Pt) optR) Qe Be) :
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (liftE2ECoinComp (e2eKeyIndTargetIface S ℓ Pt) rfl
        (e2eSamIfNec512C (e2eStepACoinSamplers ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
          (emptyTargetE2EIface ℓ)) optR))
      (fun _ (y : CoinsBadD ℓ Pt) => Sat (aEnc ℓ Pt) BV512 (2, 512) y.1) (Be + 6) := by
  dsimp only [e2eSamIfNec512C, liftE2ECoinComp]
  exact KCOK.caseOpt (Qe := Qe) (Q := fun _ (y : CoinsBadD ℓ Pt) => Sat (aEnc ℓ Pt) BV512 (2, 512) y.1) hopt
    (KCOK.mono (KCOK.bind (Bc := 6) (Bk := 0) (Qa := fun _ _ => True)
      (Qb := fun _ (y : CoinsBadD ℓ Pt) => Sat (aEnc ℓ Pt) BV512 (2, 512) y.1)
      (KCOK.conseq (KCOK.sample_bv512 hWin) (fun _ _ _ => trivial) (fun _ _ _ _ _ => trivial) le_rfl)
      (KCOK.ret (KEOK.struct _ rfl fun _ _ => sat_bv512 _))) (by omega))
    (KCOK.ret (KEOK.struct _ rfl fun _ _ => sat_bv512 _))

private theorem keok_liftPure_zero_post (H : OpHooks (atomicPureOps ℓ Pt)) (hH : H.Sound (aEnc ℓ Pt))
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    {Q : Env (liftCtx (Pt := Pt) Γ) → (liftTy (Pt := Pt) t).denote → Prop}
    (ε : Env (liftCtx (Pt := Pt) Γ) → AEnv (liftCtx (Pt := Pt) Γ))
    (e : Expr (drOO ℓ MP) Γ t) (hp : ExprOps IsInlE2EOp e)
    (henv : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → EnvSat (aEnc ℓ Pt) (ε ρ) ρ)
    (hok : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      (aExpr w (compPureGateHooks w 0 0 3839 0 H) (ε ρ) (liftPureAtomicExpr (Pt := Pt) e hp)).2)
    (hcw : ExprOps (fun o => compPureCw ℓ Pt 0 0 3839 0 o ≤ 0 * (atomicPureOps ℓ Pt).cost o)
      (liftPureAtomicExpr (Pt := Pt) e hp))
    (hpost : ∀ ρ, P ρ → Q ρ ((liftE2EExpr (Pt := Pt) e).eval ρ)) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr (Pt := Pt) e) Q 0 := by
  have hp' := isPure_liftE2E (Pt := Pt) e hp
  have heq := pureifyExpr_liftE2EExpr (Pt := Pt) e hp hp'
  exact KEOK.pure_aExpr_cost_dep hWin 0 0 3839 0 0 H hH ε (liftE2EExpr (Pt := Pt) e) hp' henv
    (fun ρ h0 hρ => by rw [heq]; exact hok ρ h0 hρ) (by rw [heq]; exact hcw)
    (by rw [liftE2EExpr_cost]; exact (Nat.zero_mul _).le) (fun ρ hp0 _ _ => hpost ρ hp0)

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] in
private def drop1Ren {a x : Ty (e2eSig ℓ)} {Δ : List (Ty (e2eSig ℓ))} {u} :
    _root_.ReductionDsl.Var (a :: Δ) u → _root_.ReductionDsl.Var (a :: x :: Δ) u
  | .zero => .zero | .succ v => .succ (.succ v)

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] in
private def drop1LRen {a x : Ty (e2eSig ℓ)} {Δ : List (Ty (e2eSig ℓ))} {u} :
    _root_.ReductionDsl.Var (liftCtx (Pt := Pt) (a :: Δ)) u →
      _root_.ReductionDsl.Var (liftCtx (Pt := Pt) (a :: x :: Δ)) u
  | .zero => .zero | .succ v => .succ (.succ v)

omit [DecidableEq Pt] [Zero Pt] in
private theorem keok_drop1 {a x : Ty (e2eSig ℓ)} {Δ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    {P0 : Env (liftCtx (Pt := Pt) (a :: Δ)) → Prop}
    {P' : Env (liftCtx (Pt := Pt) (a :: x :: Δ)) → Prop}
    {Q : Env (liftCtx (Pt := Pt) (a :: Δ)) → (liftTy (Pt := Pt) t).denote → Prop}
    {Q' : Env (liftCtx (Pt := Pt) (a :: x :: Δ)) → (liftTy (Pt := Pt) t).denote → Prop}
    {eFull : Expr (drOO ℓ MP) (a :: x :: Δ) t} (e : Expr (drOO ℓ MP) (a :: Δ) t)
    (heq : eFull = renExpr (drop1Ren (x := x)) e) {B : ℕ}
    (hmin : KEOK S ℓ w cap MP hWin qc Q_dom P0 (liftE2EExpr (Pt := Pt) e) Q B)
    (hP : ∀ x0 x1 ρ, P' (.cons x0 (.cons x1 ρ)) → P0 (.cons x0 ρ))
    (hQ : ∀ x0 x1 ρ y, Q (.cons x0 ρ) y → Q' (.cons x0 (.cons x1 ρ)) y) :
    KEOK S ℓ w cap MP hWin qc Q_dom P' (liftE2EExpr (Pt := Pt) eFull) Q' B := by
  rw [heq, liftE2EExpr_renExpr _ (drop1Ren (x := x)) (drop1LRen (x := x)) (fun v => by cases v <;> rfl)]
  exact KEOK.renExpr (drop1LRen (x := x)) hmin fun (.cons x0 (.cons x1 ρ)) hp' hρ' =>
    ⟨.cons x0 ρ, hP x0 x1 ρ hp', ⟨hρ'.1, hρ'.2.2⟩, (fun _ v => by cases v <;> rfl), hQ x0 x1 ρ⟩

abbrev trSendOutT (ℓ : ℕ) : Ty (e2eSig ℓ) :=
  .prod CryptoVerification.E2E.Costed.GhostStT (CryptoVerification.E2E.Costed.B 32)
abbrev trC0 (ℓ : ℕ) : List (Ty (e2eSig ℓ)) := [e2eTrInTy ℓ]
abbrev trC1 (ℓ : ℕ) : List (Ty (e2eSig ℓ)) := e2eCoinsBadT ℓ :: trC0 ℓ
abbrev trC2 (ℓ : ℕ) : List (Ty (e2eSig ℓ)) := e2eGsTy ℓ :: trC1 ℓ
abbrev trC3 (ℓ : ℕ) : List (Ty (e2eSig ℓ)) := e2eSendCallInTy ℓ :: trC2 ℓ
abbrev trC4 (ℓ : ℕ) : List (Ty (e2eSig ℓ)) := trSendOutT ℓ :: trC3 ℓ

@[expose] def trEpE (ℓ : ℕ) {Pt : Type} (MP : ModelPrimArgs ℓ Pt) (Δ qep : ℕ) :
    Expr (CryptoVerification.E2E.Costed.e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (trC1 ℓ) (.opt (e2eGsTy ℓ)) :=
  e2eEpMgmtE Δ qep (.fst .v1) (.fst (.snd .v1)) (.snd .v0)

@[expose] def trArgE (ℓ : ℕ) {Pt : Type} (MP : ModelPrimArgs ℓ Pt) :
    Expr (CryptoVerification.E2E.Costed.e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (trC2 ℓ) (e2eSendCallInTy ℓ) :=
  .pair .v0 (.pair (.fst (.snd .v2)) (.pair (.fst (.snd (.snd .v2))) (.fst .v1)))

@[expose] def TrP1 (Rs : Env (liftCtx (Pt := Pt) (trC0 ℓ)) → Prop)
    (ρ : Env (liftCtx (Pt := Pt) (trC1 ℓ))) : Prop :=
  Rs (envTl ρ) ∧ Sat (aEnc ℓ Pt) BV512 (2, 512) (envHd ρ).1

@[expose] def TrP3 (Rs : Env (liftCtx (Pt := Pt) (trC0 ℓ)) → Prop)
    (QEp : Env (liftCtx (Pt := Pt) (trC1 ℓ)) →
      Option (liftTy (Pt := Pt) (e2eGsTy ℓ)).denote → Prop)
    (ρ : Env (liftCtx (Pt := Pt) (trC3 ℓ))) : Prop :=
  (TrP1 Rs (envTl (envTl ρ)) ∧ QEp (envTl (envTl ρ)) (some (envHd (envTl ρ)))) ∧
    envHd ρ = (liftE2EExpr (Pt := Pt) (trArgE ℓ MP)).eval (envTl ρ)

@[expose] def TrP4 (Rs : Env (liftCtx (Pt := Pt) (trC0 ℓ)) → Prop)
    (QEp : Env (liftCtx (Pt := Pt) (trC1 ℓ)) →
      Option (liftTy (Pt := Pt) (e2eGsTy ℓ)).denote → Prop)
    (QC : Env (liftCtx (Pt := Pt) (trC3 ℓ)) →
      (liftTy (Pt := Pt) (.prod (CryptoVerification.E2E.Costed.GhostStT (ℓ := ℓ))
        (CryptoVerification.E2E.Costed.B (ℓ := ℓ) 32))).denote → Prop)
    (ρ : Env (liftCtx (Pt := Pt) (trC4 ℓ))) : Prop :=
  TrP3 (MP := MP) Rs QEp (envTl ρ) ∧ QC (envTl ρ) (envHd ρ)

private abbrev recMinCtx (ℓ : ℕ) (X : Ty (e2eSig ℓ)) : List (Ty (e2eSig ℓ)) :=
  [trSendOutT ℓ, e2eGsTy ℓ, e2eCoinsBadT ℓ, .prod (e2eGsTy ℓ) (.prod .bool X)]

private def recMinEps {X : Ty (e2eSig ℓ)} (k : ℕ) (ρ : Env (liftCtx (Pt := Pt) (recMinCtx ℓ X))) :
    AEnv (liftCtx (Pt := Pt) (recMinCtx ℓ X)) :=
  .cons (shpOf (aEnc ℓ Pt) _ (envHd ρ))
    (.cons (gsShpK ℓ Pt (k + 1))
      (.cons (shpOf (aEnc ℓ Pt) _ (envHd (envTl (envTl ρ))))
        (.cons (gsShpK ℓ Pt k, shpOf (aEnc ℓ Pt) _ (envHd (envTl (envTl (envTl ρ)))).2) .nil)))

private abbrev recMinE {X : Ty (e2eSig ℓ)} (q Δ : ℕ) (msgE : Expr (drOO ℓ MP) (recMinCtx ℓ X) Costed.PlainT) (isCh : Bool) :
    Expr (drOO ℓ MP) (recMinCtx ℓ X) (e2eGsTy ℓ) :=
  e2eRecordE q Δ .v1 (.fst (.snd .v3)) (.fst .v0)
    (.pair (.fst (.snd .v3)) (.pair (pGet (e2eGsEpoch .v1) (.fst (.snd .v3)))
      (.add (pGet (e2eGsIdx .v1) (.fst (.snd .v3))) (.nat 1))))
    msgE (.snd .v0) (.bool isCh)

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] in
private theorem exprOps_false_lift {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)} (e : Expr (drOO ℓ MP) Γ t)
    (h : ExprOps (fun _ => False) e) : ExprOps (fun _ => False) (liftE2EExpr (Pt := Pt) e) := by
  induction e with
  | var _ | unit | bool _ | nat _ | nil | none => exact trivial
  | fst _ ih | snd _ ih | not _ ih | some _ ih | inl _ ih | inr _ ih
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | len _ ih | tconst _ ih => exact ih h
  | pair _ _ iha ihb | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb
  | eqN _ _ iha ihb | and _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb
  | appendL _ _ _ iha ihb | findB _ _ _ iha ihb | anyB _ _ _ iha ihb
  | mapB _ _ _ iha ihb | tget _ _ iha ihb | letE _ _ iha ihb =>
    exact ⟨iha h.1, ihb h.2⟩
  | ite _ _ _ ihc iha ihb | caseOpt _ _ _ ihc iha ihb | caseSum _ _ _ ihc iha ihb
  | tset _ _ _ ihc iha ihb | foldrB _ _ _ _ ihc iha ihb =>
    exact ⟨ihc h.1, iha h.2.1, ihb h.2.2⟩
  | op _ _ => exact h.1.elim

private theorem recMin_keok {X : Ty (e2eSig ℓ)} (k q Δ : ℕ)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) (hF : Fits w (q + Δ + k + 2 ^ 33))
    (hX : HaltedKindAExprDep.noTbl (liftTy (Pt := Pt) (.prod .bool X)) = true)
    (msgE : Expr (drOO ℓ MP) (recMinCtx ℓ X) Costed.PlainT) (isCh : Bool)
    (hmsg0 : ExprOps (fun _ => False) msgE)
    (hmsgOk : ∀ ρ, (aExpr w (compPureGateHooks w 0 0 3839 0 (sessPureHooks ℓ Pt)) (recMinEps k ρ)
      (liftPureAtomicExpr (Pt := Pt) msgE (ExprOps.mono (fun _ hf => hf.elim) _ hmsg0))).2) :
    KEOK S ℓ w cap MP hWin qc Q_dom
      (fun ρ : Env (liftCtx (Pt := Pt) (recMinCtx ℓ X)) =>
        Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt (k + 1)) (envHd (envTl ρ)) ∧
          Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) (envHd (envTl (envTl (envTl ρ)))).1)
      (liftE2EExpr (Pt := Pt) (recMinE (MP := MP) q Δ msgE isCh)) (fun _ _ => True) 0 := by
  have hmp : ExprOps IsInlE2EOp msgE := ExprOps.mono (fun _ hf => hf.elim) _ hmsg0
  have hmcw : ExprOps (fun o => compPureCw ℓ Pt 0 0 3839 0 o ≤ 0 * (atomicPureOps ℓ Pt).cost o)
      (liftPureAtomicExpr (Pt := Pt) msgE hmp) := by
    have hpu := isPure_liftE2E (Pt := Pt) msgE hmp
    have hno : ExprOps (fun _ => False) (liftPureAtomicExpr (Pt := Pt) msgE hmp) := by
      rw [← pureifyExpr_liftE2EExpr (Pt := Pt) msgE hmp hpu]
      exact exprOps_noOps_pureifyExpr _ hpu (exprOps_false_lift msgE hmsg0)
    exact ExprOps.mono (fun _ hf => hf.elim) _ hno
  refine keok_liftPure_zero_post (sessPureHooks ℓ Pt) (sessPureHooks_sound ℓ Pt hPt)
    (recMinEps k) _ ?hp ?henv ?hok ?hcw (fun _ _ => True.intro)
  case hp =>
    simp only [ExprOps, orE, posSender, posEpoch, boolEq, healedByE, leN, pGet, pSet, posEq,
      posIdx, e2eRecordE, e2eSafeChE, e2eCompContainsE, e2eRecMk, e2eRecPos, e2eRecMsg, e2eRecCt,
      e2eRecComp, e2eGsMk, e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans,
      e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, hmp, and_self]
  case hcw =>
    simp only [ExprOps, liftPureAtomicExpr, orE, posSender, posEpoch, boolEq, healedByE, leN,
      pGet, pSet, posEq, posIdx, e2eRecordE, e2eSafeChE, e2eCompContainsE, e2eRecMk, e2eRecPos,
      e2eRecMsg, e2eRecCt, e2eRecComp, e2eGsMk, e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx,
      e2eGsTL, e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, hmcw, and_self]
  case henv =>
    intro ρ hp _
    match ρ, hp with
    | .cons _ (.cons _ (.cons _ (.cons _ .nil))), ⟨h1, h3⟩ =>
      exact ⟨sat_shpOf (aEnc ℓ Pt) _ _ rfl, h1, sat_shpOf (aEnc ℓ Pt) _ _ rfl,
        ⟨h3, sat_shpOf (aEnc ℓ Pt) _ _ hX⟩, trivial⟩
  case hok =>
    intro ρ _ _
    have hmo := hmsgOk ρ
    dsimp only [recMinE, orE, boolEq, healedByE, leN, pGet, pSet, posEq, posIdx,
      e2eRecordE, e2eSafeChE, e2eCompContainsE, e2eRecMk, e2eRecPos, e2eRecMsg, e2eRecCt,
      e2eRecComp, e2eGsMk, e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans,
      e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, liftPureAtomicExpr, aExpr, AEnv.get, AEnv.get_zero,
      AEnv.get_succ, recMinEps, gsShpK, kindUniformShp, liftCtx, liftVar, liftTy] at hmo ⊢
    and_intros
    all_goals first | exact True.intro | exact hmo | (simp only [Fits] at hF ⊢; omega) | (simp only [Shp.max, Fits] at hF ⊢; omega)

private abbrev trRecE (q Δ : ℕ) : Expr (drOO ℓ MP) (trC4 ℓ) (e2eGsTy ℓ) :=
  e2eRecordE q Δ .v2 (.fst (.snd .v4)) (.fst .v0)
    (.pair (.fst (.snd .v4)) (.pair (pGet (e2eGsEpoch .v2) (.fst (.snd .v4)))
      (.add (pGet (e2eGsIdx .v2) (.fst (.snd .v4))) (.nat 1))))
    (.fst (.snd (.snd .v4))) (.snd .v0) (.bool false)

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] in
private theorem drTrSendStageC_eq (q Δ qep : ℕ) :
    drTrSendStageC (ℓ := ℓ) (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q Δ qep =
      .ite (orE (.not (e2eSendOKE (.fst .v0) (.fst (.snd .v0)))) (e2eGsWin (.fst .v0))) (.ret .none)
        (.bind (e2eSamIfNec512C (e2eStepACoinSamplers ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
            (emptyTargetE2EIface ℓ)) (.snd (.snd (.snd .v0))))
          (.caseOpt (trEpE ℓ MP Δ qep) (.ret .none)
            (.bind (.ret (trArgE ℓ MP))
              (.bind (wk1Comp (drSendStageCallC MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT))
                (.ret (.some (.pair (.fst .v3) (.pair (.snd .v0) (trRecE (MP := MP) q Δ))))))))) := rfl

theorem trStage_kcok_of_rec (k L q Δ qep : ℕ)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) (hF33 : Fits w (k + 2 ^ 33))
    (hF : Fits w (q + Δ + k + 2 ^ 33))
    (εR : Env (liftCtx (Pt := Pt) (trC0 ℓ)) →
      Shp (liftTy (Pt := Pt) (.prod .bool (.prod CryptoVerification.E2E.Costed.PlainT
        (.opt CryptoVerification.E2E.Costed.BV512)))))
    (εT : Env (liftCtx (Pt := Pt) ([] : List (Ty (e2eSig ℓ)))) →
      AEnv (liftCtx (Pt := Pt) ([] : List (Ty (e2eSig ℓ)))))
    {Rs : Env (liftCtx (Pt := Pt) (trC0 ℓ)) → Prop}
    (hG : ∀ ρ, Rs ρ → SendGuardPre k εR εT ρ)
    {QEp : Env (liftCtx (Pt := Pt) (trC1 ℓ)) →
      Option (liftTy (Pt := Pt) (e2eGsTy ℓ)).denote → Prop} {Bep : ℕ}
    (hEp : KEOK S ℓ w cap MP hWin qc Q_dom (TrP1 Rs)
      (liftE2EExpr (Pt := Pt) (trEpE ℓ MP Δ qep)) QEp Bep)
    (hQEp : ∀ ρ s1, QEp ρ (some s1) → Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt (k + 1)) s1)
    {QC : Env (liftCtx (Pt := Pt) (trC3 ℓ)) → (liftTy (Pt := Pt) (trSendOutT ℓ)).denote → Prop}
    {Bc : ℕ}
    (hCall : KCOK S ℓ w cap MP hWin qc Q_dom (TrP3 (MP := MP) Rs QEp)
      (liftE2ECoinComp (e2eKeyIndTargetIface S ℓ Pt) rfl
        (wk1Comp (Γ := trC2 ℓ)
          (drSendStageCallC (ℓ := ℓ) (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)))
      QC Bc)
    {Qs : Env (liftCtx (Pt := Pt) (trC0 ℓ)) →
      (liftTy (Pt := Pt) (e2eSendStageOutTy ℓ)).denote → Prop}
    (hNone : ∀ ρ, Rs ρ → Qs ρ none)
    (hSome : ∀ ρ g, TrP4 (MP := MP) Rs QEp QC ρ →
      Qs (envTl (envTl (envTl (envTl ρ))))
        (some ((envHd (envTl (envTl (envTl ρ)))).1, ((envHd ρ).2, g)))) :
    KCOK S ℓ w cap MP hWin qc Q_dom Rs
      (liftE2ECoinComp (e2eKeyIndTargetIface S ℓ Pt) rfl
        (drTrSendStageC MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q Δ qep))
      Qs (6 + Bep + Bc + 0) := by
  rw [drTrSendStageC_eq]; dsimp only [liftE2ECoinComp]
  refine KCOK.mono (KCOK.ite (Bb := 0) (Qb := fun _ _ => True) (Q := Qs)
    (sendGuard_keok k L hPt hF33 εR εT hG)
    (KCOK.ret (KEOK.struct _ rfl fun ρ h => hNone ρ h.1))
    (KCOK.bind (Qa := fun _ (y : CoinsBadD ℓ Pt) => Sat (aEnc ℓ Pt) BV512 (2, 512) y.1)
      (samIfNec512_kcok (Qe := fun _ _ => True) (Be := 0) _ (KEOK.struct _ rfl fun _ _ => trivial))
      (KCOK.caseOpt (Qe := QEp) (Q := fun ρ y => Qs (envTl ρ) y)
        (KEOK.conseq hEp (fun _ h _ => ⟨h.1.1, h.2⟩) (fun _ _ _ _ h => h) le_rfl)
        (KCOK.ret (KEOK.struct _ rfl fun _ h => hNone _ h.1.1.1))
        (KCOK.bind (Bc := 0) (Qa := fun ρ x => x = (liftE2EExpr (Pt := Pt) (trArgE ℓ MP)).eval ρ)
          (KCOK.ret (KEOK.struct (B := 0) _ rfl fun _ _ => rfl))
          (KCOK.bind (Qa := QC)
            (KCOK.conseq hCall (fun _ h _ => ⟨⟨⟨h.1.1.1.1, h.1.1.2⟩, h.1.2⟩, h.2⟩) (fun _ _ _ _ h => h) le_rfl)
            (KCOK.ret (B := 0 + (0 + 0)) ?fin)))))) (by omega)
  case fin =>
    dsimp only [liftE2EExpr]
    refine KEOK.conseq (KEOK.some (KEOK.pair
      (Qa := fun (ρ : Env (liftCtx (Pt := Pt) (trC4 ℓ))) (c : (liftTy (Pt := Pt) Costed.BV512).denote) =>
        (envHd (envTl (envTl (envTl ρ)))).1 = c)
      (Qb := fun (ρ : Env (liftCtx (Pt := Pt) (trC4 ℓ)))
          (y : (liftTy (Pt := Pt) (.prod (Costed.B (ℓ := ℓ) 32) (e2eGsTy ℓ))).denote) =>
        (envHd ρ).2 = y.1 ∧ True)
      (KEOK.struct (B := 0) _ rfl fun ρ _ => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩; rfl)
      (KEOK.pair
        (Qa := fun (ρ : Env (liftCtx (Pt := Pt) (trC4 ℓ))) (t : (liftTy (Pt := Pt) (Costed.B (ℓ := ℓ) 32)).denote) =>
          (envHd ρ).2 = t)
        (Qb := fun _ _ => True)
        (KEOK.struct (B := 0) _ rfl fun ρ _ => by rcases ρ with _ | ⟨_, _⟩; rfl)
        ?hrec)))
      (fun _ h _ => h)
      (fun ρ _ h _ ⟨⟨c, t, g⟩, heq, h1, h2, _⟩ => by
        dsimp only at h1 h2 ⊢; subst h1 h2 heq
        exact hSome ρ g ⟨⟨⟨⟨h.1.1.1.1.1, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩) le_rfl
    case hrec =>
      refine keok_drop1 (P' := _)
        (recMinE (MP := MP) (X := .prod Costed.PlainT (.opt Costed.BV512)) q Δ (.fst (.snd (.snd .v3))) false)
        ?_ (recMin_keok k q Δ hPt hF rfl (.fst (.snd (.snd .v3))) false trivial (fun _ => trivial))
        (fun x0 x1 ρ h => ⟨hQEp _ _ h.1.1.2, (hG _ h.1.1.1.1.1).1⟩) (fun _ _ _ _ h => h)
      rfl

abbrev chC0 (ℓ : ℕ) : List (Ty (e2eSig ℓ)) := [e2eChInTy ℓ]
abbrev chC1 (ℓ : ℕ) : List (Ty (e2eSig ℓ)) := e2eCoinsBadT ℓ :: chC0 ℓ
private abbrev chGuardCtx (ℓ : ℕ) : List (Ty (e2eSig ℓ)) := [e2eGsTy ℓ, e2eCoinsBadT ℓ, e2eChInTy ℓ]

@[expose] def chEpE (ℓ : ℕ) {Pt : Type} (MP : ModelPrimArgs ℓ Pt) (Δ qep : ℕ) :
    Expr (CryptoVerification.E2E.Costed.e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (chC1 ℓ) (.opt (e2eGsTy ℓ)) :=
  e2eEpMgmtE Δ qep (.fst .v1) (.fst (.snd .v1)) (.snd .v0)

private def chArgE (ℓ : ℕ) {Pt : Type} (MP : ModelPrimArgs ℓ Pt) :
    Expr (CryptoVerification.E2E.Costed.e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (chGuardCtx ℓ) (e2eSendCallInTy ℓ) :=
  .pair .v0 (.pair (.fst (.snd .v2))
    (.pair (.ite (e2eGsB (.fst .v2)) (.fst (.snd (.snd (.snd .v2)))) (.fst (.snd (.snd .v2)))) (.fst .v1)))

private abbrev chRecE (q Δ : ℕ) :
    Expr (drOO ℓ MP) [trSendOutT ℓ, e2eSendCallInTy ℓ, e2eGsTy ℓ, e2eCoinsBadT ℓ, e2eChInTy ℓ] (e2eGsTy ℓ) :=
  e2eRecordE q Δ .v2 (.fst (.snd .v4)) (.fst .v0)
    (.pair (.fst (.snd .v4)) (.pair (pGet (e2eGsEpoch .v2) (.fst (.snd .v4)))
      (.add (pGet (e2eGsIdx .v2) (.fst (.snd .v4))) (.nat 1))))
    (.ite (e2eGsB (.fst .v4)) (.fst (.snd (.snd (.snd .v4)))) (.fst (.snd (.snd .v4))))
    (.snd .v0) (.bool true)

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] in
private theorem drChSendStageC_eq (q Δ qep : ℕ) :
    drChSendStageC (ℓ := ℓ) (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q Δ qep =
      .ite (orE (.not (e2eSendOKE (.fst .v0) (.fst (.snd .v0)))) (e2eGsWin (.fst .v0))) (.ret .none)
        (.bind (e2eSamIfNec512C (e2eStepACoinSamplers ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
            (emptyTargetE2EIface ℓ)) (.snd (.snd (.snd (.snd .v0)))))
          (.caseOpt (chEpE ℓ MP Δ qep) (.ret .none)
            (.ite (Expr.not (e2eSafeChE Δ .v0 (.fst (.snd .v2)))) (.ret .none)
              (.bind (.ret (chArgE ℓ MP))
                (.bind (wk1Comp (drSendStageCallC MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT))
                  (.ret (.some (.pair (.fst .v3) (.pair (.snd .v0) (chRecE (MP := MP) q Δ)))))))))) := rfl

@[expose] def ChP1 (Rs : Env (liftCtx (Pt := Pt) (chC0 ℓ)) → Prop)
    (ρ : Env (liftCtx (Pt := Pt) (chC1 ℓ))) : Prop :=
  Rs (envTl ρ) ∧ Sat (aEnc ℓ Pt) BV512 (2, 512) (envHd ρ).1

private def chGuardEps (k : ℕ) (ρ : Env (liftCtx (Pt := Pt) (chGuardCtx ℓ))) :
    AEnv (liftCtx (Pt := Pt) (chGuardCtx ℓ)) :=
  .cons (gsShpK ℓ Pt (k + 1)) (.cons (shpOf (aEnc ℓ Pt) _ (envHd (envTl ρ)))
    (.cons (gsShpK ℓ Pt k, shpOf (aEnc ℓ Pt) _ (envHd (envTl (envTl ρ))).2) .nil))

private theorem chSafeGuard_keok (k Δ : ℕ)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) (hF : Fits w (Δ + k + 2 ^ 33))
    {P : Env (liftCtx (Pt := Pt) (chGuardCtx ℓ)) → Prop}
    (hP : ∀ ρ, P ρ →
      Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt (k + 1)) (envHd ρ) ∧
        Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) (envHd (envTl (envTl ρ))).1) :
    KEOK S ℓ w cap MP hWin qc Q_dom P
      (liftE2EExpr (Pt := Pt) (Expr.not (O := CryptoVerification.E2E.Costed.e2eOps ℓ MP.P MP.sp.C MP.sp.K
        MP.sp.decT MP.sp.encT) (Γ := chGuardCtx ℓ) (e2eSafeChE Δ .v0 (.fst (.snd .v2)))))
      (fun _ _ => True) 0 := by
  refine keok_liftPure_zero_post (sessPureHooks ℓ Pt) (sessPureHooks_sound ℓ Pt hPt) (chGuardEps k) _
    (by simp only [ExprOps, healedByE, leN, pGet, e2eSafeChE, e2eGsTL, e2eGsEpoch, Expr.v0, Expr.v1, Expr.v2, and_self])
    (fun ρ hp _ => match ρ, hP ρ hp with
      | .cons _ (.cons _ (.cons _ .nil)), ⟨h0, h2⟩ =>
        ⟨h0, sat_shpOf (aEnc ℓ Pt) _ _ rfl, ⟨h2, sat_shpOf (aEnc ℓ Pt) _ _ rfl⟩, trivial⟩)
    (fun _ _ _ => by
      dsimp only [healedByE, leN, pGet, e2eSafeChE, e2eGsTL, e2eGsEpoch, Expr.v0, Expr.v1, Expr.v2,
        liftPureAtomicExpr, aExpr, AEnv.get, AEnv.get_zero, AEnv.get_succ, chGuardEps, gsShpK,
        kindUniformShp, liftCtx, liftVar, liftTy]
      and_intros; all_goals first | exact True.intro | (simp only [Fits] at hF ⊢; omega))
    (by simp only [ExprOps, liftPureAtomicExpr, healedByE, leN, pGet, e2eSafeChE, e2eGsTL,
      e2eGsEpoch, Expr.v0, Expr.v1, Expr.v2, and_self])
    (fun _ _ => True.intro)

theorem chStage_kcok_of_drSend {Bds Wct : ℕ → ℕ}
    (hSend : DrSendKCOK S ℓ w cap Pt MP hWin qc Q_dom Bds Wct)
    {epMax : ℕ} (hFep : Fits w (epMax + 1)) (hEpB : epMax + 1 ≤ 2 ^ 144)
    (k L q Δ qep : ℕ)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) (hF : Fits w (q + Δ + k + 2 ^ 33))
    (εR : Env (liftCtx (Pt := Pt) (chC0 ℓ)) →
      Shp (liftTy (Pt := Pt) (.prod .bool (.prod CryptoVerification.E2E.Costed.PlainT
        (.prod CryptoVerification.E2E.Costed.PlainT (.opt CryptoVerification.E2E.Costed.BV512))))))
    (εT : Env (liftCtx (Pt := Pt) ([] : List (Ty (e2eSig ℓ)))) →
      AEnv (liftCtx (Pt := Pt) ([] : List (Ty (e2eSig ℓ)))))
    {Rs : Env (liftCtx (Pt := Pt) (chC0 ℓ)) → Prop}
    (hG : ∀ ρ, Rs ρ → SendGuardPre k εR εT ρ)
    {QEp : Env (liftCtx (Pt := Pt) (chC1 ℓ)) →
      Option (liftTy (Pt := Pt) (e2eGsTy ℓ)).denote → Prop} {Bep : ℕ}
    (hEp : KEOK S ℓ w cap MP hWin qc Q_dom (ChP1 Rs)
      (liftE2EExpr (Pt := Pt) (chEpE ℓ MP Δ qep)) QEp Bep)
    (hQEp : ∀ ρ s, ChP1 Rs ρ → QEp ρ (some s) → Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt (k + 1)) s)
    (hW : ∀ ρ s, ChP1 Rs ρ → QEp ρ (some s) →
      GhostSnapWFW epMax (if (envHd (envTl ρ)).2.1 then s.1.2 else s.1.1)) :
    KCOK S ℓ w cap MP hWin qc Q_dom Rs
      (liftE2ECoinComp (e2eKeyIndTargetIface S ℓ Pt) rfl
        (drChSendStageC MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q Δ qep))
      (fun _ y => ∀ v, y = some v → (aEnc ℓ Pt (.bytes 32) v.2.1).length ≤ Wct ℓ)
      (6 + Bep + Bds ℓ) := by
  have hF33 : Fits w (k + 2 ^ 33) := by simp only [Fits] at hF ⊢; omega
  have hFΔ : Fits w (Δ + k + 2 ^ 33) := by simp only [Fits] at hF ⊢; omega
  rw [drChSendStageC_eq]; dsimp only [liftE2ECoinComp]
  refine KCOK.mono (B := 0 + (6 + (Bep + (0 + (0 + (Bds ℓ + (0 + (0 + 0))))))))
    (KCOK.ite (Bb := 0) (Qb := fun _ _ => True)
      (sendGuard_keok k L hPt hF33 εR εT hG)
      (KCOK.ret (KEOK.struct _ rfl fun _ _ _ hv => by cases hv))
      (KCOK.bind (Qa := fun _ (y : CoinsBadD ℓ Pt) => Sat (aEnc ℓ Pt) BV512 (2, 512) y.1)
        (samIfNec512_kcok (Qe := fun _ _ => True) (Be := 0) _ (KEOK.struct _ rfl fun _ _ => trivial))
        (KCOK.caseOpt (Qe := QEp)
          (KEOK.conseq hEp (fun _ h _ => ⟨h.1.1, h.2⟩) (fun _ _ _ _ h => h) le_rfl)
          (KCOK.ret (KEOK.struct _ rfl fun _ _ _ hv => by cases hv))
          (KCOK.ite (Bb := 0) (Qb := fun _ _ => True)
            (chSafeGuard_keok k Δ hPt hFΔ fun _ h => ⟨hQEp _ _ ⟨h.1.1.1, h.1.2⟩ h.2, (hG _ h.1.1.1).1⟩)
            (KCOK.ret (KEOK.struct _ rfl fun _ _ _ hv => by cases hv))
            (KCOK.bind (Bc := 0) (Qa := fun ρ x => x = (liftE2EExpr (Pt := Pt) (chArgE ℓ MP)).eval ρ)
              (KCOK.ret (KEOK.struct (B := 0) _ rfl fun _ _ => rfl))
              (KCOK.bind
                (KCOK.conseq (wk1_drSendStageCallC_kcok_of hSend hFep hEpB (Γ := chGuardCtx ℓ)
                  (P := fun ρ => (ChP1 Rs (envTl (envTl ρ)) ∧ QEp (envTl (envTl ρ)) (some (envHd (envTl ρ)))) ∧
                    envHd ρ = (liftE2EExpr (Pt := Pt) (chArgE ℓ MP)).eval (envTl ρ))
                  fun ρ h _ => by
                    rcases ρ with _ | ⟨a3, _ | ⟨s, _ | ⟨c1, _ | ⟨c0, _⟩⟩⟩⟩
                    obtain ⟨⟨h1, hq⟩, he⟩ := h
                    simp only [envHd, envTl, chArgE, Expr.v0, Expr.v1, Expr.v2, liftE2EExpr,
                      liftVar, Expr.eval, Env.get] at he
                    change GhostSnapWFW epMax (if a3.2.1 = true then a3.1.1.2 else a3.1.1.1)
                    rw [he]; exact hW _ _ h1 hq)
                  (fun _ h _ => ⟨⟨⟨h.1.1.1.1.1, h.1.1.1.2⟩, h.1.1.2⟩, h.2⟩) (fun _ _ _ _ h => h) le_rfl)
                (KCOK.ret (B := 0 + (0 + 0)) ?fin))))))) (by omega)
  case fin =>
    dsimp only [liftE2EExpr]
    let Xc : Ty (e2eSig ℓ) := .prod Costed.PlainT (.prod Costed.PlainT (.opt Costed.BV512))
    let msgC : Expr (drOO ℓ MP) (recMinCtx ℓ Xc) Costed.PlainT :=
      .ite (e2eGsB (.fst .v3)) (.fst (.snd (.snd (.snd .v3)))) (.fst (.snd (.snd .v3)))
    refine KEOK.conseq (KEOK.some (KEOK.pair (Qa := fun _ _ => True)
      (Qb := fun _ (y : (liftTy (Pt := Pt) (.prod (Costed.B (ℓ := ℓ) 32) (e2eGsTy ℓ))).denote) =>
        (aEnc ℓ Pt (.bytes 32) y.1).length ≤ Wct ℓ ∧ True)
      (KEOK.struct (B := 0) _ rfl fun _ _ => trivial)
      (KEOK.pair (Qa := fun _ (t : (liftTy (Pt := Pt) (Costed.B (ℓ := ℓ) 32)).denote) =>
          (aEnc ℓ Pt (.bytes 32) t).length ≤ Wct ℓ) (Qb := fun _ _ => True)
        (KEOK.struct (B := 0) _ rfl fun ρ h => by rcases ρ with _ | ⟨_, _⟩; exact h.2.2) ?hrec)))
      (fun _ h _ => h)
      (fun _ _ _ _ ⟨_, heq, _, hct, _⟩ v hv => by rw [heq] at hv; cases hv; exact hct) le_rfl
    case hrec =>
      refine keok_drop1 (P' := _) (recMinE (MP := MP) (X := Xc) q Δ msgC true) ?_
        (recMin_keok k q Δ hPt hF rfl msgC true (by simp only [msgC, e2eGsB, ExprOps, Expr.v3, and_self])
          (fun _ => by
            dsimp only [msgC, e2eGsB, Expr.v3, liftPureAtomicExpr, aExpr, AEnv.get, AEnv.get_zero,
              AEnv.get_succ, recMinEps, gsShpK, kindUniformShp, liftCtx, liftVar, liftTy]
            exact ⟨trivial, trivial, trivial⟩))
        (fun x0 x1 ρ h => ⟨hQEp _ _ ⟨h.1.1.1.1.1.1, h.1.1.1.1.2⟩ h.1.1.1.2, (hG _ h.1.1.1.1.1.1).1⟩)
        (fun _ _ _ _ h => h)
      rfl

end StageAux

/-! ## §4. Challenge Arm `KCOK` (supersedes `HaltedKindChArmKCOK`) -/

section ChArmProofs

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt} {w : ℕ}
  {hWin : RAMWordWindow w} {cap : ℕ} {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}

theorem chArmKCOK_of_drSend [DecidableEq Pt] [Zero Pt] {Bds Wct : ℕ → ℕ} {BFin : ℕ → ℕ → ℕ → ℕ}
    (hSend : DrSendKCOK S ℓ w cap Pt MP hWin qc Q_dom Bds Wct)
    (hFin : FinishSendKCOK S ℓ Pt MP w hWin cap qc Q_dom Wct BFin)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) :
    ChArmKCOK S ℓ Pt MP w hWin cap qc Q_dom
      (fun ℓ q _ => (6 + 0 + Bds ℓ) + BFin ℓ q (Wct ℓ)) := by
  intro k q qep hcap hk hFq Γ P gsE shE argE Bin hin
  have hFq' : Fits w (q + k + 2 ^ 33) := by simp only [Fits] at hFq ⊢; omega
  have hF1 : Fits w (q + (2 + 1) + k + 2 ^ 33) := by simp only [Fits] at hFq ⊢; omega
  have hF2 : Fits w (qep + (2 + 1) + k + 2 ^ 33) := by simp only [Fits] at hFq ⊢; omega
  have hFep : Fits w (k + 1) := by simp only [Fits] at hFq ⊢; omega
  let Rs : Env [liftTy (Pt := Pt) (e2eChInTy ℓ)] → Prop :=
    fun ρ => Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt k) (envHd ρ).1 ∧ GsWFW k (envHd ρ).1
  have hSt : KCOK S ℓ w cap MP hWin qc Q_dom Rs
      (liftE2ECoinComp (Pt := Pt) (e2eKeyIndTargetIface S ℓ Pt) rfl
        (drChSendStageC MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q (2 + 1) qep))
      (fun _ y => ∀ v, y = some v → (aEnc ℓ Pt (.bytes 32) v.2.1).length ≤ Wct ℓ) (6 + 0 + Bds ℓ) :=
    chStage_kcok_of_drSend hSend hFep hk k 0 q (2 + 1) qep hPt hF1
      (fun ρ => shpOf (aEnc ℓ Pt) _ (envHd ρ).2) (fun _ => .nil) (Rs := Rs)
      (fun ρ h => ⟨h.1, sat_shpOf (aEnc ℓ Pt) _ _ rfl, by generalize envTl ρ = e; cases e; trivial⟩)
      (epMgmt_keok (MP := MP) _ rfl k (2 + 1) qep hPt hF2 fun ρ h => h.1.1)
      (fun _ _ _ h => (h _ rfl).1.1)
      (fun _ _ h hq => by
        obtain ⟨_, hs1⟩ := hq _ rfl; rw [hs1]
        obtain ⟨hA, hB⟩ := h.1.2
        split; exact hB; exact hA)
  refine KCOK.mono (chArmKCOK_of_stage q (2 + 1) qep
    (sendArmKCOK_of_finishSend (k := k) (Ba := 0) (B2 := 0)
      (Γ := Γ) (t0 := .prod (gsAtomicTy ℓ Pt) (.prod (sessHTy ℓ Pt) (chArgAtomicTy ℓ Pt)))
      (R0 := fun ρ => ArmShpIn ℓ k (envHd ρ).1 (envHd ρ).2.1)
      (Qa := fun ρ x => x.1 = (envHd ρ).1) (Rs := Rs)
      (R2 := fun ρ => ArmShpIn ℓ k (envHd (envTl ρ)).1 (envHd (envTl ρ)).2.1 ∧
        ∀ v, envHd ρ = some v → (aEnc ℓ Pt (.bytes 32) v.2.1).length ≤ Wct ℓ)
      (Q2 := fun ρ y => y.1 = envHd ρ ∧ y.2.1 = (envHd (envTl ρ)).1 ∧ y.2.2.1 = (envHd (envTl ρ)).2.1)
      hin (fun _ _ _ hx => hx) (KEOK.struct _ rfl fun (.cons _ _) _ => rfl)
      (fun (.cons _ _) x hR hx => by show Sat _ _ _ x.1 ∧ GsWFW k x.1; rw [hx]; exact ⟨hR.1.1, hR.1.2⟩)
      hSt (fun _ _ _ hR _ hy => ⟨hR, hy⟩)
      (KEOK.struct _ rfl fun (.cons _ (.cons _ _)) _ => ⟨rfl, rfl, rfl⟩)
      (fun (.cons _ (.cons _ _)) _ hR ⟨h1, h2, h3⟩ =>
        ⟨by rw [h2, h3]; exact hR.1, fun v hv => hR.2 v (h1 ▸ hv)⟩)
      hFin hcap hk hFq')) (by beta_reduce; omega)

end ChArmProofs

abbrev _root_.Computational.Proofs.WordRAM.Form1.Composition.HaltedKindTrStageKCOK.trC0 :=
  Computational.Proofs.WordRAM.Form1.Composition.HaltedKindV2Dr.trC0

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindV2Dr
