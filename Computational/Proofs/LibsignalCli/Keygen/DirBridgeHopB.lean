/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Game.StatementPqKeygen
public import Computational.Specifications.LibsignalCli.KeygenBudgets
-- proof-setup: allow-public-import (cliE2EExpWithKiCoinLogged in exported theorem statement)
public import Computational.Proofs.LibsignalCli.CliKemFailCouplingDefs
-- proof-setup: allow-public-import (L_bh in exported theorem statement)
public import Computational.Proofs.SpecLemmas.Game.BhShallowHelpers
-- proof-setup: allow-public-import (wkgAdv in exported theorem statement)
public import Computational.Proofs.LibsignalCli.Keygen.DirBridgeBase
-- proof-setup: allow-public-import (cliDslBA_hop1Keygen in exported theorem statement)
public import Computational.Proofs.LibsignalCli.Keygen.Hop1FixA
-- proof-setup: allow-public-import (cliHndlE2EExpWithKiCoinLogged, pqxdhKeyIndImpl1KeyHndl in hopB_Lbh_wkg_hndl_eq_hop1Keygen)
public import Computational.Proofs.Hndl.CompCli.Defs
public import VCVio.EvalDist.EvalDistEq
import Computational.Proofs.E2E.BhAdapterIjHelpersV1Core
import Computational.Proofs.E2E.Dsl.ClampsLossless
import Computational.Proofs.E2E.Dsl.CliAdapterCosted
import Computational.Proofs.E2E.Dsl.SmReachInv
import Computational.Proofs.E2E.Dsl.SmReachInvParty
import Computational.Proofs.E2E.Dsl.StartAndExtSmAux
import Computational.Proofs.E2E.Dsl.TablesHonest
import VCVio.EvalDist.Monad.Basic
import VCVio.OracleComp.EvalDist.Measure

/-!
# Hop B Coupling: `L_bh ∘ wkgAdv` equals `cliDslBA_hop1Keygen` in `cliE2EExpWithKiCoinLogged`

Direct state-coupled induction over `A.run : OracleComp (cliGameSpec S ℓ (BitVec 512)) Bool`
running inside the send-coin-logged model driver `cliE2EDrvImplWithCoinLogged` (`logDrvImpl`),
coupling `(w : WkgState S, sL : CliAdapterState S)` on the LHS (`L_bh` applied to `wkgAdv`) with
`sR : (cliAdapterKeygenStateTy S ℓ).denote` on the RHS (`cliAdapterHop1KeygenProg`), together with
the driver invariants (`MirrorKiInv`, `DrvSmReachInv`, `DrvWirePartyInv`).
Every query arm matches identically except post-accept Bob `.dl` on a partnered `PreKeySignalMessage`
whose inner payload also decodes as a `PreKeySignalMessage`, where LHS discards one uniform
`BitVec 256` draw while RHS sees `inTransit = none` — discharged in `EvalDistEq` (`=ᵈ`).
-/

set_option autoImplicit false

namespace Computational.Proofs.LibsignalCli.Keygen.DirBridgeHopB

open OracleComp (isQueryBoundP_query_bind_iff)
open _root_.ReductionDsl (Comp Env Expr Ty Var handlerImpl)
open _root_.SignalPqxdh (
  CryptoWellFormedPrimitivesδ HandshakeHdr KeyIndQuery KeyIndResponse KeyIndState
  PreKeyBundleInput Primitives QueryBudget SessionId Setup pqxdhKeyIndImpl1KeyReal
)
open _root_.CryptoGames (Party SMSchemeR)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.HMAC (keyToBytes32)
open _root_.CryptoGames.LibsignalSession (
  Crypto GhostState Mut OutgoingTripleRatchet PublicKey SessionState
  aesCbcEncrypt currentVersion liftE versionByte
)
open _root_.CryptoGames.LibsignalSessionApi.Prost (bytesField key uint32Field varint)
open _root_.CryptoGames.RFC7748 (X25519Pt x25519DecT x25519EncT)
open _root_.CryptoGames.SM (
  GameState Pos RecvResult challImpl challR corrR deliverR initState injectR oracleImplR partyEnc
  transmitImpl transmitR
)
open CryptoVerification.LibsignalSpqrV1 (MlKem msgPreamble spqrV1SessionUniformCoins)
open CryptoVerification.SignalSession (realPEParams realPEParamsWithKeygen stdinCapBytes)
open CryptoVerification.E2E (
  BHAdapterInstMeta BHDRCtlQuery BHE2EDrvState BHModelInst BinState Bytes CliAdapterState
  CliGameAdversary CliGameAdversaryPerInstanceBounded L_bh ModelDriverBase
  ModelDriverInstanceMeta PreKeyMessageFields RecordExtras SetupMatchesKeygen
  allTestedSessionsFresh bhAlicePreKeyMsgE bhBaseMirror bhBinStateOfParty
  bhDecodePreKeyMsgE bhDecodePreKeyMsgERaw bhDrvKiQueryOk bhDrvSessionInitPrin?
  bhE2EDrvInstClean bhE2EDrvWon bhE2EFinishStartSpk bhE2EGuard bhE2EInstIkACorr bhE2EMirror
  bhExpectedPreKeyMsg bhFwdU bhGameSpec bhHdrOfPreKeyMsg bhInitRegId
  bhInstExtrasA bhInstExtrasB bhIsBobAcceptSMResp bhIsBobRecvSMQuery bhKiRefusedByInstMeta bhLiftP
  bhModelSmDefault bhPackSmResp bhParseDjbKeyField bhParseInnerMsgFieldWithRest
  bhParseKyberCtField bhParseOptPreKeyId bhParseUint32Field bhPartneredInnerBytes
  bhReadProstVarint bhShallowAdapterGameStep bhShallowAdapterImpl
  bhShallowBobUpdate bhShallowParsePreKey bhShallowQueryTarget bhShallowSplitWhisper
  bhShallowStepMirrorGuard bhShallowUpdateInstMeta bhShallowWrapWhisper bhTargetGameSpec
  bhUnpackSmResp bhWrapSendOut binStateOfUnderExtras cliAdapterInitState
  cliGameAdversaryReassoc cliGameSpec compositionLocalStart configRefuseEarlyBobCorr
  deliverRM djbKey encStateUnderExtras encodeRecordUnderExtras fitVec injectRM kyberKey
  modelPrimsWithKeygen ofU8 oracleImplRM paramsIdsWithSpqr sessionSchemeFixedSpk shortCiphertext
  smSchemeCoinLogged toU8 u32 u8Vec vecU8 wirePrekey wireWhisper
)
open CryptoVerification.E2E.Abstract (realMathOracles)
open CryptoVerification.E2E.BhAdapterIjHelpersV1 (
  injectPost injectR_run params_receive_nil params_receive_wireWhisper_cons
  ratchetKeyOnCurve_wireWhisper_cons
)
open Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables (
  B BV256 E2EAdapterTag E2EPureOp FinT PB PU32 U32 boolToParty bundleOfV bundleT bundleV
  e2eAdapterCodec e2eAdapterIface e2eAdapterOps e2eEncodeSessionRecord e2ePureOps
  e2eRecordExtras e2eSig hdrOfV hdrT hdrV keyIndQdec keyIndQenc keyIndQT keyIndRdec
  keyIndRenc keyIndRT partyToBool recvResultEnc recvResultT sidOfV sidT sidV smQenc smRdec
)
open Computational.Proofs.E2E.Dsl.ClampsLossless (
  aesCbcEncrypt_length_eq e2ePartneredInnerBytes_lossless
  e2ePureOps_eval_parsePreKeyWire_lossless e2ePureOps_eval_wrapPreKeyWire_lossless
  e2ePureOps_eval_wrapWhisperWire_lossless encodeRecordUnderExtras_length_le_708531
  signalMsgNew_serialized_length_le
)
open Computational.Proofs.E2E.Dsl.CliAdapterCosted (
  KiFreshKeys eval_capOkBytesExpr eval_initRegIdExpr eval_isEmptyBytesExpr eval_sidEqExpr
  kiFreshKeys_pqxdhKeyIndImpl1KeyReal sendEntryToV
)
open Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs (
  bhCtlUnStart byte1ToNatE capOkBytesExpr cliQuery e2eBhAdapterCodec e2eBhAdapterIface
)
open Computational.Proofs.E2E.Dsl.CliAdapterTblByKind (isRoQueryExpr)
open Computational.Proofs.E2E.Dsl.SmReachInv (
  DrvSmReachInv drvSmReachInv_bhE2EStepLocalSm drvSmReachInv_compositionLocalStart
  drvSmReachInv_mirror
)
open Computational.Proofs.E2E.Dsl.SmReachInvParty (
  PartyReachInv serializedPartyAddresses_length_le_128 spqrV1Send_pqMsg_length_le_96
)
open Computational.Proofs.E2E.Dsl.StartAndExtSmAux (
  e2eDecodePreKeyMsg_eq e2eExpectedPreKeyMsg_eq e2eHdrOfPreKeyMsg_eq
)
open Computational.Proofs.E2E.Dsl.TablesHonest (
  adapterCrArm adapterInstMetaT adapterNoneSmRespExpr adapterPureOp boolToParty_partyToBool
  eval_adapterPureOp hdrOfV_hdrV keyIndQdec_keyIndQenc keyIndRdec_keyIndRenc
  recvResultDec_recvResultEnc sidOfV_sidV
)
open Computational.Proofs.Hndl.CompCli.Defs (
  allTestedSessionsFreshHndl bhHndlDrvKiQueryOk cliHndlE2EDrvImplWithCoinLogged
  cliHndlE2EExpWithKiCoinLogged pqxdhKeyIndImpl1KeyHndl
)
open Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList (
  M_id_on M_on M_opk_on M_send_on M_spk_on
)
open Computational.Proofs.LibsignalCli.CliKemFailCouplingDefs (
  CoinLogM bhE2EStepLocalSmCoinLogged cliE2EDrvImplWithCoinLogged cliE2EExpWithKiCoinLogged
  forgetCoinS1_oracleImplRM_smSchemeCoinLogged forgetCoinW_bhE2EStepLocalSmCoinLogged
)
open Computational.Proofs.LibsignalCli.Keygen.DirBridgeBase (
  WkgInstMeta WkgState bv256LowU32 clampScalar25519_32 guardPromoteWkg keygenExtrasA
  keygenExtrasB rewrapSessionRecord rewrapSessionRecord_encodeRecordUnderExtras
  shiftBundleDown shiftBundleUp shiftHdrDown shiftHdrUp stepWkgMirrorNonInit
  translateKeyIndQDown translateKeyIndRUp wkgAdv wkgHandle wkgLiftUnif wkgWithInst
)
open Computational.Proofs.LibsignalCli.Keygen.Hop1FixA (
  bv256LowU32Expr byteAt32ToNatExpr clampScalar25519Expr cliAdapterChArmKeygen cliAdapterDlArmKeygen
  cliAdapterHop1KeygenAtomic_eval_eq cliAdapterHop1KeygenHandle cliAdapterHop1KeygenProg
  cliAdapterIjArmKeygen cliAdapterKeygenStateTy cliAdapterKiOrCtlArmHop1Keygen
  cliAdapterSmDispatchKeygen cliAdapterTrArmKeygen cliAliceUpdateStateKeygenExpr
  cliBobUpdateStateKeygenExpr cliDslBA_hop1Keygen drvMirrorKeygenTy eval_clampScalar25519Expr
  guardPromoteKeygenExpr isUninitGenOpkExpr shiftBundleDownExpr shiftBundleUpExpr
  shiftHdrDownExpr shiftHdrUpExpr shiftPu32DownExpr shiftPu32UpExpr sidInitPrinExpr
  stepBaseMirrorKeygenNonInitExpr translateKeyIndQDownExpr translateKeyIndRUpExpr
)

/-- Bundled static parameters for the Hop B coupling proofs. -/
private structure HopBCtx where
  S : Setup
  ℓ : ℕ
  Pt : Type
  P : Primitives
  ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (KeyIndState S) ProbComp)
  C : Crypto
  K : MlKem
  qep : ℕ
  decT : PublicKey → Option Pt
  encT : Pt → PublicKey
  hndl : Bool := false

private abbrev DrvState (ctx : HopBCtx) : Type := BHE2EDrvState ctx.S ctx.ℓ
private abbrev LogList : Type := List (BitVec 512)
private abbrev LogDrvState (S : Setup) (ℓ : ℕ) : Type := BHE2EDrvState S ℓ × LogList
private abbrev RState (ctx : HopBCtx) : Type := (cliAdapterKeygenStateTy ctx.S ctx.ℓ).denote
private abbrev CliSpec (ctx : HopBCtx) := cliGameSpec ctx.S ctx.ℓ (BitVec 512)
private abbrev TgtSpec (ctx : HopBCtx) := unifSpec + bhTargetGameSpec ctx.S ctx.ℓ (BitVec 512)
private abbrev GsState (ℓ : ℕ) : Type := GameState (GhostState Bytes) (Plain ℓ) Bytes
private abbrev SmDom (ℓ : ℕ) : Type :=
  (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain
private abbrev SmRange (ℓ : ℕ) (sq : SmDom ℓ) : Type :=
  (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Range sq
private abbrev SmBinDom (ℓ : ℕ) : Type :=
  (CryptoGames.SM.spec BinState (Plain ℓ) (BitVec 512) Bytes).Domain
private abbrev InstSch (ctx : HopBCtx) (d : BHModelInst ctx.S ctx.ℓ) :=
  sessionSchemeFixedSpk
    (paramsIdsWithSpqr ctx.C (spqrV1SessionUniformCoins ctx.C.F ctx.K) d.idA d.idB)
    ctx.ℓ d.spkCoins
private abbrev InstCfg (ctx : HopBCtx) :=
  configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := Plain ctx.ℓ) ctx.decT ctx.encT
private abbrev E2EExpr (ℓ : ℕ) {Pt : Type} (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) :=
  Expr (e2eAdapterOps ℓ decT encT)
private abbrev CtxIface (ctx : HopBCtx) := e2eBhAdapterIface ctx.S ctx.ℓ
private abbrev ContL (ctx : HopBCtx) (α β : Type) : Type :=
  α → WkgState ctx.S → CliAdapterState ctx.S → DrvState ctx → LogList → ProbComp β
private abbrev ContR (ctx : HopBCtx) (α β : Type) : Type :=
  α → RState ctx → DrvState ctx → LogList → ProbComp β

/-! ## 1. `EvalDistEq`, coin-logged driver, and query-fusion plumbing -/

section Plumbing

variable {ctx : HopBCtx}

private theorem evalDistEq_bind_support {α β : Type} (mx : ProbComp α)
    {f g : α → ProbComp β} (h : ∀ a ∈ support mx, f a =ᵈ g a) :
    (mx >>= f) =ᵈ (mx >>= g) := by
  let _ : MeasurableSpace β := ⊤
  exact EvalDistEq.of_evalDist_eq
    (OracleComp.evalDist_bind_congr_of_support mx f g fun a ha => (h a ha).evalDist_eq)

private theorem mem_support_map_hopB {α β : Type} {f : α → β} {oa : ProbComp α} {y : β} :
    y ∈ support (f <$> oa) ↔ ∃ x ∈ support oa, f x = y := by
  simp only [map_eq_bind_pure_comp, Function.comp_def, mem_support_bind_iff, support_pure,
    Set.mem_singleton_iff, eq_comm]

private def HopBCtx.rawDrvImpl (ctx : HopBCtx) :
    QueryImpl (TgtSpec ctx) (StateT (DrvState ctx) CoinLogM) :=
  if ctx.hndl then
    cliHndlE2EDrvImplWithCoinLogged ctx.P ctx.ki ctx.C ctx.K ctx.qep ctx.decT ctx.encT
  else
    cliE2EDrvImplWithCoinLogged ctx.P ctx.ki ctx.C ctx.K ctx.qep ctx.decT ctx.encT

private abbrev HopBCtx.kiQueryOk (ctx : HopBCtx) (d : ModelDriverBase ctx.S)
    (kq : KeyIndQuery ctx.S) : Bool :=
  if ctx.hndl then bhHndlDrvKiQueryOk ctx.P d kq else bhDrvKiQueryOk ctx.P d kq

private def logDrvImpl (ctx : HopBCtx) :
    QueryImpl (TgtSpec ctx) (StateT (LogDrvState ctx.S ctx.ℓ) ProbComp) := QueryImpl.mk fun q =>
  StateT.mk fun s =>
    (fun x => (x.1.1, (x.1.2, s.2 ++ x.2))) <$> WriterT.run ((ctx.rawDrvImpl q).run s.1)

private theorem logDrvImpl_apply (ctx : HopBCtx) (q : (TgtSpec ctx).Domain) :
    logDrvImpl ctx q = StateT.mk fun s =>
      (fun x => (x.1.1, (x.1.2, s.2 ++ x.2))) <$> WriterT.run ((ctx.rawDrvImpl q).run s.1) := rfl

private theorem run_liftM_prob_hopB {α : Type} (c : ProbComp α) :
    WriterT.run (liftM c : CoinLogM α) = (fun a => (a, ([] : LogList))) <$> c := rfl

private theorem rawDrvImpl_eq_std {q : (TgtSpec ctx).Domain}
    (hNonKi : ∀ kq, q ≠ .inr (.inl (.inl kq))) :
    ctx.rawDrvImpl q =
      cliE2EDrvImplWithCoinLogged ctx.P ctx.ki ctx.C ctx.K ctx.qep ctx.decT ctx.encT q := by
  unfold HopBCtx.rawDrvImpl
  cases ctx.hndl with
  | false => rfl
  | true =>
    rcases q with _ | ((kq | ⟨_⟩) | ⟨_, _⟩)
    · rfl
    · exact absurd rfl (hNonKi kq)
    · rfl
    · rfl

private theorem logDrvImpl_unif (u : ℕ) (σ : DrvState ctx) (log : LogList) :
    (logDrvImpl ctx (.inl u)).run (σ, log) =
      ((query (spec := unifSpec) u : ProbComp (Fin (u + 1))) >>= fun r => pure (r, (σ, log))) := by
  rw [logDrvImpl_apply, StateT.run_mk, rawDrvImpl_eq_std (fun _ h => by cases h)]
  simp only [cliE2EDrvImplWithCoinLogged, StateT.run_monadLift, WriterT.run_bind,
    WriterT.run_pure, run_liftM_prob_hopB, map_eq_bind_pure_comp, Function.comp_def, bind_assoc,
    pure_bind, List.empty_eq, List.append_nil]
  rfl

private theorem logDrvImpl_sm (i : ℕ) (sq : SmDom ctx.ℓ) (σ : DrvState ctx) (log : LogList) :
    (logDrvImpl ctx (.inr (.inr ⟨i, sq⟩))).run (σ, log) =
      (fun x => (bhUnpackSmResp sq x.1.1, (x.1.2, log ++ x.2))) <$>
        WriterT.run (bhE2EStepLocalSmCoinLogged ctx.C ctx.K ctx.qep ctx.decT ctx.encT σ i sq) := by
  rw [logDrvImpl_apply, StateT.run_mk, rawDrvImpl_eq_std (fun _ h => by cases h)]
  simp only [cliE2EDrvImplWithCoinLogged, StateT.run_bind, StateT.run_get, StateT.run_lift,
    StateT.run_set, StateT.run_pure, WriterT.run_bind, WriterT.run_pure, map_eq_bind_pure_comp,
    Function.comp_def, bind_assoc, pure_bind, List.empty_eq, List.append_nil]

private theorem simulateQ_liftM_query_hopB {ι : Type} {spec : OracleSpec ι} {m : Type → Type}
    [Monad m] [LawfulMonad m] (impl : QueryImpl spec m) (q : spec.Domain) :
    simulateQ impl (liftM (OracleSpec.query (spec := spec) q)) = impl q := by
  rw [simulateQ_query]
  simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map]

private theorem simulateQ_query_hopB {ι : Type} {spec : OracleSpec ι} {m : Type → Type}
    [Monad m] [LawfulMonad m] (impl : QueryImpl spec m) (q : spec.Domain) :
    simulateQ impl (query (spec := spec) q) = impl q :=
  simulateQ_liftM_query_hopB impl q

private def reassocImpl {S : Setup} {ℓ : ℕ} :
    QueryImpl (cliGameSpec S ℓ (BitVec 512))
      (OracleComp (unifSpec + bhGameSpec S ℓ (BitVec 512))) where
  toFun
  | .inl (.inl (.inl n)) => query (spec := unifSpec + bhGameSpec S ℓ (BitVec 512)) (.inl n)
  | .inl (.inl (.inr kq)) =>
      query (spec := unifSpec + bhGameSpec S ℓ (BitVec 512)) (.inr (.inl (.inl kq)))
  | .inl (.inr cq) => query (spec := unifSpec + bhGameSpec S ℓ (BitVec 512)) (.inr (.inl (.inr cq)))
  | .inr dq => query (spec := unifSpec + bhGameSpec S ℓ (BitVec 512)) (.inr (.inr dq))

private theorem reassocImpl_unif {S : Setup} {ℓ : ℕ} (n : ℕ) :
    reassocImpl (S := S) (ℓ := ℓ) (.inl (.inl (.inl n))) =
      query (spec := unifSpec + bhGameSpec S ℓ (BitVec 512)) (.inl n) := rfl

private theorem reassocImpl_ki {S : Setup} {ℓ : ℕ} (kq : KeyIndQuery S) :
    reassocImpl (S := S) (ℓ := ℓ) (.inl (.inl (.inr kq))) =
      query (spec := unifSpec + bhGameSpec S ℓ (BitVec 512)) (.inr (.inl (.inl kq))) := rfl

private theorem reassocImpl_sm {S : Setup} {ℓ : ℕ} (i : ℕ) (sq : SmDom ℓ) :
    reassocImpl (S := S) (ℓ := ℓ) (.inr ⟨i, sq⟩) =
      query (spec := unifSpec + bhGameSpec S ℓ (BitVec 512)) (.inr (.inr ⟨i, sq⟩)) := rfl

private theorem bhShallowAdapterImpl_inl {S : Setup} {ℓ : ℕ} (n : ℕ) :
    bhShallowAdapterImpl S ℓ (BitVec 512) (.inl n) =
      StateT.mk fun σ =>
        query (spec := unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) (.inl n) >>=
          pure ∘ fun a => (a, σ) := rfl

private theorem bhShallowAdapterImpl_inr {S : Setup} {ℓ : ℕ}
    (t : (bhGameSpec S ℓ (BitVec 512)).Domain) :
    bhShallowAdapterImpl S ℓ (BitVec 512) (.inr t) =
      StateT.mk fun σ => bhShallowAdapterGameStep t σ := rfl

private theorem logDrvImpl_simulateQ_bhLiftP {α : Type} (c : ProbComp α)
    (σ : DrvState ctx) (log : LogList) :
    (simulateQ (logDrvImpl ctx)
      (bhLiftP (G := bhTargetGameSpec ctx.S ctx.ℓ (BitVec 512)) c)).run (σ, log) =
      (fun x => (x, (σ, log))) <$> c := by
  induction c using OracleComp.inductionOn with
  | pure a => simp [bhLiftP, simulateQ_pure, StateT.run_pure]
  | query_bind u k ih =>
    unfold bhLiftP at ih ⊢
    rw [simulateQ_query_bind, simulateQ_bind, StateT.run_bind]
    dsimp only [OracleQuery.input_query, OracleQuery.cont_query, monadLift_self, bhFwdU]
    rw [simulateQ_query_hopB, logDrvImpl_unif]
    simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind, id_eq]
    exact bind_congr fun r => by simpa only [map_eq_bind_pure_comp, Function.comp_def] using ih r

end Plumbing

/-! ## 2. Pure-expression evaluation and canonical tag-3 `PreKeySignalMessage` lemmas -/

section PureEvalAndPreKey

variable {S : Setup} {ℓ : ℕ} {Pt : Type}
  {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
  {Γ : List (Ty (e2eSig ℓ))}

private theorem env_get_zero {Sg : _root_.ReductionDsl.Sig} {Δ : List (Ty Sg)} {t : Ty Sg}
    (x : t.denote) (ρ : Env Δ) : (Env.cons x ρ).get .zero = x := rfl

private theorem env_get_succ {Sg : _root_.ReductionDsl.Sig} {Δ : List (Ty Sg)} {t u : Ty Sg}
    (x : u.denote) (ρ : Env Δ) (v : Var Δ t) : (Env.cons x ρ).get (.succ v) = ρ.get v := rfl

private theorem eval_bv256LowU32Expr (r : E2EExpr ℓ decT encT Γ BV256) (ρ : Env Γ) :
    (bv256LowU32Expr r).eval ρ = bv256LowU32 (r.eval ρ) := by
  have hPre : ∀ b : BitVec 8,
      (match msgPreamble [b, 1#8, 0#8] with
        | .ok p => some (p.version, (p.epoch, (p.index, p.remaining.take 3)))
        | .error _ => none) = some (b, (1#64, (0, []))) := by
    decide
  let bs := keyToBytes32 (r.eval ρ)
  have hlen : bs.length = 32 := by simp [bs, keyToBytes32]
  let ρ' : Env (B 32 :: Γ) := .cons bs ρ
  have hByte : ∀ (k : ℕ) (hk : k < bs.length),
      (byteAt32ToNatExpr (decT := decT) (encT := encT) .v0 k).eval ρ' = (bs.getD k 0#8).toNat :=
    fun k hk => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
      have h3 : (adapterPureOp (decT := decT) (encT := encT) (.bytesWiden 3 29)
          (adapterPureOp (.bytesCat 1 2)
            (.pair (adapterPureOp (.bytesTakeK 32 1)
                (adapterPureOp (.bytesDrop 32) (.pair (.nat k) .v0)))
              (adapterPureOp (.bytesLit 2 [1#8, 0#8]) .unit)))).eval ρ' = [bs[k]'hk, 1#8, 0#8] := by
        refine (eval_adapterPureOp _ _ _).trans ((eval_adapterPureOp _ _ _).trans ?_)
        change (adapterPureOp (decT := decT) (encT := encT) (.bytesTakeK 32 1)
            (adapterPureOp (.bytesDrop 32) (.pair (.nat k) .v0))).eval ρ' ++
          (adapterPureOp (decT := decT) (encT := encT) (.bytesLit 2 [1#8, 0#8]) .unit).eval ρ' = _
        rw [eval_adapterPureOp, eval_adapterPureOp, eval_adapterPureOp]
        change (bs.drop k).take 1 ++ [1#8, 0#8] = _
        rw [List.take_one_drop_eq_of_lt_length hk, List.get_eq_getElem]
        rfl
      unfold byteAt32ToNatExpr byte1ToNatE
      rw [Expr.eval, (eval_adapterPureOp _ _ _).trans
        ((congrArg (E2EPureOp.eval ℓ .spqrParsePreamble) h3).trans (hPre (bs[k]'hk)))]
      rfl
  unfold bv256LowU32Expr bv256LowU32
  simp only [Expr.eval, eval_adapterPureOp]
  dsimp only [E2EPureOp.eval]
  change BitVec.ofNat 32 _ = _
  rw [hByte 0 (by omega), hByte 1 (by omega), hByte 2 (by omega), hByte 3 (by omega)]

private theorem eval_capOk_eq (e : E2EExpr ℓ decT encT Γ (B 32)) (ρ : Env Γ) {c : Bytes}
    (he : e.eval ρ = c) : (capOkBytesExpr e).eval ρ = decide (c.length ≤ stdinCapBytes) := by
  simp [eval_capOkBytesExpr, he]

private theorem eval_findB_of_le {Δ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)} (n : ℕ)
    (lE : E2EExpr ℓ decT encT Δ (.list t)) (pE : E2EExpr ℓ decT encT (t :: Δ) .bool)
    (ρ : Env Δ) {l : List t.denote} {p : t.denote → Bool}
    (hl : lE.eval ρ = l) (hlen : l.length ≤ n) (hp : ∀ x, pE.eval (.cons x ρ) = p x) :
    (Expr.findB n lE pE).eval ρ = l.find? p := by
  change ((lE.eval ρ).take n).find? (fun x => pE.eval (.cons x ρ)) = l.find? p
  rw [hl, List.take_of_length_le hlen]
  exact congrArg (fun f => List.find? f l) (funext hp)

private theorem eval_shiftPu32UpExpr (e : E2EExpr ℓ decT encT Γ PU32) (ρ : Env Γ) :
    (shiftPu32UpExpr e).eval ρ = e.eval ρ + 1 := by
  unfold shiftPu32UpExpr
  simp only [eval_adapterPureOp, Expr.eval]
  dsimp only [E2EPureOp.eval]
  rfl

private theorem eval_shiftHdrUpExpr (e : E2EExpr ℓ decT encT Γ hdrT) (ρ : Env Γ) :
    (shiftHdrUpExpr e).eval ρ = hdrV (ℓ := ℓ) (shiftHdrUp (hdrOfV (ℓ := ℓ) (e.eval ρ))) := by
  unfold shiftHdrUpExpr
  rcases he : e.eval ρ with ⟨_, _, _, op?, _, _⟩
  simp only [Expr.eval, he, Expr.v0, env_get_zero, eval_shiftPu32UpExpr, hdrOfV, shiftHdrUp, hdrV]
  cases op?
  all_goals rfl

private theorem eval_translateKeyIndQDownExpr (e : E2EExpr ℓ decT encT Γ (keyIndQT S)) (ρ : Env Γ)
    (kq : KeyIndQuery S) (he : e.eval ρ = keyIndQenc (ℓ := ℓ) kq) :
    (translateKeyIndQDownExpr e).eval ρ = keyIndQenc (ℓ := ℓ) (translateKeyIndQDown kq) := by
  have hPu : ∀ {Δ} (x : E2EExpr ℓ decT encT Δ PU32) (ρ' : Env Δ),
      (shiftPu32DownExpr x).eval ρ' = x.eval ρ' - 1 := fun x ρ' => by
    simp only [shiftPu32DownExpr, eval_adapterPureOp, Expr.eval]
    dsimp only [E2EPureOp.eval]
    rfl
  have hBnd : ∀ {Δ} (x : E2EExpr ℓ decT encT Δ bundleT) (ρ' : Env Δ),
      (shiftBundleDownExpr x).eval ρ' =
        bundleV (ℓ := ℓ) (shiftBundleDown (bundleOfV (ℓ := ℓ) (x.eval ρ'))) := fun x ρ' => by
    unfold shiftBundleDownExpr
    rcases hx : x.eval ρ' with ⟨_, _, _, _, op?, _, _, _⟩
    simp only [Expr.eval, hx, Expr.v0, env_get_zero, hPu, bundleOfV, shiftBundleDown, bundleV]
    cases op?
    all_goals rfl
  have hHdr : ∀ {Δ} (x : E2EExpr ℓ decT encT Δ hdrT) (ρ' : Env Δ),
      (shiftHdrDownExpr x).eval ρ' =
        hdrV (ℓ := ℓ) (shiftHdrDown (hdrOfV (ℓ := ℓ) (x.eval ρ'))) := fun x ρ' => by
    unfold shiftHdrDownExpr
    rcases hx : x.eval ρ' with ⟨_, _, _, op?, _, _⟩
    simp only [Expr.eval, hx, Expr.v0, env_get_zero, hPu, hdrOfV, shiftHdrDown, hdrV]
    cases op?
    all_goals rfl
  unfold translateKeyIndQDownExpr
  rw [Expr.eval, he]
  cases kq with
  | initiateOPK _ _ _ | initiateNoOPK _ _ _ =>
    simp only [keyIndQenc, translateKeyIndQDown, Expr.eval, Expr.v0, env_get_zero, hBnd]
    rfl
  | acceptOPK _ _ _ _ | acceptNoOPK _ _ _ _ =>
    simp only [keyIndQenc, translateKeyIndQDown, Expr.eval, Expr.v0, env_get_zero, hHdr]
    rfl
  | _ => rfl

private theorem eval_translateKeyIndRUpExpr (e : E2EExpr ℓ decT encT Γ keyIndRT) (ρ : Env Γ)
    (kr : KeyIndResponse) (he : e.eval ρ = keyIndRenc (ℓ := ℓ) kr) :
    (translateKeyIndRUpExpr e).eval ρ = keyIndRenc (ℓ := ℓ) (translateKeyIndRUp kr) := by
  have hClamp : ∀ {Δ} (x : E2EExpr ℓ decT encT Δ (PB 32)) (ρ' : Env Δ),
      (clampScalar25519Expr x).eval ρ' = clampScalar25519_32 (x.eval ρ') := fun x ρ' => by
    unfold clampScalar25519_32
    by_cases hlen : (x.eval ρ').length = 32
    · simp only [hlen, beq_self_eq_true, ↓reduceIte]
      exact eval_clampScalar25519Expr x ρ' hlen
    · simp only [beq_eq_false_iff_ne.mpr hlen, Bool.false_eq_true, ↓reduceIte,
        clampScalar25519Expr, Expr.eval, eval_adapterPureOp, Expr.v0,
        Expr.v1, env_get_zero, env_get_succ]
      dsimp only [E2EPureOp.eval]
      simp only [ofU8, List.length_map, decide_eq_false hlen, Bool.false_eq_true, ↓reduceIte]
  have hBnd : ∀ {Δ} (x : E2EExpr ℓ decT encT Δ bundleT) (ρ' : Env Δ),
      (shiftBundleUpExpr x).eval ρ' =
        bundleV (ℓ := ℓ) (shiftBundleUp (bundleOfV (ℓ := ℓ) (x.eval ρ'))) := fun x ρ' => by
    unfold shiftBundleUpExpr
    rcases hx : x.eval ρ' with ⟨_, _, _, _, op?, _, _, _⟩
    simp only [Expr.eval, hx, Expr.v0, env_get_zero, eval_shiftPu32UpExpr, bundleOfV,
      shiftBundleUp, bundleV]
    cases op?
    all_goals rfl
  unfold translateKeyIndRUpExpr
  rw [Expr.eval, he]
  cases kr with
  | corrResp _ _ | spkSkResp _ =>
    simp only [keyIndRenc, translateKeyIndRUp, Expr.eval, Expr.v0, env_get_zero, hClamp]
  | bundleResp _ =>
    simp only [keyIndRenc, translateKeyIndRUp, Expr.eval, Expr.v0, env_get_zero, hBnd]
    rfl
  | hdrResp _ | initUnfreshResp _ _ =>
    simp only [keyIndRenc, translateKeyIndRUp, Expr.eval, Expr.v0, env_get_zero, eval_shiftHdrUpExpr]
    rfl
  | _ => rfl

private theorem eval_stepBaseMirrorKeygenNonInitExpr (b : QueryBudget)
    (drv : E2EExpr ℓ decT encT Γ (drvMirrorKeygenTy S ℓ))
    (kqE : E2EExpr ℓ decT encT Γ (keyIndQT S)) (krE : E2EExpr ℓ decT encT Γ keyIndRT)
    (ρ : Env Γ) (w : WkgState S) (origTbl : ℕ → Option (BitVec 32 × (hdrT (ℓ := ℓ)).denote))
    (kq : KeyIndQuery S) (kr : KeyIndResponse)
    (hdrv : drv.eval ρ =
      (w.prins, (w.bundles, (w.opks, (w.sends.map (sendEntryToV (ℓ := ℓ)), origTbl)))))
    (hkq : kqE.eval ρ = keyIndQenc (ℓ := ℓ) kq)
    (hkr : krE.eval ρ = keyIndRenc (ℓ := ℓ) kr)
    (hBnd : (stepWkgMirrorNonInit w kq kr).bundles.length ≤ M_spk_on S b ∧
      (stepWkgMirrorNonInit w kq kr).opks.length ≤ M_opk_on S b ∧
      (stepWkgMirrorNonInit w kq kr).sends.length ≤ M_send_on S b) :
    (stepBaseMirrorKeygenNonInitExpr S b drv kqE krE).eval ρ =
      let w' := stepWkgMirrorNonInit w kq kr
      (w'.prins, (w'.bundles, (w'.opks, (w'.sends.map (sendEntryToV (ℓ := ℓ)), origTbl)))) := by
  unfold stepBaseMirrorKeygenNonInitExpr
  rw [Expr.eval, show (Expr.pair drv (.pair kqE krE)).eval ρ =
      ((w.prins, (w.bundles, (w.opks, (w.sends.map (sendEntryToV (ℓ := ℓ)), origTbl)))),
        (keyIndQenc (ℓ := ℓ) kq, keyIndRenc (ℓ := ℓ) kr)) from Prod.ext hdrv (Prod.ext hkq hkr)]
  cases kq with
  | genSPK _ _ =>
    cases kr with
    | bundleResp _ =>
      simpa [stepWkgMirrorNonInit, keyIndQenc, keyIndRenc, bundleV, Expr.eval, Expr.v0, Expr.v1,
        Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6, env_get_zero, env_get_succ] using
        List.take_of_length_le hBnd.1
    | _ => rfl
  | genOPK _ _ _ =>
    cases kr with
    | pkResp _ =>
      simpa [stepWkgMirrorNonInit, keyIndQenc, keyIndRenc, Expr.eval, Expr.v0, Expr.v1,
        Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6, env_get_zero, env_get_succ] using
        List.take_of_length_le hBnd.2.1
    | _ => rfl
  | initiateOPK _ _ _ | initiateNoOPK _ _ _ =>
    cases kr with
    | hdrResp _ =>
      dsimp only [stepWkgMirrorNonInit, keyIndQenc, keyIndRenc, bundleV, Expr.eval, Expr.v0, Expr.v1,
        Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6, env_get_zero, env_get_succ] at hBnd ⊢
      rw [List.take_of_length_le (by simpa [List.length_cons, List.length_map] using hBnd.2.2)]
      rfl
    | _ => rfl
  | _ => rfl

private def wkgMetaToR {ℓ : ℕ} (im : WkgInstMeta) : (adapterInstMetaT (ℓ := ℓ)).denote :=
  ((im.randRegIdA, (im.randRegIdB, (im.bobRemoteRegId, hdrV (ℓ := ℓ) im.hdr1))), im.bobAcc)

private def wkgMetaToOrig {ℓ : ℕ} (im : WkgInstMeta) : BitVec 32 × (hdrT (ℓ := ℓ)).denote :=
  (im.origRegIdA, hdrV (ℓ := ℓ) im.hdr0)

private theorem eval_guardPromoteKeygenExpr (b : QueryBudget)
    (drv : E2EExpr ℓ decT encT Γ (drvMirrorKeygenTy S ℓ))
    (sidE : E2EExpr ℓ decT encT Γ (sidT S))
    (ρ : Env Γ) (w : WkgState S) (origTbl : ℕ → Option (BitVec 32 × (hdrT (ℓ := ℓ)).denote))
    (sid : SessionId S)
    (hdrv : drv.eval ρ =
      (w.prins, (w.bundles, (w.opks, (w.sends.map (sendEntryToV (ℓ := ℓ)), origTbl)))))
    (hsid : sidE.eval ρ = sidV (ℓ := ℓ) sid)
    (hBnd : w.prins.length ≤ M_id_on S b ∧ w.bundles.length ≤ M_spk_on S b ∧
      w.opks.length ≤ M_opk_on S b ∧ w.sends.length ≤ M_send_on S b) :
    (guardPromoteKeygenExpr S b drv sidE).eval ρ =
      (guardPromoteWkg w sid).map fun im =>
        (wkgMetaToR (ℓ := ℓ) im, wkgMetaToOrig (ℓ := ℓ) im) := by
  unfold guardPromoteKeygenExpr guardPromoteWkg
  rw [Expr.eval, show (Expr.pair drv sidE).eval ρ =
      ((w.prins, (w.bundles, (w.opks, (w.sends.map (sendEntryToV (ℓ := ℓ)), origTbl)))),
        sidV (ℓ := ℓ) sid) from Prod.ext hdrv hsid]
  rw [Expr.eval, eval_findB_of_le (t := .prod (sidT S) (.prod bundleT hdrT)) (M_send_on S b)
      _ _ (l := w.sends.map (sendEntryToV (ℓ := ℓ))) _ rfl (by simpa using hBnd.2.2.2)
      (p := fun x => sidOfV x.1 == sid) fun _ => by
        simp only [eval_sidEqExpr, Expr.eval, Expr.v0, Expr.v1, env_get_zero, env_get_succ, sidOfV_sidV],
    List.find?_map, show ((fun x => sidOfV x.1 == sid) ∘ sendEntryToV (ℓ := ℓ)) =
      (fun x => x.1 == sid) from funext fun ⟨_, _, _⟩ => by simp [sendEntryToV, sidOfV_sidV]]
  cases w.sends.find? (fun x => x.1 == sid) with
  | none => rfl
  | some sbh =>
    rcases sbh with ⟨s0, bnd0, hdr0⟩
    dsimp only [bind, Option.bind, Option.map_some]
    rw [Expr.eval, eval_findB_of_le
      (t := .prod (.prod (FinT S.N_id) (FinT S.N_recv)) (.prod (PB 32) (PB 1568)))
      (M_spk_on S b) _ _ (l := w.bundles) _ rfl hBnd.2.1
      (p := fun x => x.2.1 == bnd0.spkB && x.2.2 == bnd0.pqspkB &&
        hdr0.spkId == UInt32.ofNat x.1.2.val && hdr0.pqspkId == UInt32.ofNat x.1.2.val)
      fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => by
        simp only [Expr.eval, Expr.v0, Expr.v1, env_get_zero, env_get_succ,
          sendEntryToV, bundleV, hdrV, eval_adapterPureOp]
        dsimp only [E2EPureOp.eval]
        simp only [Bool.and_assoc]]
    cases w.bundles.find? (fun x => x.2.1 == bnd0.spkB && x.2.2 == bnd0.pqspkB &&
        hdr0.spkId == UInt32.ofNat x.1.2.val && hdr0.pqspkId == UInt32.ofNat x.1.2.val) with
    | none => rfl
    | some ujB =>
      rcases ujB with ⟨⟨u_resp, j_resp⟩, ⟨spkB0, pqspkB0⟩⟩
      dsimp only [bind, Option.bind]
      rw [Expr.eval, eval_findB_of_le (t := .prod (FinT S.N_id) (.prod (PB 32) U32))
        (M_id_on S b) _ _ (l := w.prins) _ rfl hBnd.1
        (p := fun x => x.1 == u_resp && x.2.1 == bnd0.ikB) fun ⟨_, _, _⟩ => by
          simp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, env_get_zero,
            env_get_succ, sendEntryToV, bundleV, eval_adapterPureOp]
          dsimp only [E2EPureOp.eval]]
      cases w.prins.find? (fun x => x.1 == u_resp && x.2.1 == bnd0.ikB) with
      | none => rfl
      | some prinEntry =>
        rcases prinEntry with ⟨uP, pkP, randRegIdB⟩
        dsimp only [bind, Option.bind]
        rw [Expr.eval]
        have hCond : ∀ {b1 b2 : Bool} {x} {im : WkgInstMeta}, b1 = b2 →
            x = (wkgMetaToR (ℓ := ℓ) im, wkgMetaToOrig (ℓ := ℓ) im) →
            (if b1 = true then some x else none) =
              Option.map (fun im => (wkgMetaToR (ℓ := ℓ) im, wkgMetaToOrig (ℓ := ℓ) im))
                (if (!b2) = true then none else some im) := by
          rintro (_ | _) _ _ _ rfl rfl
          all_goals rfl
        refine hCond ?_ ?_
        · rw [Expr.eval]
          dsimp only [Expr.eval, Expr.v2, env_get_zero, env_get_succ, sendEntryToV, bundleV]
          cases bnd0.opkB? with
          | none => rfl
          | some op =>
            rcases op with ⟨opkId, opkPk⟩
            change (List.take (M_opk_on S b) w.opks).any _ = _
            rw [List.take_of_length_le hBnd.2.2.1]
            exact congrArg (fun p => w.opks.any p) (funext fun ⟨⟨_, _, o⟩, _⟩ => by
              simp only [Expr.eval, Expr.v0, Expr.v1, Expr.v3, env_get_zero, env_get_succ,
                eval_adapterPureOp]
              dsimp only [E2EPureOp.eval]
              simp only [Bool.and_assoc]
              by_cases h : o.val = opkId.toNat
              all_goals simp [h])
        · have hSidInit : ∀ {Δ} (e : E2EExpr ℓ decT encT Δ (sidT S)) (ρ' : Env Δ),
              (sidInitPrinExpr (decT := decT) (encT := encT) e).eval ρ' =
                bhDrvSessionInitPrin? (sidOfV (ℓ := ℓ) (e.eval ρ')) := fun e ρ' => by
            unfold sidInitPrinExpr
            rw [Expr.eval]
            rcases e.eval ρ' with _ | _ | _ | _
            all_goals rfl
          simp only [wkgMetaToR, wkgMetaToOrig, Expr.eval, eval_initRegIdExpr, eval_shiftHdrUpExpr,
            hSidInit, sidOfV_sidV, hdrOfV_hdrV, env_get_zero, env_get_succ, Expr.v2, Expr.v3,
            sendEntryToV]
          cases bhDrvSessionInitPrin? sid with
          | none => rfl
          | some uA =>
            dsimp only [bind, Option.bind, Expr.eval, Expr.v4, env_get_zero, env_get_succ]
            rw [List.take_of_length_le hBnd.1]
            have hFind : ∀ {Δ : List (Ty (e2eSig ℓ))} (ρ' : Env Δ),
                (w.prins.find? fun x : (Ty.prod (FinT S.N_id) (.prod (PB 32) U32)).denote =>
                  (adapterPureOp (decT := decT) (encT := encT) (.finEq S.N_id) (.pair (.fst .v0) .v1)).eval
                    (.cons x (.cons uA ρ'))) = w.prins.find? (fun x => x.1 == uA) := fun _ =>
              congrArg (fun p => w.prins.find? p) (funext fun x => by
                simp only [Expr.eval, Expr.v0, Expr.v1, env_get_zero, env_get_succ,
                  eval_adapterPureOp]
                dsimp only [E2EPureOp.eval])
            rw [hFind]
            cases w.prins.find? (fun x => x.1 == uA) with
            | none =>
              dsimp only [Option.map, Option.getD]
              cases sid
              all_goals rfl
            | some _ => rfl

/-! ### Canonical tag-3 `PreKeySignalMessage` roundtrip and prefix uniqueness -/

private theorem bhReadProstVarint_prostVarint (n : ℕ) (rest : List (BitVec 8)) :
    bhReadProstVarint (varint n ++ rest) = some (n, rest) := by
  induction n using Nat.strongRecOn generalizing rest with
  | ind n ih =>
    rw [varint.eq_1]
    split_ifs with hlt
    · simp [bhReadProstVarint, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 256), hlt]
    · have h8 : (BitVec.ofNat 8 (n % 128 + 128)).toNat = n % 128 + 128 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      simp only [List.cons_append, bhReadProstVarint, h8,
        show ¬ (n % 128 + 128 < 128) by omega, ↓reduceIte,
        ih (n / 128) (Nat.div_lt_self (by omega) (by omega)) rest, Option.map_some]
      congr 1
      congr 1
      omega

private theorem bhDecodePreKeyMsgERaw_wirePrekey_append (m : PreKeyMessageFields) (suf : Bytes) :
    bhDecodePreKeyMsgERaw ((wirePrekey :: m.bytes) ++ suf) = some m := by
  rcases m with ⟨regId, opkId, spkId, kpkId, ⟨kyberCtL, hct⟩, ⟨baseKeyL, hbk⟩, ⟨idPubL, hid⟩, inner⟩
  have hkey : ∀ (tag wt : ℕ), 8 * tag + wt < 128 →
      key tag wt = [BitVec.ofNat 8 (8 * tag + wt)] := fun tag wt h => by
    unfold key
    rw [varint.eq_1]
    simp [h]
  have hv33 : varint 33 = [0x21#8] := by
    rw [varint.eq_1]
    simp
  have hv1569 : varint 1569 = [0xa1#8, 0x0c#8] := by
    rw [varint.eq_1]
    simp only [show ¬ (1569 < 128) by omega, ↓reduceDIte]
    rw [varint.eq_1]
    simp only [show 1569 / 128 < 128 by omega, ↓reduceDIte]
  have hbf : ∀ (t : ℕ) (ht : 8 * t + 2 < 128) (b : Bytes),
      bytesField t (some b) = [BitVec.ofNat 8 (8 * t + 2)] ++ varint b.length ++ b := fun t ht b => by
    unfold bytesField
    rw [hkey t 2 ht]
  have hfu : ∀ (t : ℕ) (ht : 8 * t < 128) (v : BitVec 32),
      uint32Field t (some v) = [BitVec.ofNat 8 (8 * t)] ++ varint v.toNat := fun t ht v => by
    unfold uint32Field
    rw [hkey t 0 ht]
    rfl
  let tail8 : Bytes := 0x42#8 :: 0xa1#8 :: 0x0c#8 :: 0x08#8 :: (kyberCtL ++ suf)
  let tail7 : Bytes := 0x38#8 :: (varint kpkId.toNat ++ tail8)
  let tail6 : Bytes := 0x30#8 :: (varint spkId.toNat ++ tail7)
  let tail5 : Bytes := 0x28#8 :: (varint regId.toNat ++ tail6)
  let tail4 : Bytes := 0x22#8 :: (varint inner.length ++ (inner ++ tail5))
  let tail3 : Bytes := 0x1a#8 :: 0x21#8 :: 0x05#8 :: (idPubL ++ tail4)
  let tail2 : Bytes := 0x12#8 :: 0x21#8 :: 0x05#8 :: (baseKeyL ++ tail3)
  have hbytes :
      (wirePrekey :: (PreKeyMessageFields.mk regId opkId spkId kpkId
        ⟨kyberCtL, hct⟩ ⟨baseKeyL, hbk⟩ ⟨idPubL, hid⟩ inner).bytes) ++ suf =
      wirePrekey :: versionByte currentVersion :: (uint32Field 1 opkId ++ tail2) := by
    unfold PreKeyMessageFields.bytes CryptoGames.LibsignalSessionApi.ProtoPreKeySignalMessage.encode
    rw [hbf 2 (by omega), hbf 3 (by omega), hbf 4 (by omega), hfu 5 (by omega),
      hfu 6 (by omega), hfu 7 (by omega), hbf 8 (by omega)]
    simp [djbKey, kyberKey, hbk, hid, hct, hv33, hv1569, tail2, tail3, tail4, tail5, tail6,
      tail7, tail8, List.append_assoc]
  have hopk : bhParseOptPreKeyId (uint32Field 1 opkId ++ tail2) =
      some (opkId.map (fun v => UInt32.ofNat v.toNat), tail2) := by
    cases opkId with
    | none =>
      simp [uint32Field, tail2, bhParseOptPreKeyId, show (0x12#8 == 0x08#8) = false by decide]
    | some v =>
      rw [hfu 1 (by omega) v]
      simp [bhParseOptPreKeyId, bhReadProstVarint_prostVarint]
  rw [hbytes]
  unfold bhDecodePreKeyMsgERaw
  simp [hopk, tail2, tail3, tail4, tail5, tail6, tail7, tail8, Function.comp_def,
    bhParseDjbKeyField, bhParseInnerMsgFieldWithRest, bhReadProstVarint_prostVarint,
    bhParseUint32Field, bhParseKyberCtField, List.take_left', List.drop_left', hbk, hid, hct]

private theorem bhDecodePreKeyMsgE_wirePrekey (m : PreKeyMessageFields) :
    bhDecodePreKeyMsgE (wirePrekey :: m.bytes) = some m := by
  unfold bhDecodePreKeyMsgE
  have h := bhDecodePreKeyMsgERaw_wirePrekey_append m []
  rw [List.append_nil] at h
  simp [h]

private theorem bhDecodePreKeyMsgE_eq_bytes {c : Bytes} {m : PreKeyMessageFields}
    (h : bhDecodePreKeyMsgE c = some m) : c = wirePrekey :: m.bytes := by
  unfold bhDecodePreKeyMsgE at h
  cases hraw : bhDecodePreKeyMsgERaw c with
  | none => simp [hraw] at h
  | some m' =>
    simp only [hraw] at h
    split at h
    · next heq =>
      injection h with hm
      subst hm
      exact beq_iff_eq.mp heq
    · cases h

private theorem bhDecodePreKeyMsgE_wireWhisper_cons (r : Bytes) :
    bhDecodePreKeyMsgE (wireWhisper :: r) = none := by
  unfold bhDecodePreKeyMsgE bhDecodePreKeyMsgERaw
  cases r with
  | nil => rfl
  | cons _ _ => simp [show (wireWhisper == wirePrekey) = false by decide]

private theorem bhDecodePreKeyMsgE_nil : bhDecodePreKeyMsgE [] = none := rfl

private theorem bhShallowSplitWhisper_wrap_nil :
    bhShallowSplitWhisper (bhShallowWrapWhisper []) = none := rfl

private theorem bhHdrOfPreKeyMsg_expected_of_match (regId : BitVec 32)
    (hdr0 : HandshakeHdr) (m : PreKeyMessageFields) (inner : Bytes)
    (hMatch : bhHdrOfPreKeyMsg m = shiftHdrUp hdr0) :
    bhHdrOfPreKeyMsg (bhExpectedPreKeyMsg regId hdr0 inner) = hdr0 := by
  have hVec : ∀ {n : ℕ} (bs : SignalPqxdh.Bytes), bs.length = n → vecU8 (u8Vec n bs) = bs :=
    fun {n} bs hl => by
      unfold vecU8 u8Vec fitVec toU8 ofU8
      have hof : (bs.map UInt8.toBitVec).length = n := by simp [hl]
      rw [List.Vector.toList_mk, List.take_append_of_le_length (Nat.le_of_eq hof.symm),
        List.take_of_length_le (Nat.le_of_eq hof), List.map_map,
        show (UInt8.ofBitVec ∘ UInt8.toBitVec) = id from funext UInt8.ofBitVec_toBitVec, List.map_id]
  have hLenF : ∀ (f : HandshakeHdr → SignalPqxdh.Bytes) (n : ℕ),
      (f (bhHdrOfPreKeyMsg m)).length = n → (f (shiftHdrUp hdr0)).length = n := fun f _ h =>
    (congrArg (List.length ∘ f) hMatch).symm.trans h
  have hu : ∀ x : UInt32, u32 (BitVec.ofNat 32 x.toNat) = x := fun ⟨bv⟩ =>
    congrArg UInt32.ofBitVec (BitVec.eq_of_toNat_eq (by simp))
  rcases hdr0 with ⟨ikAPk, ekAPk, spkId, opkId?, pqspkId, kemCt⟩
  unfold bhHdrOfPreKeyMsg bhExpectedPreKeyMsg
  dsimp only [SignalPqxdh.kyberCtLen]
  rw [hVec ikAPk (hLenF HandshakeHdr.ikAPk 32 (by simp [bhHdrOfPreKeyMsg, vecU8, toU8])),
    hVec ekAPk (hLenF HandshakeHdr.ekAPk 32 (by simp [bhHdrOfPreKeyMsg, vecU8, toU8])),
    hVec (n := 1568) kemCt
      (hLenF HandshakeHdr.kemCt 1568 (by simp [bhHdrOfPreKeyMsg, vecU8, toU8])),
    hu, hu]
  congr 1
  cases opkId? with
  | none => rfl
  | some id => exact congrArg some (hu id)

end PureEvalAndPreKey

/-! ## 3. Driver invariants and `bhE2EStepLocalSmCoinLogged` step lemmas -/

section DriverInvariants

private def initSidToSum? {S : Setup} : SessionId S →
    Option ((Fin S.N_id × Fin S.N_send_opk) ⊕ (Fin S.N_id × Fin S.N_send_no_opk))
  | .sendOPK u i => some (.inl (u, i))
  | .sendNoOPK u i => some (.inr (u, i))
  | _ => none

private structure MirrorKiInv {S : Setup} (d : ModelDriverBase S) (st : KeyIndState S) : Prop where
  prins_nodup : (d.prins.map Prod.fst).Nodup
  prins_sub : ∀ u ∈ d.prins.map Prod.fst, u.val ∈ st.principals.map Prod.fst
  bundles_nodup : (d.bundles.map Prod.fst).Nodup
  bundles_sub : ∀ x ∈ d.bundles.map Prod.fst, (x.1.val, x.2.val) ∈ st.spkBundles.map Prod.fst
  opks_nodup : (d.opks.map Prod.fst).Nodup
  opks_sub : ∀ x ∈ d.opks.map Prod.fst,
    (x.1.val, x.2.1.val, x.2.2.val) ∈ st.opkEntries.map Prod.fst
  sends_nodup : (d.sends.filterMap (fun x => initSidToSum? x.1)).Nodup
  sends_sub : ∀ x ∈ d.sends,
    (initSidToSum? x.1).isSome = true ∧
      x.1 ∈ st.sessions.map SignalPqxdh.KeyIndInitiatorEntry.sid

private theorem mirrorKiInv_bhBaseMirror {S : Setup}
    {ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (KeyIndState S) ProbComp)}
    (hKi : KiFreshKeys S ki) {d : ModelDriverBase S} {st st' : KeyIndState S}
    (hInv : MirrorKiInv d st) (kq : KeyIndQuery S) (kr : KeyIndResponse)
    (hStep : (kr, st') ∈ support ((ki kq).run st)) :
    MirrorKiInv (bhBaseMirror d kq kr) st' := by
  have hm := hKi.mono kq st kr st' hStep
  have hMono : MirrorKiInv d st' :=
    ⟨hInv.prins_nodup, fun u hu => hm.1 (hInv.prins_sub u hu),
     hInv.bundles_nodup, fun x hx => hm.2.1 (hInv.bundles_sub x hx),
     hInv.opks_nodup, fun x hx => hm.2.2.1 (hInv.opks_sub x hx),
     hInv.sends_nodup, fun x hx => ⟨(hInv.sends_sub x hx).1, hm.2.2.2 (hInv.sends_sub x hx).2⟩⟩
  have hPush : ∀ {α β : Type} {f : α → β} {l : List α} {s₀ s₁ : List β} (a : α),
      l.Nodup → (∀ x ∈ l, f x ∈ s₀) → (∀ x ∈ l, f x ∈ s₁) →
      f a ∉ s₀ ∧ f a ∈ s₁ → (a :: l).Nodup ∧ (∀ x ∈ a :: l, f x ∈ s₁) :=
    fun a hnd hsub0 hsub1 ⟨hnot, hin⟩ =>
      ⟨List.nodup_cons.mpr ⟨fun ha => hnot (hsub0 a ha), hnd⟩, fun x hx =>
        (List.mem_cons.mp hx).elim (fun h => h ▸ hin) (hsub1 x)⟩
  have hPushSend : ∀ {sid : SessionId S} {sumV} {bnd hdr},
      initSidToSum? sid = some sumV →
      sid ∉ st.sessions.map SignalPqxdh.KeyIndInitiatorEntry.sid ∧
        sid ∈ st'.sessions.map SignalPqxdh.KeyIndInitiatorEntry.sid →
      MirrorKiInv { d with sends := (sid, bnd, hdr) :: d.sends } st' := by
    intro sid sumV bnd hdr hSum ⟨hNot, hIn⟩
    refine { hMono with
      sends_nodup := ?_
      sends_sub := fun x hx => (List.mem_cons.mp hx).elim
        (fun h => h ▸ ⟨by simp [hSum], hIn⟩) (hMono.sends_sub x) }
    simp only [List.filterMap_cons, hSum]
    refine List.nodup_cons.mpr ⟨fun hm => ?_, hInv.sends_nodup⟩
    rcases List.mem_filterMap.mp hm with ⟨x, hx, hsum⟩
    have hOfSum : ∀ {s : SessionId S}, initSidToSum? s = some sumV →
        s = match sumV with
          | .inl (u, i) => .sendOPK u i
          | .inr (u, i) => .sendNoOPK u i := fun {s} hs => by
      cases s with
      | sendOPK _ _ | sendNoOPK _ _ => exact Option.some.inj hs ▸ rfl
      | _ => cases hs
    exact hNot (((hOfSum hsum).trans (hOfSum hSum).symm) ▸ (hInv.sends_sub x hx).2)
  cases kq with
  | initPrin u =>
    cases kr with
    | initPrinResp ikPk sPk =>
      obtain ⟨h1, h2⟩ := hPush (f := Fin.val) u hInv.prins_nodup hInv.prins_sub hMono.prins_sub
        (hKi.initPrin_fresh u st ikPk sPk st' hStep)
      exact { hMono with prins_nodup := h1, prins_sub := h2 }
    | _ => exact hMono
  | genSPK u j =>
    cases kr with
    | bundleResp bnd =>
      obtain ⟨h1, h2⟩ := hPush (f := fun x : Fin S.N_id × Fin S.N_recv => (x.1.val, x.2.val)) (u, j)
        hInv.bundles_nodup hInv.bundles_sub hMono.bundles_sub (hKi.genSPK_fresh u j st bnd st' hStep)
      exact { hMono with bundles_nodup := h1, bundles_sub := h2 }
    | _ => exact hMono
  | genOPK u j o =>
    cases kr with
    | pkResp pk =>
      obtain ⟨h1, h2⟩ := hPush
        (f := fun x : Fin S.N_id × Fin S.N_recv × Fin S.N_opk => (x.1.val, x.2.1.val, x.2.2.val))
        (u, j, o) hInv.opks_nodup hInv.opks_sub hMono.opks_sub (hKi.genOPK_fresh u j o st pk st' hStep)
      exact { hMono with opks_nodup := h1, opks_sub := h2 }
    | _ => exact hMono
  | initiateOPK u i bnd =>
    cases kr with
    | hdrResp hdr => exact hPushSend rfl (hKi.initiateOPK_fresh u i bnd st hdr st' hStep)
    | _ => exact hMono
  | initiateNoOPK u i bnd =>
    cases kr with
    | hdrResp hdr => exact hPushSend rfl (hKi.initiateNoOPK_fresh u i bnd st hdr st' hStep)
    | _ => exact hMono
  | _ => exact hMono

private theorem mirrorKiInv_lengths_le {S : Setup} {d : ModelDriverBase S} {st : KeyIndState S}
    (h : MirrorKiInv d st) :
    d.prins.length ≤ S.N_id ∧ d.bundles.length ≤ S.N_spk_tot ∧
      d.opks.length ≤ S.N_opk_tot ∧ d.sends.length ≤ S.N_send_tot := by
  have hCard : ∀ {α : Type} [DecidableEq α] [Fintype α] {l : List α},
      l.Nodup → l.length ≤ Fintype.card α := fun hnd =>
    (List.toFinset_card_of_nodup hnd).symm ▸ Finset.card_le_univ _
  have hFiltLen : ∀ {α β : Type} (f : α → Option β) (l : List α),
      (∀ x ∈ l, (f x).isSome = true) → (l.filterMap f).length = l.length := by
    intro α β f l hall
    induction l with
    | nil => rfl
    | cons a as ih =>
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hall a List.mem_cons_self)
      simp only [List.filterMap_cons, hb, List.length_cons,
        ih fun x hx => hall x (List.mem_cons_of_mem a hx)]
  refine ⟨by simpa using hCard h.prins_nodup,
    by simpa [Setup.N_spk_tot] using hCard h.bundles_nodup,
    by simpa [Setup.N_opk_tot, Setup.N_spk_tot, Nat.mul_assoc] using hCard h.opks_nodup, ?_⟩
  have hlen := hCard h.sends_nodup
  rw [hFiltLen _ d.sends (fun x hx => (h.sends_sub x hx).1)] at hlen
  simpa [Setup.N_send_tot, Setup.N_send_opk_tot, Setup.N_send_no_opk_tot] using hlen

/-! ### Wire-format and party-tag invariants on `BHE2EDrvState` -/

private theorem fixedSpk_send_wire_props {ctx : HopBCtx} (d : BHModelInst ctx.S ctx.ℓ)
    (g : GhostState Bytes) (pt : Plain ctx.ℓ) (r : BitVec 512) :
    let res := (InstSch ctx d).send g pt r
    res.1.party = g.party ∧
    res.2.length ≤ 32 * (ctx.ℓ / 32) + 450 ∧
    (res.2 ≠ [] →
      (∀ rest, res.2 ≠ wireWhisper :: rest) ∧ (∀ rest, res.2 ≠ wirePrekey :: rest)) := by
  have hBind : ∀ {σ α β : Type} (m : Mut σ α) (f : α → Mut σ β) (st : σ),
      (m >>= f).exec st = match m.exec st with
        | (.error e, st') => (.error e, st')
        | (.ok a, st') => (f a).exec st' := fun m f st => by
    unfold Mut.exec
    rw [ExceptT.run_bind, StateT.run_bind]
    rcases m.run.run st with ⟨_ | _, _⟩
    all_goals rfl
  have hGet : ∀ {σ : Type} (st : σ), (get : Mut σ σ).exec st = (.ok st, st) := fun _ => rfl
  have hThrow : ∀ {σ α : Type} (e : CryptoGames.LibsignalSession.SignalProtocolError) (st : σ),
      (throw e : Mut σ α).exec st = (.error e, st) := fun _ _ => rfl
  have hLiftE : ∀ {σ α : Type} (e : Except CryptoGames.LibsignalSession.SignalProtocolError α) (st : σ),
      (liftE e : Mut σ α).exec st = (e, st) := fun e _ => by
    cases e
    all_goals rfl
  dsimp only [InstSch, sessionSchemeFixedSpk, CryptoGames.LibsignalSession.Params.send,
    SessionState.messageEncrypt]
  rcases hfrom : OutgoingTripleRatchet.fromSessionState.exec g.session with ⟨_ | o0, taken⟩
  · exact ⟨rfl, by simp, fun h => absurd rfl h⟩
  · dsimp only
    let P0 := paramsIdsWithSpqr ctx.C (spqrV1SessionUniformCoins ctx.C.F ctx.K) d.idA d.idB
    rcases henc : (OutgoingTripleRatchet.encrypt P0.C P0.codec P0.spqr
      pt.toList (g.session.encryptAddresses (P0.sendAddrs g.party)) r).exec o0 with ⟨_ | msg, o1⟩
    · exact ⟨rfl, by simp, fun h => absurd rfl h⟩
    · dsimp only
      unfold OutgoingTripleRatchet.encrypt at henc
      rw [hBind, hGet] at henc
      dsimp only at henc
      split_ifs at henc
      · rw [hBind, hThrow] at henc
        cases henc
      · rcases hsp : P0.spqr.send o0.pqrState r with _ | ⟨newPq, pqKey, pqMsg⟩
        · simp [hsp, hThrow] at henc
        · simp only [hsp] at henc
          rw [hBind, hLiftE] at henc
          rcases hnext : o0.senderChainKey.nextChainKey P0.C.F with _ | ckNext
          · simp [hnext] at henc
          · simp only [hnext] at henc
            rw [hBind] at henc
            dsimp only [Mut.exec, set, MonadStateOf.set, ExceptT.lift, StateT.run_set,
              ExceptT.run_mk, map_pure, pure, ExceptT.pure, StateT.pure] at henc
            obtain rfl := Except.ok.inj (Prod.mk.inj henc).1
            have hct : (aesCbcEncrypt ctx.C.E
                ((o0.senderChainKey.messageKeys ctx.C.F).generateKeys ctx.C.F pqKey).cipherKey
                ((o0.senderChainKey.messageKeys ctx.C.F).generateKeys ctx.C.F pqKey).iv
                pt.toList).length ≤ 32 * (ctx.ℓ / 32 + 2) := by
              rw [aesCbcEncrypt_length_eq]
              omega
            have haddr : ∀ a ∈ g.session.encryptAddresses (P0.sendAddrs g.party), a.length ≤ 128 := by
              intro a ha
              unfold SessionState.encryptAddresses at ha
              split_ifs at ha
              · cases hgP : g.party with
                | A | B => exact serializedPartyAddresses_length_le_128 _ _ _ a (hgP ▸ ha)
              · cases ha
            have hne : ∀ v : BitVec 8, versionByte v ≠ wireWhisper ∧ versionByte v ≠ wirePrekey := by
              decide
            refine ⟨rfl, signalMsgNew_serialized_length_le ctx.C.F o0.sessionVersion _ _
              o0.senderRatchetKey.publicKey o0.senderChainKey.index o0.previousCounter _
              o0.localIdentityKey o0.remoteIdentityKey pqMsg hct
              (spqrV1Send_pqMsg_length_le_96 ctx.C.F ctx.K o0.pqrState r hsp) haddr, fun _ =>
              ⟨fun rest hcons => (hne o0.sessionVersion).1 (List.cons.inj hcons).1,
               fun rest hcons => (hne o0.sessionVersion).2 (List.cons.inj hcons).1⟩⟩

private theorem fixedSpk_receive_party {ctx : HopBCtx} {d : BHModelInst ctx.S ctx.ℓ}
    {g g' : GhostState Bytes} {c : Bytes} {rc : BitVec 256} {t idx : ℕ} {m : Plain ctx.ℓ}
    (h : (InstSch ctx d).receive g c rc = some (g', t, idx, m)) : g'.party = g.party := by
  dsimp only [InstSch, sessionSchemeFixedSpk, CryptoGames.LibsignalSession.Params.receive] at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      all_goals exact (congrArg (fun x => x.1.party) (Option.some.inj h)).symm

private def GameWirePartyInv {ℓ : ℕ} (gs : GsState ℓ) : Prop :=
  (∀ rec_ ∈ gs.trans, rec_.ct.length ≤ 32 * (ℓ / 32) + 450 ∧
    (rec_.ct ≠ [] → (∀ rest, rec_.ct ≠ wireWhisper :: rest) ∧
      (∀ rest, rec_.ct ≠ wirePrekey :: rest))) ∧
  (∀ p : Party, (gs.st p).party = p)

private def DrvWirePartyInv {S : Setup} {ℓ : ℕ} (σ : BHE2EDrvState S ℓ) : Prop :=
  ∀ d ∈ σ.insts, ∀ gs ∈ d.gs, GameWirePartyInv gs

variable {ctx : HopBCtx}

private theorem sm_send_step_support (d : BHModelInst ctx.S ctx.ℓ)
    {gs gs' : GsState ctx.ℓ} (p : Party) {optCt : Option Bytes}
    (hout :
      (∃ m r, (optCt, gs') ∈ support
        ((transmitR (InstSch ctx d) (2 + 1) ctx.qep (InstCfg ctx) (p, m, r)).run gs)) ∨
      (∃ m0 m1 r, (optCt, gs') ∈ support
        ((challR (InstSch ctx d) (2 + 1) ctx.qep (InstCfg ctx) (p, m0, m1, r)).run gs))) :
    (optCt = none ∧ gs' = gs) ∨
    ∃ (s1 : GsState ctx.ℓ) (bad : Bool)
      (msg : Plain ctx.ℓ) (coins : BitVec 512) (isChall : Bool) (pos : Pos),
      gs.epMgmt (2 + 1) ctx.qep p bad = some s1 ∧
      let res := (InstSch ctx d).send (s1.st p) msg coins
      optCt = some res.2 ∧ gs' = s1.record (2 + 1) p res.1 ⟨pos, msg, res.2⟩ isChall := by
  have hPure : (optCt, gs') ∈ support (pure (none, gs) : ProbComp _) → optCt = none ∧ gs' = gs := by
    simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq]
    exact id
  rcases hout with ⟨m, r, htr⟩ | ⟨m0, m1, r, hch⟩
  · unfold transmitR transmitImpl SMSchemeR.sendPart at htr
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at htr
    split_ifs at htr
    · exact Or.inl (hPure (by simpa [StateT.run_pure] using htr))
    · simp only [StateT.run_bind, StateT.run_get, pure_bind] at htr
      split_ifs at htr
      · exact Or.inl (hPure (by simpa [StateT.run_pure] using htr))
      · simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind,
          mem_support_bind_iff] at htr
        rcases htr with ⟨⟨coins, bad⟩, -, hcont⟩
        cases hep : gs.epMgmt (2 + 1) ctx.qep p bad with
        | none => exact Or.inl (hPure (by simpa [hep, StateT.run_pure] using hcont))
        | some s1 =>
          simp only [hep, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
            support_pure, Set.mem_singleton_iff] at hcont
          exact Or.inr ⟨s1, bad, m, coins, false, _, hep, Prod.mk.inj hcont⟩
  · unfold challR challImpl SMSchemeR.sendPart at hch
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hch
    split at hch
    · exact Or.inl (hPure (by simpa [StateT.run_pure] using hch))
    · simp only [StateT.run_bind, StateT.run_get, pure_bind] at hch
      split at hch
      · exact Or.inl (hPure (by simpa [StateT.run_pure] using hch))
      · simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind,
          mem_support_bind_iff] at hch
        rcases hch with ⟨⟨coins, bad⟩, -, hcont⟩
        cases hep : gs.epMgmt (2 + 1) ctx.qep p bad with
        | none => exact Or.inl (hPure (by simpa [hep, StateT.run_pure] using hcont))
        | some s1 =>
          simp only [hep] at hcont
          split at hcont
          · exact Or.inl (hPure (by simpa [StateT.run_pure] using hcont))
          · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
              support_pure, Set.mem_singleton_iff] at hcont
            exact Or.inr ⟨s1, bad, ((InstCfg ctx).base.challMsg (s1.epoch p)).getD
              (if gs.b = true then m1 else m0), coins, true, _, hep, Prod.mk.inj hcont⟩

private theorem gameWirePartyInv_oracleImplR (d : BHModelInst ctx.S ctx.ℓ)
    {gs : GsState ctx.ℓ} (h : GameWirePartyInv gs)
    (q : SmDom ctx.ℓ) {out : SmRange ctx.ℓ q × GsState ctx.ℓ}
    (hout : out ∈ support ((oracleImplR (InstSch ctx d) (2 + 1) ctx.qep (InstCfg ctx) q).run gs)) :
    GameWirePartyInv out.2 := by
  have hUpdPty : ∀ (s : GsState ctx.ℓ) (p : Party) (st' : GhostState Bytes),
      (∀ qP, (s.st qP).party = qP) → st'.party = (s.st p).party →
      ∀ qP, (Function.update s.st p st' qP).party = qP := fun s p st' hs hp qP => by
    by_cases hqp : qP = p
    · rw [hqp, Function.update_self]
      exact hp.trans (hs p)
    · rw [Function.update_of_ne hqp]
      exact hs qP
  have hAcc : ∀ (p : Party) (st' : GhostState Bytes) (pos : Pos),
      st'.party = (gs.st p).party → GameWirePartyInv (gs.accept p st' pos) := fun p st' pos hp =>
    ⟨fun r_ hr => h.1 r_ (List.mem_of_mem_filter hr), hUpdPty gs p st' h.2 hp⟩
  have hPureEq : ∀ {α : Type} {a : α} {s' : GsState ctx.ℓ} {x : α × GsState ctx.ℓ},
      x ∈ support (pure (a, s') : ProbComp _) → GameWirePartyInv s' → GameWirePartyInv x.2 :=
    fun {α a s' x} hx hs' => (congrArg Prod.snd (by simpa [support_pure] using hx : x = (a, s'))) ▸ hs'
  have hSetPure : ∀ {α : Type} {a : α} {s' : GsState ctx.ℓ} {x : α × GsState ctx.ℓ},
      x ∈ support ((set s' >>= fun _ => pure a : StateT _ ProbComp α).run gs) →
      GameWirePartyInv s' → GameWirePartyInv x.2 := fun hx hs' =>
    hPureEq (by simpa [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind] using hx) hs'
  have hSend : ∀ {p : Party} {optCt : Option Bytes} {gs' : GsState ctx.ℓ},
      ((∃ m r, (optCt, gs') ∈ support
          ((transmitR (InstSch ctx d) (2 + 1) ctx.qep (InstCfg ctx) (p, m, r)).run gs)) ∨
       (∃ m0 m1 r, (optCt, gs') ∈ support
          ((challR (InstSch ctx d) (2 + 1) ctx.qep (InstCfg ctx) (p, m0, m1, r)).run gs))) →
      GameWirePartyInv gs' := fun {p} _ _ hsc => by
    rcases sm_send_step_support d p hsc with
      ⟨_, rfl⟩ | ⟨s1, bad, msg, coins, isChall, pos, hep, _, rfl⟩
    · exact h
    · have hs1 : GameWirePartyInv s1 := by
        unfold GameState.epMgmt at hep
        split_ifs at hep
        all_goals exact Option.some.inj hep ▸ h
      have hp := fixedSpk_send_wire_props d (s1.st p) msg coins
      exact ⟨fun rec_ hr => (List.mem_cons.mp hr).elim (fun he => he ▸ ⟨hp.2.1, hp.2.2⟩) (hs1.1 rec_),
        hUpdPty s1 p _ hs1.2 hp.1⟩
  rcases q with (((⟨p, m, r⟩ | ⟨p, m0, m1, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p
  · exact hSend (Or.inl ⟨m, r, hout⟩)
  · exact hSend (Or.inr ⟨m0, m1, r, hout⟩)
  · change out ∈ support ((deliverR (InstSch ctx d) (InstCfg ctx) (p, c)).run gs) at hout
    unfold deliverR at hout
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hout
    split_ifs at hout
    · exact hPureEq (by simpa [StateT.run_pure] using hout) h
    · cases htr : gs.inTransit p.other c with
      | none => exact hPureEq (by simpa [htr, StateT.run_pure] using hout) h
      | some rec_ =>
        simp only [htr, StateT.run_bind, StateT.run_monadLift, monadLift_self,
          bind_assoc, pure_bind, mem_support_bind_iff] at hout
        rcases hout with ⟨rc, -, hcont⟩
        rcases hrc : (InstSch ctx d).receive (gs.st p) c rc with _ | ⟨st', t', i', m'⟩
        · simp only [hrc] at hcont
          split_ifs at hcont
          · exact hSetPure hcont h
          · exact hPureEq (by simpa [StateT.run_pure] using hcont) h
        · simp only [hrc] at hcont
          have hA := hAcc p st' rec_.pos (fixedSpk_receive_party hrc)
          split_ifs at hcont
          all_goals exact hSetPure hcont hA
  · change out ∈ support ((injectR (InstSch ctx d) (2 + 1) ctx.qep (InstCfg ctx) (p, c)).run gs) at hout
    rw [injectR_run] at hout
    split_ifs at hout
    · exact hPureEq hout h
    · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hout
      rcases hout with ⟨rc, -, rfl⟩
      unfold injectPost
      rcases hrc : (InstSch ctx d).receive (gs.st p) c rc with _ | ⟨st', t', i', m'⟩
      · exact h
      · dsimp only
        split_ifs
        all_goals first | exact h | exact hAcc p st' _ (fixedSpk_receive_party hrc)
  · change out ∈ support ((corrR (InstCfg ctx) p).run gs) at hout
    unfold corrR at hout
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hout
    split_ifs at hout
    · exact hPureEq (by simpa [StateT.run_pure] using hout) h
    · exact hSetPure hout h

/-! ### Pure SM inner-query rewriting and unified `logDrvImpl_sm_eq` -/

private def bhSmInnerQuery? {S : Setup} {ℓ : ℕ} (d : BHModelInst S ℓ) (bobAcc : Bool) :
    SmDom ℓ → Option (SmDom ℓ)
  | .inl (.inl (.inr (.A, c))) =>
    if (bhDecodePreKeyMsgE c).isSome then none else some (.inl (.inl (.inr (.A, c))))
  | .inl (.inr (.A, c)) =>
    if (bhDecodePreKeyMsgE c).isSome then none else some (.inl (.inr (.A, c)))
  | .inl (.inl (.inr (.B, c))) =>
    if !bobAcc then
      match bhDecodePreKeyMsgE c with
      | some m =>
        if c == wirePrekey :: (bhExpectedPreKeyMsg (bhInitRegId d.sid) d.hdr m.inner).bytes then
          some (.inl (.inl (.inr (.B, m.inner))))
        else none
      | none => none
    else
      match bhDecodePreKeyMsgE c with
      | some m =>
        if bhHdrOfPreKeyMsg m == d.hdr then some (.inl (.inl (.inr (.B, m.inner)))) else none
      | none => some (.inl (.inl (.inr (.B, c))))
  | .inl (.inr (.B, c)) =>
    if !bobAcc then none
    else
      match bhDecodePreKeyMsgE c with
      | some m =>
        if bhHdrOfPreKeyMsg m == d.hdr && shortCiphertext c &&
            decide (m.inner.length + 2048 < 2 ^ 32) then
          some (.inl (.inr (.B, m.inner)))
        else none
      | none => some (.inl (.inr (.B, c)))
  | q => some q

private theorem bhSmInnerQuery?_of_not_bob {S : Setup} {ℓ : ℕ} {d : BHModelInst S ℓ}
    {bobAcc : Bool} {sq q' : SmDom ℓ}
    (h : bhSmInnerQuery? d bobAcc sq = some q') (hNB : bhIsBobRecvSMQuery sq = false) :
    q' = sq := by
  rcases sq with (((_ | _) | ⟨_ | _, _⟩) | ⟨_ | _, _⟩) | _
  all_goals try exact (Option.some.inj h).symm
  all_goals cases hNB
  all_goals dsimp only [bhSmInnerQuery?] at h
  all_goals split_ifs at h
  all_goals exact (Option.some.inj h).symm

private theorem bhSmInnerQuery?_bob_dl {S : Setup} {ℓ : ℕ} {d : BHModelInst S ℓ}
    {bobAcc : Bool} {c : Bytes} {q' : SmDom ℓ}
    (h : bhSmInnerQuery? d bobAcc (.inl (.inl (.inr (.B, c)))) = some q') :
    ∃ c', q' = .inl (.inl (.inr (.B, c'))) ∧
      ((bhDecodePreKeyMsgE c = none ∧ bobAcc = true ∧ c' = c) ∨
       (∃ m, bhDecodePreKeyMsgE c = some m ∧ c' = m.inner)) := by
  dsimp only [bhSmInnerQuery?] at h
  cases hdc : bhDecodePreKeyMsgE c with
  | none =>
    cases bobAcc with
    | false => simp [hdc] at h
    | true => exact ⟨c, (Option.some.inj (by simpa [hdc] using h)).symm, Or.inl ⟨rfl, rfl, rfl⟩⟩
  | some m =>
    simp only [hdc] at h
    split_ifs at h
    all_goals exact ⟨m.inner, (Option.some.inj h).symm, Or.inr ⟨m, rfl, rfl⟩⟩

private def smStepRunInst (ctx : HopBCtx) (σ : DrvState ctx) (log : LogList) (i : ℕ)
    (d : BHModelInst ctx.S ctx.ℓ) (im : ModelDriverInstanceMeta ctx.S) (gs : GsState ctx.ℓ)
    (sq q' : SmDom ctx.ℓ) : ProbComp (SmRange ctx.ℓ sq × LogDrvState ctx.S ctx.ℓ) :=
  (fun x => (bhUnpackSmResp sq (bhPackSmResp q' x.1.1),
    ({ σ with
      insts := σ.insts.set i { d with gs := some x.1.2 }
      instMeta := σ.instMeta.set i
        (if !im.bobAccepted && bhIsBobAcceptSMResp q' x.1.1 then
          { im with bobAccepted := true, ikACorrAtAccept := bhE2EInstIkACorr σ d }
         else im) }, log ++ x.2))) <$>
    WriterT.run ((oracleImplRM (smSchemeCoinLogged (InstSch ctx d)) (2 + 1) ctx.qep (InstCfg ctx) q').run gs)

private theorem logDrvImpl_sm_eq (σ : DrvState ctx) (log : LogList) (i : ℕ) (sq : SmDom ctx.ℓ) :
    (logDrvImpl ctx (.inr (.inr ⟨i, sq⟩))).run (σ, log) =
      if !bhE2EDrvInstClean σ i then pure (bhModelSmDefault sq, (σ, log))
      else match σ.insts[i]?, σ.instMeta[i]? with
        | some d, some im =>
          if !im.bobAccepted && bhIsBobRecvSMQuery sq && bhE2EInstIkACorr σ d then
            let im' := { im with bobAccepted := true, ikACorrAtAccept := true }
            pure (bhModelSmDefault sq, ({ σ with instMeta := σ.instMeta.set i im' }, log))
          else match d.gs with
            | none => pure (bhModelSmDefault sq, (σ, log))
            | some gs =>
              match bhSmInnerQuery? d im.bobAccepted sq with
              | none => pure (bhModelSmDefault sq, (σ, log))
              | some q' => smStepRunInst ctx σ log i d im gs sq q'
        | _, _ => pure (bhModelSmDefault sq, (σ, log)) := by
  have hDflt : ∀ σ' : DrvState ctx,
      (fun x => (bhUnpackSmResp sq x.1.1, (x.1.2, log ++ x.2))) <$>
        WriterT.run (pure ((none, none, none), σ') : CoinLogM _) =
      pure (bhModelSmDefault sq, (σ', log)) := fun _ => by
    have hNone : bhUnpackSmResp sq (none, none, none) = bhModelSmDefault sq := by
      rcases sq with (((_ | _) | _) | _) | _
      all_goals rfl
    simp [hNone, List.empty_eq]
  rw [logDrvImpl_sm]
  unfold bhE2EStepLocalSmCoinLogged
  cases bhE2EDrvInstClean σ i with
  | false => exact hDflt σ
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rcases σ.insts[i]? with _ | d
    · exact hDflt σ
    · rcases σ.instMeta[i]? with _ | im
      · exact hDflt σ
      · cases hcorr : (!im.bobAccepted && bhIsBobRecvSMQuery sq && bhE2EInstIkACorr σ d) with
        | true => simpa only [hcorr, ↓reduceIte] using hDflt _
        | false =>
          simp only [hcorr, Bool.false_eq_true, ↓reduceIte]
          rcases d.gs with _ | gs
          · exact hDflt σ
          · have hStd : ∀ q', (fun x => (bhUnpackSmResp sq x.1.1, (x.1.2, log ++ x.2))) <$>
                WriterT.run ((oracleImplRM (smSchemeCoinLogged (InstSch ctx d)) (2 + 1) ctx.qep
                    (InstCfg ctx) q').run gs >>= fun __x =>
                  pure (bhPackSmResp q' __x.1,
                    { σ with
                      insts := σ.insts.set i { d with gs := some __x.2 }
                      instMeta := σ.instMeta.set i
                        (if !im.bobAccepted && bhIsBobAcceptSMResp q' __x.1 then
                          { im with bobAccepted := true, ikACorrAtAccept := bhE2EInstIkACorr σ d }
                        else im) })) =
                smStepRunInst ctx σ log i d im gs sq q' := fun q' => by
              simp only [smStepRunInst, WriterT.run_bind, WriterT.run_pure,
                map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind,
                List.empty_eq, List.append_nil]
            rcases sq with (((_ | _) | ⟨_ | _, c⟩) | ⟨_ | _, c⟩) | _
            all_goals try exact hStd _
            · dsimp only [bhSmInnerQuery?]
              split_ifs
              all_goals first | exact hDflt σ | exact hStd _
            · dsimp only [bhSmInnerQuery?]
              cases hba : im.bobAccepted
              all_goals
                have hStd' : ∀ q', _ := fun q' => by simpa only [hba] using hStd q'
                try simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                try simp only [Bool.not_false, ↓reduceIte]
                cases bhDecodePreKeyMsgE c
                all_goals
                  dsimp only
                  try split_ifs
                  all_goals first | exact hDflt σ | exact hStd' _
            · dsimp only [bhSmInnerQuery?]
              split_ifs
              all_goals first | exact hDflt σ | exact hStd _
            · dsimp only [bhSmInnerQuery?]
              cases hba : im.bobAccepted with
              | false => exact hDflt σ
              | true =>
                have hStd' : ∀ q', _ := fun q' => by simpa only [hba] using hStd q'
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                cases bhDecodePreKeyMsgE c
                all_goals
                  dsimp only
                  try split_ifs
                  all_goals first | exact hDflt σ | exact hStd' _

private theorem logDrvImpl_sm_support_cases {σ σ₁ : DrvState ctx} {log log₁ : LogList}
    {i : ℕ} {sq : SmDom ctx.ℓ} {r : SmRange ctx.ℓ sq}
    (hm : (r, (σ₁, log₁)) ∈ support ((logDrvImpl ctx (.inr (.inr ⟨i, sq⟩))).run (σ, log))) :
    (r = bhModelSmDefault sq ∧ σ₁ = σ) ∨
    (∃ d im, σ.insts[i]? = some d ∧ σ.instMeta[i]? = some im ∧
      (!im.bobAccepted && bhIsBobRecvSMQuery sq && bhE2EInstIkACorr σ d) = true ∧
      r = bhModelSmDefault sq ∧
      σ₁ = { σ with
        instMeta := σ.instMeta.set i ({ im with bobAccepted := true, ikACorrAtAccept := true }) }) ∨
    (∃ d im gs q' r' gs',
      σ.insts[i]? = some d ∧ σ.instMeta[i]? = some im ∧ d.gs = some gs ∧
      bhSmInnerQuery? d im.bobAccepted sq = some q' ∧
      (r', gs') ∈ support ((oracleImplR (InstSch ctx d) (2 + 1) ctx.qep (InstCfg ctx) q').run gs) ∧
      r = bhUnpackSmResp sq (bhPackSmResp q' r') ∧
      σ₁ = { σ with
        insts := σ.insts.set i { d with gs := some gs' }
        instMeta := σ.instMeta.set i
          (if !im.bobAccepted && bhIsBobAcceptSMResp q' r' then
            { im with bobAccepted := true, ikACorrAtAccept := bhE2EInstIkACorr σ d }
           else im) }) := by
  have hPure : ∀ {σ' : DrvState ctx},
      (r, (σ₁, log₁)) ∈ support (pure (bhModelSmDefault sq, (σ', log)) : ProbComp _) →
      r = bhModelSmDefault sq ∧ σ₁ = σ' := fun hp => by
    simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hp
    exact ⟨hp.1, hp.2.1⟩
  rw [logDrvImpl_sm_eq] at hm
  split_ifs at hm with hcl
  · exact Or.inl (hPure hm)
  · cases hd : σ.insts[i]? with
    | none => exact Or.inl (hPure (by simpa [hd] using hm))
    | some d =>
      cases him : σ.instMeta[i]? with
      | none => exact Or.inl (hPure (by simpa [hd, him] using hm))
      | some im =>
        simp only [hd, him] at hm
        split_ifs at hm with hcorr
        · obtain ⟨hr, hσ⟩ := hPure hm
          exact Or.inr (Or.inl ⟨d, im, rfl, rfl, hcorr, hr, hσ⟩)
        · cases hgs : d.gs with
          | none => exact Or.inl (hPure (by simpa [hgs] using hm))
          | some gs =>
            simp only [hgs] at hm
            cases hq' : bhSmInnerQuery? d im.bobAccepted sq with
            | none => exact Or.inl (hPure (by simpa [hq'] using hm))
            | some q' =>
              simp only [hq', smStepRunInst, mem_support_map_hopB] at hm
              rcases hm with ⟨⟨⟨r', gs'⟩, wLog⟩, hor, hEq⟩
              have hForg := congrArg (fun m => m.run gs)
                (forgetCoinS1_oracleImplRM_smSchemeCoinLogged (InstSch ctx d) (2 + 1) ctx.qep (InstCfg ctx) q')
              have hor' : (r', gs') ∈ support
                  ((oracleImplR (InstSch ctx d) (2 + 1) ctx.qep (InstCfg ctx) q').run gs) :=
                hForg ▸ mem_support_map_hopB.mpr ⟨((r', gs'), wLog), hor, rfl⟩
              simp only [Prod.mk.injEq] at hEq
              exact Or.inr (Or.inr ⟨d, im, gs, q', r', gs', rfl, rfl, hgs, hq', hor',
                hEq.1.symm, hEq.2.1.symm⟩)

private theorem logDrvImpl_sm_unclean {σ : DrvState ctx} {log : LogList}
    {idx : ℕ} (hUnclean : bhE2EDrvInstClean σ idx = false) (sq : SmDom ctx.ℓ) :
    (logDrvImpl ctx (.inr (.inr ⟨idx, sq⟩))).run (σ, log) =
      pure (bhModelSmDefault sq, (σ, log)) := by
  rw [logDrvImpl_sm_eq]
  simp [hUnclean]

private theorem logDrvImpl_sm_none {σ : DrvState ctx} (log : LogList)
    {i : ℕ} (hNone : σ.insts[i]? = none) (sq : SmDom ctx.ℓ) :
    (logDrvImpl ctx (.inr (.inr ⟨i, sq⟩))).run (σ, log) = pure (bhModelSmDefault sq, (σ, log)) := by
  rw [logDrvImpl_sm_eq]
  cases bhE2EDrvInstClean σ i with
  | false => simp
  | true => simp [hNone]

/-! ### `injectRM` and `deliverRM` wire-invariance lemmas under `DrvWirePartyInv` -/

private theorem injectRM_smSchemeCoinLogged_run {Key St Msg C : Type}
    [DecidableEq Msg] [DecidableEq C]
    (sch : CryptoGames.SMSchemeR Key St Msg (BitVec 512) (BitVec 256) C)
    (Δ qep : ℕ) (cfg : CryptoGames.SM.ConfigR St Msg C)
    (gs : GameState St Msg C) (p : Party) (c : C) :
    WriterT.run ((injectRM (smSchemeCoinLogged sch) Δ qep cfg (p, c)).run gs) =
      (fun x => (x, ([] : List (BitVec 512)))) <$> (injectR sch Δ qep cfg (p, c)).run gs := by
  unfold injectRM injectR
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases (gs.win || (gs.inTransit p.other c).isSome || !(gs.safeInj Δ) || !(cfg.injOK c)) with
  | true => simp [StateT.run_pure, WriterT.run_pure, List.empty_eq]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift,
      StateT.run_monadLift, monadLift_self, WriterT.run_bind, run_liftM_prob_hopB,
      map_bind, bind_map_left, bind_assoc, pure_bind]
    refine bind_congr fun rc => ?_
    simp only [smSchemeCoinLogged, WriterT.run_pure, pure_bind, List.empty_eq]
    rcases sch.receive (gs.st p) c rc with _ | ⟨st', t', i', m'⟩
    · simp [StateT.run_pure, WriterT.run_pure, List.empty_eq]
    · dsimp only
      split_ifs
      all_goals simp [WriterT.run_pure, List.empty_eq]

private theorem wrapWhisperWire_cons (ℓ : ℕ) (b0 : BitVec 8) (bs : Bytes) :
    ∃ r, E2EPureOp.eval ℓ .wrapWhisperWire (b0 :: bs) = wireWhisper :: r := by
  dsimp only [E2EPureOp.eval]
  simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨m, hm⟩ : ∃ m, 32 * (2 * (ℓ / 32) + 26) = m + 1 := ⟨32 * (2 * (ℓ / 32) + 26) - 1, by omega⟩
  rw [hm, List.take_succ_cons]
  exact ⟨_, rfl⟩

private theorem inTransit_eq_none_of_not_mem {ℓ : ℕ} {gs : GsState ℓ}
    (p : Party) (c : Bytes) (h : ∀ rec_ ∈ gs.trans, rec_.ct ≠ c) :
    gs.inTransit p c = none := by
  unfold GameState.inTransit
  cases hf : gs.trans.find? (fun x => x.pos.sender == p && decide (x.ct = c)) with
  | none => rfl
  | some rec_ =>
    have hp := List.find?_some hf
    exact absurd (of_decide_eq_true (Bool.and_eq_true_iff.mp hp).2)
      (h rec_ (List.mem_of_find?_eq_some hf))

private theorem list_set_self_of_getElem? {α : Type} {l : List α} {i : ℕ} {a : α}
    (h : l[i]? = some a) : l.set i a = l := by
  refine List.ext_getElem? fun j => ?_
  by_cases hji : j = i
  · exact hji ▸ (List.getElem?_set_self (List.getElem?_eq_some_iff.mp h).1).trans h.symm
  · exact List.getElem?_set_ne (Ne.symm hji)

private theorem list_set_inst_gs_self {S : Setup} {ℓ : ℕ} {σ : BHE2EDrvState S ℓ} {i : ℕ}
    {d : BHModelInst S ℓ} {gs : GsState ℓ}
    (hd : σ.insts[i]? = some d) (hgs : d.gs = some gs) :
    σ.insts.set i { d with gs := some gs } = σ.insts := by
  have hd' : { d with gs := some gs } = d := by
    cases d
    cases hgs
    rfl
  rw [hd', list_set_self_of_getElem? hd]

private theorem logDrvImpl_ij_wireWhisper_irrel {σ : DrvState ctx}
    (hWire : DrvWirePartyInv σ) (log : LogList) (i : ℕ) (p : Party) (r₁ r₂ : Bytes) :
    (logDrvImpl ctx (.inr (.inr ⟨i, .inl (.inr (p, wireWhisper :: r₁))⟩))).run (σ, log) =
    (logDrvImpl ctx (.inr (.inr ⟨i, .inl (.inr (p, wireWhisper :: r₂))⟩))).run (σ, log) := by
  rw [logDrvImpl_sm_eq, logDrvImpl_sm_eq]
  have hBobEq : bhIsBobRecvSMQuery (ℓ := ctx.ℓ) (PQC := BitVec 512) (.inl (.inr (p, wireWhisper :: r₁))) =
      bhIsBobRecvSMQuery (ℓ := ctx.ℓ) (PQC := BitVec 512) (.inl (.inr (p, wireWhisper :: r₂))) := by
    cases p
    all_goals rfl
  simp only [hBobEq]
  split_ifs
  · rfl
  · rcases hd : σ.insts[i]? with _ | d
    · rfl
    · rcases σ.instMeta[i]? with _ | im
      · rfl
      · dsimp only
        split_ifs
        · rfl
        · rcases hgs : d.gs with _ | gs
          · rfl
          · have hRunEq :
                smStepRunInst ctx σ log i d im gs
                  (.inl (.inr (p, wireWhisper :: r₁))) (.inl (.inr (p, wireWhisper :: r₁))) =
                smStepRunInst ctx σ log i d im gs
                  (.inl (.inr (p, wireWhisper :: r₂))) (.inl (.inr (p, wireWhisper :: r₂))) := by
              unfold smStepRunInst
              have hAccEq : bhIsBobAcceptSMResp (St := GhostState Bytes) (PQC := BitVec 512) (ℓ := ctx.ℓ)
                  (.inl (.inr (p, wireWhisper :: r₁))) =
                bhIsBobAcceptSMResp (St := GhostState Bytes) (PQC := BitVec 512) (ℓ := ctx.ℓ)
                  (.inl (.inr (p, wireWhisper :: r₂))) := funext fun x => by
                cases p with
                | A => rfl
                | B =>
                  rcases x with _ | (_ | ⟨_, _, _⟩)
                  all_goals rfl
              simp only [bhUnpackSmResp, bhPackSmResp, hAccEq]
              congr 1
              dsimp only [oracleImplRM, QueryImpl.add_apply]
              rw [injectRM_smSchemeCoinLogged_run, injectRM_smSchemeCoinLogged_run]
              refine congrArg (fun m => (fun x => (x, ([] : LogList))) <$> m) ?_
              have hInv := hWire d (List.mem_of_getElem? hd) gs hgs
              have htr : ∀ r, gs.inTransit p.other (wireWhisper :: r) = none := fun r =>
                inTransit_eq_none_of_not_mem p.other _ fun rec_ hm hEq =>
                  ((hInv.1 rec_ hm).2 (hEq ▸ List.cons_ne_nil _ _)).1 r hEq
              have hok : ∀ r, (InstCfg ctx).injOK (wireWhisper :: r) = true := fun r =>
                ratchetKeyOnCurve_wireWhisper_cons _ ctx.decT ctx.encT r
              rw [injectR_run, injectR_run, htr r₁, htr r₂, hok r₁, hok r₂]
              split_ifs
              · rfl
              · refine bind_congr fun rc => ?_
                dsimp only [injectPost, InstSch, sessionSchemeFixedSpk]
                rw [params_receive_wireWhisper_cons, params_receive_wireWhisper_cons]
            cases p with
            | A =>
              simpa only [bhSmInnerQuery?, bhDecodePreKeyMsgE_wireWhisper_cons, Option.isSome,
                Bool.false_eq_true, ↓reduceIte] using hRunEq
            | B =>
              cases im.bobAccepted with
              | false => rfl
              | true =>
                simpa only [bhSmInnerQuery?, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                  bhDecodePreKeyMsgE_wireWhisper_cons] using hRunEq

private theorem logDrvImpl_ij_wrapWhisperWire_eq {σ : DrvState ctx}
    (hWire : DrvWirePartyInv σ) (log : LogList) (i : ℕ) (p : Party) (y : Bytes) :
    (logDrvImpl ctx (.inr (.inr ⟨i, .inl (.inr (p, E2EPureOp.eval ctx.ℓ .wrapWhisperWire y))⟩))).run (σ, log) =
    (logDrvImpl ctx (.inr (.inr ⟨i, .inl (.inr (p, bhShallowWrapWhisper y))⟩))).run (σ, log) := by
  cases y with
  | nil => rfl
  | cons b bs =>
    obtain ⟨r, hr⟩ := wrapWhisperWire_cons ctx.ℓ b bs
    rw [hr]
    exact logDrvImpl_ij_wireWhisper_irrel hWire log i p r (b :: bs)

private def bobDiscardState {S : Setup} {ℓ : ℕ} (σ : BHE2EDrvState S ℓ) (i : ℕ) :
    BHE2EDrvState S ℓ :=
  if !bhE2EDrvInstClean σ i then σ
  else match σ.insts[i]?, σ.instMeta[i]? with
    | some d, some im =>
      if !im.bobAccepted && bhE2EInstIkACorr σ d then
        { σ with instMeta := σ.instMeta.set i { im with bobAccepted := true, ikACorrAtAccept := true } }
      else σ
    | _, _ => σ

private theorem logDrvImpl_ij_bob_discard_evalDistEq {β : Type} {σ : DrvState ctx}
    (log : LogList) (i : ℕ) {c : Bytes} (hc : c = [] ∨ ∃ r, c = wireWhisper :: r)
    (cont : LogDrvState ctx.S ctx.ℓ → ProbComp β) :
    ((logDrvImpl ctx (.inr (.inr ⟨i, .inl (.inr (.B, c))⟩))).run (σ, log) >>= fun x => cont x.2) =ᵈ
      cont (bobDiscardState σ i, log) := by
  rw [logDrvImpl_sm_eq]
  unfold bobDiscardState
  have hDec : bhDecodePreKeyMsgE c = none :=
    hc.elim (fun h => h ▸ rfl) (fun ⟨r, h⟩ => h ▸ bhDecodePreKeyMsgE_wireWhisper_cons r)
  split_ifs
  · simp
  · rcases hd : σ.insts[i]? with _ | d
    · simp
    · rcases him : σ.instMeta[i]? with _ | im
      · simp
      · simp only [bhIsBobRecvSMQuery, Bool.and_true]
        split_ifs
        · simp
        · rcases hgs : d.gs with _ | gs
          · simp
          · cases hba : im.bobAccepted with
            | false => simp [bhSmInnerQuery?]
            | true =>
              simp only [bhSmInnerQuery?, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hDec,
                smStepRunInst, oracleImplRM, QueryImpl.add_apply]
              rw [injectRM_smSchemeCoinLogged_run, injectR_run]
              have hsetD := list_set_inst_gs_self hd hgs
              have hsetM := list_set_self_of_getElem? him
              split_ifs
              · simp [hsetD, hsetM, bhIsBobAcceptSMResp, List.append_nil]
              · simp only [map_bind, map_pure, bind_assoc, pure_bind, List.append_nil]
                have hPost : ∀ rc, injectPost (InstSch ctx d) (2 + 1) ctx.qep (InstCfg ctx) gs .B c rc =
                    (some .rejected, gs) := fun rc => by
                  unfold injectPost
                  rcases hc with rfl | ⟨r, rfl⟩
                  · simp only [InstSch, sessionSchemeFixedSpk, params_receive_nil, Option.map_none]
                  · simp only [InstSch, sessionSchemeFixedSpk, params_receive_wireWhisper_cons, Option.map_none]
                simp only [hPost, bhIsBobAcceptSMResp, Bool.and_false, Bool.false_eq_true,
                  ↓reduceIte, hsetD, hsetM]
                exact EvalDistEq.of_forall_prEvent_eq fun p => by
                  rw [map_bind, OracleComp.prEvent_bind_const]

private theorem logDrvImpl_sm_nonbob_oracle {σ σ₁ : DrvState ctx}
    {log log₁ : LogList} {i : ℕ} {sq : SmDom ctx.ℓ} {r : SmRange ctx.ℓ sq}
    (hNotBob : bhIsBobRecvSMQuery sq = false)
    (hm : (r, (σ₁, log₁)) ∈ support ((logDrvImpl ctx (.inr (.inr ⟨i, sq⟩))).run (σ, log))) :
    r = bhModelSmDefault sq ∨
      ∃ d gs gs', σ.insts[i]? = some d ∧ d.gs = some gs ∧
        (r, gs') ∈ support ((oracleImplR (InstSch ctx d) (2 + 1) ctx.qep (InstCfg ctx) sq).run gs) := by
  rcases logDrvImpl_sm_support_cases hm with
    ⟨hr, _⟩ | ⟨_, _, _, _, hcorr, _, _⟩ | ⟨d, _, gs, q', r', gs', hd, _, hgs, hq', hor, hr, _⟩
  · exact Or.inl hr
  · simp [hNotBob] at hcorr
  · have hqEq := bhSmInnerQuery?_of_not_bob hq' hNotBob
    subst hqEq
    have hUnp : bhUnpackSmResp q' (bhPackSmResp q' r') = r' := by
      rcases q' with (((_ | _) | _) | _) | _
      all_goals rfl
    rw [hUnp] at hr
    exact Or.inr ⟨d, gs, gs', hd, hgs, hr ▸ hor⟩

private theorem logDrvImpl_alice_recv_not_accepted {σ σ₁ : DrvState ctx}
    {log log₁ : LogList} {i : ℕ} {sq : SmDom ctx.ℓ}
    (hSq : sq = .inl (.inl (.inr (.A, []))) ∨ ∃ r, sq = .inl (.inr (.A, wireWhisper :: r)))
    (hRange : SmRange ctx.ℓ sq = Option (RecvResult (Plain ctx.ℓ)))
    {optRr : Option (RecvResult (Plain ctx.ℓ))}
    (hm : (cast hRange.symm optRr, (σ₁, log₁)) ∈ support ((logDrvImpl ctx (.inr (.inr ⟨i, sq⟩))).run (σ, log))) :
    ∀ t k m, optRr ≠ some (.accepted t k m) := by
  have hNoAcc : ∀ v : Option (RecvResult (Plain ctx.ℓ)),
      v = none ∨ v = some .rejected → ∀ t k m, v ≠ some (.accepted t k m) := by
    rintro _ (rfl | rfl) _ _ _ h
    all_goals cases h
  have hPureNA : ∀ {s s' : GsState ctx.ℓ} {v : Option (RecvResult (Plain ctx.ℓ))},
      v = none ∨ v = some .rejected →
      (optRr, s') ∈ support (pure (v, s) : ProbComp _) → ∀ t k m, optRr ≠ some (.accepted t k m) :=
    fun hv hp => (Prod.mk.inj (by simpa [support_pure] using hp)).1 ▸ hNoAcc _ hv
  rcases hSq with rfl | ⟨r, rfl⟩
  · rcases logDrvImpl_sm_nonbob_oracle rfl hm with rfl | ⟨d, gs, gs', _, _, hdel⟩
    · exact hNoAcc none (Or.inl rfl)
    · unfold oracleImplR deliverR at hdel
      simp only [QueryImpl.add_apply, StateT.run_bind, StateT.run_get, pure_bind] at hdel
      split_ifs at hdel
      · exact hPureNA (Or.inl rfl) (by simpa [StateT.run_pure] using hdel)
      · dsimp only [Party.other] at hdel
        cases htr : gs.inTransit .B [] with
        | none => exact hPureNA (Or.inl rfl) (by simpa [htr, StateT.run_pure] using hdel)
        | some rec_ =>
          simp only [htr, StateT.run_bind, StateT.run_monadLift, monadLift_self, bind_assoc,
            pure_bind, mem_support_bind_iff] at hdel
          rcases hdel with ⟨rc, -, hcont⟩
          simp only [InstSch, sessionSchemeFixedSpk, params_receive_nil, Option.map_none] at hcont
          split_ifs at hcont
          all_goals exact hPureNA (Or.inr rfl) (by simpa using hcont)
  · rcases logDrvImpl_sm_nonbob_oracle rfl hm with rfl | ⟨d, gs, gs', _, _, hinj⟩
    · exact hNoAcc none (Or.inl rfl)
    · dsimp only [oracleImplR, QueryImpl.add_apply] at hinj
      rw [injectR_run] at hinj
      split_ifs at hinj
      · exact hPureNA (Or.inl rfl) hinj
      · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hinj
        rcases hinj with ⟨rc, -, hEq3⟩
        have hr : optRr = (injectPost (InstSch ctx d) (2 + 1) ctx.qep (InstCfg ctx) gs .A
            (wireWhisper :: r) rc).1 := (Prod.mk.inj hEq3).1
        simp only [injectPost, InstSch, sessionSchemeFixedSpk, params_receive_wireWhisper_cons] at hr
        exact hNoAcc optRr (Or.inr hr)

end DriverInvariants

/-! ## 4. Coupled state invariant (`HopBInv`), driver step lemmas, and per-arm coupling -/

section HopBCoupling

private structure InstSlotSync (ctx : HopBCtx) (w : WkgState ctx.S) (sL : CliAdapterState ctx.S)
    (sR : RState ctx) (σ : BHE2EDrvState ctx.S ctx.ℓ) (i : ℕ) (im : WkgInstMeta)
    (instL : BHAdapterInstMeta ctx.S) (d : BHModelInst ctx.S ctx.ℓ)
    (drvIm : ModelDriverInstanceMeta ctx.S) : Prop where
  w_eq : w.insts i = some im
  sL_eq : sL.1 i = some instL
  sR_eq : sR.1 i = some (wkgMetaToR (ℓ := ctx.ℓ) im)
  sRo_eq : sR.2.2.2.2.2.2 i = some (wkgMetaToOrig (ℓ := ctx.ℓ) im)
  inst_eq : σ.insts[i]? = some d
  meta_eq : σ.instMeta[i]? = some drvIm
  hdrL : instL.hdr = im.hdr0
  hdrD : d.hdr = im.hdr0
  regL : bhInitRegId instL.sid = im.origRegIdA
  regD : bhInitRegId d.sid = im.origRegIdA
  hdr1 : im.hdr1 = shiftHdrUp im.hdr0
  ackLF : instL.aliceAcked = false
  ackL : sL.2.1 i = im.aliceAcked
  ackR : sR.2.1 i = im.aliceAcked
  bobL : instL.bobAccepted = im.bobAcc
  bobSync : drvIm.ikACorrAtAccept = false → im.bobAcc = drvIm.bobAccepted

private def InstSyncAt (ctx : HopBCtx) (w : WkgState ctx.S) (sL : CliAdapterState ctx.S)
    (sR : RState ctx) (σ : BHE2EDrvState ctx.S ctx.ℓ) (i : ℕ) : Prop :=
  (w.insts i = none ∧ sL.1 i = none ∧ sR.1 i = none ∧ sR.2.2.2.2.2.2 i = none ∧
    σ.insts[i]? = none ∧ sL.2.1 i = false ∧ sR.2.1 i = false) ∨
  (∃ im instL d drvIm, InstSlotSync ctx w sL sR σ i im instL d drvIm)

private structure HopBInv (ctx : HopBCtx) (usedOn usedStart : ℕ) (w : WkgState ctx.S)
    (sL : CliAdapterState ctx.S) (sR : RState ctx) (σ : BHE2EDrvState ctx.S ctx.ℓ) : Prop where
  mir : MirrorKiInv σ.toModelDriverBase σ.st
  reach : DrvSmReachInv ctx.C ctx.K σ
  wire : DrvWirePartyInv σ
  metaLen : σ.insts.length = σ.instMeta.length
  lens : σ.prins.length ≤ usedOn ∧ σ.bundles.length ≤ usedOn ∧
    σ.opks.length ≤ usedOn ∧ σ.sends.length ≤ usedOn
  instsLen : σ.insts.length ≤ usedStart
  sL_drv : sL.2.2 = σ.toModelDriverBase
  w_prins : w.prins.map (fun (u, pk, _) => (u, pk)) = σ.prins
  w_bundles : w.bundles = σ.bundles
  w_opks : w.opks = σ.opks
  w_sends : w.sends = σ.sends
  sR_prins : sR.2.2.1 = w.prins
  sR_bundles : sR.2.2.2.1 = w.bundles
  sR_opks : sR.2.2.2.2.1 = w.opks
  sR_sends : sR.2.2.2.2.2.1 = w.sends.map (sendEntryToV (ℓ := ctx.ℓ))
  inst_ge : ∀ i ≥ usedStart,
    w.insts i = none ∧ sL.1 i = none ∧ sR.1 i = none ∧ sR.2.2.2.2.2.2 i = none
  inst_sync : ∀ i, InstSyncAt ctx w sL sR σ i

private def sRInit (S : Setup) (ℓ : ℕ) : (cliAdapterKeygenStateTy S ℓ).denote :=
  ((fun _ => none), ((fun _ => false), ([], ([], ([], ([], fun _ => none))))))

variable {ctx : HopBCtx} {b : QueryBudget} {qStart usedOn usedStart : ℕ} {β : Type}
  {w w' : WkgState ctx.S} {sL sL' : CliAdapterState ctx.S} {sR sR' : RState ctx}
  {σ σ' σ₁ : DrvState ctx} {log log₁ : LogList}

private theorem InstSyncAt.of_eq {i : ℕ} (h : InstSyncAt ctx w sL sR σ i)
    (hw : w'.insts i = w.insts i) (hsL1 : sL'.1 i = sL.1 i) (hsL2 : sL'.2.1 i = sL.2.1 i)
    (hsR1 : sR'.1 i = sR.1 i) (hsR2 : sR'.2.1 i = sR.2.1 i)
    (hsRo : sR'.2.2.2.2.2.2 i = sR.2.2.2.2.2.2 i)
    (hI : σ'.insts[i]? = σ.insts[i]?) (hM : σ'.instMeta[i]? = σ.instMeta[i]?) :
    InstSyncAt ctx w' sL' sR' σ' i := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7⟩ | ⟨im, instL, d, drvIm, slot⟩
  · exact Or.inl ⟨hw.trans h1, hsL1.trans h2, hsR1.trans h3, hsRo.trans h4,
      hI.trans h5, hsL2.trans h6, hsR2.trans h7⟩
  · exact Or.inr ⟨im, instL, d, drvIm, { slot with
      w_eq := hw.trans slot.w_eq, sL_eq := hsL1.trans slot.sL_eq
      sR_eq := hsR1.trans slot.sR_eq, sRo_eq := hsRo.trans slot.sRo_eq
      inst_eq := hI.trans slot.inst_eq, meta_eq := hM.trans slot.meta_eq
      ackL := hsL2.trans slot.ackL, ackR := hsR2.trans slot.ackR }⟩

private theorem HopBInv.ofSameBase {usedOn' usedStart' : ℕ}
    (hInv : HopBInv ctx usedOn usedStart w sL sR σ)
    (hBase : σ'.toModelDriverBase = σ.toModelDriverBase)
    (hMir : MirrorKiInv σ'.toModelDriverBase σ'.st)
    (hReach : DrvSmReachInv ctx.C ctx.K σ') (hWire : DrvWirePartyInv σ')
    (hMetaLen : σ'.insts.length = σ'.instMeta.length)
    (hLens : σ'.prins.length ≤ usedOn' ∧ σ'.bundles.length ≤ usedOn' ∧
      σ'.opks.length ≤ usedOn' ∧ σ'.sends.length ≤ usedOn')
    (hInstsLen : σ'.insts.length ≤ usedStart')
    (hGe : ∀ i ≥ usedStart',
      w'.insts i = none ∧ sL'.1 i = none ∧ sR'.1 i = none ∧ sR'.2.2.2.2.2.2 i = none)
    (hSync : ∀ i, InstSyncAt ctx w' sL' sR' σ' i)
    (hwBase : w'.prins = w.prins ∧ w'.bundles = w.bundles ∧ w'.opks = w.opks ∧
      w'.sends = w.sends := by exact ⟨rfl, rfl, rfl, rfl⟩)
    (hsLBase : sL'.2.2 = sL.2.2 := by rfl)
    (hsRBase : sR'.2.2.1 = sR.2.2.1 ∧ sR'.2.2.2.1 = sR.2.2.2.1 ∧
      sR'.2.2.2.2.1 = sR.2.2.2.2.1 ∧ sR'.2.2.2.2.2.1 = sR.2.2.2.2.2.1 := by exact ⟨rfl, rfl, rfl, rfl⟩) :
    HopBInv ctx usedOn' usedStart' w' sL' sR' σ' where
  mir := hMir
  reach := hReach
  wire := hWire
  metaLen := hMetaLen
  lens := hLens
  instsLen := hInstsLen
  sL_drv := by rw [hsLBase, hInv.sL_drv, hBase]
  w_prins := by rw [hwBase.1, hInv.w_prins, hBase]
  w_bundles := by rw [hwBase.2.1, hInv.w_bundles, hBase]
  w_opks := by rw [hwBase.2.2.1, hInv.w_opks, hBase]
  w_sends := by rw [hwBase.2.2.2, hInv.w_sends, hBase]
  sR_prins := by rw [hsRBase.1, hInv.sR_prins, hwBase.1]
  sR_bundles := by rw [hsRBase.2.1, hInv.sR_bundles, hwBase.2.1]
  sR_opks := by rw [hsRBase.2.2.1, hInv.sR_opks, hwBase.2.2.1]
  sR_sends := by rw [hsRBase.2.2.2, hInv.sR_sends, hwBase.2.2.2]
  inst_ge := hGe
  inst_sync := hSync

private theorem HopBInv.ofSmAt (hInv : HopBInv ctx usedOn usedStart w sL sR σ) (i : ℕ)
    (hBase : σ'.toModelDriverBase = σ.toModelDriverBase) (hSt : σ'.st = σ.st)
    (hReach : DrvSmReachInv ctx.C ctx.K σ') (hWire : DrvWirePartyInv σ')
    (hLenI : σ'.insts.length = σ.insts.length) (hLenM : σ'.instMeta.length = σ.instMeta.length)
    (hOut : ∀ j, j ≠ i →
      w'.insts j = w.insts j ∧ sL'.1 j = sL.1 j ∧ sL'.2.1 j = sL.2.1 j ∧
      sR'.1 j = sR.1 j ∧ sR'.2.1 j = sR.2.1 j ∧ sR'.2.2.2.2.2.2 j = sR.2.2.2.2.2.2 j ∧
      σ'.insts[j]? = σ.insts[j]? ∧ σ'.instMeta[j]? = σ.instMeta[j]?)
    (hGeI : i < usedStart ∨
      (w'.insts i = w.insts i ∧ sL'.1 i = sL.1 i ∧ sR'.1 i = sR.1 i ∧
        sR'.2.2.2.2.2.2 i = sR.2.2.2.2.2.2 i))
    (hAtI : InstSyncAt ctx w' sL' sR' σ' i)
    (hwBase : w'.prins = w.prins ∧ w'.bundles = w.bundles ∧ w'.opks = w.opks ∧
      w'.sends = w.sends := by exact ⟨rfl, rfl, rfl, rfl⟩)
    (hsLBase : sL'.2.2 = sL.2.2 := by rfl)
    (hsRBase : sR'.2.2.1 = sR.2.2.1 ∧ sR'.2.2.2.1 = sR.2.2.2.1 ∧
      sR'.2.2.2.2.1 = sR.2.2.2.2.1 ∧ sR'.2.2.2.2.2.1 = sR.2.2.2.2.2.1 := by exact ⟨rfl, rfl, rfl, rfl⟩) :
    HopBInv ctx usedOn usedStart w' sL' sR' σ' :=
  hInv.ofSameBase hBase (hBase ▸ hSt ▸ hInv.mir) hReach hWire
    (hLenI.trans (hInv.metaLen.trans hLenM.symm)) (hBase.symm ▸ hInv.lens) (hLenI.symm ▸ hInv.instsLen)
    (fun j hj => by
      by_cases hji : j = i
      · subst hji
        rcases hGeI with hlt | ⟨h1, h2, h3, h4⟩
        · omega
        · rw [h1, h2, h3, h4]
          exact hInv.inst_ge j hj
      · obtain ⟨h1, h2, _, h3, _, h4, _, _⟩ := hOut j hji
        rw [h1, h2, h3, h4]
        exact hInv.inst_ge j hj)
    (fun j => by
      by_cases hji : j = i
      · exact hji ▸ hAtI
      · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hOut j hji
        exact (hInv.inst_sync j).of_eq h1 h2 h3 h4 h5 h6 h7 h8)
    hwBase hsLBase hsRBase

private theorem HopBInv.ofSameSlots {usedOn' : ℕ}
    (hInv : HopBInv ctx usedOn usedStart w sL sR σ)
    (hMir : MirrorKiInv σ'.toModelDriverBase σ'.st)
    (hReach : DrvSmReachInv ctx.C ctx.K σ') (hWire : DrvWirePartyInv σ')
    (hInsts : σ'.insts = σ.insts) (hMeta : σ'.instMeta = σ.instMeta)
    (hLens : σ'.prins.length ≤ usedOn' ∧ σ'.bundles.length ≤ usedOn' ∧
      σ'.opks.length ≤ usedOn' ∧ σ'.sends.length ≤ usedOn')
    (hsLDrv : sL'.2.2 = σ'.toModelDriverBase)
    (hwPrins : w'.prins.map (fun (u, pk, _) => (u, pk)) = σ'.prins)
    (hwBundles : w'.bundles = σ'.bundles) (hwOpks : w'.opks = σ'.opks) (hwSends : w'.sends = σ'.sends)
    (hsRPrins : sR'.2.2.1 = w'.prins) (hsRBundles : sR'.2.2.2.1 = w'.bundles)
    (hsROpks : sR'.2.2.2.2.1 = w'.opks)
    (hsRSends : sR'.2.2.2.2.2.1 = w'.sends.map (sendEntryToV (ℓ := ctx.ℓ)))
    (hwI : w'.insts = w.insts := by rfl) (hsL1 : sL'.1 = sL.1 := by rfl)
    (hsL2 : sL'.2.1 = sL.2.1 := by rfl) (hsR1 : sR'.1 = sR.1 := by rfl)
    (hsR2 : sR'.2.1 = sR.2.1 := by rfl) (hsRo : sR'.2.2.2.2.2.2 = sR.2.2.2.2.2.2 := by rfl) :
    HopBInv ctx usedOn' usedStart w' sL' sR' σ' where
  mir := hMir
  reach := hReach
  wire := hWire
  metaLen := hInsts.symm ▸ hMeta.symm ▸ hInv.metaLen
  lens := hLens
  instsLen := hInsts.symm ▸ hInv.instsLen
  sL_drv := hsLDrv
  w_prins := hwPrins
  w_bundles := hwBundles
  w_opks := hwOpks
  w_sends := hwSends
  sR_prins := hsRPrins
  sR_bundles := hsRBundles
  sR_opks := hsROpks
  sR_sends := hsRSends
  inst_ge := fun j hj => hwI.symm ▸ hsL1.symm ▸ hsR1.symm ▸ hsRo.symm ▸ hInv.inst_ge j hj
  inst_sync := fun j =>
    (hInv.inst_sync j).of_eq (congrFun hwI j) (congrFun hsL1 j) (congrFun hsL2 j)
      (congrFun hsR1 j) (congrFun hsR2 j) (congrFun hsRo j) (hInsts ▸ rfl) (hMeta ▸ rfl)

private theorem HopBInv.ofKiSameBase {usedOn' : ℕ}
    (hInv : HopBInv ctx usedOn usedStart w sL sR σ)
    (hBase : σ'.toModelDriverBase = σ.toModelDriverBase)
    (hMir : MirrorKiInv σ'.toModelDriverBase σ'.st)
    (hReach : DrvSmReachInv ctx.C ctx.K σ') (hWire : DrvWirePartyInv σ')
    (hInsts : σ'.insts = σ.insts) (hMeta : σ'.instMeta = σ.instMeta)
    (hLens : σ'.prins.length ≤ usedOn' ∧ σ'.bundles.length ≤ usedOn' ∧
      σ'.opks.length ≤ usedOn' ∧ σ'.sends.length ≤ usedOn') :
    HopBInv ctx usedOn' usedStart w sL sR σ' :=
  hInv.ofSameSlots hMir hReach hWire hInsts hMeta hLens
    (hInv.sL_drv.trans hBase.symm)
    (hInv.w_prins.trans (congrArg ModelDriverBase.prins hBase.symm))
    (hInv.w_bundles.trans (congrArg ModelDriverBase.bundles hBase.symm))
    (hInv.w_opks.trans (congrArg ModelDriverBase.opks hBase.symm))
    (hInv.w_sends.trans (congrArg ModelDriverBase.sends hBase.symm))
    hInv.sR_prins hInv.sR_bundles hInv.sR_opks hInv.sR_sends

private theorem HopBInv.slot_of_w_some (hInv : HopBInv ctx usedOn usedStart w sL sR σ)
    {i : ℕ} {im : WkgInstMeta} (hwi : w.insts i = some im) :
    i < usedStart ∧ ∃ instL d drvIm, InstSlotSync ctx w sL sR σ i im instL d drvIm := by
  have hiLt : i < usedStart := by
    by_contra hge
    exact Option.some_ne_none _ (hwi.symm.trans (hInv.inst_ge i (Nat.le_of_not_lt hge)).1)
  rcases hInv.inst_sync i with hN | ⟨im0, instL, d, drvIm, slot⟩
  · exact absurd (hwi.symm.trans hN.1) (Option.some_ne_none _)
  · obtain rfl : im0 = im := Option.some.inj (slot.w_eq.symm.trans hwi)
    exact ⟨hiLt, instL, d, drvIm, slot⟩

private theorem hopBInv_w_lens_le (hInv : HopBInv ctx usedOn usedStart w sL sR σ)
    (hOnLe : usedOn ≤ M_on b) :
    w.prins.length ≤ M_id_on ctx.S b ∧ w.bundles.length ≤ M_spk_on ctx.S b ∧
      w.opks.length ≤ M_opk_on ctx.S b ∧ w.sends.length ≤ M_send_on ctx.S b := by
  have hN := mirrorKiInv_lengths_le hInv.mir
  have hpLen : w.prins.length = σ.prins.length := by rw [← hInv.w_prins, List.length_map]
  exact ⟨hpLen ▸ Nat.le_min.mpr ⟨le_trans hInv.lens.1 hOnLe, hN.1⟩,
    hInv.w_bundles ▸ Nat.le_min.mpr ⟨le_trans hInv.lens.2.1 hOnLe, hN.2.1⟩,
    hInv.w_opks ▸ Nat.le_min.mpr ⟨le_trans hInv.lens.2.2.1 hOnLe, hN.2.2.1⟩,
    hInv.w_sends ▸ Nat.le_min.mpr ⟨le_trans hInv.lens.2.2.2 hOnLe, hN.2.2.2⟩⟩

private theorem bhE2EGuard_implies_promote (hInv : HopBInv ctx usedOn usedStart w sL sR σ)
    {sid : SessionId ctx.S} {hdr : HandshakeHdr} {bnd : PreKeyBundleInput}
    {u : Fin ctx.S.N_id} {j : Fin ctx.S.N_recv}
    (hG : bhE2EGuard σ sid = some (hdr, bnd, (u, j))) :
    ∃ im instL,
      guardPromoteWkg w sid = some im ∧
      (bhShallowStepMirrorGuard (.inr (sL.2.2, sid))).2 = some instL ∧
      im.hdr0 = hdr ∧ im.origRegIdA = bhInitRegId sid ∧
      im.hdr1 = shiftHdrUp hdr ∧ im.aliceAcked = false ∧ im.bobAcc = false ∧
      instL.sid = sid ∧ instL.hdr = hdr ∧
      instL.aliceAcked = false ∧ instL.bobAccepted = false := by
  unfold bhE2EGuard at hG
  split_ifs at hG
  cases hs : σ.sends.find? (fun (s, _, _) => s == sid) with
  | none => simp [hs] at hG
  | some sbh =>
    rcases sbh with ⟨s0, bnd0, hdr0⟩
    simp only [hs] at hG
    split_ifs at hG
    cases hb : σ.bundles.find? (fun ((_, j'), (spkB, pqspkB)) =>
        spkB == bnd0.spkB && pqspkB == bnd0.pqspkB &&
        hdr0.spkId == UInt32.ofNat j'.val && hdr0.pqspkId == UInt32.ofNat j'.val) with
    | none => simp [hb] at hG
    | some ujB =>
      rcases ujB with ⟨⟨u0, j0⟩, spkPair⟩
      simp only [hb] at hG
      split_ifs at hG with hcond
      simp only [Bool.and_eq_true, Option.some.injEq, Prod.mk.injEq] at hcond hG
      rcases hcond with ⟨⟨⟨hPrinsAny, hOpkOk⟩, _⟩, _⟩
      rcases hG with ⟨rfl, rfl, rfl, rfl⟩
      obtain ⟨⟨u', pk'⟩, hMemMap, hMatch⟩ := List.any_eq_true.mp (hInv.w_prins ▸ hPrinsAny)
      obtain ⟨⟨uX, pkX, regX⟩, hxP, hMapEq⟩ := List.mem_map.mp hMemMap
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hMapEq
      obtain ⟨⟨uP, pkP, randRegB⟩, hFindPrin⟩ :=
        Option.isSome_iff_exists.mp (List.find?_isSome (p := fun (u', pk', _) => u' == u0 && pk' == bnd0.ikB).mpr
          ⟨(uX, pkX, regX), hxP, by simpa using hMatch⟩)
      let regA := ((bhDrvSessionInitPrin? sid).bind fun uA =>
        (w.prins.find? fun (u', _, _) => u' == uA).map (·.2.2)).getD (bhInitRegId sid)
      refine ⟨{
          randRegIdA := regA, randRegIdB := randRegB, bobRemoteRegId := regA,
          hdr1 := shiftHdrUp hdr0, origRegIdA := bhInitRegId sid, hdr0 := hdr0,
          bobAcc := false, aliceAcked := false },
        { sid := sid, u_resp := u0, hdr := hdr0, idB := bnd0.ikB,
          bobRemoteRegId := bhInitRegId sid }, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · unfold guardPromoteWkg
        simp only [bind, Option.bind, hInv.w_sends, hs, hInv.w_bundles, hb, hFindPrin, hInv.w_opks, regA]
        exact (congrArg (fun b => if !b then none else _) hOpkOk).trans rfl
      · unfold bhShallowStepMirrorGuard
        rw [hInv.sL_drv]
        dsimp only [BHE2EDrvState.toModelDriverBase] at hs hb hPrinsAny hOpkOk ⊢
        simp only [hs, hb, hPrinsAny, hOpkOk, Bool.and_true, ↓reduceIte]

private theorem ctl_startDR_step_inv (hKi : KiFreshKeys ctx.S ctx.ki)
    (hInv : HopBInv ctx usedOn usedStart w sL sR σ) (sid : SessionId ctx.S) (optIdx : Option ℕ)
    (hm : (optIdx, (σ₁, log₁)) ∈ support
      ((logDrvImpl ctx (.inr (.inl (.inr (.startDR sid))))).run (σ, log))) :
    σ₁.toModelDriverBase = σ.toModelDriverBase ∧
    MirrorKiInv σ₁.toModelDriverBase σ₁.st ∧ DrvSmReachInv ctx.C ctx.K σ₁ ∧
    DrvWirePartyInv σ₁ ∧ σ₁.insts.length = σ₁.instMeta.length ∧
    (optIdx = none → σ₁.insts = σ.insts ∧ σ₁.instMeta = σ.instMeta) ∧
    (∀ idx, optIdx = some idx →
      idx = σ.insts.length ∧
      ∃ hdr bnd uj d drvIm,
        bhE2EGuard σ sid = some (hdr, bnd, uj) ∧
        σ₁.insts = σ.insts ++ [d] ∧ σ₁.instMeta = σ.instMeta ++ [drvIm] ∧
        d.sid = sid ∧ d.hdr = hdr ∧ drvIm.bobAccepted = false ∧ drvIm.ikACorrAtAccept = false) := by
  have hCtl : (logDrvImpl ctx (.inr (.inl (.inr (.startDR sid))))).run (σ, log) =
      (fun p => (p.1, (p.2, log))) <$> compositionLocalStart ctx.ki ctx.C ctx.K (some σ.b) σ sid := by
    rw [logDrvImpl_apply, StateT.run_mk, rawDrvImpl_eq_std (fun _ h => by cases h)]
    simp only [cliE2EDrvImplWithCoinLogged, StateT.run_bind, StateT.run_get, StateT.run_lift,
      StateT.run_set, StateT.run_pure, WriterT.run_bind, WriterT.run_pure, run_liftM_prob_hopB,
      map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind, List.empty_eq, List.append_nil]
  rw [hCtl, mem_support_map_hopB] at hm
  rcases hm with ⟨⟨o, σ'⟩, hcomp, hEq⟩
  rcases Prod.mk.inj hEq with ⟨rfl, hEq2⟩
  rcases Prod.mk.inj hEq2 with ⟨rfl, _⟩
  have hReach' := drvSmReachInv_compositionLocalStart ctx.ki ctx.C ctx.K (some σ.b) hInv.reach sid hcomp
  have hNoStart : ∀ {P : ℕ → Prop} {st' : KeyIndState ctx.S}, MirrorKiInv σ.toModelDriverBase st' →
      o = none → σ' = { σ with st := st' } →
      σ'.toModelDriverBase = σ.toModelDriverBase ∧
      MirrorKiInv σ'.toModelDriverBase σ'.st ∧ DrvSmReachInv ctx.C ctx.K σ' ∧
      DrvWirePartyInv σ' ∧ σ'.insts.length = σ'.instMeta.length ∧
      (o = none → σ'.insts = σ.insts ∧ σ'.instMeta = σ.instMeta) ∧
      (∀ idx, o = some idx → P idx) := by
    rintro _ st' hMir' rfl rfl
    exact ⟨rfl, hMir', hReach', hInv.wire, hInv.metaLen, fun _ => ⟨rfl, rfl⟩, fun _ h => by cases h⟩
  unfold compositionLocalStart at hcomp
  cases hG : bhE2EGuard σ sid with
  | none =>
    simp only [hG, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hcomp
    exact hNoStart hInv.mir hcomp.1 hcomp.2
  | some tup =>
    rcases tup with ⟨hdr, bnd, ⟨u, j⟩⟩
    simp only [hG, mem_support_bind_iff] at hcomp
    rcases hcomp with ⟨⟨kr1, st1⟩, hki1, hcomp⟩
    have hMir1 : MirrorKiInv σ.toModelDriverBase st1 := by
      simpa [bhBaseMirror] using mirrorKiInv_bhBaseMirror hKi hInv.mir (.testSession sid) kr1 hki1
    cases kr1 with
    | drKeyResp dk =>
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hcomp
      rcases hcomp with ⟨⟨kr2, st2⟩, hki2, ac, -, hFin⟩
      have hMir2 : MirrorKiInv σ.toModelDriverBase st2 := by
        simpa [bhBaseMirror] using mirrorKiInv_bhBaseMirror hKi hMir1 (.revealSpkSk u j) kr2 hki2
      unfold bhE2EFinishStartSpk at hFin
      rw [show bhE2EGuard { σ with st := st2 } sid = some (hdr, bnd, (u, j)) from hG] at hFin
      cases kr2 with
      | spkSkResp spkSk =>
        dsimp only at hFin
        cases hLens : (dk.rootKey.length == 32 && dk.chainKey.length == 32 &&
            dk.pqrKey.length == 32 && spkSk.length == 32) with
        | false =>
          simp only [hLens, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hFin
          exact hNoStart hMir2 hFin.1 hFin.2
        | true =>
          simp only [hLens, ↓reduceIte, Prod.mk.injEq] at hFin
          rcases hFin with ⟨rfl, rfl⟩
          refine ⟨rfl, hMir2, hReach', ?_, by simp [hInv.metaLen], (fun h => by cases h), fun idx hIdx =>
            Option.some.inj hIdx ▸ ⟨rfl, hdr, bnd, (u, j), _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
          intro d hd gs hgs
          rcases List.mem_append.mp hd with hd0 | hd1
          · exact hInv.wire d hd0 gs hgs
          · obtain rfl := List.mem_singleton.mp hd1
            obtain rfl := Option.some.inj (Option.mem_def.mp hgs)
            refine ⟨(fun _ hr => nomatch hr), fun p => ?_⟩
            cases p with
            | A =>
              dsimp only [initState, SMSchemeR.sendPart, sessionSchemeFixedSpk,
                CryptoGames.LibsignalSession.Params.initA]
              split
              all_goals rfl
            | B => rfl
      | _ =>
        rcases Prod.mk.inj hFin with ⟨h1, h2⟩
        exact hNoStart hMir2 h1 h2
    | _ =>
      simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hcomp
      exact hNoStart hMir1 hcomp.1 hcomp.2

private theorem sm_step_preserves_inv (hReach : DrvSmReachInv ctx.C ctx.K σ)
    (hWire : DrvWirePartyInv σ) (hMetaLen : σ.insts.length = σ.instMeta.length)
    (i : ℕ) (sq : SmDom ctx.ℓ) {r : SmRange ctx.ℓ sq}
    (hm : (r, (σ₁, log₁)) ∈ support ((logDrvImpl ctx (.inr (.inr ⟨i, sq⟩))).run (σ, log))) :
    σ₁.toModelDriverBase = σ.toModelDriverBase ∧ σ₁.st = σ.st ∧
    DrvSmReachInv ctx.C ctx.K σ₁ ∧ DrvWirePartyInv σ₁ ∧
    σ₁.insts.length = σ.insts.length ∧ σ₁.instMeta.length = σ.instMeta.length ∧
    (∀ j, j ≠ i → σ₁.insts[j]? = σ.insts[j]? ∧ σ₁.instMeta[j]? = σ.instMeta[j]?) ∧
    (∀ d drvIm, σ.insts[i]? = some d → σ.instMeta[i]? = some drvIm →
      ∃ d₁ drvIm₁, σ₁.insts[i]? = some d₁ ∧ σ₁.instMeta[i]? = some drvIm₁ ∧
        d₁.sid = d.sid ∧ d₁.hdr = d.hdr ∧
        (((!bhIsBobRecvSMQuery sq) = true ∨ drvIm.bobAccepted = true ∨
          (∃ c, sq = .inl (.inl (.inr (.B, c))) ∧ bhDecodePreKeyMsgE c = none) ∨
          (∃ c, sq = .inl (.inr (.B, c)) ∧ bhDecodePreKeyMsgE c = none)) →
          drvIm₁.ikACorrAtAccept = false → drvIm₁.bobAccepted = drvIm.bobAccepted) ∧
        (∀ c, sq = .inl (.inl (.inr (.B, c))) → drvIm.bobAccepted = false →
          drvIm₁.ikACorrAtAccept = false → drvIm₁.bobAccepted = bhIsBobAcceptSMResp sq r)) := by
  have hReach' : DrvSmReachInv ctx.C ctx.K σ₁ := by
    have hm0 := logDrvImpl_sm (ctx := ctx) (σ := σ) (log := log) (i := i) (sq := sq) ▸ hm
    rcases mem_support_map_hopB.mp hm0 with ⟨⟨⟨sr, σ'⟩, wLog⟩, hStep, hEq⟩
    rw [← (Prod.mk.inj (Prod.mk.inj hEq).2).1]
    exact drvSmReachInv_bhE2EStepLocalSm ctx.C ctx.K ctx.qep ctx.decT ctx.encT hReach i sq
      (out := (sr, σ')) ((forgetCoinW_bhE2EStepLocalSmCoinLogged ..).symm ▸
        mem_support_map_hopB.mpr ⟨((sr, σ'), wLog), hStep, rfl⟩)
  rcases logDrvImpl_sm_support_cases hm with
    ⟨hr, rfl⟩ |
    ⟨d0, im0, hd0, him0, _, _, rfl⟩ |
    ⟨d0, im0, gs, q', r', gs', hd0, him0, hgs, hq', hor, hr, rfl⟩
  · exact ⟨rfl, rfl, hReach', hWire, rfl, rfl, fun _ _ => ⟨rfl, rfl⟩, fun d drvIm hd him =>
      ⟨d, drvIm, hd, him, rfl, rfl, fun _ _ => rfl, fun c hsq hba _ => by
        subst hsq
        simp [hr, bhModelSmDefault, bhIsBobAcceptSMResp, hba]⟩⟩
  · have hiLtM : i < σ.instMeta.length := hMetaLen ▸ (List.getElem?_eq_some_iff.mp hd0).1
    refine ⟨rfl, rfl, hReach', hWire, rfl, List.length_set,
      fun j hne => ⟨rfl, List.getElem?_set_ne hne.symm⟩, fun d drvIm hd him => ?_⟩
    obtain ⟨rfl, rfl⟩ : d = d0 ∧ drvIm = im0 :=
      ⟨Option.some.inj (hd.symm.trans hd0), Option.some.inj (him.symm.trans him0)⟩
    exact ⟨d, { drvIm with bobAccepted := true, ikACorrAtAccept := true },
      hd0, List.getElem?_set_self hiLtM, rfl, rfl,
      (fun _ hF => nomatch hF), (fun _ _ _ hF => nomatch hF)⟩
  · have hiLt : i < σ.insts.length := (List.getElem?_eq_some_iff.mp hd0).1
    have hiLtM : i < σ.instMeta.length := hMetaLen ▸ hiLt
    refine ⟨rfl, rfl, hReach', ?_, List.length_set, List.length_set,
      fun j hne => ⟨List.getElem?_set_ne hne.symm, List.getElem?_set_ne hne.symm⟩,
      fun d drvIm hd him => ?_⟩
    · have hgs' := gameWirePartyInv_oracleImplR d0 (hWire d0 (List.mem_of_getElem? hd0) gs hgs) q' hor
      intro d' hd' gs0 hgs0
      rcases List.mem_iff_getElem.mp hd' with ⟨j, hj, rfl⟩
      by_cases hji : j = i
      · subst hji
        simp only [List.getElem_set_self, Option.mem_def, Option.some.injEq] at hgs0
        exact hgs0 ▸ hgs'
      · rw [List.getElem_set_ne (Ne.symm hji)] at hgs0
        exact hWire _ (List.getElem_mem _) gs0 hgs0
    · obtain ⟨rfl, rfl⟩ : d = d0 ∧ drvIm = im0 :=
        ⟨Option.some.inj (hd.symm.trans hd0), Option.some.inj (him.symm.trans him0)⟩
      refine ⟨{ d with gs := some gs' }, _, List.getElem?_set_self hiLt,
        List.getElem?_set_self hiLtM, rfl, rfl, ?_, ?_⟩
      · intro hCond _
        rcases hCond with hNotBob | hAcc | ⟨c, rfl, hNone⟩ | ⟨c, rfl, _⟩
        · have hNB : bhIsBobRecvSMQuery sq = false := Bool.eq_false_of_not_eq_true (by simpa using hNotBob)
          have hqEq := (bhSmInnerQuery?_of_not_bob hq' hNB).symm
          subst hqEq
          have hAccF : bhIsBobAcceptSMResp sq r' = false := by
            rcases sq with ((_ | ⟨_ | _, _⟩) | ⟨_ | _, _⟩) | _
            all_goals first | rfl | cases hNB
          simp [hAccF]
        · simp [hAcc]
        · cases hba : drvIm.bobAccepted with
          | true => simp [hba]
          | false =>
            rcases bhSmInnerQuery?_bob_dl (hba ▸ hq') with ⟨_, _, ⟨_, hT, _⟩ | ⟨_, hSome, _⟩⟩
            · cases hT
            · simp [hNone] at hSome
        · cases hba : drvIm.bobAccepted with
          | false => simp [bhSmInnerQuery?, hba] at hq'
          | true => simp [hba]
      · intro c hsq hba _
        subst hsq
        obtain ⟨c', rfl, _⟩ := bhSmInnerQuery?_bob_dl hq'
        have hrUnp : r = r' := hr
        subst hrUnp
        simp only [hba, Bool.not_false, Bool.true_and, bhIsBobAcceptSMResp]
        rcases r with _ | (_ | ⟨_, _, _⟩)
        · simp [hba]
        · simp [hba]
        · simp

private theorem cr_rewrap_eq_e2eEncodeSessionRecord {S : Setup} {ℓ : ℕ} {C : Crypto} {K : MlKem}
    (im : WkgInstMeta) (instL : BHAdapterInstMeta S) (p : Party) (g : GhostState Bytes)
    (hReach : PartyReachInv C K g) (hParty : g.party = p) :
    let bs := bhBinStateOfParty instL g
    let x1 := match p with
      | .A => keygenExtrasA im.randRegIdA im.randRegIdB im.hdr1
      | .B => keygenExtrasB im.randRegIdB im.bobRemoteRegId im.hdr1
    { bs with bytes := rewrapSessionRecord x1 bs.bytes } =
      e2eEncodeSessionRecord (ℓ := ℓ)
        ((im.randRegIdA, (im.randRegIdB, (im.bobRemoteRegId, hdrV (ℓ := ℓ) im.hdr1))), g) := by
  intro bs x1
  rw [hReach.encodeSessionRecord_lossless im.randRegIdA im.randRegIdB im.bobRemoteRegId
    (hdrV (ℓ := ℓ) im.hdr1), hdrOfV_hdrV]
  unfold bs bhBinStateOfParty binStateOfUnderExtras
  dsimp only
  apply congrArg (fun b => BinState.mk g.party b (CryptoVerification.E2E.EpochGhost.ofGhost g))
  let x0 : RecordExtras := match g.party with
    | .A => bhInstExtrasA instL
    | .B => bhInstExtrasB instL
  have hBnd0 : (encodeRecordUnderExtras (fun _ => x0) g).length ≤ 708531 := by
    refine encodeRecordUnderExtras_length_le_708531 (fun _ => x0) g
      (hReach.reachableSessionRecordBounds (fun _ => x0) ?_ ?_)
    · dsimp only [x0]
      cases g.party
      · simp [bhInstExtrasA, PublicKey.serialize]
      · simp [bhInstExtrasB, PublicKey.serialize]
    · dsimp only [x0]
      cases g.party with
      | A =>
        intro k hk
        simp only [bhInstExtrasA, Option.mem_def, Option.some.injEq] at hk
        subst hk
        change (u8Vec SignalPqxdh.kyberCtLen instL.hdr.kemCt).1.length + 1 ≤ 1569
        rw [(u8Vec SignalPqxdh.kyberCtLen instL.hdr.kemCt).2]
        decide
      | B =>
        intro k hk
        simp [bhInstExtrasB] at hk
  have hLenSt : (encStateUnderExtras x0 g.session).length < 2 ^ 64 := by
    have : (encStateUnderExtras x0 g.session).length ≤ (encodeRecordUnderExtras (fun _ => x0) g).length := by
      simp only [encodeRecordUnderExtras, CryptoVerification.E2E.msgField,
        CryptoVerification.E2E.lenField, List.length_append]
      omega
    omega
  change rewrapSessionRecord x1 (encodeRecordUnderExtras (fun _ => x0) g) = _
  rw [rewrapSessionRecord_encodeRecordUnderExtras x0 x1 g hLenSt]
  have hxEq : x1 = e2eRecordExtras im.randRegIdA im.randRegIdB im.bobRemoteRegId im.hdr1 g.party := by
    rw [hParty]
    cases p
    all_goals rfl
  unfold encodeRecordUnderExtras
  rw [hxEq]

private theorem sm_step_ikACorr_false_of_after {i : ℕ} {sq : SmDom ctx.ℓ} {r : SmRange ctx.ℓ sq}
    {d : BHModelInst ctx.S ctx.ℓ} {drvIm drvIm₁ : ModelDriverInstanceMeta ctx.S}
    (hd : σ.insts[i]? = some d) (him : σ.instMeta[i]? = some drvIm)
    (him₁ : σ₁.instMeta[i]? = some drvIm₁) (hik₁ : drvIm₁.ikACorrAtAccept = false)
    (hm : (r, (σ₁, log₁)) ∈ support ((logDrvImpl ctx (.inr (.inr ⟨i, sq⟩))).run (σ, log))) :
    drvIm.ikACorrAtAccept = false := by
  by_contra hik0
  have hNotClean : bhE2EDrvInstClean σ i = false := by
    cases h0 : drvIm.ikACorrAtAccept with
    | false => exact absurd h0 hik0
    | true => simp [bhE2EDrvInstClean, hd, him, h0]
  rw [logDrvImpl_sm_unclean hNotClean sq] at hm
  simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hm
  rcases hm with ⟨_, rfl, _⟩
  exact hik0 (Option.some.inj (him.symm.trans him₁) ▸ hik₁)

private theorem hopBInv_after_sm_same (hInv : HopBInv ctx usedOn usedStart w sL sR σ)
    (i : ℕ) (sq : SmDom ctx.ℓ) {r : SmRange ctx.ℓ sq}
    (hm : (r, (σ₁, log₁)) ∈ support ((logDrvImpl ctx (.inr (.inr ⟨i, sq⟩))).run (σ, log)))
    (hSafe : (!bhIsBobRecvSMQuery sq) = true ∨
      (∀ im, w.insts i = some im → im.bobAcc = true) ∨
      (∃ c, sq = .inl (.inl (.inr (.B, c))) ∧ bhDecodePreKeyMsgE c = none) ∨
      (∃ c, sq = .inl (.inr (.B, c)) ∧ bhDecodePreKeyMsgE c = none)) :
    HopBInv ctx usedOn usedStart w sL sR σ₁ := by
  obtain ⟨hBase, hSt, hReach', hWire', hLenI, hLenM, hNe, hAtI⟩ :=
    sm_step_preserves_inv hInv.reach hInv.wire hInv.metaLen i sq hm
  refine hInv.ofSmAt i hBase hSt hReach' hWire' hLenI hLenM
    (fun j hj => ⟨rfl, rfl, rfl, rfl, rfl, rfl, (hNe j hj).1, (hNe j hj).2⟩)
    (Or.inr ⟨rfl, rfl, rfl, rfl⟩) ?_
  rcases hInv.inst_sync i with ⟨hw, hsL, hsR, hsRo, hd, hAckL, hAckR⟩ | ⟨im, instL, d, drvIm, slot⟩
  · have hge : σ.insts.length ≤ i := List.getElem?_eq_none_iff.mp hd
    exact Or.inl ⟨hw, hsL, hsR, hsRo, List.getElem?_eq_none (by omega), hAckL, hAckR⟩
  · obtain ⟨d₁, drvIm₁, hd₁, him₁, hSidEq, hHdrEq, hSameBob, _⟩ :=
      hAtI d drvIm slot.inst_eq slot.meta_eq
    refine Or.inr ⟨im, instL, d₁, drvIm₁, { slot with
      inst_eq := hd₁, meta_eq := him₁, hdrD := hHdrEq.trans slot.hdrD
      regD := hSidEq ▸ slot.regD, bobSync := ?_ }⟩
    intro hik₁
    have hik0 := sm_step_ikACorr_false_of_after slot.inst_eq slot.meta_eq him₁ hik₁ hm
    rw [hSameBob ?_ hik₁]
    · exact slot.bobSync hik0
    · rcases hSafe with hNB | hAcc | hDl | hIj
      · exact Or.inl hNB
      · exact Or.inr (Or.inl ((slot.bobSync hik0).symm.trans (hAcc im slot.w_eq)))
      · exact Or.inr (Or.inr (Or.inl hDl))
      · exact Or.inr (Or.inr (Or.inr hIj))

private theorem hopBInv_after_sm_bob_preacc (hInv : HopBInv ctx usedOn usedStart w sL sR σ)
    {i : ℕ} {im : WkgInstMeta} {instL : BHAdapterInstMeta ctx.S}
    (hwi : w.insts i = some im) (hsLi : sL.1 i = some instL) (hBobF : im.bobAcc = false)
    (c0 : Bytes) (mRegId : BitVec 32) {optRr : Option (RecvResult (Plain ctx.ℓ))}
    (hm : (optRr, (σ₁, log₁)) ∈ support
      ((logDrvImpl ctx (.inr (.inr ⟨i, .inl (.inl (.inr (.B, c0)))⟩))).run (σ, log))) :
    let w' := match optRr with
      | some (.accepted _ _ _) =>
          let im' := { im with bobRemoteRegId := mRegId, bobAcc := true }
          { w with insts := fun j => if j = i then some im' else w.insts j }
      | _ => w
    let sL' := bhShallowBobUpdate sL i instL c0 optRr
    let sR' := match optRr with
      | some (.accepted _ _ _) =>
          ((fun j => if j = i then some (wkgMetaToR (ℓ := ctx.ℓ)
            { im with bobRemoteRegId := mRegId, bobAcc := true }) else sR.1 j), sR.2)
      | _ => sR
    HopBInv ctx usedOn usedStart w' sL' sR' σ₁ := by
  obtain ⟨hBase, hSt, hReach', hWire', hLenI, hLenM, hNe, hAtI⟩ :=
    sm_step_preserves_inv hInv.reach hInv.wire hInv.metaLen i (.inl (.inl (.inr (.B, c0)))) hm
  obtain ⟨hiLt, instL0, d, drvIm, slot⟩ := hInv.slot_of_w_some hwi
  obtain rfl : instL = instL0 := Option.some.inj (hsLi.symm.trans slot.sL_eq)
  obtain ⟨d₁, drvIm₁, hd₁, him₁, hSidEq, hHdrEq, _, hPreAcc⟩ :=
    hAtI d drvIm slot.inst_eq slot.meta_eq
  have hBobDrv : drvIm₁.ikACorrAtAccept = false →
      drvIm₁.bobAccepted = bhIsBobAcceptSMResp (St := GhostState Bytes) (PQC := BitVec 512)
        (.inl (.inl (.inr (.B, c0)))) optRr := fun hik₁ =>
    hPreAcc c0 rfl ((slot.bobSync
      (sm_step_ikACorr_false_of_after slot.inst_eq slot.meta_eq him₁ hik₁ hm)).symm.trans hBobF) hik₁
  have hKeep : im.bobAcc = bhIsBobAcceptSMResp (St := GhostState Bytes) (PQC := BitVec 512)
      (.inl (.inl (.inr (.B, c0)))) optRr → HopBInv ctx usedOn usedStart w sL sR σ₁ := fun hMatch =>
    hInv.ofSmAt i hBase hSt hReach' hWire' hLenI hLenM
      (fun j hj => ⟨rfl, rfl, rfl, rfl, rfl, rfl, (hNe j hj).1, (hNe j hj).2⟩) (Or.inl hiLt)
      (Or.inr ⟨im, instL, d₁, drvIm₁, { slot with
        inst_eq := hd₁, meta_eq := him₁, hdrD := hHdrEq.trans slot.hdrD, regD := hSidEq ▸ slot.regD
        bobSync := fun hik₁ => by rw [hBobDrv hik₁, hMatch] }⟩)
  rcases optRr with _ | (_ | ⟨t, k, m⟩)
  · exact hKeep hBobF
  · exact hKeep hBobF
  · dsimp only [bhShallowBobUpdate]
    refine hInv.ofSmAt i hBase hSt hReach' hWire' hLenI hLenM
      (fun j hj => ⟨by simp [hj], by simp [hj], rfl, by simp [hj], rfl, rfl,
        (hNe j hj).1, (hNe j hj).2⟩) (Or.inl hiLt) ?_
    exact Or.inr ⟨{ im with bobRemoteRegId := mRegId, bobAcc := true },
      (bhShallowUpdateInstMeta instL false true c0).2, d₁, drvIm₁, { slot with
        w_eq := by simp, sL_eq := by simp, sR_eq := by simp
        sRo_eq := by simpa [wkgMetaToOrig] using slot.sRo_eq
        inst_eq := hd₁, meta_eq := him₁, hdrD := hHdrEq.trans slot.hdrD
        regD := hSidEq ▸ slot.regD
        ackLF := by simp [bhShallowUpdateInstMeta, slot.ackLF]
        bobL := by simp [bhShallowUpdateInstMeta]
        bobSync := fun hik₁ => (hBobDrv hik₁).symm }⟩

/-! ### Coupled execution runners and query-fusion combinators -/

private def runHopBL (ctx : HopBCtx) (qStart : ℕ) {α : Type} (oa : OracleComp (CliSpec ctx) α)
    (w : WkgState ctx.S) (sL : CliAdapterState ctx.S) (σ : DrvState ctx) (log : LogList) :
    ProbComp (α × LogDrvState ctx.S ctx.ℓ) :=
  (fun x => (x.1.1.1, x.2)) <$>
    (simulateQ (logDrvImpl ctx)
      ((simulateQ (bhShallowAdapterImpl ctx.S ctx.ℓ (BitVec 512))
        (simulateQ reassocImpl ((simulateQ (wkgHandle ctx.S ctx.ℓ qStart) oa).run w))).run sL)).run
      (σ, log)

private def runHopBR (ctx : HopBCtx) (b : QueryBudget) (qStart : ℕ) {α : Type}
    (oa : OracleComp (CliSpec ctx) α) (sR : RState ctx) (σ : DrvState ctx) (log : LogList) :
    ProbComp (α × LogDrvState ctx.S ctx.ℓ) :=
  (fun x => (x.1.1, x.2)) <$>
    (simulateQ (logDrvImpl ctx)
      ((simulateQ (handlerImpl (C := e2eBhAdapterCodec ctx.S ctx.ℓ) (I := CtxIface ctx)
        (cliAdapterHop1KeygenHandle ctx.S ctx.ℓ b qStart ctx.decT ctx.encT))
        (simulateQ reassocImpl oa)).run sR)).run (σ, log)

private abbrev runStepL (ctx : HopBCtx) {α β : Type}
    (m : StateT (WkgState ctx.S) (OracleComp (CliSpec ctx)) α)
    (w : WkgState ctx.S) (sL : CliAdapterState ctx.S) (σ : DrvState ctx) (log : LogList)
    (contL : ContL ctx α β) : ProbComp β :=
  (simulateQ (logDrvImpl ctx)
    ((simulateQ (bhShallowAdapterImpl ctx.S ctx.ℓ (BitVec 512))
      (simulateQ reassocImpl (m.run w))).run sL)).run (σ, log) >>=
    fun x => contL x.1.1.1 x.1.1.2 x.1.2 x.2.1 x.2.2

private theorem runStepL_pure {α : Type} (a : α) (contL : ContL ctx α β) :
    runStepL ctx (pure a) w sL σ log contL = contL a w sL σ log := by
  simp only [runStepL, StateT.run_pure, simulateQ_pure, pure_bind]

private theorem runStepL_set_pure {α : Type} (a : α) (contL : ContL ctx α β) :
    runStepL ctx (set w' >>= fun _ => pure a) w sL σ log contL = contL a w' sL σ log := by
  simp only [runStepL, StateT.run_bind, StateT.run_set, StateT.run_pure, simulateQ_pure, pure_bind]

private abbrev HopBStepEq (ctx : HopBCtx) (b : QueryBudget) (qStart : ℕ) {β : Type}
    (w : WkgState ctx.S) (sL : CliAdapterState ctx.S) (sR : RState ctx)
    (σ : DrvState ctx) (log : LogList) (q : (CliSpec ctx).Domain)
    (contL : ContL ctx ((CliSpec ctx).Range q) β) (contR : ContR ctx ((CliSpec ctx).Range q) β) : Prop :=
  runStepL ctx (wkgHandle ctx.S ctx.ℓ qStart q) w sL σ log contL =ᵈ
  ((simulateQ (logDrvImpl ctx)
    ((simulateQ (handlerImpl (C := e2eBhAdapterCodec ctx.S ctx.ℓ) (I := CtxIface ctx)
      (cliAdapterHop1KeygenHandle ctx.S ctx.ℓ b qStart ctx.decT ctx.encT))
      (reassocImpl q)).run sR)).run
    (σ, log) >>= fun x => contR x.1.1 x.1.2 x.2.1 x.2.2)

private theorem runStepL_lift_bind {α : Type} (q : (CliSpec ctx).Domain)
    (k : (CliSpec ctx).Range q → StateT (WkgState ctx.S) (OracleComp (CliSpec ctx)) α)
    (contL : ContL ctx α β) :
    runStepL ctx (StateT.lift (query (spec := CliSpec ctx) q) >>= k) w sL σ log contL =
    ((simulateQ (logDrvImpl ctx)
      ((simulateQ (bhShallowAdapterImpl ctx.S ctx.ℓ (BitVec 512)) (reassocImpl q)).run sL)).run (σ, log) >>=
      fun x => runStepL ctx (k x.1.1) w x.1.2 x.2.1 x.2.2 contL) := by
  simp only [runStepL, StateT.run_bind, StateT.run_lift, simulateQ_bind, simulateQ_query_hopB,
    bind_assoc, pure_bind]

private theorem runStepL_wkgLiftUnif_bind {α γ : Type} (c : ProbComp α)
    (k : α → StateT (WkgState ctx.S) (OracleComp (CliSpec ctx)) γ) (contL : ContL ctx γ β) :
    runStepL ctx (StateT.lift (wkgLiftUnif c) >>= k) w sL σ log contL =
      (c >>= fun a => runStepL ctx (k a) w sL σ log contL) := by
  induction c using OracleComp.inductionOn with
  | pure a =>
    simp [runStepL, wkgLiftUnif, StateT.run_bind, StateT.run_lift, simulateQ_pure, pure_bind]
  | query_bind u g ih =>
    unfold runStepL wkgLiftUnif at ih ⊢
    rw [simulateQ_query_bind]
    simp only [OracleQuery.input_query, OracleQuery.cont_query, monadLift_self, StateT.run_bind,
      StateT.run_lift, simulateQ_bind, reassocImpl_unif, simulateQ_query_hopB,
      bhShallowAdapterImpl_inl, StateT.run_mk, Function.comp_apply, bind_assoc, pure_bind,
      id_eq]
    rw [logDrvImpl_unif]
    simp only [bind_assoc, pure_bind]
    exact bind_congr fun r => by
      simpa only [StateT.run_bind, StateT.run_lift, simulateQ_bind, bind_assoc, pure_bind] using ih r

private theorem runStepL_wkgWithInst {α : Type} {i : ℕ} {im : WkgInstMeta}
    (hlt : i < qStart) (hwi : w.insts i = some im) (defV : α)
    (f : WkgState ctx.S → WkgInstMeta → StateT (WkgState ctx.S) (OracleComp (CliSpec ctx)) α)
    (contL : ContL ctx α β) :
    runStepL ctx (wkgWithInst qStart i defV f) w sL σ log contL =
    runStepL ctx (f w im) w sL σ log contL := by
  simp only [runStepL, wkgWithInst, hlt, decide_true, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, StateT.run_bind, StateT.run_get, hwi, pure_bind]

private theorem runStepL_sm_bind {α : Type} (i : ℕ) (sq : SmDom ctx.ℓ)
    (k : (CliSpec ctx).Range (.inr ⟨i, sq⟩) → StateT (WkgState ctx.S) (OracleComp (CliSpec ctx)) α)
    (contL : ContL ctx α β) :
    runStepL ctx (StateT.lift (query (spec := CliSpec ctx) (.inr ⟨i, sq⟩)) >>= k) w sL σ log contL =
    ((simulateQ (logDrvImpl ctx) (bhShallowAdapterGameStep (.inr ⟨i, sq⟩) sL)).run (σ, log) >>=
      fun x => runStepL ctx (k x.1.1) w x.1.2 x.2.1 x.2.2 contL) := by
  simp only [runStepL_lift_bind, reassocImpl_sm, simulateQ_query_hopB, bhShallowAdapterImpl_inr,
    StateT.run_mk]
  rfl

private theorem runStepL_sm (i : ℕ) (sq : SmDom ctx.ℓ)
    (contL : ContL ctx ((CliSpec ctx).Range (.inr ⟨i, sq⟩)) β) :
    runStepL ctx (StateT.lift (query (spec := CliSpec ctx) (.inr ⟨i, sq⟩))) w sL σ log contL =
    ((simulateQ (logDrvImpl ctx) (bhShallowAdapterGameStep (.inr ⟨i, sq⟩) sL)).run (σ, log) >>=
      fun x => contL x.1.1 w x.1.2 x.2.1 x.2.2) := by
  rw [show (StateT.lift (query (spec := CliSpec ctx) (.inr ⟨i, sq⟩)) : StateT (WkgState ctx.S) _ _) =
      StateT.lift (query (spec := CliSpec ctx) (.inr ⟨i, sq⟩)) >>= pure from (bind_pure _).symm,
    runStepL_sm_bind]
  simp only [runStepL_pure]

private theorem sim_handlerR_game_query_bind (t : (bhGameSpec ctx.S ctx.ℓ (BitVec 512)).Domain)
    (f : ((bhGameSpec ctx.S ctx.ℓ (BitVec 512)).Range t × RState ctx) × LogDrvState ctx.S ctx.ℓ →
      ProbComp β) :
    ((simulateQ (logDrvImpl ctx)
      ((simulateQ (handlerImpl (C := e2eBhAdapterCodec ctx.S ctx.ℓ) (I := CtxIface ctx)
        (cliAdapterHop1KeygenHandle ctx.S ctx.ℓ b qStart ctx.decT ctx.encT))
        (query (spec := unifSpec + bhGameSpec ctx.S ctx.ℓ (BitVec 512)) (.inr t))).run sR)).run
      (σ, log) >>= f) =
    ((simulateQ (logDrvImpl ctx)
      ((cliAdapterHop1KeygenHandle ctx.S ctx.ℓ b qStart ctx.decT ctx.encT).eval
        (.cons sR (.cons ((e2eBhAdapterCodec ctx.S ctx.ℓ).qenc t) .nil)))).run (σ, log) >>=
      fun x => f (((e2eBhAdapterCodec ctx.S ctx.ℓ).rdec t x.1.1, x.1.2), x.2)) := by
  rw [simulateQ_query_hopB]
  simp only [handlerImpl, StateT.run_mk, simulateQ_bind, simulateQ_pure, StateT.run_bind,
    StateT.run_pure, bind_assoc, pure_bind]

section CompEvalLemmas
variable {Sg : _root_.ReductionDsl.Sig} {O : _root_.ReductionDsl.Ops Sg}
  {ι : Type} {T : OracleSpec ι} {I : _root_.ReductionDsl.Iface Sg T} {Γ : List (Ty Sg)}

private theorem comp_eval_ret {t : Ty Sg} (e : Expr O Γ t) (ρ : Env Γ) :
    (Comp.ret (I := I) e).eval ρ = pure (e.eval ρ) := rfl

private theorem comp_eval_ite {t : Ty Sg} (b : Expr O Γ .bool) (c d : Comp O I Γ t) (ρ : Env Γ) :
    (Comp.ite b c d).eval ρ = (if b.eval ρ then c.eval ρ else d.eval ρ) := rfl

private theorem comp_eval_caseOpt {t u : Ty Sg} (e : Expr O Γ (.opt t))
    (n : Comp O I Γ u) (s : Comp O I (t :: Γ) u) (ρ : Env Γ) :
    (Comp.caseOpt e n s).eval ρ =
      (match e.eval ρ with
        | none => n.eval ρ
        | some x => s.eval (.cons x ρ)) := rfl

private theorem comp_eval_caseSum {t u v : Ty Sg} (e : Expr O Γ (.sum t u))
    (l : Comp O I (t :: Γ) v) (r : Comp O I (u :: Γ) v) (ρ : Env Γ) :
    (Comp.caseSum e l r).eval ρ =
      (match e.eval ρ with
        | .inl x => l.eval (.cons x ρ)
        | .inr y => r.eval (.cons y ρ)) := rfl

private theorem comp_eval_query (g : I.Tag) (e : Expr O Γ (I.dom g)) (ρ : Env Γ) :
    (Comp.query (O := O) (I := I) g e).eval ρ =
      (I.dec g (e.eval ρ)) <$> liftM (OracleSpec.query (spec := T) (I.enc g (e.eval ρ))) := by
  simp only [Comp.eval, map_eq_bind_pure_comp, Function.comp_def]

end CompEvalLemmas

private theorem sim_logDrv_compQuery_bind {Γ : List (Ty (e2eSig ctx.ℓ))} {u : Ty (e2eSig ctx.ℓ)}
    (tag : E2EAdapterTag) (e : E2EExpr ctx.ℓ ctx.decT ctx.encT Γ ((CtxIface ctx).dom tag))
    (k : Comp (e2eAdapterOps ctx.ℓ ctx.decT ctx.encT) (CtxIface ctx) ((CtxIface ctx).cod tag :: Γ) u)
    (ρ : Env Γ) {v} (he : e.eval ρ = v) (cont : u.denote × LogDrvState ctx.S ctx.ℓ → ProbComp β) :
    ((simulateQ (logDrvImpl ctx) ((Comp.bind (cliQuery (S := ctx.S) (ℓ := ctx.ℓ) (decT := ctx.decT)
      (encT := ctx.encT) tag e) k).eval ρ)).run (σ, log) >>= cont) =
    ((logDrvImpl ctx ((CtxIface ctx).enc tag v)).run (σ, log) >>= fun p =>
      (simulateQ (logDrvImpl ctx)
        (k.eval (.cons ((CtxIface ctx).dec tag v p.1) ρ))).run p.2 >>= cont) := by
  dsimp only [cliQuery, Comp.eval]
  generalize hx : e.eval ρ = x
  rw [hx] at he
  subst he
  simp only [map_eq_bind_pure_comp, Function.comp_def, simulateQ_bind, StateT.run_bind,
    simulateQ_liftM_query_hopB, bind_assoc, pure_bind]

private theorem e2eBhAdapterIface_enc (S : Setup) (ℓ : ℕ) (tag : E2EAdapterTag)
    (x : ((e2eBhAdapterIface S ℓ).dom tag).denote) :
    (e2eBhAdapterIface S ℓ).enc tag x = (e2eAdapterIface S ℓ BHDRCtlQuery.startDR).enc tag x := rfl

private theorem e2eBhAdapterIface_dec (S : Setup) (ℓ : ℕ) (tag : E2EAdapterTag)
    (x : ((e2eBhAdapterIface S ℓ).dom tag).denote) (r) :
    (e2eBhAdapterIface S ℓ).dec tag x r = (e2eAdapterIface S ℓ BHDRCtlQuery.startDR).dec tag x r := rfl

private theorem boolToParty_false : boolToParty false = .A := rfl

private theorem boolToParty_true : boolToParty true = .B := rfl

private theorem eval_checkShortCiphertext (ℓ : ℕ)
    (x : (E2EPureOp.dom ℓ .checkShortCiphertext).denote) :
    E2EPureOp.eval ℓ .checkShortCiphertext x =
      match x.2 with
      | none => shortCiphertext x.1
      | some inner => shortCiphertext x.1 && decide (inner.length + 2048 < 2 ^ 32) := by
  rcases x with ⟨c, o⟩
  cases o with
  | none =>
    dsimp only [E2EPureOp.eval]
    exact Bool.and_true _
  | some _ => rfl

private theorem eval_partneredInnerBytes (ℓ : ℕ)
    (x : (E2EPureOp.dom ℓ .partneredInnerBytes).denote) :
    E2EPureOp.eval ℓ .partneredInnerBytes x =
      bhPartneredInnerBytes x.1 x.2.1 (hdrOfV (ℓ := ℓ) x.2.2.1) x.2.2.2 := by
  rcases x with ⟨bobAcc, _, _, _⟩
  dsimp only [E2EPureOp.eval]
  simp only [e2ePartneredInnerBytes_lossless, bhPartneredInnerBytes]
  cases bobAcc with
  | false =>
    simp only [Bool.not_false, ↓reduceIte, e2eDecodePreKeyMsg_eq, e2eExpectedPreKeyMsg_eq]
    rfl
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, e2eDecodePreKeyMsg_eq,
      e2eHdrOfPreKeyMsg_eq]
    rfl

private theorem sim_handlerR_sm_lt (i : ℕ) (hlt : i < qStart) (sq : SmBinDom ctx.ℓ)
    (f : ((bhGameSpec ctx.S ctx.ℓ (BitVec 512)).Range (.inr ⟨i, sq⟩) × RState ctx) ×
      LogDrvState ctx.S ctx.ℓ → ProbComp β) :
    ((simulateQ (logDrvImpl ctx)
      ((simulateQ (handlerImpl (C := e2eBhAdapterCodec ctx.S ctx.ℓ) (I := CtxIface ctx)
        (cliAdapterHop1KeygenHandle ctx.S ctx.ℓ b qStart ctx.decT ctx.encT))
        (reassocImpl (.inr ⟨i, sq⟩))).run sR)).run (σ, log) >>= f) =
    ((simulateQ (logDrvImpl ctx)
      ((cliAdapterSmDispatchKeygen ctx.S ctx.ℓ ctx.decT ctx.encT).eval
        (.cons (i, smQenc (ℓ := ctx.ℓ) sq)
          (.cons sR (.cons (.inr (i, smQenc (ℓ := ctx.ℓ) sq)) .nil))))).run (σ, log) >>=
      fun x => f ((match x.1.1 with
        | .inr sr => smRdec (ℓ := ctx.ℓ) id sq sr
        | .inl _ => (e2eBhAdapterCodec ctx.S ctx.ℓ).rdec (.inr ⟨i, sq⟩) (.inl (.inr none)), x.1.2), x.2)) := by
  dsimp only [reassocImpl]
  rw [sim_handlerR_game_query_bind]
  simp only [e2eBhAdapterCodec, e2eAdapterCodec, cliAdapterHop1KeygenHandle, comp_eval_caseSum,
    comp_eval_ite, Expr.eval, Expr.v0, Expr.v1, env_get_zero, env_get_succ, hlt, decide_true,
    ↓reduceIte]
  refine bind_congr fun ⟨⟨r, s⟩, st⟩ => ?_
  cases r
  all_goals rfl

private theorem eval_splitWhisperWire_eq (ℓ : ℕ) (c : Bytes) :
    E2EPureOp.eval ℓ .splitWhisperWire c = bhShallowSplitWhisper c := by
  cases c
  all_goals rfl

private theorem eval_parsePreKeyWire_eq (ℓ : ℕ) (c : Bytes) :
    E2EPureOp.eval ℓ .parsePreKeyWire c =
      (bhDecodePreKeyMsgE c).map fun m => (m.regId, (hdrV (ℓ := ℓ) (bhHdrOfPreKeyMsg m), m.inner)) := by
  simpa only [e2ePureOps, e2eDecodePreKeyMsg_eq, e2eHdrOfPreKeyMsg_eq] using
    e2ePureOps_eval_parsePreKeyWire_lossless ℓ c

private theorem ki_step_preserves_inv (hKi : KiFreshKeys ctx.S ctx.ki)
    (hInv : HopBInv ctx usedOn usedStart w sL sR σ) (kq0 : KeyIndQuery ctx.S) (kr0 : KeyIndResponse)
    (hm : (kr0, (σ₁, log₁)) ∈ support ((logDrvImpl ctx (.inr (.inl (.inl kq0)))).run (σ, log))) :
    σ₁.toModelDriverBase = bhBaseMirror σ.toModelDriverBase kq0 kr0 ∧
    MirrorKiInv σ₁.toModelDriverBase σ₁.st ∧
    DrvSmReachInv ctx.C ctx.K σ₁ ∧ DrvWirePartyInv σ₁ ∧
    σ₁.insts = σ.insts ∧ σ₁.instMeta = σ.instMeta ∧
    (σ₁.prins.length ≤ usedOn + 1 ∧ σ₁.bundles.length ≤ usedOn + 1 ∧
      σ₁.opks.length ≤ usedOn + 1 ∧ σ₁.sends.length ≤ usedOn + 1) := by
  have hRaw : ctx.rawDrvImpl (.inr (.inl (.inl kq0))) = (do
      let σ0 ← get
      if !ctx.kiQueryOk σ0.toModelDriverBase kq0 then return KeyIndResponse.noneResp
      else if bhKiRefusedByInstMeta σ0.instMeta kq0 then return KeyIndResponse.noneResp
      else
        let (kr, st') ← StateT.lift (liftM ((ctx.ki kq0).run σ0.st))
        set (bhE2EMirror { σ0 with st := st' } kq0 kr)
        return kr) := by
    unfold HopBCtx.rawDrvImpl HopBCtx.kiQueryOk
    cases ctx.hndl
    all_goals rfl
  unfold logDrvImpl at hm
  rw [StateT.run_mk, hRaw] at hm
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hm
  by_cases hGo : ctx.kiQueryOk σ.toModelDriverBase kq0 = true ∧ bhKiRefusedByInstMeta σ.instMeta kq0 = false
  · simp only [hGo.1, hGo.2, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      StateT.run_bind, StateT.run_lift, StateT.run_set, StateT.run_pure, WriterT.run_bind,
      WriterT.run_pure, run_liftM_prob_hopB, map_eq_bind_pure_comp, Function.comp_def, bind_assoc,
      pure_bind, List.empty_eq, List.append_nil, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff, Prod.mk.injEq] at hm
    rcases hm with ⟨⟨kr', st'⟩, hki, rfl, rfl, _⟩
    have hLens' : (bhBaseMirror σ.toModelDriverBase kq0 kr0).prins.length ≤ σ.prins.length + 1 ∧
        (bhBaseMirror σ.toModelDriverBase kq0 kr0).bundles.length ≤ σ.bundles.length + 1 ∧
        (bhBaseMirror σ.toModelDriverBase kq0 kr0).opks.length ≤ σ.opks.length + 1 ∧
        (bhBaseMirror σ.toModelDriverBase kq0 kr0).sends.length ≤ σ.sends.length + 1 := by
      unfold bhBaseMirror
      split
      all_goals simp
    exact ⟨rfl, mirrorKiInv_bhBaseMirror hKi hInv.mir kq0 kr0 hki,
      drvSmReachInv_mirror (σ := { σ with st := st' }) hInv.reach kq0 kr0, hInv.wire, rfl, rfl,
      ⟨le_trans hLens'.1 (Nat.add_le_add_right hInv.lens.1 1),
       le_trans hLens'.2.1 (Nat.add_le_add_right hInv.lens.2.1 1),
       le_trans hLens'.2.2.1 (Nat.add_le_add_right hInv.lens.2.2.1 1),
       le_trans hLens'.2.2.2 (Nat.add_le_add_right hInv.lens.2.2.2 1)⟩⟩
  · have hm' : (kr0, (σ₁, log₁)) ∈ support (pure (KeyIndResponse.noneResp, (σ, log)) : ProbComp _) := by
      cases h1 : ctx.kiQueryOk σ.toModelDriverBase kq0
      · simpa [h1, StateT.run_pure, WriterT.run_pure] using hm
      · cases h2 : bhKiRefusedByInstMeta σ.instMeta kq0
        · exact absurd ⟨h1, h2⟩ hGo
        · simpa [h1, h2, StateT.run_pure, WriterT.run_pure] using hm
    simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hm'
    rcases hm' with ⟨rfl, rfl, _⟩
    have hBase : σ₁.toModelDriverBase = bhBaseMirror σ₁.toModelDriverBase kq0 .noneResp := by
      cases kq0
      all_goals rfl
    exact ⟨hBase, hInv.mir, hInv.reach, hInv.wire, rfl, rfl,
      ⟨Nat.le_succ_of_le hInv.lens.1, Nat.le_succ_of_le hInv.lens.2.1,
       Nat.le_succ_of_le hInv.lens.2.2.1, Nat.le_succ_of_le hInv.lens.2.2.2⟩⟩

section StepCoupling

attribute [local simp]
  env_get_zero env_get_succ
  Expr.v0 Expr.v1 Expr.v2 Expr.v3 Expr.v4 Expr.v5 Expr.v6
  comp_eval_ret comp_eval_ite comp_eval_caseOpt comp_eval_caseSum
  cliQuery bhShallowQueryTarget comp_eval_query simulateQ_liftM_query_hopB
  simulateQ_query_hopB bhShallowAdapterImpl StateT.run_mk
  runStepL_pure runStepL_set_pure
  bind_map_left
  e2eBhAdapterIface_enc e2eBhAdapterIface_dec e2eAdapterIface
  Function.comp_def recvResultDec_recvResultEnc
  bhDecodePreKeyMsgE_nil bhDecodePreKeyMsgE_wirePrekey bhDecodePreKeyMsgE_wireWhisper_cons
  bhShallowSplitWhisper_wrap_nil
  eval_adapterPureOp eval_isEmptyBytesExpr
  eval_splitWhisperWire_eq eval_parsePreKeyWire_eq
  eval_checkShortCiphertext eval_partneredInnerBytes
  keyIndQdec_keyIndQenc keyIndRdec_keyIndRenc sidOfV_sidV boolToParty_partyToBool
  boolToParty_false boolToParty_true hdrOfV_hdrV
  StateT.run_pure simulateQ_pure pure_bind

/-! ### Per-query coupling steps: `unif`, `ki`, and `ctl` -/

private def isUninitGenOpk {S : Setup} (w : WkgState S) : KeyIndQuery S → Bool
  | .genOPK u _ _ => !w.prins.any (fun (u', _, _) => u' == u)
  | _ => false

private theorem hopB_step_ki_ro (hKi : KiFreshKeys ctx.S ctx.ki)
    (hInv : HopBInv ctx usedOn usedStart w sL sR σ) (secrets : SignalPqxdh.Bytes)
    {contL contR}
    (hCont : ∀ r w' sL' sR' σ' log', HopBInv ctx usedOn usedStart w' sL' sR' σ' →
      contL r w' sL' σ' log' =ᵈ contR r sR' σ' log') :
    HopBStepEq ctx b qStart (β := β) w sL sR σ log (.inl (.inl (.inr (.roQuery secrets)))) contL contR := by
  dsimp only [HopBStepEq, wkgHandle, reassocImpl]
  rw [show (StateT.lift (query (spec := CliSpec ctx) (.inl (.inl (.inr (.roQuery secrets))))) :
      StateT (WkgState ctx.S) _ _) =
      StateT.lift (query (spec := CliSpec ctx) (.inl (.inl (.inr (.roQuery secrets))))) >>= pure from
    (bind_pure _).symm, runStepL_lift_bind, sim_handlerR_game_query_bind]
  dsimp only [reassocImpl, e2eBhAdapterCodec, e2eAdapterCodec, cliAdapterHop1KeygenHandle,
    cliAdapterKiOrCtlArmHop1Keygen, isRoQueryExpr, keyIndQenc]
  simp [-bind_pure_comp, bhShallowAdapterGameStep, keyIndQdec, Expr.eval, bind_assoc]
  refine evalDistEq_bind_support _ fun ⟨kr, σ₁, log₁⟩ hm => ?_
  obtain ⟨hBase, hMir', hReach', hWire', hInsts, hMeta, _⟩ :=
    ki_step_preserves_inv hKi hInv (.roQuery secrets) kr hm
  exact hCont kr w sL sR σ₁ log₁
    (hInv.ofKiSameBase hBase hMir' hReach' hWire' hInsts hMeta (hBase.symm ▸ hInv.lens))

private theorem hopB_step_ki_nonro (hKi : KiFreshKeys ctx.S ctx.ki)
    (hInv : HopBInv ctx usedOn usedStart w sL sR σ) (hOnLe : usedOn + 1 ≤ M_on b)
    (kq : KeyIndQuery ctx.S) (hNotRo : ∀ sec, kq ≠ .roQuery sec) {contL contR}
    (hCont : ∀ r w' sL' sR' σ' log', HopBInv ctx (usedOn + 1) usedStart w' sL' sR' σ' →
      contL r w' sL' σ' log' =ᵈ contR r sR' σ' log') :
    HopBStepEq ctx b qStart (β := β) w sL sR σ log (.inl (.inl (.inr kq))) contL contR := by
  have hCurLens := hopBInv_w_lens_le hInv (by omega : usedOn ≤ M_on b)
  let ρKi0 := Env.cons (t := keyIndQT ctx.S) (keyIndQenc (ℓ := ctx.ℓ) kq)
    (.cons (t := .sum (keyIndQT ctx.S) (sidT ctx.S)) (Sum.inl (keyIndQenc (ℓ := ctx.ℓ) kq))
      (.cons (t := cliAdapterKeygenStateTy ctx.S ctx.ℓ) sR
        (.cons (t := (e2eBhAdapterCodec ctx.S ctx.ℓ).Q) (Sum.inl (Sum.inl (keyIndQenc (ℓ := ctx.ℓ) kq))) .nil)))
  have hIsRoF : (isRoQueryExpr (O := e2eAdapterOps ctx.ℓ ctx.decT ctx.encT) .v0).eval ρKi0 = false := by
    cases kq with
    | roQuery sec => exact absurd rfl (hNotRo sec)
    | _ => rfl
  have hUninitEval : (isUninitGenOpkExpr ctx.S b (decT := ctx.decT) (encT := ctx.encT)
      (.snd (.snd .v2)) (.var .zero)).eval ρKi0 = isUninitGenOpk w kq := by
    unfold isUninitGenOpkExpr isUninitGenOpk
    cases kq with
    | genOPK u j o =>
      simp [ρKi0, keyIndQenc, Expr.rename, Expr.eval, hInv.sR_prins,
        List.take_of_length_le hCurLens.1]
      dsimp only [E2EPureOp.eval]
    | _ => rfl
  dsimp only [HopBStepEq, reassocImpl]
  rw [sim_handlerR_game_query_bind]
  dsimp only [e2eBhAdapterCodec, e2eAdapterCodec, cliAdapterHop1KeygenHandle,
    cliAdapterKiOrCtlArmHop1Keygen]
  simp only [comp_eval_caseSum, comp_eval_ite, Expr.eval, Expr.v0, Expr.v1, env_get_zero,
    env_get_succ]
  rw [show (isRoQueryExpr (O := e2eAdapterOps ctx.ℓ ctx.decT ctx.encT) (.var .zero)).eval ρKi0 = false from hIsRoF]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hUninitEval]
  cases hUn : isUninitGenOpk w kq with
  | true =>
    cases kq with
    | genOPK u j o =>
      simp only [isUninitGenOpk, Bool.not_eq_true'] at hUn
      dsimp only [runStepL, wkgHandle]
      simp [hUn, Expr.eval, StateT.run_bind, StateT.run_get, keyIndRdec]
      exact hCont .noneResp w sL sR σ log
        { hInv with lens := ⟨Nat.le_succ_of_le hInv.lens.1, Nat.le_succ_of_le hInv.lens.2.1,
            Nat.le_succ_of_le hInv.lens.2.2.1, Nat.le_succ_of_le hInv.lens.2.2.2⟩ }
    | _ => cases hUn
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hInit : ∃ u, kq = .initPrin u
    · rcases hInit with ⟨u, rfl⟩
      dsimp only [wkgHandle, keyIndQenc]
      rw [runStepL_lift_bind]
      conv_lhs =>
        simp only [reassocImpl_ki, simulateQ_query_hopB, simulateQ_liftM_query_hopB,
          bhShallowAdapterImpl_inr, StateT.run_mk, bhShallowAdapterGameStep, bhShallowQueryTarget,
          bhShallowStepMirrorGuard, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
          bind_assoc, pure_bind]
      rw [sim_logDrv_compQuery_bind .ki _ _ _ (v := keyIndQenc (ℓ := ctx.ℓ) (.initPrin u))
        (by simp [Expr.eval, keyIndQenc])]
      dsimp only [CtxIface, e2eBhAdapterIface, e2eAdapterIface]
      rw [keyIndQdec_keyIndQenc]
      refine evalDistEq_bind_support _ fun ⟨kr, σ₁, log₁⟩ hm => ?_
      obtain ⟨hBase, hMir', hReach', hWire', hInsts, hMeta, hLens1⟩ :=
        ki_step_preserves_inv hKi hInv (.initPrin u) kr hm
      have hN1 := mirrorKiInv_lengths_le hMir'
      by_cases hInitR : ∃ ikPk ikSignPk, kr = .initPrinResp ikPk ikSignPk
      · rcases hInitR with ⟨ikPk, ikSignPk, rfl⟩
        dsimp only [bhBaseMirror] at hBase
        dsimp only
        rw [runStepL_wkgLiftUnif_bind]
        conv_rhs =>
          simp only [keyIndRenc, Comp.eval, Expr.eval, env_get_zero, env_get_succ,
            simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind]
          change ((simulateQ (logDrvImpl ctx)
            (bhLiftP (G := bhTargetGameSpec ctx.S ctx.ℓ (BitVec 512)) ($ᵗ BitVec 256 : ProbComp (BitVec 256)))).run
            (σ₁, log₁) >>= _)
        rw [logDrvImpl_simulateQ_bhLiftP]
        have hAssocR : ∀ (k : BitVec 256 × LogDrvState ctx.S ctx.ℓ → ProbComp β),
            (($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun r256 => k (r256, (σ₁, log₁))) =ᵈ
            (((fun x => (x, (σ₁, log₁))) <$> ($ᵗ BitVec 256 : ProbComp (BitVec 256))) >>= k) := fun _ => by
          rw [map_eq_bind_pure_comp, bind_assoc]
          rfl
        refine (?_ : _ =ᵈ _).trans (hAssocR _)
        refine evalDistEq_bind_support ($ᵗ BitVec 256 : ProbComp (BitVec 256)) fun r256 _ => ?_
        dsimp only [keyIndRdec]
        have hMapP : ((u, (ikPk, bv256LowU32 r256)) :: w.prins).map (fun (u', pk, _) => (u', pk)) =
            σ₁.prins := by
          rw [List.map_cons, hInv.w_prins, congrArg ModelDriverBase.prins hBase]
        have hpLen1 : ((u, (ikPk, bv256LowU32 r256)) :: w.prins).length ≤ M_id_on ctx.S b := by
          rw [← List.length_map (f := fun (u', pk, _) => (u', pk)), hMapP]
          exact Nat.le_min.mpr ⟨le_trans hLens1.1 hOnLe, hN1.1⟩
        have hEqR : ∀ (s1 s2 : RState ctx) (a : ProbComp β),
            s1 = s2 → a =ᵈ contR (.initPrinResp ikPk ikSignPk) s2 σ₁ log₁ →
            a =ᵈ contR (.initPrinResp ikPk ikSignPk) s1 σ₁ log₁ := fun _ _ _ h ha => h ▸ ha
        refine hEqR _ (sR.1, (sR.2.1, ((u, (ikPk, bv256LowU32 r256)) :: w.prins, sR.2.2.2))) _ ?_ ?_
        · refine (congrArg (fun x => (sR.1, (sR.2.1,
              (List.take (M_id_on ctx.S b) ((u, (ikPk, x)) :: sR.2.2.1), sR.2.2.2))))
            (eval_bv256LowU32Expr (.var .zero) _)).trans ?_
          rw [hInv.sR_prins]
          exact congrArg (fun l => (sR.1, (sR.2.1, (l, sR.2.2.2)))) (List.take_of_length_le hpLen1)
        · simp only [runStepL, modify, modifyGet, MonadStateOf.modifyGet, StateT.run]
          exact hCont (.initPrinResp ikPk ikSignPk)
            { w with prins := (u, ikPk, bv256LowU32 r256) :: w.prins }
            (sL.1, (sL.2.1, bhBaseMirror sL.2.2 (.initPrin u) (.initPrinResp ikPk ikSignPk)))
            (sR.1, (sR.2.1, ((u, (ikPk, bv256LowU32 r256)) :: w.prins, sR.2.2.2))) σ₁ log₁
            (hInv.ofSameSlots hMir' hReach' hWire' hInsts hMeta hLens1
              (by
                dsimp only [bhBaseMirror]
                rw [hInv.sL_drv, hBase]) hMapP
              (by rw [hInv.w_bundles, congrArg ModelDriverBase.bundles hBase])
              (by rw [hInv.w_opks, congrArg ModelDriverBase.opks hBase])
              (by rw [hInv.w_sends, congrArg ModelDriverBase.sends hBase])
              rfl hInv.sR_bundles hInv.sR_opks hInv.sR_sends)
      · by_cases hNoneR : kr = .noneResp
        · subst hNoneR
          simp only [runStepL_pure, keyIndRenc, bhBaseMirror, translateKeyIndRUp,
            comp_eval_caseSum, comp_eval_ret, Expr.eval, env_get_zero,
            StateT.run_pure, simulateQ_pure, pure_bind, keyIndRdec]
          exact hCont .noneResp w sL sR σ₁ log₁
            (hInv.ofKiSameBase hBase hMir' hReach' hWire' hInsts hMeta hLens1)
        · obtain ⟨vR, hvR⟩ : ∃ vR, keyIndRenc (ℓ := ctx.ℓ) kr = .inr (.inr vR) := by
            cases kr with
            | noneResp => exact absurd rfl hNoneR
            | initPrinResp a b => exact absurd ⟨a, b, rfl⟩ hInitR
            | _ => exact ⟨_, rfl⟩
          simp only [hvR, comp_eval_caseSum, comp_eval_ret, Expr.eval, Expr.v2, env_get_zero,
            env_get_succ, StateT.run_pure, simulateQ_pure, pure_bind]
          rw [eval_translateKeyIndRUpExpr (.var (.succ (.succ .zero))) _ kr
            (by simp [Expr.eval, hvR]), keyIndRdec_keyIndRenc]
          cases kr with
          | initPrinResp a b => exact absurd ⟨a, b, rfl⟩ hInitR
          | _ =>
            simp only [runStepL_pure, bhBaseMirror]
            exact hCont (translateKeyIndRUp _) w sL sR σ₁ log₁
              (hInv.ofKiSameBase hBase hMir' hReach' hWire' hInsts hMeta hLens1)
    · have hNotInit : ∀ u, kq ≠ .initPrin u := fun u h => hInit ⟨u, h⟩
      let kq0 := translateKeyIndQDown kq
      have hWkg : (wkgHandle ctx.S ctx.ℓ qStart (.inl (.inl (.inr kq)))).run w =
          (StateT.lift (query (spec := CliSpec ctx) (.inl (.inl (.inr kq0)))) >>= fun kr => do
            modify (fun st => stepWkgMirrorNonInit st kq0 kr)
            return translateKeyIndRUp kr).run w := by
        cases kq with
        | roQuery sec => exact absurd rfl (hNotRo sec)
        | initPrin u => exact absurd rfl (hNotInit u)
        | genOPK u j o =>
          have hIn : w.prins.any (fun (u', _, _) => u' == u) = true := by simpa [isUninitGenOpk] using hUn
          dsimp only [wkgHandle, kq0, translateKeyIndQDown]
          simp only [StateT.run_bind, StateT.run_get, StateT.run_lift, StateT.run_set,
            StateT.run_pure, modify, modifyGet, MonadStateOf.modifyGet,
            hIn, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_bind, bind_assoc]
          simp only [StateT.modifyGet, StateT.run, pure_bind]
        | _ => rfl
      dsimp only [runStepL]
      rw [hWkg]
      change runStepL ctx _ w sL σ log contL =ᵈ _
      rw [runStepL_lift_bind]
      obtain ⟨v, hv⟩ : ∃ v, keyIndQenc (ℓ := ctx.ℓ) kq = .inr v := by
        cases kq with
        | initPrin u => exact absurd rfl (hNotInit u)
        | _ => exact ⟨_, rfl⟩
      conv_lhs =>
        simp only [reassocImpl_ki, simulateQ_query_hopB, simulateQ_liftM_query_hopB,
          bhShallowAdapterImpl_inr, StateT.run_mk, bhShallowAdapterGameStep, bhShallowQueryTarget,
          bhShallowStepMirrorGuard, runStepL, StateT.run_modify,
          simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind]
      conv_rhs => simp only [hv]
      rw [sim_logDrv_compQuery_bind .ki _ _ _ (v := keyIndQenc (ℓ := ctx.ℓ) kq0)
        (by
          rw [← hv]
          exact eval_translateKeyIndQDownExpr (.inr .v0) _ kq (by simp [Expr.eval, hv]))]
      dsimp only [CtxIface, e2eBhAdapterIface, e2eAdapterIface]
      rw [keyIndQdec_keyIndQenc]
      conv_rhs => simp only [comp_eval_ret, simulateQ_pure, StateT.run_pure, pure_bind]
      refine evalDistEq_bind_support _ fun ⟨kr0, σ₁, log₁⟩ hm => ?_
      obtain ⟨hBase, hMir', hReach', hWire', hInsts, hMeta, hLens1⟩ :=
        ki_step_preserves_inv hKi hInv kq0 kr0 hm
      have hN1 := mirrorKiInv_lengths_le hMir'
      have hKq0NotInit : ∀ u, kq0 ≠ .initPrin u := by
        dsimp only [kq0]
        cases kq with
        | initPrin u => exact absurd rfl (hNotInit u)
        | _ => exact fun _ h => nomatch h
      have hSync : (stepWkgMirrorNonInit w kq0 kr0).prins = w.prins ∧
          (stepWkgMirrorNonInit w kq0 kr0).insts = w.insts ∧
          (stepWkgMirrorNonInit w kq0 kr0).bundles = (bhBaseMirror σ.toModelDriverBase kq0 kr0).bundles ∧
          (stepWkgMirrorNonInit w kq0 kr0).opks = (bhBaseMirror σ.toModelDriverBase kq0 kr0).opks ∧
          (stepWkgMirrorNonInit w kq0 kr0).sends = (bhBaseMirror σ.toModelDriverBase kq0 kr0).sends ∧
          (bhBaseMirror σ.toModelDriverBase kq0 kr0).prins = σ.prins := by
        have hId : w.prins = w.prins ∧ w.insts = w.insts ∧ w.bundles = σ.bundles ∧
            w.opks = σ.opks ∧ w.sends = σ.sends ∧ σ.prins = σ.prins :=
          ⟨rfl, rfl, hInv.w_bundles, hInv.w_opks, hInv.w_sends, rfl⟩
        cases hkq : kq0 with
        | initPrin u => exact absurd hkq (hKq0NotInit u)
        | genSPK _ _ =>
          cases kr0 with
          | bundleResp _ => exact ⟨rfl, rfl, congrArg _ hInv.w_bundles, hInv.w_opks, hInv.w_sends, rfl⟩
          | _ => exact hId
        | genOPK _ _ _ =>
          cases kr0 with
          | pkResp _ => exact ⟨rfl, rfl, hInv.w_bundles, congrArg _ hInv.w_opks, hInv.w_sends, rfl⟩
          | _ => exact hId
        | initiateOPK _ _ _ | initiateNoOPK _ _ _ =>
          cases kr0 with
          | hdrResp _ => exact ⟨rfl, rfl, hInv.w_bundles, hInv.w_opks, congrArg _ hInv.w_sends, rfl⟩
          | _ => exact hId
        | _ => exact hId
      obtain ⟨hwPrinsEq, hwInstsEq, hBndEq, hOpkEq, hSndEq, hPrinsEq⟩ := hSync
      have hStepBnd :
          (stepWkgMirrorNonInit w kq0 kr0).bundles.length ≤ M_spk_on ctx.S b ∧
          (stepWkgMirrorNonInit w kq0 kr0).opks.length ≤ M_opk_on ctx.S b ∧
          (stepWkgMirrorNonInit w kq0 kr0).sends.length ≤ M_send_on ctx.S b := by
        rw [hBndEq, hOpkEq, hSndEq, ← hBase]
        exact ⟨Nat.le_min.mpr ⟨le_trans hLens1.2.1 hOnLe, hN1.2.1⟩,
               Nat.le_min.mpr ⟨le_trans hLens1.2.2.1 hOnLe, hN1.2.2.1⟩,
               Nat.le_min.mpr ⟨le_trans hLens1.2.2.2 hOnLe, hN1.2.2.2⟩⟩
      let ρKi := Env.cons (t := keyIndRT (ℓ := ctx.ℓ)) (keyIndRenc (ℓ := ctx.ℓ) kr0)
        (.cons v (.cons (t := keyIndQT ctx.S) (Sum.inr v)
          (.cons (t := .sum (keyIndQT ctx.S) (sidT ctx.S)) (Sum.inl (Sum.inr v))
            (.cons (t := cliAdapterKeygenStateTy ctx.S ctx.ℓ) sR
              (.cons (t := (e2eBhAdapterCodec ctx.S ctx.ℓ).Q) (Sum.inl (Sum.inl (Sum.inr v))) .nil)))))
      have hTransR := eval_translateKeyIndRUpExpr (decT := ctx.decT) (encT := ctx.encT) .v0 ρKi kr0 rfl
      have hMirExpr := eval_stepBaseMirrorKeygenNonInitExpr (decT := ctx.decT) (encT := ctx.encT) b
        (.snd (.snd .v4)) (translateKeyIndQDownExpr (.inr .v1)) .v0 ρKi w sR.2.2.2.2.2.2 kq0 kr0
        (by
          simp only [ρKi, Expr.eval, Expr.v4, env_get_zero, env_get_succ]
          exact Prod.ext hInv.sR_prins
            (Prod.ext hInv.sR_bundles (Prod.ext hInv.sR_opks (Prod.ext hInv.sR_sends rfl))))
        (eval_translateKeyIndQDownExpr (.inr .v1) ρKi kq
          (by simp only [ρKi, Expr.eval, Expr.v1, env_get_zero, env_get_succ, hv])) rfl hStepBnd
      dsimp only [ρKi, Expr.v0, Expr.v1, Expr.v4] at hTransR hMirExpr
      simp only [Expr.eval, Expr.v4, env_get_zero, env_get_succ, hTransR, hMirExpr,
        keyIndRdec_keyIndRenc]
      exact hCont (translateKeyIndRUp kr0) (stepWkgMirrorNonInit w kq0 kr0)
        (sL.1, (sL.2.1, bhBaseMirror sL.2.2 kq0 kr0))
        (sR.1, (sR.2.1, ((stepWkgMirrorNonInit w kq0 kr0).prins,
          ((stepWkgMirrorNonInit w kq0 kr0).bundles,
           ((stepWkgMirrorNonInit w kq0 kr0).opks,
            ((stepWkgMirrorNonInit w kq0 kr0).sends.map (sendEntryToV (ℓ := ctx.ℓ)), sR.2.2.2.2.2.2))))))
        σ₁ log₁
        (hInv.ofSameSlots hMir' hReach' hWire' hInsts hMeta hLens1
          (by rw [hInv.sL_drv, hBase])
          ((congrArg (List.map (fun (u, pk, _) => (u, pk))) hwPrinsEq).trans
            (hInv.w_prins.trans (hPrinsEq.symm.trans (congrArg ModelDriverBase.prins hBase.symm))))
          (hBndEq.trans (congrArg ModelDriverBase.bundles hBase.symm))
          (hOpkEq.trans (congrArg ModelDriverBase.opks hBase.symm))
          (hSndEq.trans (congrArg ModelDriverBase.sends hBase.symm))
          rfl rfl rfl rfl hwInstsEq)

private theorem hopB_step_ctl (hKi : KiFreshKeys ctx.S ctx.ki)
    (hInv : HopBInv ctx usedOn usedStart w sL sR σ) (hOnLe : usedOn ≤ M_on b)
    (sid : SessionId ctx.S) {contL contR}
    (hCont : ∀ r w' sL' sR' σ' log', HopBInv ctx usedOn (usedStart + 1) w' sL' sR' σ' →
      contL r w' sL' σ' log' =ᵈ contR r sR' σ' log') :
    HopBStepEq ctx b qStart (β := β) w sL sR σ log (.inl (.inr (.startDR sid))) contL contR := by
  have hCurLens := hopBInv_w_lens_le hInv hOnLe
  dsimp only [HopBStepEq, wkgHandle, reassocImpl]
  rw [runStepL_lift_bind, sim_handlerR_game_query_bind]
  conv_lhs => simp [-bind_pure_comp, reassocImpl, bhShallowAdapterGameStep, bind_assoc]
  conv_rhs =>
    dsimp only [e2eBhAdapterCodec, e2eAdapterCodec, bhCtlUnStart, cliAdapterHop1KeygenHandle,
      cliAdapterKiOrCtlArmHop1Keygen]
    simp only [comp_eval_caseSum, Expr.eval, Expr.v0, Expr.v1, env_get_zero, env_get_succ]
  rw [sim_logDrv_compQuery_bind .ctl _ _ _ (v := sidV (ℓ := ctx.ℓ) sid) (by simp [Expr.eval])]
  dsimp only [CtxIface, e2eBhAdapterIface, e2eAdapterIface]
  rw [sidOfV_sidV]
  refine evalDistEq_bind_support _ fun ⟨optIdx, σ₁, log₁⟩ hm => ?_
  obtain ⟨hBase, hMir', hReach', hWire', hMetaLen', hNoneC, hSomeC⟩ :=
    ctl_startDR_step_inv hKi hInv sid optIdx hm
  simp only [comp_eval_caseOpt, Expr.eval, env_get_zero]
  cases optIdx with
  | none =>
    obtain ⟨hI, hM⟩ := hNoneC rfl
    simp [Expr.eval]
    exact hCont none w sL sR σ₁ log₁
      (hInv.ofSameBase hBase hMir' hReach' hWire' hMetaLen'
        (hBase.symm ▸ hInv.lens) (hI.symm ▸ Nat.le_succ_of_le hInv.instsLen)
        (fun j hj => hInv.inst_ge j (by omega))
        fun j => (hInv.inst_sync j).of_eq rfl rfl rfl rfl rfl rfl (hI ▸ rfl) (hM ▸ rfl))
  | some idx =>
    obtain ⟨hIdxEq, hdr, bnd, ⟨u, j⟩, dNew, imNew, hG, hI, hM, hSidNew, hHdrNew, hBobNew, _⟩ :=
      hSomeC idx rfl
    obtain ⟨im, instL, hGrdW, hGrdL, hHdr0, hOrigA, hHdr1, hAckF, hBobF, hSidL, hHdrL, hAckLF, hBobLF⟩ :=
      bhE2EGuard_implies_promote hInv hG
    dsimp only
    rw [eval_guardPromoteKeygenExpr (decT := ctx.decT) (encT := ctx.encT) b (.snd (.snd .v4)) .v2 _ w
      sR.2.2.2.2.2.2 sid _ _ hCurLens]
    rotate_left 1
    · exact Prod.ext hInv.sR_prins
        (Prod.ext hInv.sR_bundles (Prod.ext hInv.sR_opks (Prod.ext hInv.sR_sends rfl)))
    · rfl
    rw [hGrdW]
    simp only [hGrdL, hGrdW, Option.map_some, comp_eval_ret, Expr.eval, Expr.v5, env_get_zero,
      env_get_succ, runStepL, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure,
      simulateQ_pure, pure_bind]
    have hSyncIdx : sL.2.1 idx = false ∧ sR.2.1 idx = false := by
      rcases hInv.inst_sync idx with hNone | ⟨_, _, _, _, slot⟩
      · exact ⟨hNone.2.2.2.2.2.1, hNone.2.2.2.2.2.2⟩
      · exact absurd (slot.inst_eq.symm.trans (List.getElem?_eq_none (by omega))) (Option.some_ne_none _)
    have hAppNe : ∀ {α : Type} (l : List α) (x : α) (k : ℕ), k ≠ l.length → (l ++ [x])[k]? = l[k]? :=
      fun l x k hne => by
        by_cases hlt : k < l.length
        · exact List.getElem?_append_left hlt
        · have hge : l.length + 1 ≤ k := by omega
          rw [List.getElem?_eq_none (by simpa using hge), List.getElem?_eq_none (by omega)]
    refine hCont (some idx)
      { w with insts := fun k => if k = idx then some im else w.insts k }
      ((fun k => if k = idx then some instL else sL.1 k), sL.2)
      ((fun k => if k = idx then some (wkgMetaToR (ℓ := ctx.ℓ) im) else sR.1 k),
       (sR.2.1, (sR.2.2.1, (sR.2.2.2.1, (sR.2.2.2.2.1, (sR.2.2.2.2.2.1,
         fun k => if k = idx then some (wkgMetaToOrig (ℓ := ctx.ℓ) im) else sR.2.2.2.2.2.2 k))))))
      σ₁ log₁
      (hInv.ofSameBase hBase hMir' hReach' hWire' hMetaLen' (hBase.symm ▸ hInv.lens)
        (by simpa [hI] using Nat.add_le_add_right hInv.instsLen 1)
        (fun k hk => by
          have := hInv.instsLen
          simpa [show k ≠ idx by omega] using hInv.inst_ge k (by omega))
        fun k => ?_)
    by_cases hk : k = idx
    · subst hk
      exact Or.inr ⟨im, instL, dNew, imNew,
        { w_eq := by simp, sL_eq := by simp, sR_eq := by simp, sRo_eq := by simp
          inst_eq := hI.symm ▸ hIdxEq.symm ▸ List.getElem?_concat_length
          meta_eq := hM.symm ▸ (hIdxEq.trans hInv.metaLen).symm ▸ List.getElem?_concat_length
          hdrL := hHdrL.trans hHdr0.symm, hdrD := hHdrNew.trans hHdr0.symm
          regL := by rw [hSidL, hOrigA], regD := by rw [hSidNew, hOrigA]
          hdr1 := by rw [hHdr1, hHdr0], ackLF := hAckLF
          ackL := hSyncIdx.1.trans hAckF.symm, ackR := hSyncIdx.2.trans hAckF.symm
          bobL := hBobLF.trans hBobF.symm, bobSync := fun _ => hBobF.trans hBobNew.symm }⟩
    · exact (hInv.inst_sync k).of_eq (by simp [hk]) (by simp [hk]) rfl (by simp [hk]) rfl
        (by simp [hk]) (hI ▸ hAppNe _ _ k (hIdxEq ▸ hk))
        (hM ▸ hAppNe _ _ k (hInv.metaLen ▸ hIdxEq ▸ hk))

/-! ### Per-query coupling steps: SM arms (`none`, `send`, `cr`, `dl`, `ij`) -/

private theorem eval_cliBobUpdateStateKeygenExpr {S : Setup} {ℓ : ℕ} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {Γ : List (Ty (e2eSig ℓ))}
    (σVar : Var (.opt recvResultT :: Γ) (cliAdapterKeygenStateTy S ℓ))
    (idxVar : Var (.opt recvResultT :: Γ) .nat)
    (instVar : Var (.opt recvResultT :: Γ) adapterInstMetaT)
    (mRegVar : Var (.opt recvResultT :: Γ) U32) (optRr : Option (RecvResult (Plain ℓ))) (ρ : Env Γ)
    (im : WkgInstMeta) (mRegId : BitVec 32)
    (hInst : Env.get (.cons (optRr.map (recvResultEnc (ℓ := ℓ))) ρ) instVar = wkgMetaToR (ℓ := ℓ) im)
    (hReg : Env.get (.cons (optRr.map (recvResultEnc (ℓ := ℓ))) ρ) mRegVar = mRegId) :
    (cliBobUpdateStateKeygenExpr (decT := decT) (encT := encT) σVar idxVar instVar mRegVar).eval
      (.cons (optRr.map (recvResultEnc (ℓ := ℓ))) ρ) =
      let sR := Env.get (.cons (optRr.map (recvResultEnc (ℓ := ℓ))) ρ) σVar
      let i := Env.get (.cons (optRr.map (recvResultEnc (ℓ := ℓ))) ρ) idxVar
      match optRr with
      | some (.accepted _ _ _) =>
        let newRem := if !im.bobAcc then mRegId else im.bobRemoteRegId
        ((fun j => if j = i then some (wkgMetaToR (ℓ := ℓ) { im with bobRemoteRegId := newRem, bobAcc := true })
          else sR.1 j), sR.2)
      | _ => sR := by
  cases optRr with
  | none => rfl
  | some rr =>
    cases rr with
    | rejected => rfl
    | accepted _ _ _ =>
      simp only [Option.map_some, recvResultEnc] at hInst hReg
      simp only [cliBobUpdateStateKeygenExpr, Option.map_some, recvResultEnc, Expr.eval, Expr.v0,
        env_get_zero, env_get_succ, hInst, hReg]
      rfl

private theorem hopB_step_sm_none (hInv : HopBInv ctx usedOn usedStart w sL sR σ) (i : ℕ)
    (sq : SmBinDom ctx.ℓ) (hNo : ¬ (i < qStart) ∨ w.insts i = none) {contL contR}
    (hCont : ∀ r, contL r w sL σ log =ᵈ contR r sR σ log) :
    HopBStepEq ctx b qStart (β := β) w sL sR σ log (.inr ⟨i, sq⟩) contL contR := by
  have hLNone : ∀ (defV : (CryptoGames.SM.spec BinState (Plain ctx.ℓ) (BitVec 512) Bytes).Range sq)
      (f : WkgState ctx.S → WkgInstMeta → StateT (WkgState ctx.S) (OracleComp (CliSpec ctx)) _),
      ((wkgWithInst qStart i defV f).run w) = pure (defV, w) := fun defV f => by
    unfold wkgWithInst
    rcases hNo with hGe | hNone
    · simp [hGe]
    · by_cases hlt : i < qStart
      · simp [hlt, hNone, StateT.run_bind, StateT.run_get]
      · simp [hlt]
  by_cases hlt : i < qStart
  · dsimp only [HopBStepEq]
    rw [sim_handlerR_sm_lt i hlt sq]
    have hNoneW : w.insts i = none := hNo.resolve_left (not_not.mpr hlt)
    have ⟨hsRNone, hσNone⟩ : sR.1 i = none ∧ σ.insts[i]? = none := by
      rcases hInv.inst_sync i with hN | ⟨_, _, _, _, slot⟩
      · exact ⟨hN.2.2.1, hN.2.2.2.2.1⟩
      · exact absurd (slot.w_eq.symm.trans hNoneW) (Option.some_ne_none _)
    rcases sq with (((_ | _) | ⟨_ | _, c⟩) | ⟨_ | _, c⟩) | _
    all_goals
      try
        dsimp only [runStepL, wkgHandle, smQenc, partyToBool, cliAdapterSmDispatchKeygen]
        dsimp only [cliAdapterTrArmKeygen]
        dsimp only [cliAdapterChArmKeygen]
        dsimp only [cliAdapterDlArmKeygen]
        dsimp only [adapterCrArm]
        simp [hLNone, adapterNoneSmRespExpr, smRdec, Expr.eval, hsRNone]
        exact hCont none
    · dsimp only [runStepL, wkgHandle, smQenc, partyToBool, cliAdapterSmDispatchKeygen,
        cliAdapterDlArmKeygen]
      simp [hLNone, adapterNoneSmRespExpr, smRdec, Expr.eval]
      cases bhShallowSplitWhisper c
      all_goals
        dsimp only
        split_ifs
        all_goals
          simp [logDrvImpl_sm_none log hσNone, bhModelSmDefault, cliAliceUpdateStateKeygenExpr, Expr.eval]
          exact hCont none
    · dsimp only [runStepL, wkgHandle, smQenc, partyToBool, cliAdapterSmDispatchKeygen,
        cliAdapterIjArmKeygen]
      simp [hLNone, adapterNoneSmRespExpr, smRdec, Expr.eval]
      cases bhShallowSplitWhisper c with
      | none => simpa using hCont none
      | some body =>
        dsimp only
        split
        · cases bhDecodePreKeyMsgE body
          all_goals
            try simp only [Option.map_none]
            split_ifs
          all_goals
            simp [logDrvImpl_sm_none log hσNone, bhModelSmDefault, cliAliceUpdateStateKeygenExpr, Expr.eval]
            exact hCont none
        · simpa using hCont none
    · dsimp only [runStepL, wkgHandle, smQenc, partyToBool, cliAdapterSmDispatchKeygen,
        cliAdapterIjArmKeygen]
      simp [hLNone, adapterNoneSmRespExpr, smRdec, Expr.eval, hsRNone]
      cases bhShallowSplitWhisper c with
      | none =>
        cases bhDecodePreKeyMsgE c
        all_goals
          simp only [Option.map_some]
          try split_ifs
        all_goals
          try simp only [simulateQ_map, simulateQ_liftM_query_hopB, StateT.run_map,
            logDrvImpl_sm_none log hσNone, map_pure, pure_bind, bhModelSmDefault, Option.map_none]
          exact hCont none
      | some body =>
        dsimp only
        split
        · cases bhDecodePreKeyMsgE body
          all_goals
            try simp only [Option.map_none]
            split_ifs
          all_goals
            simp only [Option.map_some, simulateQ_map, simulateQ_liftM_query_hopB, StateT.run_map,
              logDrvImpl_sm_none log hσNone, map_pure, pure_bind, bhModelSmDefault, Option.map_none]
            exact hCont none
        · simp only [simulateQ_map, simulateQ_liftM_query_hopB, StateT.run_map,
            logDrvImpl_sm_none log hσNone, map_pure, pure_bind, bhModelSmDefault, Option.map_none]
          exact hCont none
  · have hOob : ∀ {defV : (CryptoGames.SM.spec BinState (Plain ctx.ℓ) (BitVec 512) Bytes).Range sq},
        ((wkgHandle ctx.S ctx.ℓ qStart (.inr ⟨i, sq⟩)).run w) = pure (defV, w) →
        (e2eBhAdapterCodec ctx.S ctx.ℓ).rdec (.inr ⟨i, sq⟩) (.inr (none, (none, none))) = defV →
        HopBStepEq ctx b qStart (β := β) w sL sR σ log (.inr ⟨i, sq⟩) contL contR := fun {defV} hW hDec => by
      dsimp only [HopBStepEq, runStepL, reassocImpl]
      rw [hW, sim_handlerR_game_query_bind]
      simp [e2eBhAdapterCodec, e2eAdapterCodec, cliAdapterHop1KeygenHandle, Expr.eval, hlt,
        adapterNoneSmRespExpr]
      change contL defV w sL σ log =ᵈ
        contR ((e2eBhAdapterCodec ctx.S ctx.ℓ).rdec (.inr ⟨i, sq⟩) (.inr (none, (none, none)))) sR σ log
      rw [hDec]
      exact hCont defV
    rcases sq with (((_ | _) | ⟨_ | _, _⟩) | ⟨_ | _, _⟩) | _
    all_goals exact hOob (hLNone none _) rfl

private theorem hopB_step_sm_send (hInv : HopBInv ctx usedOn usedStart w sL sR σ)
    (i : ℕ) (hlt : i < qStart) {im : WkgInstMeta} (hwi : w.insts i = some im) (p : Party)
    (sq : (Plain ctx.ℓ × Option (BitVec 512)) ⊕ (Plain ctx.ℓ × Plain ctx.ℓ × Option (BitVec 512)))
    {contL : ContL ctx (Option Bytes) β} {contR : ContR ctx (Option Bytes) β}
    (hCont : ∀ res σ' log', HopBInv ctx usedOn usedStart w sL sR σ' →
      contL res w sL σ' log' =ᵈ contR res sR σ' log') :
    match sq with
    | .inl (m, r) => HopBStepEq ctx b qStart (β := β) w sL sR σ log
        (.inr ⟨i, .inl (.inl (.inl (.inl (p, m, r))))⟩) contL contR
    | .inr (m0, m1, r) => HopBStepEq ctx b qStart (β := β) w sL sR σ log
        (.inr ⟨i, .inl (.inl (.inl (.inr (p, m0, m1, r))))⟩) contL contR := by
  obtain ⟨_, instL, _, _, slot⟩ := hInv.slot_of_w_some hwi
  have hSendWrap : ∀ {sq0 : SmDom ctx.ℓ} (p0 : Party)
      (hSend : (∃ m r, sq0 = .inl (.inl (.inl (.inl (p0, m, r))))) ∨
               (∃ m0 m1 r, sq0 = .inl (.inl (.inl (.inr (p0, m0, m1, r))))))
      (hRange : SmRange ctx.ℓ sq0 = Option Bytes) (ct : Bytes) {σ₁ : DrvState ctx} {log₁ : LogList},
      (cast hRange.symm (some ct), (σ₁, log₁)) ∈ support
        ((logDrvImpl ctx (.inr (.inr ⟨i, sq0⟩))).run (σ, log)) →
      E2EPureOp.eval ctx.ℓ .wrapWhisperWire ct = bhShallowWrapWhisper ct ∧
      (match bhDecodePreKeyMsgE (bhWrapSendOut instL .A ct) with
        | some m0 => wirePrekey :: (bhExpectedPreKeyMsg im.randRegIdA im.hdr1 m0.inner).bytes
        | none => bhWrapSendOut instL .A ct) =
      E2EPureOp.eval ctx.ℓ .wrapPreKeyWire (im.randRegIdA, (hdrV (ℓ := ctx.ℓ) im.hdr1, ct)) := by
    intro sq0 p0 hSend hRange ct σ₁ log₁ hm
    have hLen : ct.length ≤ 32 * (ctx.ℓ / 32) + 450 := by
      have hStep : ∃ (d : BHModelInst ctx.S ctx.ℓ) (gs gs' : GameState _ _ _),
          (∃ m r, (some ct, gs') ∈ support
              ((transmitR (InstSch ctx d) (2 + 1) ctx.qep (InstCfg ctx) (p0, m, r)).run gs)) ∨
          (∃ m0 m1 r, (some ct, gs') ∈ support
              ((challR (InstSch ctx d) (2 + 1) ctx.qep (InstCfg ctx) (p0, m0, m1, r)).run gs)) := by
        rcases hSend with ⟨m, r, rfl⟩ | ⟨m0, m1, r, rfl⟩
        · rcases logDrvImpl_sm_nonbob_oracle rfl hm with hdef | ⟨d, gs, gs', _, _, htr⟩
          · cases hdef
          · exact ⟨d, gs, gs', Or.inl ⟨m, r, htr⟩⟩
        · rcases logDrvImpl_sm_nonbob_oracle rfl hm with hdef | ⟨d, gs, gs', _, _, hch⟩
          · cases hdef
          · exact ⟨d, gs, gs', Or.inr ⟨m0, m1, r, hch⟩⟩
      rcases hStep with ⟨d, _, _, hsc⟩
      rcases sm_send_step_support d p0 hsc with ⟨hnone, _⟩ | ⟨s1, _, msg, coins, _, _, _, hct, _⟩
      · cases hnone
      · exact (Option.some.inj hct) ▸ (fixedSpk_send_wire_props d (s1.st p0) msg coins).2.1
    refine ⟨by simpa [e2ePureOps, bhShallowWrapWhisper] using
        e2ePureOps_eval_wrapWhisperWire_lossless ctx.ℓ ct (by omega), ?_⟩
    have hPkw : E2EPureOp.eval ctx.ℓ .wrapPreKeyWire (im.randRegIdA, (hdrV (ℓ := ctx.ℓ) im.hdr1, ct)) =
        if ct.isEmpty then [] else wirePrekey :: (bhExpectedPreKeyMsg im.randRegIdA im.hdr1 ct).bytes := by
      simpa [e2ePureOps, e2eExpectedPreKeyMsg_eq] using
        e2ePureOps_eval_wrapPreKeyWire_lossless ctx.ℓ im.randRegIdA (hdrV (ℓ := ctx.ℓ) im.hdr1) ct (by omega)
    rw [hPkw]
    cases ct with
    | nil => simp [bhWrapSendOut]
    | cons b0 bs =>
      have hInEq : (bhExpectedPreKeyMsg (bhInitRegId instL.sid) instL.hdr (b0 :: bs)).inner = b0 :: bs := rfl
      simp [bhWrapSendOut, bhAlicePreKeyMsgE, slot.ackLF, hInEq]
  rcases sq with ⟨m, r⟩ | ⟨m0, m1, r⟩
  all_goals
    dsimp only [HopBStepEq, wkgHandle]
    rw [runStepL_wkgWithInst hlt hwi, runStepL_sm_bind, sim_handlerR_sm_lt i hlt]
    cases p
  all_goals
    dsimp only [cliAdapterSmDispatchKeygen, smQenc]
    dsimp only [cliAdapterTrArmKeygen]
    dsimp only [cliAdapterChArmKeygen]
    simp [-bind_pure_comp, bhShallowAdapterGameStep, slot.sL_eq, partyEnc, adapterNoneSmRespExpr,
      smRdec, Expr.eval, slot.sR_eq, bind_assoc]
    refine evalDistEq_bind_support _ fun ⟨optCt, σ₁, log₁⟩ hm => ?_
    have hInv1 := hopBInv_after_sm_same hInv i _ hm (Or.inl rfl)
    cases optCt with
    | none =>
      simp
      exact hCont none σ₁ log₁ hInv1
    | some ct =>
      obtain ⟨hWh, hPk⟩ := hSendWrap _ (by first | exact Or.inl ⟨_, _, rfl⟩ | exact Or.inr ⟨_, _, _, rfl⟩) rfl ct hm
      simp [-bind_pure_comp, wkgMetaToR, hWh]
      first
      | exact hCont _ σ₁ log₁ hInv1
      | cases hAck : im.aliceAcked with
        | true =>
          simp [slot.ackL, slot.ackR, hAck]
          exact hCont _ σ₁ log₁ hInv1
        | false =>
          simp only [slot.ackL, slot.ackR, hAck, Bool.false_eq_true, ↓reduceIte, ← hPk]
          cases bhDecodePreKeyMsgE (bhWrapSendOut instL .A ct)
          all_goals simpa using hCont _ σ₁ log₁ hInv1

private theorem hopB_step_sm_cr (hInv : HopBInv ctx usedOn usedStart w sL sR σ)
    (i : ℕ) (hlt : i < qStart) {im : WkgInstMeta} (hwi : w.insts i = some im) (p : Party)
    {contL contR}
    (hCont : ∀ res σ' log', HopBInv ctx usedOn usedStart w sL sR σ' →
      contL res w sL σ' log' =ᵈ contR res sR σ' log') :
    HopBStepEq ctx b qStart (β := β) w sL sR σ log (.inr ⟨i, .inr p⟩) contL contR := by
  obtain ⟨_, instL, _, _, slot⟩ := hInv.slot_of_w_some hwi
  have hGProp : ∀ (p0 : Party) {g : GhostState Bytes} {σ₁ log₁},
      (some g, (σ₁, log₁)) ∈ support ((logDrvImpl ctx (.inr (.inr ⟨i, .inr p0⟩))).run (σ, log)) →
      PartyReachInv ctx.C ctx.K g ∧ g.party = p0 := fun p0 {_ _ _} hm => by
    rcases logDrvImpl_sm_nonbob_oracle rfl hm with hdef | ⟨d, gs, gs', hd, hgs, hcr⟩
    · cases hdef
    · unfold oracleImplR corrR at hcr
      simp only [QueryImpl.add_apply, StateT.run_bind, StateT.run_get, pure_bind] at hcr
      split_ifs at hcr
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hcr
        cases (Prod.mk.inj hcr).1
      · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
          support_pure, Set.mem_singleton_iff] at hcr
        obtain rfl := Option.some.inj (Prod.mk.inj hcr).1
        exact ⟨(hInv.reach d (List.mem_of_getElem? hd) gs hgs).party p0,
          (hInv.wire d (List.mem_of_getElem? hd) gs hgs).2 p0⟩
  dsimp only [HopBStepEq, wkgHandle]
  rw [runStepL_wkgWithInst hlt hwi, runStepL_sm_bind, sim_handlerR_sm_lt i hlt]
  cases p
  all_goals
    simp [-bind_pure_comp, bhShallowAdapterGameStep, slot.sL_eq, smQenc, partyEnc,
      cliAdapterSmDispatchKeygen, adapterCrArm, adapterNoneSmRespExpr, smRdec, Expr.eval,
      slot.sR_eq, bind_assoc]
    refine evalDistEq_bind_support _ fun ⟨optG, σ₁, log₁⟩ hm => ?_
    have hInv1 := hopBInv_after_sm_same hInv i _ hm (Or.inl rfl)
    cases optG with
    | none =>
      simp
      exact hCont none σ₁ log₁ hInv1
    | some g =>
      obtain ⟨hPR, hPty⟩ := hGProp _ hm
      have hEq := cr_rewrap_eq_e2eEncodeSessionRecord (ℓ := ctx.ℓ) im instL _ g hPR hPty
      simp [-bind_pure_comp, wkgMetaToR]
      dsimp only [E2EPureOp.eval]
      dsimp only at hEq ⊢
      rw [hEq]
      exact hCont _ σ₁ log₁ hInv1

private theorem hopB_alice_recv_pt (hInv : HopBInv ctx usedOn usedStart w sL sR σ)
    {i : ℕ} {im : WkgInstMeta} (hwi : w.insts i = some im) {sq : SmDom ctx.ℓ}
    (hNotBob : (!bhIsBobRecvSMQuery sq) = true)
    (hRange : SmRange ctx.ℓ sq = Option (RecvResult (Plain ctx.ℓ)))
    (optRr : Option (RecvResult (Plain ctx.ℓ)))
    (hm : (cast hRange.symm optRr, (σ₁, log₁)) ∈ support ((logDrvImpl ctx (.inr (.inr ⟨i, sq⟩))).run (σ, log)))
    {mW : StateT (WkgState ctx.S) (OracleComp (CliSpec ctx)) (Option (RecvResult (Plain ctx.ℓ)))}
    {sL1 : CliAdapterState ctx.S} {sR1 : RState ctx}
    {contL : ContL ctx (Option (RecvResult (Plain ctx.ℓ))) β}
    {contR : ContR ctx (Option (RecvResult (Plain ctx.ℓ))) β}
    (hCont : ∀ res w' sL' sR' σ' log', HopBInv ctx usedOn usedStart w' sL' sR' σ' →
      contL res w' sL' σ' log' =ᵈ contR res sR' σ' log')
    (hAcc : ∀ t k m, optRr = some (.accepted t k m) →
      mW = (do
        set { w with insts := fun j => if j = i then some { im with aliceAcked := true } else w.insts j }
        return some (.accepted t k m)) ∧
      sL1 = (sL.1, ((fun j => if j = i then true else sL.2.1 j), sL.2.2)) ∧
      sR1 = (sR.1, ((fun j => if j = i then true else sR.2.1 j), sR.2.2)) := by
      exact fun _ _ _ h => h.symm ▸ ⟨rfl, rfl, rfl⟩)
    (hNone : optRr = none → mW = pure none ∧ sL1 = sL ∧ sR1 = sR := by
      exact fun h => h.symm ▸ ⟨rfl, rfl, rfl⟩)
    (hRej : optRr = some .rejected → mW = pure (some .rejected) ∧ sL1 = sL ∧ sR1 = sR := by
      exact fun h => h.symm ▸ ⟨rfl, rfl, rfl⟩) :
    runStepL ctx mW w sL1 σ₁ log₁ contL =ᵈ contR optRr sR1 σ₁ log₁ := by
  have hSame := hopBInv_after_sm_same hInv i sq hm (Or.inl hNotBob)
  cases optRr with
  | none =>
    obtain ⟨hW, hL, hR⟩ := hNone rfl
    rw [hW, hL, hR, runStepL_pure]
    exact hCont none w sL sR σ₁ log₁ hSame
  | some rr =>
    cases rr with
    | rejected =>
      obtain ⟨hW, hL, hR⟩ := hRej rfl
      rw [hW, hL, hR, runStepL_pure]
      exact hCont (some .rejected) w sL sR σ₁ log₁ hSame
    | accepted t k m =>
      obtain ⟨hW, hL, hR⟩ := hAcc t k m rfl
      rw [hW, hL, hR, runStepL_set_pure]
      obtain ⟨hiLt, instL, d, drvIm, slot⟩ := hSame.slot_of_w_some hwi
      exact hCont (some (.accepted t k m)) _ _ _ σ₁ log₁
        (hSame.ofSmAt i rfl rfl hSame.reach hSame.wire rfl rfl (fun j hj => by simp [hj]) (Or.inl hiLt)
          (Or.inr ⟨{ im with aliceAcked := true }, instL, d, drvIm, { slot with
            w_eq := by simp, sR_eq := by simpa [wkgMetaToR] using slot.sR_eq
            sRo_eq := by simpa [wkgMetaToOrig] using slot.sRo_eq
            ackL := by simp, ackR := by simp }⟩))

private theorem hopB_step_sm_dl_A (hInv : HopBInv ctx usedOn usedStart w sL sR σ)
    (i : ℕ) (hlt : i < qStart) {im : WkgInstMeta} (hwi : w.insts i = some im) (c : Bytes)
    {contL contR}
    (hCont : ∀ res w' sL' sR' σ' log', HopBInv ctx usedOn usedStart w' sL' sR' σ' →
      contL res w' sL' σ' log' =ᵈ contR res sR' σ' log') :
    HopBStepEq ctx b qStart (β := β) w sL sR σ log (.inr ⟨i, .inl (.inl (.inr (.A, c)))⟩) contL contR := by
  dsimp only [HopBStepEq, wkgHandle]
  rw [runStepL_wkgWithInst hlt hwi, runStepL_sm_bind, sim_handlerR_sm_lt i hlt]
  simp [-bind_pure_comp, smQenc, partyToBool, bhShallowAdapterGameStep, cliAdapterSmDispatchKeygen,
    cliAdapterDlArmKeygen, adapterNoneSmRespExpr, smRdec, Expr.eval]
  cases bhShallowSplitWhisper c with
  | none =>
    cases c with
    | nil =>
      simp [-bind_pure_comp, bhShallowWrapWhisper, bhShallowSplitWhisper, bind_assoc]
      exact evalDistEq_bind_support _ fun ⟨optRr, _, _⟩ hm =>
        hopB_alice_recv_pt hInv hwi rfl rfl optRr hm hCont
          (hAcc := fun t k m h => absurd h (logDrvImpl_alice_recv_not_accepted (Or.inl rfl) rfl hm t k m))
    | cons _ _ =>
      simp [bhShallowWrapWhisper, bhShallowSplitWhisper]
      exact hCont none w sL sR σ log hInv
  | some body =>
    cases body with
    | nil =>
      simp [bhShallowSplitWhisper]
      exact hCont none w sL sR σ log hInv
    | cons b0 bs =>
      simp [-bind_pure_comp, bhShallowWrapWhisper, bhShallowSplitWhisper, bind_assoc]
      exact evalDistEq_bind_support _ fun ⟨optRr, _, _⟩ hm =>
        hopB_alice_recv_pt hInv hwi rfl rfl optRr hm hCont

private theorem hopB_step_sm_ij_A (hInv : HopBInv ctx usedOn usedStart w sL sR σ)
    (i : ℕ) (hlt : i < qStart) {im : WkgInstMeta} (hwi : w.insts i = some im) (c : Bytes)
    {contL contR}
    (hCont : ∀ res w' sL' sR' σ' log', HopBInv ctx usedOn usedStart w' sL' sR' σ' →
      contL res w' sL' σ' log' =ᵈ contR res sR' σ' log') :
    HopBStepEq ctx b qStart (β := β) w sL sR σ log (.inr ⟨i, .inl (.inr (.A, c))⟩) contL contR := by
  dsimp only [HopBStepEq, wkgHandle]
  rw [runStepL_wkgWithInst hlt hwi, runStepL_sm_bind, sim_handlerR_sm_lt i hlt]
  simp [-bind_pure_comp, smQenc, partyToBool, bhShallowAdapterGameStep, cliAdapterSmDispatchKeygen,
    cliAdapterIjArmKeygen, adapterNoneSmRespExpr, smRdec, Expr.eval]
  cases hsp : bhShallowSplitWhisper c with
  | none =>
    simp
    exact hCont none w sL sR σ log hInv
  | some body =>
    dsimp only
    rw [eval_capOk_eq _ _ (c := c) (by simp [Expr.eval])]
    by_cases hcap : c.length ≤ stdinCapBytes ∧ shortCiphertext c = true
    · simp only [hcap, bhShallowParsePreKey]
      cases bhDecodePreKeyMsgE body with
      | none =>
        cases body with
        | nil =>
          have hcEq : c = [wireWhisper] := by
            cases c with
            | nil => cases hsp
            | cons t tl =>
              simp only [bhShallowSplitWhisper, Option.ite_none_right_eq_some, Option.some.injEq] at hsp
              rw [hsp.2, beq_iff_eq.mp hsp.1]
          simp [-bind_pure_comp, bind_assoc]
          rw [logDrvImpl_ij_wrapWhisperWire_eq hInv.wire log i .A c]
          exact evalDistEq_bind_support _ fun ⟨optRr, _, _⟩ hm =>
            hopB_alice_recv_pt hInv hwi rfl rfl optRr hm hCont
              (hAcc := fun t k m h => absurd h
                (logDrvImpl_alice_recv_not_accepted (Or.inr ⟨[wireWhisper], rfl⟩) rfl (hcEq ▸ hm) t k m))
        | cons b0 bs =>
          simp [-bind_pure_comp, bhShallowWrapWhisper, bhShallowSplitWhisper, bind_assoc]
          exact evalDistEq_bind_support _ fun ⟨optRr, _, _⟩ hm =>
            hopB_alice_recv_pt hInv hwi rfl rfl optRr hm hCont
      | some _ =>
        simp [-bind_pure_comp, bind_assoc]
        rw [logDrvImpl_ij_wrapWhisperWire_eq hInv.wire log i .A body]
        exact evalDistEq_bind_support _ fun ⟨optRr, _, _⟩ hm =>
          hopB_alice_recv_pt hInv hwi rfl rfl optRr hm hCont
    · simp [hcap]
      exact hCont none w sL sR σ log hInv

/-! ### Bob `.dl` / `.ij` helper lemmas and coupling steps -/

private theorem bhPartneredInnerBytes_some {bobAcc : Bool} {regIdA : BitVec 32}
    {hdr : HandshakeHdr} {c inner : Bytes} {m : PreKeyMessageFields}
    (hdec : bhDecodePreKeyMsgE c = some m)
    (hpart : bhPartneredInnerBytes bobAcc regIdA hdr c = some inner) :
    inner = m.inner ∧ (bobAcc = true → bhHdrOfPreKeyMsg m = hdr) := by
  unfold bhPartneredInnerBytes at hpart
  rw [hdec] at hpart
  cases bobAcc with
  | false =>
    simp only [Bool.not_false, ↓reduceIte] at hpart
    split_ifs at hpart
    exact ⟨(Option.some.inj hpart).symm, fun h => nomatch h⟩
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpart
    split_ifs at hpart with hh
    exact ⟨(Option.some.inj hpart).symm, fun _ => beq_iff_eq.mp hh⟩

private theorem logDrvImpl_dl_bob_corr_abort (i : ℕ) {d : BHModelInst ctx.S ctx.ℓ}
    {drvIm : ModelDriverInstanceMeta ctx.S}
    (hClean : bhE2EDrvInstClean σ i = true) (hd : σ.insts[i]? = some d)
    (him : σ.instMeta[i]? = some drvIm) (hAcc : drvIm.bobAccepted = false)
    (hCorr : bhE2EInstIkACorr σ d = true) (c : Bytes) :
    (logDrvImpl ctx (.inr (.inr ⟨i, .inl (.inl (.inr (.B, c)))⟩))).run (σ, log) =
      let im' := { drvIm with bobAccepted := true, ikACorrAtAccept := true }
      pure (none, ({ σ with instMeta := σ.instMeta.set i im' }, log)) := by
  rw [logDrvImpl_sm_eq]
  simp [hClean, hd, him, hAcc, hCorr, bhIsBobRecvSMQuery, bhModelSmDefault]

private theorem logDrvImpl_dl_bob_none_of_bad_inner (hWire : DrvWirePartyInv σ) (i : ℕ)
    {d : BHModelInst ctx.S ctx.ℓ} {drvIm : ModelDriverInstanceMeta ctx.S}
    (hd : σ.insts[i]? = some d) (him : σ.instMeta[i]? = some drvIm)
    (hNoAbort : bhE2EDrvInstClean σ i = true →
      (!drvIm.bobAccepted && bhE2EInstIkACorr σ d) = false)
    (c' : Bytes)
    (hBad : bhE2EDrvInstClean σ i = true →
      ∀ c'',
        ((bhDecodePreKeyMsgE c' = none ∧ drvIm.bobAccepted = true ∧ c'' = c') ∨
         (∃ m', bhDecodePreKeyMsgE c' = some m' ∧ c'' = m'.inner)) →
        (∃ rest, c'' = wirePrekey :: rest) ∨ 32 * (ctx.ℓ / 32) + 450 < c''.length) :
    (logDrvImpl ctx (.inr (.inr ⟨i, .inl (.inl (.inr (.B, c')))⟩))).run (σ, log) =
      pure (none, (σ, log)) := by
  rw [logDrvImpl_sm_eq]
  cases hCl : bhE2EDrvInstClean σ i with
  | false => simp [bhModelSmDefault]
  | true =>
    have hNo : (!drvIm.bobAccepted && true && bhE2EInstIkACorr σ d) = false := by
      simpa [Bool.and_true] using hNoAbort hCl
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hd, him,
      bhIsBobRecvSMQuery, hNo, bhModelSmDefault]
    cases hgs : d.gs with
    | none => rfl
    | some gs =>
      cases hq' : bhSmInnerQuery? d drvIm.bobAccepted (.inl (.inl (.inr (.B, c')))) with
      | none => rfl
      | some q' =>
        obtain ⟨c'', rfl, hCond⟩ := bhSmInnerQuery?_bob_dl hq'
        have hc'' : gs.inTransit .A c'' = none := by
          have hW := hWire d (List.mem_of_getElem? hd) gs hgs
          refine inTransit_eq_none_of_not_mem .A c'' fun rec_ hmem hct => ?_
          rcases hBad hCl c'' hCond with ⟨rest, rfl⟩ | hgt
          · exact ((hW.1 rec_ hmem).2 (hct ▸ List.cons_ne_nil _ _)).2 rest hct
          · have hok := (hW.1 rec_ hmem).1
            rw [hct] at hok
            omega
        have hDel : WriterT.run ((deliverRM (smSchemeCoinLogged (InstSch ctx d)) (InstCfg ctx) (.B, c'')).run gs) =
            pure ((none, gs), []) := by
          unfold deliverRM
          simp only [StateT.run_bind, StateT.run_get, pure_bind]
          cases gs.win with
          | false => simp [hc'', Party.other, WriterT.run_pure, List.empty_eq]
          | true => simp [WriterT.run_pure, List.empty_eq]
        unfold smStepRunInst
        change (fun x => _) <$>
            WriterT.run ((deliverRM (smSchemeCoinLogged (InstSch ctx d)) (InstCfg ctx) (.B, c'')).run gs) = _
        rw [hDel]
        simp [bhUnpackSmResp, bhPackSmResp, bhIsBobAcceptSMResp, list_set_inst_gs_self hd hgs,
          list_set_self_of_getElem? him]

private theorem hopB_bob_discard_ij (hInv : HopBInv ctx usedOn usedStart w sL sR σ) (i : ℕ)
    (qL : SmDom ctx.ℓ)
    (hqL : (qL = .inl (.inl (.inr (.B, []))) ∧ ∃ instL, sL.1 i = some instL) ∨
      qL = .inl (.inr (.B, [])))
    (x : Bytes)
    {contL : ContL ctx (Option (RecvResult (Plain ctx.ℓ))) β}
    {contR : ContR ctx (Option (RecvResult (Plain ctx.ℓ))) β}
    (hCont : ∀ σ', HopBInv ctx usedOn usedStart w sL sR σ' →
      contL none w sL σ' log =ᵈ contR none sR σ' log) :
    runStepL ctx (do
      let _ ← StateT.lift (query (spec := CliSpec ctx) (.inr ⟨i, qL⟩))
      return none) w sL σ log contL =ᵈ
    ((logDrvImpl ctx (.inr (.inr ⟨i, .inl (.inr (.B, E2EPureOp.eval ctx.ℓ .wrapWhisperWire x))⟩))).run
      (σ, log) >>= fun st => contR none sR st.2.1 st.2.2) := by
  rw [runStepL_sm_bind]
  have hInvD : HopBInv ctx usedOn usedStart w sL sR (bobDiscardState σ i) := by
    unfold bobDiscardState
    split_ifs
    · exact hInv
    · cases hd : σ.insts[i]? with
      | none => exact hInv
      | some d =>
        cases him : σ.instMeta[i]? with
        | none => exact hInv
        | some drvIm =>
          dsimp only
          split_ifs
          · rcases hInv.inst_sync i with hNone | ⟨im0, instL, d0, _, slot⟩
            · rw [hd] at hNone
              cases hNone.2.2.2.2.1
            · exact hInv.ofSmAt i rfl rfl hInv.reach hInv.wire rfl List.length_set
                (fun j hj => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.getElem?_set_ne hj.symm⟩)
                (Or.inr ⟨rfl, rfl, rfl, rfl⟩)
                (Or.inr ⟨im0, instL, d0, { drvIm with bobAccepted := true, ikACorrAtAccept := true },
                  { slot with
                      meta_eq := List.getElem?_set_self (List.getElem?_eq_some_iff.mp him).1,
                      bobSync := fun hF => nomatch hF }⟩)
          · exact hInv
  have hWrapCase : E2EPureOp.eval ctx.ℓ .wrapWhisperWire x = [] ∨
      ∃ r, E2EPureOp.eval ctx.ℓ .wrapWhisperWire x = wireWhisper :: r := by
    cases x with
    | nil => exact Or.inl rfl
    | cons b bs => exact Or.inr (wrapWhisperWire_cons ctx.ℓ b bs)
  have hBoth := ((logDrvImpl_ij_bob_discard_evalDistEq (ctx := ctx) log i
      (c := bhShallowWrapWhisper []) (Or.inl rfl)
      (fun st => contL none w sL st.1 st.2)).trans
    (hCont _ hInvD)).trans
    (logDrvImpl_ij_bob_discard_evalDistEq (ctx := ctx) log i hWrapCase
      (fun st => contR none sR st.1 st.2)).symm
  rcases hqL with ⟨rfl, _, hsL⟩ | rfl
  · simpa [-bind_pure_comp, bhShallowAdapterGameStep, hsL, bhShallowParsePreKey,
      bhShallowSplitWhisper, bind_assoc] using hBoth
  · simpa [-bind_pure_comp, bhShallowAdapterGameStep, bhShallowParsePreKey,
      bhShallowSplitWhisper, bind_assoc] using hBoth

private theorem hopB_bob_same_bind (hInv : HopBInv ctx usedOn usedStart w sL sR σ)
    {i : ℕ} {im : WkgInstMeta} (hwi : w.insts i = some im) {sq : SmDom ctx.ℓ}
    (hRange : SmRange ctx.ℓ sq = Option (RecvResult (Plain ctx.ℓ)))
    (f : Option (RecvResult (Plain ctx.ℓ)) → Option (RecvResult (Plain ctx.ℓ)))
    (hSafe : im.bobAcc = true ∨
      (∃ c, sq = .inl (.inl (.inr (.B, c))) ∧ bhDecodePreKeyMsgE c = none) ∨
      (∃ c, sq = .inl (.inr (.B, c)) ∧ bhDecodePreKeyMsgE c = none))
    {contL : ContL ctx (Option (RecvResult (Plain ctx.ℓ))) β}
    {contR : ContR ctx (Option (RecvResult (Plain ctx.ℓ))) β}
    (hCont : ∀ res σ' log', HopBInv ctx usedOn usedStart w sL sR σ' →
      contL res w sL σ' log' =ᵈ contR res sR σ' log') :
    ((logDrvImpl ctx (.inr (.inr ⟨i, sq⟩))).run (σ, log) >>=
      fun x => contL (f (cast hRange x.1)) w sL x.2.1 x.2.2) =ᵈ
    ((logDrvImpl ctx (.inr (.inr ⟨i, sq⟩))).run (σ, log) >>=
      fun x => contR (f (cast hRange x.1)) sR x.2.1 x.2.2) := by
  refine evalDistEq_bind_support _ fun ⟨_, σ₁, log₁⟩ hm =>
    hCont _ σ₁ log₁ (hopBInv_after_sm_same hInv i sq hm ?_)
  rcases hSafe with hBob | hDl | hIj
  · exact Or.inr (Or.inl fun _ hw' => Option.some.inj (hw'.symm.trans hwi) ▸ hBob)
  · exact Or.inr (Or.inr (Or.inl hDl))
  · exact Or.inr (Or.inr (Or.inr hIj))

private theorem hopB_bob_ij_wrap_eq (hInv : HopBInv ctx usedOn usedStart w sL sR σ) (i : ℕ)
    (x : Bytes) (keepRes : Bool)
    {contL : ContL ctx (Option (RecvResult (Plain ctx.ℓ))) β}
    {contR : ContR ctx (Option (RecvResult (Plain ctx.ℓ))) β}
    (hCont : ∀ res σ' log', HopBInv ctx usedOn usedStart w sL sR σ' →
      contL res w sL σ' log' =ᵈ contR res sR σ' log') :
    ((logDrvImpl ctx (.inr (.inr ⟨i, .inl (.inr (.B, bhShallowWrapWhisper x))⟩))).run (σ, log) >>=
      fun y => contL (if keepRes then y.1 else none) w sL y.2.1 y.2.2) =ᵈ
    ((logDrvImpl ctx (.inr (.inr ⟨i, .inl (.inr (.B, E2EPureOp.eval ctx.ℓ .wrapWhisperWire x))⟩))).run
      (σ, log) >>= fun y => contR (if keepRes then y.1 else none) sR y.2.1 y.2.2) := by
  rw [logDrvImpl_ij_wrapWhisperWire_eq hInv.wire log i .B x]
  have hDecNone : bhDecodePreKeyMsgE (bhShallowWrapWhisper x) = none := by
    cases x with
    | nil => rfl
    | cons b bs => exact bhDecodePreKeyMsgE_wireWhisper_cons (b :: bs)
  exact evalDistEq_bind_support _ fun ⟨_, σ₁, log₁⟩ hm =>
    hCont _ σ₁ log₁ (hopBInv_after_sm_same hInv i _ hm (Or.inr (Or.inr (Or.inr ⟨_, rfl, hDecNone⟩))))

private theorem hopB_step_sm_dl_B (hInv : HopBInv ctx usedOn usedStart w sL sR σ)
    (i : ℕ) (hlt : i < qStart) {im : WkgInstMeta} (hwi : w.insts i = some im) (c : Bytes)
    {contL contR}
    (hCont : ∀ res w' sL' sR' σ' log', HopBInv ctx usedOn usedStart w' sL' sR' σ' →
      contL res w' sL' σ' log' =ᵈ contR res sR' σ' log') :
    HopBStepEq ctx b qStart (β := β) w sL sR σ log (.inr ⟨i, .inl (.inl (.inr (.B, c)))⟩) contL contR := by
  obtain ⟨_, instL, d, drvIm, slot⟩ := hInv.slot_of_w_some hwi
  have hContSame : ∀ res σ' log', HopBInv ctx usedOn usedStart w sL sR σ' →
      contL res w sL σ' log' =ᵈ contR res sR σ' log' := fun res σ' log' => hCont res w sL sR σ' log'
  dsimp only [HopBStepEq, wkgHandle]
  rw [runStepL_wkgWithInst hlt hwi, sim_handlerR_sm_lt i hlt]
  conv_rhs =>
    simp [-bind_pure_comp, smQenc, partyToBool, cliAdapterSmDispatchKeygen, cliAdapterDlArmKeygen,
      adapterNoneSmRespExpr, smRdec, Expr.eval, slot.sR_eq, slot.sRo_eq]
  cases hdec : bhDecodePreKeyMsgE c with
  | none =>
    dsimp only
    rw [runStepL_sm]
    simp [-bind_pure_comp, bhShallowAdapterGameStep, bhShallowParsePreKey, slot.sL_eq, hdec]
    cases bhShallowSplitWhisper c with
    | none =>
      simp [-bind_pure_comp, bind_assoc]
      exact hopB_bob_ij_wrap_eq hInv i c false hContSame
    | some body =>
      dsimp only
      cases hdecB : bhDecodePreKeyMsgE body with
      | none =>
        cases body with
        | nil =>
          simp [-bind_pure_comp, bind_assoc]
          exact hopB_bob_ij_wrap_eq hInv i [] false hContSame
        | cons b0 bs =>
          simp [-bind_pure_comp, bhShallowWrapWhisper, bhShallowSplitWhisper, bind_assoc]
          exact hopB_bob_same_bind hInv hwi rfl id (Or.inr (Or.inl ⟨_, rfl, hdecB⟩)) hContSame
      | some _ =>
        simp [-bind_pure_comp, bind_assoc]
        exact hopB_bob_same_bind hInv hwi rfl (fun _ => none) (Or.inr (Or.inr ⟨c, rfl, hdec⟩)) hContSame
  | some m =>
    dsimp only
    cases hEmpty : m.inner.isEmpty with
    | true =>
      have hNil : m.inner = [] := List.isEmpty_iff.mp hEmpty
      have hDisc := hopB_bob_discard_ij hInv i _ (Or.inl ⟨rfl, instL, slot.sL_eq⟩) []
        fun σ' => hContSame none σ' log
      cases hPart : bhPartneredInnerBytes im.bobAcc im.randRegIdA im.hdr1 c with
      | none =>
        conv_rhs => simp [-bind_pure_comp, hNil, bind_assoc]
        exact hDisc
      | some innerB =>
        obtain ⟨rfl, _⟩ := bhPartneredInnerBytes_some hdec hPart
        simp only [hNil, List.isEmpty_nil, ↓reduceIte]
        conv_rhs => simp [-bind_pure_comp, hNil, bind_assoc]
        exact hDisc
    | false =>
      have hInnerNe : m.inner ≠ [] := fun hnil => by simp [hnil] at hEmpty
      conv_rhs => simp [-bind_pure_comp, hInnerNe, wkgMetaToR]
      cases hPart : bhPartneredInnerBytes im.bobAcc im.randRegIdA im.hdr1 c with
      | none =>
        dsimp only
        conv_rhs => simp [-bind_pure_comp, hPart, bind_assoc]
        exact hopB_bob_discard_ij hInv i _ (Or.inl ⟨rfl, instL, slot.sL_eq⟩) c
          fun σ' => hContSame none σ' log
      | some innerB =>
        obtain ⟨rfl, hHdrMatch⟩ := bhPartneredInnerBytes_some hdec hPart
        let c0 : Bytes := wirePrekey :: (bhExpectedPreKeyMsg im.origRegIdA im.hdr0 m.inner).bytes
        let c0R : Bytes := E2EPureOp.eval ctx.ℓ .wrapPreKeyWire
          (im.origRegIdA, (hdrV (ℓ := ctx.ℓ) im.hdr0, m.inner))
        have hC0REqC0 :
            (logDrvImpl ctx (.inr (.inr ⟨i, .inl (.inl (.inr (.B, c0R)))⟩))).run (σ, log) =
            (logDrvImpl ctx (.inr (.inr ⟨i, .inl (.inl (.inr (.B, c0)))⟩))).run (σ, log) := by
          by_cases hLen : m.inner.length ≤ 32 * (ctx.ℓ / 32) + 512
          · rw [show c0R = c0 by
              simpa [c0R, c0, e2ePureOps, hEmpty, e2eExpectedPreKeyMsg_eq] using
                e2ePureOps_eval_wrapPreKeyWire_lossless ctx.ℓ im.origRegIdA
                  (hdrV (ℓ := ctx.ℓ) im.hdr0) m.inner hLen]
          · cases hCl : bhE2EDrvInstClean σ i with
            | false => simp [logDrvImpl_sm_unclean hCl, bhModelSmDefault]
            | true =>
              cases hAb : (!drvIm.bobAccepted && bhE2EInstIkACorr σ d) with
              | true =>
                obtain ⟨hDrvF, hCorr⟩ := Bool.and_eq_true_iff.mp hAb
                rw [logDrvImpl_dl_bob_corr_abort i hCl slot.inst_eq slot.meta_eq
                      (by simpa using hDrvF) hCorr c0R,
                  logDrvImpl_dl_bob_corr_abort i hCl slot.inst_eq slot.meta_eq
                      (by simpa using hDrvF) hCorr c0]
              | false =>
                have hc0REq : c0R = c0.take (32 * (2 * (ctx.ℓ / 32) + 84)) := by
                  dsimp only [c0R, c0, E2EPureOp.eval]
                  simp [hEmpty, e2eExpectedPreKeyMsg_eq]
                have hC0RHead : ∃ rest, c0R = wirePrekey :: rest := by
                  rw [hc0REq, show 32 * (2 * (ctx.ℓ / 32) + 84) = (32 * (2 * (ctx.ℓ / 32) + 84) - 1) + 1 by omega,
                    List.take_succ_cons]
                  exact ⟨_, rfl⟩
                have hBadLen : ∀ (c' : Bytes), (∃ rest, c' = wirePrekey :: rest) →
                    (∀ m', bhDecodePreKeyMsgE c' = some m' → m'.inner = m.inner) →
                    (logDrvImpl ctx (.inr (.inr ⟨i, .inl (.inl (.inr (.B, c')))⟩))).run (σ, log) =
                      pure (none, (σ, log)) := fun c' hHd hIn =>
                  logDrvImpl_dl_bob_none_of_bad_inner (log := log) hInv.wire i slot.inst_eq slot.meta_eq
                    (fun _ => hAb) c' fun _ c'' hc'' => by
                      rcases hc'' with ⟨_, _, rfl⟩ | ⟨m', hm', rfl⟩
                      · exact Or.inl hHd
                      · exact Or.inr (hIn m' hm' ▸ by omega)
                rw [hBadLen c0R hC0RHead fun m' hm' => by
                    have happ : (wirePrekey :: m'.bytes) ++ c0.drop (32 * (2 * (ctx.ℓ / 32) + 84)) = c0 := by
                      rw [← bhDecodePreKeyMsgE_eq_bytes (hc0REq ▸ hm'), List.take_append_drop]
                    have h1 := (happ ▸ bhDecodePreKeyMsgERaw_wirePrekey_append m' _).symm.trans
                      (by simpa only [c0, List.append_nil] using
                        bhDecodePreKeyMsgERaw_wirePrekey_append (bhExpectedPreKeyMsg im.origRegIdA im.hdr0 m.inner) [])
                    rw [Option.some.inj h1]
                    rfl,
                  hBadLen c0 ⟨_, rfl⟩ fun _ hm' => (Option.some.inj (by simpa [c0] using hm')) ▸ rfl]
        simp only [hEmpty, Bool.false_eq_true, ↓reduceIte]
        conv_rhs =>
          simp [-bind_pure_comp, hPart, wkgMetaToOrig, bind_assoc]
          change ((logDrvImpl ctx (.inr (.inr ⟨i, .inl (.inl (.inr (.B, c0R)))⟩))).run (σ, log) >>= _)
        rw [hC0REqC0]
        cases hBob : im.bobAcc with
        | false =>
          have hC0In : (bhExpectedPreKeyMsg im.origRegIdA im.hdr0 m.inner).inner = m.inner := rfl
          simp only [Bool.not_false, ↓reduceIte]
          rw [runStepL_sm_bind]
          simp [-bind_pure_comp, bhShallowAdapterGameStep, bhShallowParsePreKey, slot.sL_eq, hC0In,
            bhShallowWrapWhisper, bhShallowSplitWhisper, hEmpty, bind_assoc]
          refine evalDistEq_bind_support _ fun ⟨optRr, σ₁, log₁⟩ hm => ?_
          have hBobUp := hopBInv_after_sm_bob_preacc hInv hwi slot.sL_eq hBob c0 m.regId hm
          rw [eval_cliBobUpdateStateKeygenExpr (im := im) (mRegId := m.regId)
            (hInst := by simp [wkgMetaToR, hBob]) (hReg := by simp)]
          simp only [env_get_zero, env_get_succ, hBob, Bool.not_false, ↓reduceIte]
          rcases optRr with _ | _ | ⟨t, k, msg⟩
          all_goals simpa [-bind_pure_comp] using hCont _ _ _ _ σ₁ log₁ hBobUp
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hBobSyncT : ∀ hCl : bhE2EDrvInstClean σ i = true, drvIm.bobAccepted = true := fun hCl => by
            have hikF : drvIm.ikACorrAtAccept = false := by
              unfold bhE2EDrvInstClean at hCl
              rw [slot.inst_eq, slot.meta_eq] at hCl
              exact Bool.eq_false_iff.mpr fun h1 => by simp [h1] at hCl
            exact (slot.bobSync hikF).symm.trans hBob
          have hNoAbT : bhE2EDrvInstClean σ i = true →
              (!drvIm.bobAccepted && bhE2EInstIkACorr σ d) = false := fun hCl => by simp [hBobSyncT hCl]
          have hC0Hdr : bhHdrOfPreKeyMsg (bhExpectedPreKeyMsg im.origRegIdA im.hdr0 m.inner) = d.hdr :=
            (bhHdrOfPreKeyMsg_expected_of_match im.origRegIdA im.hdr0 m m.inner
              (slot.hdr1 ▸ hHdrMatch hBob)).trans slot.hdrD.symm
          cases hPkIn : (bhDecodePreKeyMsgE m.inner).isSome with
          | true =>
            simp only [↓reduceIte]
            rw [runStepL_sm_bind]
            simp [-bind_pure_comp, bhShallowAdapterGameStep, slot.sL_eq, bhShallowParsePreKey,
              bhShallowSplitWhisper, bind_assoc]
            have hRNone := logDrvImpl_dl_bob_none_of_bad_inner (log := log) hInv.wire i slot.inst_eq
              slot.meta_eq hNoAbT c0 fun _ c'' hc'' => by
                rcases hc'' with ⟨_, _, rfl⟩ | ⟨m', hm', rfl⟩
                · exact Or.inl ⟨_, rfl⟩
                · obtain ⟨mIn, hmIn⟩ := Option.isSome_iff_exists.mp hPkIn
                  have hmInEq : m'.inner = m.inner := (Option.some.inj (by simpa [c0] using hm')) ▸ rfl
                  exact Or.inl ⟨mIn.bytes, hmInEq.trans (bhDecodePreKeyMsgE_eq_bytes hmIn)⟩
            have hσEq : bobDiscardState σ i = σ := by
              unfold bobDiscardState
              cases hCl : bhE2EDrvInstClean σ i
              · simp
              · simp [slot.inst_eq, slot.meta_eq, hBobSyncT hCl]
            simp only [hRNone, pure_bind]
            rw [eval_cliBobUpdateStateKeygenExpr (optRr := none) (im := im) (mRegId := m.regId)
              (hInst := by simp [wkgMetaToR, hBob]) (hReg := by simp)]
            exact (hσEq ▸ logDrvImpl_ij_bob_discard_evalDistEq (ctx := ctx) (σ := σ) log i (Or.inl rfl)
              (fun st => contL none w sL st.1 st.2)).trans (hContSame none σ log hInv)
          | false =>
            have hDecInNone : bhDecodePreKeyMsgE m.inner = none :=
              Option.not_isSome_iff_eq_none.mp (by simp [hPkIn])
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [runStepL_sm]
            simp only [bhShallowAdapterGameStep, bhShallowParsePreKey, slot.sL_eq,
              bhDecodePreKeyMsgE_wireWhisper_cons, Option.map_none, bhShallowSplitWhisper,
              beq_self_eq_true, ↓reduceIte, hDecInNone]
            cases hmi : m.inner with
            | nil => exact absurd hmi hInnerNe
            | cons b0 bs =>
              simp [bhShallowWrapWhisper]
              have hQueryEq :
                  (logDrvImpl ctx (.inr (.inr ⟨i, .inl (.inl (.inr (.B, c0)))⟩))).run (σ, log) =
                  (logDrvImpl ctx (.inr (.inr ⟨i, .inl (.inl (.inr (.B, b0 :: bs)))⟩))).run (σ, log) := by
                cases hCl : bhE2EDrvInstClean σ i with
                | false => simp [logDrvImpl_sm_unclean hCl, bhModelSmDefault]
                | true =>
                  rw [logDrvImpl_sm_eq, logDrvImpl_sm_eq]
                  simp only [hCl, Bool.not_true, Bool.false_eq_true, ↓reduceIte, slot.inst_eq,
                    slot.meta_eq, hBobSyncT hCl, bhIsBobRecvSMQuery, Bool.false_and]
                  cases d.gs with
                  | none => rfl
                  | some _ =>
                    have hDecIn' : bhDecodePreKeyMsgE (b0 :: bs) = none := by rwa [hmi] at hDecInNone
                    simp only [c0, bhSmInnerQuery?, bhDecodePreKeyMsgE_wirePrekey, hC0Hdr, hDecIn',
                      Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
                      smStepRunInst, bhUnpackSmResp, bhPackSmResp]
                    rw [show (bhExpectedPreKeyMsg im.origRegIdA im.hdr0 m.inner).inner = b0 :: bs from hmi]
              have hSRSame : ((fun j => if j = i then some (wkgMetaToR (ℓ := ctx.ℓ)
                  { im with bobRemoteRegId := im.bobRemoteRegId, bobAcc := true }) else sR.1 j), sR.2) = sR := by
                refine Prod.ext (funext fun j => ?_) rfl
                by_cases hj : j = i
                · cases im
                  cases hBob
                  simpa [hj] using slot.sR_eq.symm
                · simp [hj]
              rw [hQueryEq]
              refine evalDistEq_bind_support _ fun ⟨optRr, σ₁, log₁⟩ hm => ?_
              rw [eval_cliBobUpdateStateKeygenExpr (im := im) (mRegId := m.regId)
                (hInst := by simp [wkgMetaToR, hBob]) (hReg := by simp)]
              simp only [env_get_zero, env_get_succ, hBob, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              have hInv1 := hopBInv_after_sm_same hInv i _ hm
                (Or.inr (Or.inl fun _ hw' => Option.some.inj (hw'.symm.trans hwi) ▸ hBob))
              rcases optRr with _ | _ | ⟨t, k, msg⟩
              · exact hContSame none σ₁ log₁ hInv1
              · exact hContSame (some .rejected) σ₁ log₁ hInv1
              · simpa [hSRSame] using hContSame (some (.accepted t k msg)) σ₁ log₁ hInv1

private theorem hopB_step_sm_ij_B (hInv : HopBInv ctx usedOn usedStart w sL sR σ)
    (i : ℕ) (hlt : i < qStart) {im : WkgInstMeta} (hwi : w.insts i = some im) (c : Bytes)
    {contL contR}
    (hCont : ∀ res σ' log', HopBInv ctx usedOn usedStart w sL sR σ' →
      contL res w sL σ' log' =ᵈ contR res sR σ' log') :
    HopBStepEq ctx b qStart (β := β) w sL sR σ log (.inr ⟨i, .inl (.inr (.B, c))⟩) contL contR := by
  obtain ⟨_, _, _, _, slot⟩ := hInv.slot_of_w_some hwi
  dsimp only [HopBStepEq, wkgHandle]
  rw [runStepL_wkgWithInst hlt hwi, sim_handlerR_sm_lt i hlt]
  conv_rhs =>
    simp [-bind_pure_comp, smQenc, partyToBool, cliAdapterSmDispatchKeygen, cliAdapterIjArmKeygen,
      adapterNoneSmRespExpr, smRdec, Expr.eval]
  cases hdec : bhDecodePreKeyMsgE c with
  | none =>
    dsimp only
    rw [runStepL_sm]
    simp [-bind_pure_comp, bhShallowAdapterGameStep, bhShallowParsePreKey, hdec]
    cases bhShallowSplitWhisper c with
    | none =>
      simp [-bind_pure_comp, bind_assoc]
      exact hopB_bob_ij_wrap_eq hInv i c false hCont
    | some body =>
      dsimp only
      rw [eval_capOk_eq _ _ (c := c) (by simp [Expr.eval])]
      by_cases hcap : c.length ≤ stdinCapBytes ∧ shortCiphertext c = true
      · simp only [hcap]
        cases hdecB : bhDecodePreKeyMsgE body with
        | none =>
          cases body with
          | nil =>
            simp [-bind_pure_comp, bind_assoc]
            exact hopB_bob_ij_wrap_eq hInv i c true hCont
          | cons b0 bs =>
            simp [-bind_pure_comp, bhShallowWrapWhisper, bhShallowSplitWhisper, bind_assoc]
            exact hopB_bob_same_bind hInv hwi rfl id (Or.inr (Or.inr ⟨_, rfl, hdecB⟩)) hCont
        | some _ =>
          simp [-bind_pure_comp, bind_assoc]
          exact hopB_bob_ij_wrap_eq hInv i body true hCont
      · simp [-bind_pure_comp, hcap, bind_assoc]
        exact hopB_bob_ij_wrap_eq hInv i c false hCont
  | some m =>
    dsimp only
    have hcBytes := bhDecodePreKeyMsgE_eq_bytes hdec
    have hSpNone : bhShallowSplitWhisper c = none := by
      rw [hcBytes]
      simp [bhShallowSplitWhisper, show (wirePrekey == wireWhisper) = false by decide]
    simp only [hSpNone, Option.map_some]
    rw [eval_capOk_eq _ _ (c := c) (by simp [Expr.eval])]
    simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc, show (2 : ℕ) ^ 32 = 4294967296 from rfl]
    have hDisc := hopB_bob_discard_ij hInv i _ (Or.inr rfl) c fun σ' => hCont none σ' log
    by_cases hcap : c.length ≤ stdinCapBytes ∧ shortCiphertext c = true ∧ m.inner.length + 2048 < 4294967296
    · simp only [hcap, and_self, ↓reduceIte]
      conv_rhs =>
        simp [-bind_pure_comp, hcap, slot.sR_eq, slot.sRo_eq, wkgMetaToR]
      cases hBob : im.bobAcc with
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
        conv_rhs => simp [-bind_pure_comp, bind_assoc]
        exact hDisc
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases hPart : bhPartneredInnerBytes true im.randRegIdA im.hdr1 c with
        | none =>
          dsimp only
          conv_rhs => simp [-bind_pure_comp, hPart, bind_assoc]
          exact hDisc
        | some innerB =>
          obtain ⟨rfl, _⟩ := bhPartneredInnerBytes_some hdec hPart
          have hCapIn : m.inner.length < stdinCapBytes ∧
              shortCiphertext (wireWhisper :: m.inner) = true := by
            have hInLt : m.inner.length < c.length := by
              rw [hcBytes]
              simp only [PreKeyMessageFields.bytes,
                CryptoGames.LibsignalSessionApi.ProtoPreKeySignalMessage.encode,
                bytesField, List.length_cons, List.length_append]
              omega
            simp only [shortCiphertext, decide_eq_true_eq, List.length_cons] at hcap ⊢
            omega
          rw [runStepL_sm]
          simp [-bind_pure_comp, bhShallowAdapterGameStep, bhShallowSplitWhisper, hCapIn.1, hCapIn.2,
            bhShallowParsePreKey]
          cases m.inner with
          | nil =>
            simp [-bind_pure_comp, bhShallowWrapWhisper, bind_assoc]
            obtain ⟨rC, hrC⟩ := hcBytes ▸ wrapWhisperWire_cons ctx.ℓ wirePrekey m.bytes
            rw [hrC, logDrvImpl_ij_wireWhisper_irrel hInv.wire log i .B rC [wireWhisper]]
            exact hopB_bob_same_bind hInv hwi rfl id (Or.inl hBob) hCont
          | cons b0 bs =>
            cases bhDecodePreKeyMsgE (b0 :: bs) with
            | none =>
              simp [-bind_pure_comp, bhShallowWrapWhisper, bind_assoc]
              exact hopB_bob_same_bind hInv hwi rfl id (Or.inl hBob) hCont
            | some _ =>
              simp [-bind_pure_comp, bind_assoc]
              exact hopB_bob_ij_wrap_eq hInv i (b0 :: bs) true hCont
    · simp only [hcap, ↓reduceIte, ite_self]
      conv_rhs => simp [-bind_pure_comp, hcap, bind_assoc]
      exact hDisc

private def isNonRoKiQuery {S : Setup} {ℓ : ℕ} (q : (cliGameSpec S ℓ (BitVec 512)).Domain) : Bool :=
  (q matches .inl (.inl (.inr _))) && !(q matches .inl (.inl (.inr (.roQuery _))))

private theorem simulateQ_hopB_evalDistEq (hKi : KiFreshKeys ctx.S ctx.ki) {α : Type}
    (oa : OracleComp (CliSpec ctx) α) :
    ∀ {usedOn usedStart remOn : ℕ} {w : WkgState ctx.S} {sL : CliAdapterState ctx.S}
      {sR : RState ctx} {σ : BHE2EDrvState ctx.S ctx.ℓ} {log : List (BitVec 512)},
      HopBInv ctx usedOn usedStart w sL sR σ →
      oa.IsQueryBoundP (fun q => isNonRoKiQuery q = true) remOn →
      usedOn + remOn ≤ M_on b →
      runHopBL ctx qStart oa w sL σ log =ᵈ runHopBR ctx b qStart oa sR σ log := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro _ _ _ _ _ _ _ _ _ _ _
    simp [runHopBL, runHopBR, EvalDistEq.refl]
  | query_bind q k ih =>
    intro usedOn usedStart remOn w sL sR σ log hInv hBound hOnLe
    rw [isQueryBoundP_query_bind_iff] at hBound
    unfold runHopBL runHopBR
    rw [simulateQ_query_bind, simulateQ_query_bind]
    simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, monadLift_self,
      StateT.run_bind, simulateQ_bind, map_bind]
    have hNextSame : isNonRoKiQuery q = false →
        ∀ r, (k r).IsQueryBoundP (fun q => isNonRoKiQuery q = true) remOn :=
      fun hF r => by simpa [hF] using hBound.2 r
    change HopBStepEq ctx b qStart w sL sR σ log q (fun r => runHopBL ctx qStart (k r))
      (fun r => runHopBR ctx b qStart (k r))
    rcases q with ((u | kq) | cq) | ⟨i, sq⟩
    · dsimp only [HopBStepEq, runStepL, wkgHandle]
      simp only [StateT.run_lift, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
        reassocImpl_unif, simulateQ_query_hopB, bhShallowAdapterImpl_inl, handlerImpl,
        StateT.run_mk, Function.comp_apply, bind_assoc, pure_bind]
      rw [logDrvImpl_unif]
      simp only [bind_assoc, pure_bind]
      exact evalDistEq_bind_support (query (spec := unifSpec) u) fun r _ =>
        ih r hInv (hNextSame rfl r) hOnLe
    · by_cases hRo : ∃ sec, kq = .roQuery sec
      · rcases hRo with ⟨secrets, rfl⟩
        exact hopB_step_ki_ro (b := b) hKi hInv secrets fun r _ _ _ _ _ hInv' =>
          ih r hInv' (hNextSame rfl r) hOnLe
      · have hNotRo : ∀ sec, kq ≠ .roQuery sec := fun sec h => hRo ⟨sec, h⟩
        have hIsOn : isNonRoKiQuery (S := ctx.S) (ℓ := ctx.ℓ) (.inl (.inl (.inr kq))) = true := by
          cases kq with
          | roQuery sec => exact absurd rfl (hNotRo sec)
          | _ => rfl
        have hPos : 0 < remOn := hBound.1.resolve_left (not_not.mpr hIsOn)
        exact hopB_step_ki_nonro (b := b) hKi hInv (by omega) kq hNotRo fun r _ _ _ _ _ hInv' =>
          ih r hInv' (by simpa [hIsOn] using hBound.2 r) (by omega)
    · cases cq with
      | startDR sid =>
        exact hopB_step_ctl (b := b) hKi hInv (by omega) sid fun r _ _ _ _ _ hInv' =>
          ih r hInv' (hNextSame rfl r) hOnLe
    · have hNext := hNextSame rfl
      by_cases hlt : i < qStart
      · cases hwi : w.insts i with
        | none =>
          exact hopB_step_sm_none (b := b) hInv i sq (Or.inr hwi) fun r => ih r hInv (hNext r) hOnLe
        | some im =>
          rcases sq with (((⟨p, m, r⟩ | ⟨p, m0, m1, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p
          · exact hopB_step_sm_send (b := b) hInv i hlt hwi p (.inl (m, r)) fun res _ _ hInv' =>
              ih res hInv' (hNext res) hOnLe
          · exact hopB_step_sm_send (b := b) hInv i hlt hwi p (.inr (m0, m1, r)) fun res _ _ hInv' =>
              ih res hInv' (hNext res) hOnLe
          · cases p
            · exact hopB_step_sm_dl_A (b := b) hInv i hlt hwi c fun res _ _ _ _ _ hInv' =>
                ih res hInv' (hNext res) hOnLe
            · exact hopB_step_sm_dl_B (b := b) hInv i hlt hwi c fun res _ _ _ _ _ hInv' =>
                ih res hInv' (hNext res) hOnLe
          · cases p
            · exact hopB_step_sm_ij_A (b := b) hInv i hlt hwi c fun res _ _ _ _ _ hInv' =>
                ih res hInv' (hNext res) hOnLe
            · exact hopB_step_sm_ij_B (b := b) hInv i hlt hwi c fun res _ _ hInv' =>
                ih res hInv' (hNext res) hOnLe
          · exact hopB_step_sm_cr (b := b) hInv i hlt hwi p fun res _ _ hInv' =>
              ih res hInv' (hNext res) hOnLe
      · exact hopB_step_sm_none (b := b) hInv i sq (Or.inl hlt) fun r => ih r hInv (hNext r) hOnLe

end StepCoupling

end HopBCoupling

/-! ## 5. Headline Hop B coupling theorem (`P03b`) -/

section MainTheorem

private abbrev HopBCtx.freshCheck (ctx : HopBCtx) (st : KeyIndState ctx.S) : Bool :=
  if ctx.hndl then allTestedSessionsFreshHndl ctx.P st else allTestedSessionsFresh ctx.P st

private abbrev HopBCtx.expCoinLogged (secb : Bool) (ctx : HopBCtx)
    (B : OracleComp (unifSpec + bhTargetGameSpec ctx.S ctx.ℓ (BitVec 512)) Bool) :
    ProbComp (Bool × List (BitVec 512)) :=
  if ctx.hndl then
    cliHndlE2EExpWithKiCoinLogged secb ctx.S ctx.P ctx.ki ctx.C ctx.K ctx.ℓ ctx.qep ctx.decT ctx.encT B
  else
    cliE2EExpWithKiCoinLogged secb ctx.S ctx.P ctx.ki ctx.C ctx.K ctx.ℓ ctx.qep ctx.decT ctx.encT B

private theorem expWithKiCoinLogged_eq_logDrv (secb : Bool) (ctx : HopBCtx)
    (B : OracleComp (TgtSpec ctx) Bool) :
    ctx.expCoinLogged secb B =
    (($ᵗ Bool : ProbComp Bool) >>= fun b =>
      (simulateQ (logDrvImpl ctx) B).run ({ b := b, st := KeyIndState.empty ctx.S secb }, []) >>= fun p =>
        if !ctx.freshCheck p.2.1.st then (fun r => (r, p.2.2)) <$> ($ᵗ Bool : ProbComp Bool)
        else pure (p.1 == b || bhE2EDrvWon p.2.1 b, p.2.2)) := by
  have hRunLog : ∀ {α : Type} (oa : OracleComp (TgtSpec ctx) α) (σ : DrvState ctx) (log : LogList),
      (fun x => (x.1.1, (x.1.2, log ++ x.2))) <$> WriterT.run ((simulateQ ctx.rawDrvImpl oa).run σ) =
        (simulateQ (logDrvImpl ctx) oa).run (σ, log) := by
    intro α oa σ log
    induction oa using OracleComp.inductionOn generalizing σ log with
    | pure _ => simp [StateT.run_pure, List.empty_eq]
    | query_bind q k ih =>
      simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
        monadLift_self, StateT.run_bind, WriterT.run_bind, logDrvImpl_apply, StateT.run_mk,
        map_eq_bind_pure_comp, Function.comp_def, id_eq, bind_assoc, pure_bind]
      exact bind_congr fun a => by
        simpa only [map_eq_bind_pure_comp, Function.comp_def, List.append_assoc] using
          ih a.1.1 a.1.2 (log ++ a.2)
  have hUnfold : ctx.expCoinLogged secb B =
      WriterT.run (do
        let b ← (liftM ($ᵗ Bool : ProbComp Bool) : CoinLogM Bool)
        let (guess, drv) ← (simulateQ ctx.rawDrvImpl B).run
          { b := b, st := KeyIndState.empty ctx.S secb }
        if !ctx.freshCheck drv.st then liftM ($ᵗ Bool : ProbComp Bool)
        else return (guess == b || bhE2EDrvWon drv b)) := by
    unfold HopBCtx.expCoinLogged HopBCtx.rawDrvImpl HopBCtx.freshCheck
    cases ctx.hndl
    all_goals rfl
  rw [hUnfold]
  simp only [WriterT.run_bind, run_liftM_prob_hopB, map_eq_bind_pure_comp, Function.comp_def,
    bind_assoc, pure_bind]
  refine bind_congr fun b => ?_
  have hRun := hRunLog B { b := b, st := KeyIndState.empty ctx.S secb } []
  simp only [List.nil_append] at hRun
  rw [← hRun]
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
  refine bind_congr fun x => ?_
  cases !ctx.freshCheck x.1.2.st with
  | true =>
    simp only [↓reduceIte, run_liftM_prob_hopB, map_eq_bind_pure_comp, Function.comp_def,
      bind_assoc, pure_bind, List.nil_append, List.append_nil]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, WriterT.run_pure, pure_bind, List.empty_eq,
      List.nil_append, List.append_nil]

private theorem kiFreshKeys_pqxdhKeyIndImpl1KeyHndl (S : Setup) (P : Primitives) :
    KiFreshKeys S (pqxdhKeyIndImpl1KeyHndl S P) := by
  have hR := kiFreshKeys_pqxdhKeyIndImpl1KeyReal S P
  refine ⟨fun kq st kr st' h => ?_, hR.initPrin_fresh, hR.genSPK_fresh, hR.genOPK_fresh,
    hR.initiateOPK_fresh, hR.initiateNoOPK_fresh⟩
  cases kq with
  | revealDhSecrets =>
    dsimp only [pqxdhKeyIndImpl1KeyHndl, SignalPqxdh.pqxdhKeyIndImpl] at h
    simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, StateT.run_pure,
      pure_bind, support_pure, Set.mem_singleton_iff] at h
    rcases Prod.mk.inj h with ⟨_, rfl⟩
    exact ⟨List.Subset.refl _, List.Subset.refl _, List.Subset.refl _, List.Subset.refl _⟩
  | _ => exact hR.mono _ st kr st' h

private theorem hopB_main_of_ctx (S : Setup) (ℓ qep : ℕ) (b : QueryBudget) (qStart : ℕ)
    (qs : ℕ → ℕ) (A : CliGameAdversary S ℓ (BitVec 512))
    (hA : CliGameAdversaryPerInstanceBounded A b qStart qs)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (KeyIndState S) ProbComp))
    (hKi : KiFreshKeys S ki) (hndl : Bool) :
    let P := modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen
    let ctx : HopBCtx :=
      { S := S, ℓ := ℓ, Pt := X25519Pt, P := P, ki := ki,
        C := realPEParams.C, K := realPEParams.Q.K, qep := qep, decT := x25519DecT,
        encT := x25519EncT, hndl := hndl }
    ctx.expCoinLogged true
      ((L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) x25519DecT x25519EncT).eval
        (fun _ => cliGameAdversaryReassoc (wkgAdv S ℓ qStart A)) ()) =ᵈ
    ctx.expCoinLogged true (cliDslBA_hop1Keygen S ℓ b qStart A) := by
  intro P ctx
  have hReassoc : ∀ (A0 : CliGameAdversary S ℓ (BitVec 512)),
      cliGameAdversaryReassoc A0 = simulateQ reassocImpl A0.run := fun _ => by
    unfold cliGameAdversaryReassoc
    congr 1
    apply QueryImpl.ext; intro q
    rcases q with ((_ | _) | _) | _
    all_goals rfl
  have hBound : A.run.IsQueryBoundP (fun q => isNonRoKiQuery q = true) (M_on b) := by
    unfold M_on
    rcases le_total b.q_on b.q_total with hle | hle
    · rw [Nat.min_eq_left hle]
      exact hA.1.2.2.2.2.1.of_imp fun q hq => by
        rcases q with ((_ | kq) | _) | _
        · simp [isNonRoKiQuery] at hq
        · cases kq with
          | roQuery _ => simp [isNonRoKiQuery] at hq
          | _ => simp at hq ⊢
        · simp [isNonRoKiQuery] at hq
        · simp [isNonRoKiQuery] at hq
    · rw [Nat.min_eq_right hle]
      exact hA.1.2.2.2.1.of_imp fun q hq => by
        unfold isNonRoKiQuery at hq
        rcases q with ((_ | _) | _) | _
        all_goals simp at hq ⊢
  rw [expWithKiCoinLogged_eq_logDrv true ctx, expWithKiCoinLogged_eq_logDrv true ctx]
  refine EvalDistEq.bind_right _ fun secb => ?_
  have hLHS :
      (simulateQ (logDrvImpl ctx)
        ((L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) x25519DecT x25519EncT).eval
          (fun _ => cliGameAdversaryReassoc (wkgAdv S ℓ qStart A)) ())).run
        ({ b := secb, st := KeyIndState.empty S true }, []) =
      runHopBL ctx qStart A.run {} (cliAdapterInitState S)
        { b := secb, st := KeyIndState.empty S true } [] := by
    unfold runHopBL L_bh CryptoVerification.E2E.BhShallowRed.eval
    rw [hReassoc]
    unfold wkgAdv
    simp only [pure_bind, map_eq_bind_pure_comp, Function.comp_def, simulateQ_bind, simulateQ_pure,
      StateT.run_bind, StateT.run_pure, bind_assoc]
    rfl
  have hRHS :
      (simulateQ (logDrvImpl ctx) (cliDslBA_hop1Keygen S ℓ b qStart A)).run
        ({ b := secb, st := KeyIndState.empty S true }, []) =
      runHopBR ctx b qStart A.run (sRInit S ℓ)
        { b := secb, st := KeyIndState.empty S true } [] := by
    unfold runHopBR cliDslBA_hop1Keygen
    rw [cliAdapterHop1KeygenAtomic_eval_eq]
    unfold cliAdapterHop1KeygenProg _root_.ReductionDsl.CostedReduction.eval
      _root_.ReductionDsl.CostedReduction.impl sRInit
    rw [hReassoc]
    simp only [comp_eval_ret, Expr.eval, env_get_zero, env_get_succ, pure_bind,
      map_eq_bind_pure_comp, Function.comp_def, simulateQ_bind, simulateQ_pure, StateT.run_bind,
      StateT.run_pure]
    rfl
  have hInitInv : HopBInv ctx 0 0 {} (cliAdapterInitState S) (sRInit S ℓ)
      { b := secb, st := KeyIndState.empty S true } :=
    { mir := ⟨List.nodup_nil, (fun _ h => nomatch h), List.nodup_nil, (fun _ h => nomatch h),
        List.nodup_nil, (fun _ h => nomatch h), List.nodup_nil, (fun _ h => nomatch h)⟩
      reach := (fun _ hd => nomatch hd), wire := (fun _ hd => nomatch hd)
      metaLen := rfl, lens := ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩, instsLen := le_rfl
      sL_drv := rfl, w_prins := rfl, w_bundles := rfl, w_opks := rfl, w_sends := rfl
      sR_prins := rfl, sR_bundles := rfl, sR_opks := rfl, sR_sends := rfl
      inst_ge := fun _ _ => ⟨rfl, rfl, rfl, rfl⟩
      inst_sync := fun _ => Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ }
  rw [hLHS, hRHS]
  exact EvalDistEq.bind_left
    (simulateQ_hopB_evalDistEq (ctx := ctx) hKi A.run hInitInv hBound (by omega)) _

public section

/-- Hop B: running `L_bh` on `wkgAdv S ℓ qStart A` inside `cliE2EExpWithKiCoinLogged` has the exact
same distribution as running `cliDslBA_hop1Keygen S ℓ b qStart A`. -/
theorem hopB_Lbh_wkg_eq_hop1Keygen (S : Setup) (ℓ : ℕ)
    (hSetup : SetupMatchesKeygen S)
    (hP : CryptoWellFormedPrimitivesδ
      (modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen))
    (qep : ℕ) (hℓ : ℓ < 10 ^ 6) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hA : CliGameAdversaryPerInstanceBounded A b qStart qs) :
    let P := modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen
    (cliE2EExpWithKiCoinLogged true S P (pqxdhKeyIndImpl1KeyReal S P)
        realPEParams.C realPEParams.Q.K ℓ qep x25519DecT x25519EncT
        ((L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) x25519DecT x25519EncT).eval
          (fun _ => cliGameAdversaryReassoc (wkgAdv S ℓ qStart A)) ())) =ᵈ
      (cliE2EExpWithKiCoinLogged true S P (pqxdhKeyIndImpl1KeyReal S P)
        realPEParams.C realPEParams.Q.K ℓ qep x25519DecT x25519EncT
        (cliDslBA_hop1Keygen S ℓ b qStart A)) := by
  let _ := hSetup
  let _ := hP
  let _ := hℓ
  exact hopB_main_of_ctx S ℓ qep b qStart qs A hA _
    (kiFreshKeys_pqxdhKeyIndImpl1KeyReal S _) false

/-- Hop B (HNDL): running `L_bh` on `wkgAdv S ℓ qStart A` inside `cliHndlE2EExpWithKiCoinLogged`
has the exact same distribution as running `cliDslBA_hop1Keygen S ℓ b qStart A`. -/
theorem hopB_Lbh_wkg_hndl_eq_hop1Keygen (S : Setup) (ℓ : ℕ)
    (hSetup : SetupMatchesKeygen S)
    (hP : CryptoWellFormedPrimitivesδ
      (modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen))
    (qep : ℕ) (hℓ : ℓ < 10 ^ 6) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hA : CliGameAdversaryPerInstanceBounded A b qStart qs) :
    let P := modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen
    (Computational.Proofs.Hndl.CompCli.Defs.cliHndlE2EExpWithKiCoinLogged true S P
        (Computational.Proofs.Hndl.CompCli.Defs.pqxdhKeyIndImpl1KeyHndl S P)
        realPEParams.C realPEParams.Q.K ℓ qep x25519DecT x25519EncT
        ((L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) x25519DecT x25519EncT).eval
          (fun _ => cliGameAdversaryReassoc (wkgAdv S ℓ qStart A)) ())) =ᵈ
      (Computational.Proofs.Hndl.CompCli.Defs.cliHndlE2EExpWithKiCoinLogged true S P
        (Computational.Proofs.Hndl.CompCli.Defs.pqxdhKeyIndImpl1KeyHndl S P)
        realPEParams.C realPEParams.Q.K ℓ qep x25519DecT x25519EncT
        (cliDslBA_hop1Keygen S ℓ b qStart A)) := by
  let _ := hSetup
  let _ := hP
  let _ := hℓ
  exact hopB_main_of_ctx S ℓ qep b qStart qs A hA _
    (kiFreshKeys_pqxdhKeyIndImpl1KeyHndl S _) true

end

end MainTheorem

end Computational.Proofs.LibsignalCli.Keygen.DirBridgeHopB
