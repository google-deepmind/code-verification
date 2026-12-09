/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuHeadlineT  -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhBoundsH
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhChalBoundsH
import Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.MasterCert
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhCompQFitRestrict
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonAns
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonRespLenN
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonSendRej
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidCaps
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidQFit
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSupportWhereQFit
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WBase
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkIntRes
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigV2DX
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigV2Reach

/-!
# Final `Auth.sig` Phase Closers & Unconditional Headline Theorems (`AuthSigV2Close`)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigV2Close

open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec RAMCfg RAMMacros RAMSnapshot ShortAnsAt ramRunPhase ramWireMax stepFuel)
open _root_.ReductionDsl (Comp Env Expr PB Ty Var pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthAdversary AuthQuery BoundedAdv Bytes QueryBudget Setup)
open _root_.SignalPqxdh.Costed (authCodec authRT)
open _root_.SignalPqxdh.Security (authChalIfaceDdhQueryWeight authChalIfacePrimQueryWeight
  authChalIfaceSigQueryWeight authKindCounts authQueryKind samplerZeroQueryWeight)
open _root_.SignalPqxdh.Security.RAM (authGame sigWire)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (bindV letV)
open SignalPqxdh.AtomicLift (compRename_queries mapComp tlAuthSigDdh)
open SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhBoundsH (a1sArm_roRootQueryH_prim_le a1sArm_sendH_prim_le)
open SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhChalBoundsH (a1sArm_genSPKH_ddh_le
  a1sArm_genSPKH_sig_le a1sArm_roRootQueryH_ddh_le a1sArm_roRootQueryH_sig_eq a1sArm_sendH_ddh_le)
open SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels authRecvQAtomicTy authSendQAtomicTy dispatchAuthQ wk1)
open SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (a1gWrapCoreArm a1s2KindInit
  a1sArm_recv a1sCaseAPa2AtomicE a1sDelegateCoreArm a1sPutSimSigBE a1sSigBAtomicE a1sSimAtomicE
  a1sWrapNonSendArm fgCoreArm_recv fgCoreOutTy liftCs1)
open SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn (a1sArm_corrupt_ddh_le
  a1sArm_corrupt_prim_le a1sArm_corrupt_sig_le a1sArm_genOPK_ddh_le a1sArm_genOPK_prim_le
  a1sArm_genOPK_sig_le a1sArm_initPrin_ddh_le a1sArm_initPrin_prim_le a1sArm_initPrin_sig_le
  a1sArm_recv_ddh_le a1sArm_recv_prim_le a1sArm_recv_sig_le a1sArm_registerKey_ddh_le
  a1sArm_registerKey_prim_le a1sArm_registerKey_sig_le a1sArm_revealDh_ddh_le
  a1sArm_revealDh_prim_le a1sArm_revealDh_sig_le)
open SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostRo (a1sArm_roQuery_ddh_le
  a1sArm_roQuery_prim_le a1sArm_roQuery_sig_eq)
open SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH (a1s2KindHandleH a1s2KindProgH
  a1sArm_genSPKH a1sArm_sendH a1sSendCheckLegCH fgCoreArm_genSPKH fgCoreArm_sendH)
open Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Compile.Interface (AnsPred gsupp numRegs wireEval wireSpec)
open Compile.MacroWord.Ser (sEnc)
open Compile.ReSamp (reSampC)
open Native.PqPhaseCodec (layW_authQ layW_bool layW_pb natHandlePC unitSer_tS_le)
open Native.PqPhaseCodecAt (NatInv2Kind hp2Kind hp2Kind_step_nonzero hp2Kind_step_zero hp2Kind_zero)
open Native.PqPhaseLaySer (NoDhSecretsAuth authGame_decR_encode authQLay authQLay_noList authQ_layEnc
  authQ_layOK authRSer authRSer_bits authRSer_time_le boolLay bool_layEnc bool_layOK pbPairSer
  pbPairSer_bits pbPqLay pbPq_layEnc pbPq_layOK unitSer)
open AuthGdhSimCore (pqAuthSigDdh_queries_unit_le unboundedAuthSide_toNoWireMax)
open AuthGdhSimMidGsupp (auTGdh_compXB_exactX gsupp_mono_ans inOK_pqCanonHB_of_len_le phaseOKG_mono_rel)
open AuthSigV2Certs (AuComp AuExpr IAu SigEC auTSigAns canonAuTSig_init_nq_le
  canonAuTSig_phases_le_cap canonAuTSig_redGenOK1HT_cap)
open AuthSigV2DX (AuSigStShortT auSigStShortT_init_canon auSig_handle_dx k0Lim k1Lim xLim)
open AuthSigV2Reach (A1G ALow Arm AuQ AuR AuSigReach2 AuSt CoreOK CpgOps EvLevOps FOf QDom17 QLowS S2 SumRS
  a1s2KindHandleH_eq_dispatch auSigReach2_finish auSigReach2_init auSigReach2_step authNIO_lt_two_pow_w
  hw0_of mkSigStShp)
open AuthSigValLev (AuSigShortDom BLen EnvLevShp TyLev ValLev evalExprLev sigInHonest_encode_le_authNIO)
open AuthSigValLevQN (CheckPostGenQN checkCompPostQN tyLevLeBN)
open CanonAuFuelsT (canonAuTSigNatRCG canonAuTSigR canonAuTruncC canonAuTruncQuery canonAuTruncR)
open CanonAuHeadlineT (AuthSigCHT AuthSigQCT canonAuthHeadlineRedsT_of_ge64)
open CanonComp (mapQueryComp tightWidths)
open Form1.Pqxdh.Link (KernelSim1 pqBaseSampFn)
open PqCanonHeadline (canonAuthHeadlineFuels canonAuthSplitNums)
open PqCanonKeyIndArmLeaves (kiSdJ kiSdWS)
open PqCanonTouchedAt (pqCanonDeltaOffOn pqCanonFB pqCanonHB pqCanonHm pqCanonHm_add_ts_le
  pqCanonHm_natWidthAt_of_ramWidthOK pqCanonLayoutOK pqCanonTSMax q_total_le_two_pow_192_of_ramWidthOK wireAnsPred)
open UnboundedAssembly (SigDdhAnsHonest SigInHonest UnboundedAuthSide authNIO pqChalAnsBudget)

private abbrev Ag (S : Setup) := authGame S
private abbrev Ac (S : Setup) := authCodec S
private abbrev RS (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w) := canonAuTSigR S b w hw
private abbrev J (w : ℕ) (hw : 0 < w) := kiSdJ w hw
private abbrev WS (w : ℕ) (hw : 0 < w) := kiSdWS w hw
private abbrev KC := authKindCounts
private abbrev SDom := AuSigShortDom
private abbrev zW {S} := samplerZeroQueryWeight (Samp := S)
private abbrev andIff := @Bool.and_eq_true_iff
private abbrev SigW (S : Setup) := sigWire (Ag S)
private abbrev SigWB (S : Setup) (w : ℕ) (hw0 : 0 < w) := (SigW S).withBridge (Session.LiftCompile.wireBridgeT (J w hw0))
private abbrev SpS (S : Setup) (b : QueryBudget) (n : ℕ) := PqCanonKeyIndExec.canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)
private abbrev QFixS (S : Setup) (b : QueryBudget) := PqCanonRes.pqCanonQFix S b (b.q_ro + b.q_roRoot)
private abbrev QKindS (S : Setup) (b : QueryBudget) := PqCanonRes.pqCanonQKind S b (b.q_ro + b.q_roRoot)
private abbrev qUnit {Γ t} (c : AuComp Γ t) : ℕ := c.queries (fun _ => 1) (fun _ => 0)
private abbrev wP {C} := authChalIfacePrimQueryWeight (ChalTag := C)
private abbrev wS := authChalIfaceSigQueryWeight
private abbrev wD := authChalIfaceDdhQueryWeight
private abbrev HonAns (w : ℕ) (hw : 0 < w) := AuthGdhHonTransfer.auTGdhHonAns w hw
private abbrev RejP := AuthGdhHonRecvRej.auHonRejP
private abbrev QOut := AuthGdhHonQOut.qOutHon
private abbrev tD_of (n : ℕ) : ℕ := 70 * (n + 1) + 30000
private abbrev CanOut (S : Setup) (t : AuthQuery S) (out : List Bool) : Prop := out = BitCodec.encode ((Ag S).decR t out)
private abbrev RemUpd (rem : Fin 2 → ℕ) (kk : Fin 2) : Fin 2 → ℕ := Function.update rem kk (rem kk - 1)

private abbrev RCl (S : Setup) (b : QueryBudget) := PqCanonClampIn.clampIn1 (a1s2KindProgH S b)
private abbrev hDomA {w : ℕ} (hw0 : 0 < w) := AuthGdhSimMidQFit.auTGdh_hPA_shortDom hw0

private abbrev A1 := auTSigAns

/-! ## §1. Per-Kind `.isRight` Query Bounds -/

private theorem qUnitTrunc {Γ t} (c : AuComp Γ t) : qUnit (canonAuTruncC tightWidths c) = qUnit c :=
  CanonComp.mapQueryComp_queries _ (fun g e => by
    have h0 := CanonComp.canonAuthSigDdhC_queries (wt := fun _ => 1) (ws := fun _ => 0) tightWidths (fun _ => rfl) (fun _ => rfl) (.query g e)
    dsimp only [CanonComp.canonAuthSigDdhC, mapQueryComp, Comp.queries] at h0
    rcases g with (pt | _) | (_ | ⟨⟩) <;> first | rfl | (try cases pt with | isCanonical => rfl | _ => ?_) <;>
      simp [canonAuTruncQuery, CanonKiTrunc.canonKiTruncQuery, CanonKiTrunc.truncQ, Comp.queries, h0]) c

private theorem genSpkPrim (F : AuthKindFuels) : (a1sArm_genSPKH F).queries wP zW ≤ 4 := by
  dsimp only [a1sArm_genSPKH, a1sWrapNonSendArm, Comp.queries, a1sDelegateCoreArm, a1gWrapCoreArm]
  rw [compRename_queries, show (fgCoreArm_genSPKH F _ _ _ _ _).queries wP zW =
      (fgCoreArm_genSPKH F (.fst (.fst (.fst .v1))) (.snd (.fst (.fst .v1))) (.snd (.fst .v1)) (.snd .v1) .v0).queries wP zW by
    simp only [fgCoreArm_genSPKH, liftCs1, Comp.queries, Nat.zero_add, Nat.add_zero]
    exact (compRename_queries (I := IAu) wP zW wk1 _).trans (compRename_queries (I := IAu) wP zW wk1 _).symm]
  have hG := AuthGdhSimCore.a1gArm_genSPKH_prim_le F
  dsimp only [SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH.a1gArm_genSPKH, a1gWrapCoreArm, Comp.queries] at hG
  rw [compRename_queries] at hG; exact Nat.max_le.mpr ⟨Nat.zero_le _, hG⟩

private theorem sendSig0 (S : Setup) (F : AuthKindFuels) (opk : Bool) : (a1sArm_sendH S F opk).queries wS zW = 0 :=
  AuthSigV2DX.queries_zero_of_B (wt := wS) (by cases opk <;> kernel_rfl)

private theorem nqDisp {S : Setup} {w : ℕ} (hw : 0 < w) {M0 M1 : ℕ}
    {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12} (s : AuSt.denote) (t : AuthQuery S) (kk : Fin 2) (hkk : authQueryKind t = kk.val)
    (h1 : qUnit a1 ≤ M0) (h2 : qUnit a2 ≤ M0) (h3 : qUnit a3 ≤ M0) (h4 : qUnit a4 ≤ M0)
    (h5 : qUnit a5 ≤ M0) (h6 : qUnit a6 ≤ M0) (h7 : qUnit a7 ≤ M0) (h8 : qUnit a8 ≤ M0)
    (h9 : qUnit a9 ≤ M1) (h10 : qUnit a10 ≤ M1) (h11 : qUnit a11 ≤ M0) (h12 : qUnit a12 ≤ M0) :
    IsQueryBoundP (wireEval (reSampC (pqBaseSampFn w hw) (canonAuTruncC tightWidths
      (dispatchAuthQ (out := .prod AuR AuSt) .v1 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12))) (.cons s (.cons ((Ac S).qenc t) .nil)))
      (fun q => q.isRight = true) (if kk.val = 0 then M0 else M1) := by
  have hEv {Γ rTy} (arm : AuComp Γ rTy) (ρ : Env Γ) {M : ℕ} (hle : qUnit arm ≤ M) :
      IsQueryBoundP (wireEval (reSampC (pqBaseSampFn w hw) (mapQueryComp (fun {_} g e => canonAuTruncQuery tightWidths g e) arm)) ρ)
        (fun q => q.isRight = true) M := (Compile.AutoAbsIntV2.MasterCert.wireEval_isQueryBoundP_right _ ρ).mono (by
    change (reSampC (pqBaseSampFn w hw) (canonAuTruncC tightWidths arm)).queries (fun _ => 1) (fun _ => 0) ≤ _
    rw [AuthGdhSimCore.reSampC_queries_unit]; exact (qUnitTrunc arm).le.trans hle)
  have hR {Γ Δ u} {ξ : ∀ {a}, Var Γ a → Var Δ a} {c : AuComp Γ u} {M} (h : qUnit c ≤ M) :=
    (compRename_queries (I := IAu) (fun _ => 1) (fun _ => 0) ξ c).le.trans h
  dsimp only [canonAuTruncC]
  cases t <;> fin_cases kk <;> first | (simp [authQueryKind] at hkk; done) | (
    dsimp only [dispatchAuthQ, mapQueryComp, Ac, authCodec, _root_.SignalPqxdh.Costed.authQenc, reSampC, wireEval, Expr.eval, Env.get, Expr.v0, Expr.v1]
    refine hEv _ _ ?_; dsimp only [qUnit]; simp only [↓reduceIte, Nat.one_ne_zero]
    first | exact h1 | exact hR h2 | exact hR h3 | exact hR h4 | exact hR h5 | exact hR h6 |
      exact hR h7 | exact hR h8 | exact hR h9 | exact hR h10 | exact hR h11 | exact hR h12)

private theorem hNq (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w)
    (s : AuSt.denote) (t : AuthQuery S) (kk : Fin 2) (hkk : authQueryKind t = kk.val) :
    IsQueryBoundP (wireEval (RS S b hw).handle (.cons s (.cons ((Ac S).qenc t) .nil)))
      (fun q => q.isRight = true) (QKindS S b kk) := by
  let F := FOf S b
  have hKOn := AuthKindFuels.K_on_eq_M_on S b; have hKOnLe1 : F.K_on ≤ b.q_on := hKOn.le.trans (Nat.min_le_left _ _)
  have hKOnLe2 : F.K_on ≤ b.q_total := AuthKindFuels.K_on_le_q_total S b
  have hMdh := AuthKindFuels.min_K_on_N_dh S b; have hMinLe : min F.K_on S.N_dh ≤ F.K_on := Nat.min_le_left _ _
  have hKRo : F.K_ro ≤ min (b.q_ro + b.q_roRoot) b.q_total + min b.q_on b.q_total := Nat.min_le_right _ _
  have h0 {Γ} (a : AuComp Γ (.prod AuR AuSt)) {P D} (hp : a.queries wP zW ≤ P) (hs : a.queries wS zW ≤ 2)
      (hd : a.queries wD zW ≤ D) (hPD : P + D ≤ 196 + 32 * min F.K_on S.N_dh + 5 * F.K_ro) : qUnit a ≤ QKindS S b 0 :=
    (pqAuthSigDdh_queries_unit_le a).trans (by dsimp only [wP, wS, wD, zW] at hp hs hd; dsimp only [QKindS, PqCanonRes.pqCanonQKind, Matrix.cons_val_zero]; omega)
  have h1 {Γ} (a : AuComp Γ (.prod AuR AuSt)) {P D} (hp : a.queries wP zW ≤ P) (hs : a.queries wS zW = 0)
      (hd : a.queries wD zW ≤ D) (hPD : P + D ≤ 4 + 4 * F.K_on) : qUnit a ≤ QKindS S b 1 :=
    (pqAuthSigDdh_queries_unit_le a).trans (by dsimp only [wP, wS, wD, zW] at hp hs hd; dsimp only [QKindS, PqCanonRes.pqCanonQKind, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons]; omega)
  have hEq : (if kk.val = 0 then QKindS S b 0 else QKindS S b 1) = QKindS S b kk := by fin_cases kk <;> rfl
  change IsQueryBoundP (wireEval (reSampC (pqBaseSampFn w hw) (canonAuTruncC tightWidths (a1s2KindHandleH S b))) _) _ _
  rw [a1s2KindHandleH_eq_dispatch S b, ← hEq]
  have hSnd opk := h0 _ (a1sArm_sendH_prim_le S F opk) ((sendSig0 S F opk).le.trans (Nat.zero_le 2)) (a1sArm_sendH_ddh_le S F opk) (by omega)
  have hRcv opk := h0 _ (a1sArm_recv_prim_le S F opk) (a1sArm_recv_sig_le S F opk) (a1sArm_recv_ddh_le S F opk) (by omega)
  refine nqDisp hw s t kk hkk
    (h0 _ (a1sArm_initPrin_prim_le S F) (a1sArm_initPrin_sig_le F) (a1sArm_initPrin_ddh_le F) ?_)
    (h0 _ (a1sArm_corrupt_prim_le S F) (a1sArm_corrupt_sig_le F) (a1sArm_corrupt_ddh_le F) ?_)
    (h0 _ (genSpkPrim F) (a1sArm_genSPKH_sig_le F) (a1sArm_genSPKH_ddh_le F) ?_)
    (h0 _ (a1sArm_genOPK_prim_le S F) (a1sArm_genOPK_sig_le F) (a1sArm_genOPK_ddh_le F) ?_)
    (hSnd true) (hSnd false) (hRcv true) (hRcv false)
    (h1 _ (a1sArm_roQuery_prim_le F) (a1sArm_roQuery_sig_eq F) (a1sArm_roQuery_ddh_le F) ?_)
    (h1 _ (a1sArm_roRootQueryH_prim_le F) (a1sArm_roRootQueryH_sig_eq F) (a1sArm_roRootQueryH_ddh_le F) ?_)
    (h0 _ (a1sArm_revealDh_prim_le S F) (a1sArm_revealDh_sig_le F) (a1sArm_revealDh_ddh_le F) ?_)
    (h0 _ (a1sArm_registerKey_prim_le S F) (a1sArm_registerKey_sig_le F) (a1sArm_registerKey_ddh_le F) ?_) <;> omega

/-! ## §2. Honest-Run `CheckPostGenQN` & `honStep` -/

private def HSt : TyLev AuSt := mkSigStShp AuthGdhHonest.auGdhHonStShp
private abbrev HR := AuthGdhHonCertsN.auGdhHonRespShpN
private abbrev HQ := AuthGdhHonQShp.auHonQShp
private abbrev CcpQN {Γ t} := checkCompPostQN QOut (Γ := Γ) (t := t)
private abbrev CpgQN {Γ t} := CheckPostGenQN QOut (Γ := Γ) (t := t)
private def HonSt (q_cap : ℕ) (s : AuSt.denote) : Prop := ValLev 0 0 0 (q_cap / 9) AuSt HSt s

private theorem honSt0 :
    AuthSigValLevQN.tyLevNoL123 AuSt HSt = true ∧ tyLevLeBN _ (AuthSigValLev.tyLevConst (BLen.const 0) _) HR = true ∧ tyLevLeBN AuSt HSt HSt = true :=
  ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl⟩
private theorem honInitC (S : Setup) (b : QueryBudget) :
    CcpQN (.cons (BLen.const 32 : TyLev (PB 32)) .nil) (a1s2KindProgH S b).init ((), HSt) = true := by kernel_rfl

private theorem chkSendH (S : Setup) (F : AuthKindFuels) :
    CpgQN (.cons (HSt.1, HQ.2.2.2.2.1) .nil) (mapComp tlAuthSigDdh (a1sSendCheckLegCH S F)) ((HR, HSt.1), ()) := by
  dsimp only [a1sSendCheckLegCH, letV, bindV, Comp.letC, Comp.iteC, mapComp]
  refine .letExpr rfl (.letExpr rfl (.letExpr rfl (.letExpr rfl (.letExpr rfl (.letExpr rfl ?_)))))
  refine .bind (.leaf (post := (⟨30000, 0, 0, 0, 1⟩, ⟨30000, 0, 0, 0, 1⟩)) (by kernel_rfl))
    (.ite rfl (.leaf (by exact andIff.mpr ⟨andIff.mpr ⟨honSt0.2.1, (andIff.mp honSt0.2.2).1⟩, rfl⟩)) (.leaf (by kernel_rfl)))

private abbrev evHon : EvLevOps where
  ev := AuthSigValLevQ.evalCompLevQ QOut; hRet _ _ := rfl
  hBind sh c k := by dsimp only [AuthSigValLevQ.evalCompLevQ]; cases AuthSigValLevQ.evalCompLevQ QOut sh c <;> rfl
  hRen c ξ shΓ shΔ h := AuthSigValLevQ.evalCompLevQ_rename QOut c ξ shΓ shΔ h

private theorem bJoinR (a b c : BLen) (h : AuthSigValLevQN.BLen.leBN (a.join b) c = true) :
    AuthSigValLevQN.BLen.leBN b c = true := by
  have hm (x y : ℕ) : AuthSigValLev.natMaxB x y = max x y := by simp only [AuthSigValLev.natMaxB, Nat.ble_eq]; split_ifs <;> omega
  simp only [AuthSigValLevQN.BLen.leBN, BLen.join, BLen.normL4, BLen.leB, hm, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h ⊢
  split_ifs at h with hk4 <;> dsimp only at h ⊢
  · rcases h with h | h <;> [left; right] <;> omega
  · right; rcases h with h | h <;> omega

private theorem leBNJoinR : ∀ (t : Ty pqAtomicSig) (a b c : TyLev t),
    tyLevLeBN t (AuthSigValLev.tyLevJoin t a b) c = true → tyLevLeBN t b c = true
  | .base s, a, b, c, h => by cases s <;> first | exact rfl | exact bJoinR a b c h
  | .unit, _, _, _, _ | .bool, _, _, _, _ => rfl
  | .nat, a, b, c, h => by cases a <;> cases b <;> cases c <;> simp [tyLevLeBN, AuthSigValLev.tyLevJoin] at h ⊢
  | .opt t, a, b, c, h | .list t, a, b, c, h | .tbl t, a, b, c, h => leBNJoinR t a b c h
  | .prod t u, a, b, c, h | .sum t u, a, b, c, h => by
      simp only [tyLevLeBN, AuthSigValLev.tyLevJoin, Bool.and_eq_true] at h ⊢
      exact ⟨leBNJoinR t a.1 b.1 c.1 h.1, leBNJoinR u a.2 b.2 c.2 h.2⟩

private theorem wrapQN {F p} {pS : TyLev p} {stG : TyLev A1G} {qS : TyLev AuQ} {rS : TyLev AuR}
    {core : Arm A1G fgCoreOutTy p}
    (h : CcpQN (.cons pS (.cons stG (.cons qS .nil))) (a1gWrapCoreArm F .v1 core) (rS, stG) = true) :
    CoreOK evHon tyLevLeBN pS stG qS rS core := by
  let shG := EnvLevShp.cons pS (.cons stG (.cons qS .nil))
  dsimp only [CcpQN, checkCompPostQN, a1gWrapCoreArm, AuthSigValLevQ.evalCompLevQ] at h
  rw [AuthSigV2Reach.ev_a1gHaltGuard F.K_on shG (.fst (.fst (.fst .v1))) (.snd (.fst (.fst .v1))) rfl rfl] at h
  dsimp only [AuthSigValLevQ.evalCompLevQ, evalExprLev, Expr.v0, Expr.v1, EnvLevShp.get] at h
  rw [AuthSigValLevQ.evalCompLevQ_rename QOut core Var.succ shG _ (fun _ => rfl)] at h
  cases he : AuthSigValLevQ.evalCompLevQ QOut shG core with
  | none => rw [he] at h; cases h
  | some sc =>
      rw [he] at h; dsimp only [evalExprLev, Expr.v0, Expr.v1, EnvLevShp.get] at h
      obtain ⟨hR, hSt⟩ := andIff.mp (leBNJoinR _ _ _ _ h)
      obtain ⟨hSt1, hAux⟩ := andIff.mp hSt; obtain ⟨hSt11, hSigB⟩ := andIff.mp hSt1
      exact ⟨sc, he, hR, (andIff.mp hSt11).2, hSigB, hAux⟩

private abbrev cpgHon : CpgOps where
  toEvLevOps := evHon; Cpg := CpgQN
  A1gOK pS stG qS rS arm := CcpQN (.cons pS (.cons stG (.cons qS .nil))) arm (rS, stG) = true
  Cap _ := True; le := tyLevLeBN; le_prod := rfl; hWrap := wrapQN
  hRetC he hle := .leaf (by dsimp only [checkCompPostQN, AuthSigValLevQ.evalCompLevQ]; rw [he]; exact hle)
  hBindRetC hc he hle := .leaf (by dsimp only [evHon] at hc; dsimp only [checkCompPostQN, AuthSigValLevQ.evalCompLevQ]; rw [hc]; dsimp only; rw [he]; exact hle)
  hIte := .ite; hLet := .letExpr; hBindSum _ hm hl hr := .bind hm (.caseSum rfl hl hr)
  hDisp := AuthSigValLevQN.checkPostGenQN_dispatchAuthQ

private theorem cpgHonH (S : Setup) (b : QueryBudget) :
    CpgQN (.cons HSt (.cons HQ .nil)) (RCl S b).handle (HR, HSt) :=
  AuthSigV2Reach.auSig_cpg_of_a1g cpgHon S b rfl rfl rfl honSt0.2.1 honSt0.2.2 (by kernel_rfl) trivial
    (.letExpr rfl ((chkSendH S (FOf S b)).rename wk1 _ (fun | .zero => rfl | .succ v => nomatch v)))
    (AuthGdhHonCertsN.auGdh_certHonN_arm1 S b) (AuthGdhHonCertsN.auGdh_certHonN_arm2 S b) (AuthGdhHonCertsN.auGdh_certHonN_arm3 S b)
    (AuthGdhHonCertsN.auGdh_certHonN_arm4 S b) (AuthGdhHonCertsN.auGdh_certHonN_arm5 S b) (AuthGdhHonCertsN.auGdh_certHonN_arm6 S b)
    (AuthGdhHonCertsN.auGdh_certHonN_arm7 S b) (AuthGdhHonCertsN.auGdh_certHonN_arm8 S b) (AuthGdhHonCertsN.auGdh_certHonN_arm9 S b)
    (AuthGdhHonCertsN.auGdh_certHonN_arm10 S b) (AuthGdhHonCertsN.auGdh_certHonN_arm11 S b) (AuthGdhHonCertsN.auGdh_certHonN_arm12 S b)

private theorem gsHonRaw {w : ℕ} (hw0 : 0 < w) {Γ t} (c : AuComp Γ t)
    (hR : Compile.CompCompileOn.QueriesIn (CanonComp.AuthSigDdhTagInRange tightWidths) c) (ρ : Env Γ) {v}
    (hv : v ∈ gsupp (J w hw0) (HonAns w hw0) (wireEval (reSampC (pqBaseSampFn w hw0) (canonAuTruncC tightWidths c)) ρ)) :
    v ∈ gsupp IAu RejP (wireEval c ρ) :=
  AuthGdhHonTransfer.gsupp_canonKiTruncReSamp_hon tightWidths _ (fun g x y => AuthGdhHonQOut.auHonAnsP g x y ∧ AuthGdhHonRecvRej.auKemRejP g x y)
    (pqBaseSampFn w hw0) (AuthGdhDynXArms.pqBaseSampFn_support_subsetG w hw0)
    (fun g => (AuthSigValLev.auAuthSigDdhCapG_canon_eq tightWidths PqCanonSimHoles.authAnsCap g).le)
    (fun g x _ ⟨a, ha, hy⟩ => ⟨hy ▸ AuthGdhHonAns.auHonAnsP_of_sigDdhHonest tightWidths g x a ha, AuthGdhHonRecvRej.auKemRejP_of_honW tightWidths g x _ ⟨a, ha, hy⟩⟩)
    (fun g x y h => ⟨AuthGdhHonTransfer.auHonAnsP_truncVal g x y h.1, AuthGdhHonRecvRej.auKemRejP_truncVal g x y h.2⟩) c hR ρ hv

private theorem supHonSub {w : ℕ} (hw0 : 0 < w) {Γ t} (c : Comp pqAtomicOps (J w hw0) Γ t) (ρ : Env Γ) (hc : QLowS w hw0 c ρ) :
    let _ := (WS w hw0).domCodec; let _ := (WS w hw0).pairCodec; let e := (WS w hw0).wireIso
    Form1.RestrictSupport.supportWhere (fun q y => ∃ a, SigDdhAnsHonest (e.toQ q) a ∧ e.ansBack q a = y) (wireEval c ρ) ⊆
      gsupp (J w hw0) (HonAns w hw0) (wireEval c ρ) := by
  let _ := (WS w hw0).domCodec; let _ := (WS w hw0).pairCodec; let e := (WS w hw0).wireIso
  exact (AuthGdhSupportWhereQFit.supportWhere_subset_gsupp_of_qfit (I := J w hw0) (A := ALow w hw0)
    (A' := fun g x y => HonAns w hw0 g x y ∧ ALow w hw0 g x y) (Q := SDom)
    (P := fun q y => ∃ a, SigDdhAnsHonest (e.toQ q) a ∧ e.ansBack q a = y)
    (fun g x y hq ⟨a, ha, hya⟩ => by
      have hSh : ShortAnsAt _ (pqChalAnsBudget ∘ e.toQ) ⟨g, x⟩ y := by
        rw [← hya]; exact (PhaseQueriesLe.shortAnsAt_wireIso_iff e pqChalAnsBudget ⟨g, x⟩ a).mp (PqCanonKeyIndExec.sigDdhAnsHonest_shortAnsAt _ a ha)
      have hPA := hDomA hw0 g x y hq hSh
      exact ⟨⟨⟨a, ha, hya⟩, hPA⟩, AuthGdhDynXShort.auGdhLowCapG_of_shortAns hw0 g x y hq ⟨hSh, hPA⟩⟩)
    (fun _ _ _ h => h.2) c ρ hc).trans (gsupp_mono_ans (fun _ _ _ h => h.1) _)

attribute [local irreducible] a1s2KindInit

private theorem honInit (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) (pk : Bytes) (q_cap : ℕ) :
    ∀ v ∈ gsupp (J w hw0) (HonAns w hw0) (wireEval (RS S b hw0).init (.cons pk .nil)), HonSt q_cap v.2 := fun v hv => by
  have hraw := gsHonRaw hw0 _ (PqCanonClampIn.redQueriesIn_clampIn1 _ _ (CanonCompInst.a1s2H_inRange S b)).init (.cons pk .nil) hv
  change v ∈ gsupp IAu RejP (wireEval (PqCanonClampIn.clampPhase1 (a1s2KindProgH S b).init) (.cons pk .nil)) at hraw
  rw [AuthGdhInitSplit.wireEval_clampPhase1 (a1s2KindProgH S b).init pk] at hraw
  exact AuthGdhDynXArms.valLev_mono le_rfl le_rfl le_rfl (Nat.zero_le _) AuSt HSt
    (AuthSigValLevQN.checkCompPostQN_sound (L1 := 0) (L2 := 0) (L3 := 0) (L4 := 0) (by decide) le_rfl RejP QOut
      (fun g se sc x y hq hx hy => AuthGdhHonQOut.qOutHon_sound g se sc x y hq hx hy.1.1) _ _ _
      (.cons (PqCanonClampIn.clampFixedVal (PB 32) pk) .nil) (honInitC S b) ⟨List.length_take_le 32 pk, trivial⟩ v hraw).2

section
attribute [local irreducible] _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.extractHC
  fgCoreArm_sendH fgCoreArm_recv _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftBase a1sCaseAPa2AtomicE a1sPutSimSigBE

private theorem delNone {A : AnsPred IAu} (F : AuthKindFuels) {Γ} (stE : AuExpr Γ AuSt) (core : AuComp Γ fgCoreOutTy) (ρ : Env Γ)
    (hc : ∀ y ∈ gsupp IAu A (wireEval core ρ), y.1 = Sum.inl ()) :
    ∀ u ∈ gsupp IAu A (wireEval (a1sDelegateCoreArm F stE core) ρ), u.1 = Sum.inl () := by
  intro u hu; unfold a1sDelegateCoreArm at hu; dsimp only [wireEval] at hu; split at hu
  · rw [mem_gsupp_pure hu]; rfl
  · obtain ⟨_, h1, hu⟩ := mem_gsupp_bind hu; obtain rfl := mem_gsupp_pure h1
    obtain ⟨x2, hx2, hu⟩ := mem_gsupp_bind hu; rw [mem_gsupp_pure hu]
    exact hc x2 (cast (congrArg (x2 ∈ gsupp IAu A ·)
      (Compile.NatRangeCut.wireEval_rename core Var.succ ρ (.cons ((stE.pair .unit).eval ρ) ρ) (fun _ => rfl))) hx2)

private theorem recvNone (S : Setup) (F : AuthKindFuels) (opk : Bool) (x : authRecvQAtomicTy.denote) (s : AuSt.denote) (q : AuQ.denote) (hl : x.2.2.2.1.2.2.2.2.2.length ≠ 1568) :
    ∀ u ∈ gsupp IAu RejP (wireEval (a1sArm_recv S F opk) (.cons x (.cons s (.cons q .nil)))), u.1 = Sum.inl () := fun u hu => by
  unfold a1sArm_recv a1sWrapNonSendArm at hu; dsimp only [wireEval] at hu; split at hu
  · rw [mem_gsupp_pure hu]; rfl
  · exact delNone F .v1 _ (.cons x (.cons s (.cons q .nil)))
      (AuthGdhHonRecvRej.fgCoreArm_recv_aNone S F opk (fun _ _ _ h => h.1.2)
        (a1sSimAtomicE (.fst .v1)) (a1sSigBAtomicE (.fst .v1)) (.snd .v1) .v0 _ hl) u hu

private theorem sendNone (S : Setup) (F : AuthKindFuels) (opk : Bool) {x : authSendQAtomicTy.denote} {s : AuSt.denote} {q : AuQ.denote}
    {u} (hu : u ∈ gsupp IAu RejP (wireEval (a1sArm_sendH S F opk) (.cons x (.cons s (.cons q .nil)))))
    (hl : x.2.2.2.1.length ≠ x.2.2.2.2.length) : u.1 = Sum.inl () := by
  unfold a1sArm_sendH at hu; dsimp only [wireEval] at hu; split at hu
  · rw [mem_gsupp_pure hu]; rfl
  · obtain ⟨pre, hpre, hu⟩ := mem_gsupp_bind hu; rcases pre with r | u0
    · dsimp only [Expr.v0, Expr.eval, Env.get, Sum.elim] at hu; rw [mem_gsupp_pure hu]
      obtain ⟨_, hx, hpre⟩ := mem_gsupp_bind hpre; obtain rfl := mem_gsupp_pure hx
      let ρ0 := Env.cons (S := pqAtomicSig) x (.cons s (.cons q .nil))
      let arg := (Expr.pair (.fst .v1) .v0 : AuExpr [authSendQAtomicTy, AuSt, AuQ] _).eval ρ0
      have hz := cast (congrArg (Sum.inl r ∈ gsupp IAu RejP ·)
        (Compile.NatRangeCut.wireEval_rename (mapComp tlAuthSigDdh (a1sSendCheckLegCH S F)) wk1 (.cons arg .nil) (.cons arg ρ0)
          (fun | .zero => by simp [wk1] | .succ v => nomatch v))) hpre
      unfold a1sSendCheckLegCH letV bindV Comp.letC Comp.iteC at hz; dsimp only [mapComp, wireEval] at hz
      iterate 6 (obtain ⟨_, h, hz⟩ := mem_gsupp_bind hz; obtain rfl := mem_gsupp_pure h)
      obtain ⟨_, -, hz⟩ := mem_gsupp_bind hz; split at hz <;> (have hq := mem_gsupp_pure hz; cases hq; try rfl)
    · dsimp only [Expr.v0, Expr.eval, Env.get, Sum.elim] at hu
      let ρu : Env [.unit, SumRS, authSendQAtomicTy, AuSt, AuQ] := .cons u0 (.cons (.inr u0) (.cons x (.cons s (.cons q .nil))))
      exact delNone F .v3 _ ρu (AuthGdhHonSendRej.fgCoreArm_sendH_aNone RejP S F opk _ _ _ _ .v2 ρu hl) u hu

section
attribute [local irreducible] a1s2KindHandleH a1sArm_sendH a1sArm_recv

private theorem honStep {S : Setup} {b : QueryBudget} {w n : ℕ} (hSide : S2 S b w n)
    {s : AuSt.denote} {t : AuthQuery S} (ht : ((Ag S).encQ t).length ≤ n) (hs : HonSt n s) :
    let hw0 := hw0_of hSide
    ∀ v ∈ gsupp (J w hw0) (HonAns w hw0) (wireEval (RS S b hw0).handle (.cons s (.cons ((Ac S).qenc t) .nil))),
      (BitCodec.encode ((Ac S).rdec t v.1)).length ≤ n ∧ HonSt n v.2 := fun v hv => by
  have hw0 := hw0_of hSide; have hn19 : 2 ^ 19 ≤ n := hSide.2.1
  have hraw := gsHonRaw hw0 _ (PqCanonClampIn.redQueriesIn_clampIn1 _ _ (CanonCompInst.a1s2H_inRange S b)).handle _ hv
  obtain ⟨hsum, hxV⟩ := AuthGdhHonQShp.auTGdh_qencLevHon S t ht
  have h192 := (AuthGdhFitsSide.auTGdh_fits_of_side hSide (PqCanonFuels.authNIO_ge_n n) (k := 0) (Nat.zero_le _)).1
  have H := CheckPostGenQN.sound (L1 := AuthGdhHonQShp.auQL1 t) (L2 := AuthGdhHonQShp.auQL2 t) (L3 := 0) (L4 := n / 9)
    (by omega) (by omega) RejP (fun g se sc x y hq hx hy => AuthGdhHonQOut.qOutHon_sound g se sc x y hq hx hy.1.1)
    (cpgHonH S b) (.cons s (.cons ((Ac S).qenc t) .nil))
    ⟨AuthGdhDynXArms.valLev_mono (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) le_rfl _ _ hs, hxV, trivial⟩ v hraw
  refine ⟨?_, AuthSigValLevQN.valLev_zero_of_noL123 _ _ honSt0.1 H.2⟩
  have hNoDh := AuthSigV2Reach.auSig_noDh_handle S b RejP s t hraw
  have hRdecANone : (BitCodec.encode ((Ac S).rdec t (Sum.inl ()))).length ≤ 16 := by
    have h := Abstract.ShortAnsWitness.encode_nat_len_le 0; simp at h; exact h.trans (by decide)
  change v ∈ gsupp IAu RejP (wireEval (a1s2KindHandleH S b) _) at hraw; rw [a1s2KindHandleH_eq_dispatch] at hraw
  have hW {z} (he : _ = z) := cast (congrArg (v ∈ gsupp IAu RejP ·) he) hraw
  by_cases heq : AuthGdhHonQShp.AuSendLenEq t
  · by_cases hkem : AuthGdhHonQShp.auQL2 t = 0 ∨ 1568 ≤ AuthGdhHonQShp.auRecvKemLen t
    · exact (AuthGdhHonRespLenN.authRdec_encode_le_N v.1 hNoDh H.1).trans (AuthGdhHonRespLenN.auHon_bound_le_n t ht le_rfl hn19 heq hkem)
    · have hRej : v.1 = Sum.inl () := by
        cases t with
        | recvOPK _ _ _ m | recvNoOPK _ _ _ m =>
            have hm : m.hdr.kemCt.length ≠ 1568 := by dsimp only [AuthGdhHonQShp.auQL2, AuthGdhHonQShp.auRecvKemLen] at hkem; omega
            first | exact recvNone S _ true _ s _ hm v (hW (AuthGdhHonRecvRej.wireEval_dispatchAuthQ_recvOpk (qE := .v1) rfl))
                  | exact recvNone S _ false _ s _ hm v (hW (AuthGdhHonRecvRej.wireEval_dispatchAuthQ_recvNoOpk (qE := .v1) rfl))
        | _ => exact absurd (Or.inl rfl) hkem
      rw [hRej]; omega
  · have hRej : v.1 = Sum.inl () := by
      cases t with
      | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ =>
          first | exact sendNone S _ true (hW (AuthGdhHonRecvRej.wireEval_dispatchAuthQ_sendOpk (qE := .v1) rfl)) heq
                | exact sendNone S _ false (hW (AuthGdhHonRecvRej.wireEval_dispatchAuthQ_sendNoOpk (qE := .v1) rfl)) heq
      | _ => exact absurd trivial heq
    rw [hRej]; omega
end
end

/-! ## §3. 2-Kind Phase Closers -/

private theorem tchLtMax (B0 : ℕ) (snap : RAMSnapshot numRegs) :
    ∀ a ∈ snap.touched, a < max B0 (snap.touched.sup id + 1) :=
  fun _ ha => lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) ha)) (Nat.le_max_right _ _)

attribute [local irreducible] a1s2KindHandleH canonAuthSplitNums

private abbrev EMF := Compile.PqAuthMFTable.pqAuthEMF
private abbrev dInit (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w) (n : ℕ) : ℕ :=
  tD_of (authNIO n) + (35 * (RS S b hw0).init.cost + 1000000000)
private abbrev dK (S : Setup) (b : QueryBudget) (n : ℕ) (k : Fin 2) : ℕ :=
  pqCanonDeltaOffOn 10850 (KC b 0) n 280 100 6800050000 (canonAuthSplitNums S b).sig k
private abbrev hmS (S : Setup) (b : QueryBudget) (n : ℕ) : ℕ := pqCanonHm S b (b.q_ro + b.q_roRoot) (authNIO n) n
private abbrev HpS (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w) (n c0 c1 : ℕ) : ℕ :=
  hp2Kind (pqCanonHB w (authNIO n)) (dInit S b w hw0 n) (dK S b n 0) (dK S b n 1) c0 c1
private abbrev NatInvS (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w) (n c0 c1 : ℕ) :=
  NatInv2Kind w sEnc (pqCanonHB w (authNIO n)) (dInit S b w hw0 n) (dK S b n 0) (dK S b n 1) c0 c1 (hmS S b n) AuSt
private abbrev auTSigRed (S : Setup) (b : QueryBudget) {w : ℕ} (hw64 : 64 ≤ w) (n : ℕ) :=
  let hw0 : 0 < w := by omega
  Compile.CompileSim.compileRedB 35 w (EMF w) (SigEC w hw0) (RS S b hw0)
    (canonAuTSigNatRCG S b hw64 n (canonAuthHeadlineFuels S b n))
private abbrev hSpace (S : Setup) (b : QueryBudget) {n tS} (h : tS ≤ pqCanonTSMax (authNIO n)) := pqCanonHm_add_ts_le S b (q_off := b.q_ro + b.q_roRoot) (n := n) h
private abbrev nWOK {S b w n} (hs : S2 S b w n) {tS} (h : tS ≤ pqCanonTSMax (authNIO n)) := pqCanonHm_natWidthAt_of_ramWidthOK (n := n) (hw0_of hs) h hs.2.2.2
private theorem hpFin {S : Setup} {b : QueryBudget} {w n c0 c1 : ℕ} (hs : S2 S b w n) (hc0 : c0 ≤ KC b 0) (hc1 : c1 ≤ KC b 1) :
    let hw0 := hw0_of hs
    HpS S b w hw0 n c0 c1 + (tD_of (authNIO n) + (35 * (RS S b hw0).finish.cost + (canonAuthHeadlineFuels S b n).sigXF)) ≤ hmS S b n :=
  AuthSigV2Certs.canonAuTSig_hp_le_hm S b (n := n) (hw0_of hs) (q_total_le_two_pow_192_of_ramWidthOK hs.1 hs.2.2.2) hc0 hc1

private abbrev PhOk {w : ℕ} (hw0 : 0 < w) {Γ t} (prog : _root_.MainSecurity.RAMProgram numRegs) (fuel : ℕ)
    (snap : RAMSnapshot numRegs) (bs : List Bool) (cm : Comp pqAtomicOps (J w hw0) Γ t) (ρ : Env Γ)
    (Rel : List Bool × RAMSnapshot numRegs → t.denote → Prop) : Prop :=
  letI := (WS w hw0).domCodec; letI := (WS w hw0).pairCodec
  Compile.CompileSim.PhaseOKG w RAMMacros.none sEnc (A1 w hw0) prog fuel snap bs cm ρ id Rel

private abbrev InRun {w : ℕ} (hw0 : 0 < w) (prog : _root_.MainSecurity.RAMProgram numRegs) (fuel : ℕ)
    (snap : RAMSnapshot numRegs) (bs : List Bool) (out : List Bool) (c_end : RAMCfg numRegs) : Prop :=
  letI := (WS w hw0).domCodec; letI := (WS w hw0).pairCodec
  some (out, c_end) ∈ Form1.RestrictSupport.supportWhere (wireAnsPred (A1 w hw0))
    (ramRunPhase (spec := wireSpec (J w hw0)) w RAMMacros.none prog fuel snap bs)

private abbrev InTouched {w : ℕ} (hw0 : 0 < w) (prog : _root_.MainSecurity.RAMProgram numRegs) (fuel : ℕ)
    (snap : RAMSnapshot numRegs) (bs : List Bool) (B : ℕ) : Prop :=
  ∀ {out c_end}, InRun hw0 prog fuel snap bs out c_end → ∀ a ∈ c_end.touched, a < B

private theorem relInRun {w : ℕ} (hw0 : 0 < w) {Γ t} {prog fuel snap bs} {cm : Comp pqAtomicOps (J w hw0) Γ t} {ρ : Env Γ}
    {Rel : List Bool × RAMSnapshot numRegs → t.denote → Prop} (hPh : PhOk hw0 prog fuel snap bs cm ρ Rel)
    {out c_end} (ho : InRun hw0 prog fuel snap bs out c_end) :
    ∃ snap' v, v ∈ gsupp (J w hw0) (A1 w hw0) (wireEval cm ρ) ∧ Rel (out, snap') v := by
  let _ := (WS w hw0).domCodec; let _ := (WS w hw0).pairCodec
  obtain ⟨_, _, hsome, -, -, v, -, hvg, hrel⟩ := PhaseQueriesLe.phaseOKG_q_where_halts_queries w RAMMacros.none sEnc (A1 w hw0)
    (fun _ _ => True) _ _ snap bs cm ρ id _ hPh (PhaseQueriesLe.compQFit_true _ _ _) (wireAnsPred (A1 w hw0))
    (fun _ _ _ _ hy => hy) (some (out, c_end)) ho
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsome); exact ⟨_, v, hvg, hrel⟩

private theorem pkLen200k {n : ℕ} (hn : n ≤ ramWireMax) {pk : Bytes} (hpk : (BitCodec.encode pk).length ≤ authNIO n) : pk.length ≤ 200000 := by
  rw [Abstract.ShortAnsWitness.encode_bytes_len] at hpk; unfold ramWireMax at hn; unfold authNIO at hpk; omega

private theorem initCore {S : Setup} {b : QueryBudget} {w n : ℕ} (hs : S2 S b w n)
    (pk : Bytes) (hpk : ((SigW S).cIn.encode pk).length ≤ authNIO n) (hpk200 : pk.length ≤ 200000) :
    let hw0 := hw0_of hs; let red := auTSigRed S b hs.1.1 n
    PhOk hw0 red.initP red.tInit (RAMSnapshot.empty numRegs) ((SigW S).cIn.encode pk) (RS S b hw0).init (.cons pk .nil)
      (fun p z => (SigWB S w hw0).cAIn.decodeOut p.1 = z.1 ∧ NatInvS S b w hw0 n 0 0 p.2 z.2) ∧
    InTouched hw0 red.initP red.tInit (RAMSnapshot.empty numRegs) ((SigW S).cIn.encode pk) (SpS S b n) := by
  have hw64 := hs.1.1; have hw192 := hs.1.2; have hw0 := hw0_of hs
  let _ := (WS w hw0).domCodec; let _ := (WS w hw0).pairCodec; let nIO := authNIO n; let R := RS S b hw0
  have hgI := (canonAuTSig_redGenOK1HT_cap S b hw64 hw192).init (auTGdh_compXB_exactX w hw0 R.init)
  obtain ⟨hLayI, _, _⟩ := canonAuTSig_phases_le_cap S b hw64
  have htSI_max : 10000 ≤ pqCanonTSMax nIO := by unfold pqCanonTSMax; omega
  have hHm0 : pqCanonHB w nIO + dInit S b w hw0 n ≤ hmS S b n := by
    have h0 := hpFin hs (Nat.zero_le _) (Nat.zero_le _); dsimp only [HpS] at h0; rw [hp2Kind_zero] at h0; exact Nat.le_of_add_right_le h0
  have hxFit : Compile.Interface.ValFitsW w sEnc (CanonComp.PBT 32) pk := by
    show _root_.MainSecurity.Fits w (sEnc (S := pqAtomicSig) (.pbytes 32) pk).length
    have hpk' : (BitCodec.encode pk).length ≤ authNIO n := hpk
    rw [AuthGapDhReach.sEnc_pbytes_len]; have := Abstract.ShortAnsWitness.encode_bytes_len pk
    have := (authNIO_lt_two_pow_w hs).2.1; unfold _root_.MainSecurity.Fits; omega
  have htDI : Native.DesSlope.ndesSlopeTD (pbPqLay 32) w ((SigW S).cIn.encode pk).length ≤ tD_of nIO := by
    unfold Native.DesSlope.ndesSlopeTD; rw [show Native.DesSlope.laySlope (pbPqLay 32) = 65 from rfl, show Native.DesSlope.layConst (pbPqLay 32) = 147 from rfl]; nlinarith [hw192, hpk]
  have hBoth := PqCanonTouchedAt.natInit_phaseOKG_and_touched_at (I := J w hw0) (B := SpS S b n) hw0 _ sEnc _ _ _ _ _ 3 _ _ _ 1000000000 _ (tD_of nIO) 10000 _
    (hSpace S b htSI_max) (pbPqLay 32) (layW_pb (by omega) 32) rfl (unitSer w []) (Compile.Touched.NativePhase.unitSer_t w []) R.init hgI le_rfl
    (SigWB S w hw0).cAIn.decodeOut (nWOK hs htSI_max) (pqCanonLayoutOK hLayI.2) le_rfl hHm0 _ (inOK_pqCanonHB_of_len_le hw0 hs.2.2.2 hpk)
    (pbPq_layEnc 32 pk).symm (pbPq_layOK 32 pk) hxFit htDI (unitSer_tS_le w) (fun _ => rfl)
    (Nat.add_le_add_left (AuthSigV2Certs.auTSig_xInit S b hw64 hw192 hs.2.2.1 hpk200) _) le_rfl (auSigReach2_init hs pk hpk).2.1
  exact ⟨phaseOKG_mono_rel hBoth.1 (fun _ _ ⟨hd, hinv⟩ => ⟨hd, by dsimp only [NatInvS, NatInv2Kind]; rw [hp2Kind_zero]; exact hinv⟩), hBoth.2⟩

private theorem finCore {S : Setup} {b : QueryBudget} {w n c0 c1 : ℕ}
    (hs : S2 S b w n) (hc0 : c0 ≤ KC b 0) (hc1 : c1 ≤ KC b 1) (snap : RAMSnapshot numRegs) (s : AuSt.denote) (bv : Bool)
    (hInv : NatInvS S b w (hw0_of hs) n c0 c1 snap s) (hR : AuSigReach2 S b n (c0 + c1) s) :
    let hw0 := hw0_of hs; let red := auTSigRed S b hs.1.1 n
    PhOk hw0 red.finishP red.tFin snap ((SigW S).cAOut.encode bv) (RS S b hw0).finish (.cons s (.cons bv .nil)) (fun p o => (SigWB S w hw0).cOut.decodeOut p.1 = o) ∧
    ((∀ a ∈ snap.touched, a < SpS S b n) → InTouched hw0 red.finishP red.tFin snap ((SigW S).cAOut.encode bv) (SpS S b n)) ∧
    (∀ {out c_end}, InRun hw0 red.finishP red.tFin snap ((SigW S).cAOut.encode bv) out c_end → ∃ o' tail, (SigW S).cOut.decode out = some (o', tail)) := by
  have hw64 := hs.1.1; have hw192 := hs.1.2; have hw0 := hw0_of hs
  let _ := (WS w hw0).domCodec; let _ := (WS w hw0).pairCodec
  let nIO := authNIO n; let R := RS S b hw0; let F := canonAuthHeadlineFuels S b n
  let tSF := 100 * (nIO + 1) + 40000000; let tB := 35 * R.finish.cost + F.sigXF; let so := pbPairSer w 1569 64 []
  let encB := (SigW S).cAOut.encode bv; let ρ : Env [AuSt, .bool] := .cons s (.cons bv .nil); let decOut := (SigW S).cOut.decode
  have hgF := (canonAuTSig_redGenOK1HT_cap S b hw64 hw192).finish (auTGdh_compXB_exactX w hw0 R.finish)
  obtain ⟨_, _, hLayF⟩ := canonAuTSig_phases_le_cap S b hw64
  have htSF_max : tSF ≤ pqCanonTSMax nIO := by unfold tSF pqCanonTSMax; omega
  have hBF := hSpace S b htSF_max
  have hIn := inOK_pqCanonHB_of_len_le (w := w) (nIO := nIO) hw0 hs.2.2.2
    ((by change (BitCodec.encode bv).length ≤ 2 ^ 20; cases bv <;> decide : encB.length ≤ 2 ^ 20).trans (Nat.le_max_right _ _))
  have htBF : 35 * R.finish.cost + Compile.CompXBExact.exactX (A1 w hw0) (EMF w) (SigEC w hw0) R.finish ρ ≤ tB :=
    Nat.add_le_add_left ((AuthSigV2Certs.auTSig_xFin S b hw64 s bv ⟨Compile.Phase.Repr_valFitsW _ _ _ _ _ _ _ _ hInv.2.2.2, trivial, trivial⟩).trans (Nat.le_add_right 1000000000 _)) _
  obtain ⟨hPserF, hFitsFin, _, _⟩ := auSigReach2_finish hs s hR bv
  have hDecB (o : Bytes × Bytes) : decOut (so.bits o) = some (o, []) := by
    rw [pbPairSer_bits]; change BitCodec.decode _ = _
    simpa using Form1.NativeCodecsLawful.dec_enc (MainSecurity.BitCodecProofs.lawfulBitCodec_prod Form1.NativeCodecsLawful.lawful_bytes Form1.NativeCodecsLawful.lawful_bytes) o []
  have hOutDec (o : Bytes × Bytes) : (SigWB S w hw0).cOut.decodeOut (so.bits o) = o := by
    unfold _root_.MainSecurity.WireCodec.decodeOut; rw [show (SigWB S w hw0).cOut.decode (so.bits o) = some (o, []) from hDecB o]
  let Bsp := SpS S b n
  have hRun (B) (hBB : hmS S b n + tSF ≤ B) (hst : ∀ a ∈ snap.touched, a < B) (dec : List Bool → Bytes × Bytes) (hOut : ∀ o, dec (so.bits o) = o) :=
    PqCanonTouchedAt.natFin_phaseOKG_and_touched_at (I := J w hw0) (B := B) hw0 _ sEnc _ (EMF w) (SigEC w hw0) _ _ 3 _ _ _ F.sigXF tB (tD_of nIO) tSF
      _ hBB boolLay (layW_bool w) rfl so (Compile.Touched.NativePhase.pbPairSer_t w 1569 64 []) R.finish hgF le_rfl dec _ hPserF
      (nWOK hs htSF_max) (pqCanonLayoutOK hLayF.2) (hpFin hs hc0 hc1) (AuthSigV2Reach.valLev_finish_tS_le w n) (fun o _ => hOut o)
      snap hst hInv encB hIn (bool_layEnc bv).symm (bool_layOK bv) trivial (AuthGdhSimMidGsupp.boolLay_ndesSlopeTD_le (nIO := nIO) hw192 bv) htBF le_rfl hFitsFin
  have hAny dec (h : ∀ o, dec (so.bits o) = o) := (hRun (max Bsp (snap.touched.sup id + 1)) (hBF.trans (Nat.le_max_left _ _)) (tchLtMax Bsp snap) dec h).1
  refine ⟨hAny _ hOutDec, fun hst => (hRun Bsp hBF hst _ hOutDec).2, fun {out c_end} ho => ?_⟩
  cases h : decOut out with
  | some p => exact ⟨p.1, p.2, h⟩
  | none =>
      let d (x : Bytes) bs := (decOut bs).elim (x, []) Prod.fst
      obtain ⟨_, v1, hv1, r1⟩ := relInRun hw0 (hAny (d []) (fun o => by dsimp only [d]; rw [hDecB o]; rfl)) ho
      obtain ⟨_, v2, hv2, r2⟩ := relInRun hw0 (hAny (d [0]) (fun o => by dsimp only [d]; rw [hDecB o]; rfl)) ho
      have h12 : d [] out = d [0] out := r1.trans (((mem_gsupp_pure hv1).trans (mem_gsupp_pure hv2).symm).trans r2.symm)
      dsimp only [d] at h12; rw [h] at h12; cases h12

private theorem flArith (on : Bool) (n qtot hCost cK m0 rio : ℕ) :
    let tS := if on then 725000000 else 150000
    let tK := if on then 10850 * cK + 4000000000 * (m0 + 1) + 280 * (n + 1) + 6800050000 else 10850 * cK + 160000000 * m0 + 400000000 + 100 * (n + 1) + 400000
    (tD_of n + 5) + min (35 * hCost + xLim qtot n) (if on then k0Lim cK m0 n else k1Lim cK m0 n) + (7 + (2 + 2 * tS)) + 1 ≤
    min ((tD_of n + 5) + (35 * hCost + (4000000000 * (qtot + 1) + 150 * (n + 1))) + (7 + (2 + 2 * (26 * (n + 1) + 3400000000))) + 1) (tK + rio) := by
  intro tS tK; cases on <;> simp only [tS, tK, ↓reduceIte, Bool.false_eq_true] <;>
    exact le_min ((Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left (Nat.min_le_left _ _) _) _) _).trans (by dsimp only [tD_of, xLim]; omega))
      ((Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left (Nat.min_le_right _ _) _) _) _).trans (by dsimp only [tD_of, k0Lim, k1Lim]; omega))

private theorem stepCore {S : Setup} {b : QueryBudget} {w n c0 c1 : ℕ}
    (hs : S2 S b w n) (hc0 : c0 ≤ KC b 0) (hc1 : c1 ≤ KC b 1) (hsum : c0 + c1 < b.q_total)
    (snap : RAMSnapshot numRegs) (s : AuSt.denote) (t : AuthQuery S)
    (hk0 : (Ag S).kind t = 0 → c0 < KC b 0) (hk1 : (Ag S).kind t ≠ 0 → c1 < KC b 1)
    (hlen : ((Ag S).encQ t).length ≤ n) (hInv : NatInvS S b w (hw0_of hs) n c0 c1 snap s)
    (hR : AuSigReach2 S b n (c0 + c1) s) (hStepX : AuthSigV2DX.AuTSigStepXOK S b w (hw0_of hs) n s t) :
    let hw0 := hw0_of hs; let red := auTSigRed S b hs.1.1 n
    let fl := stepFuel w red.tStep (canonAuthHeadlineFuels S b n).sigKs (Ag S) t
    PhOk hw0 red.handleP fl snap ((Ag S).encQ t) (RS S b hw0).handle (.cons s (.cons ((Ac S).qenc t) .nil))
      (fun p v => (Ag S).decR t p.1 = (Ac S).rdec t v.1 ∧ NatInvS S b w hw0 n (c0 + if (Ag S).kind t = 0 then 1 else 0) (c1 + if (Ag S).kind t = 0 then 0 else 1) p.2 v.2) ∧
    ((∀ a ∈ snap.touched, a < SpS S b n) → InTouched hw0 red.handleP fl snap ((Ag S).encQ t) (SpS S b n)) ∧
    (∀ {out c_end}, InRun hw0 red.handleP fl snap ((Ag S).encQ t) out c_end → CanOut S t out) := by
  have hw64 := hs.1.1; have hw192 := hs.1.2; have hw0 := hw0_of hs
  let _ := (WS w hw0).domCodec; let _ := (WS w hw0).pairCodec
  let nIO := authNIO n; let R := RS S b hw0; let F := canonAuthHeadlineFuels S b n; let E := EMF w; let EC := SigEC w hw0
  let sp := (canonAuthSplitNums S b).sig; let m0 := KC b 0; let Bsp := SpS S b n; let red := auTSigRed S b hw64 n
  let c0' := c0 + if (Ag S).kind t = 0 then 1 else 0; let c1' := c1 + if (Ag S).kind t = 0 then 0 else 1
  let ρ : Env [R.σ, (Ac S).Q] := .cons s (.cons ((Ac S).qenc t) .nil)
  have hc0' : c0' ≤ m0 := by dsimp only [c0', m0]; split_ifs with h0; exact Nat.succ_le_of_lt (hk0 h0); exact hc0
  have hc1' : c1' ≤ KC b 1 := by dsimp only [c1']; split_ifs with h0; exact hc1; exact Nat.succ_le_of_lt (hk1 h0)
  have hgS := (canonAuTSig_redGenOK1HT_cap S b hw64 hw192).handleAt (auTGdh_compXB_exactX w hw0 R.handle)
  obtain ⟨_, hLayS, _⟩ := canonAuTSig_phases_le_cap S b hw64; have hStep := auSigReach2_step hs hsum s hR t hlen
  let tS := if (Ag S).kind t = 0 then 725000000 else 150000
  let Pser : authRT.denote → Prop := fun r => NoDhSecretsAuth r ∧ (BitCodec.encode ((Ac S).rdec t r)).length ≤ if (Ag S).kind t = 0 then 30000000 else 3000
  have htS_max : tS ≤ pqCanonTSMax nIO := by dsimp only [tS]; unfold pqCanonTSMax; split_ifs <;> omega
  have hBS := hSpace S b htS_max
  let tB := min (35 * R.handle.cost + xLim b.q_total n) (if (Ag S).kind t = 0 then k0Lim sp.cOn m0 n else k1Lim sp.cOff m0 n)
  have htB_ok : 35 * Form1.GenOKCAt.costAtS R.handle ρ + Compile.CompXBExact.exactX (A1 w hw0) E EC R.handle ρ ≤ tB :=
    le_min (Nat.add_le_add (Nat.mul_le_mul_left 35 (Form1.GenOKCAt.costAtS_le_cost R.handle _)) hStepX.1) hStepX.2
  have hΔ_ok : HpS S b w hw0 n c0 c1 + (tD_of n + tB) ≤ HpS S b w hw0 n c0' c1' := by
    dsimp only [HpS, c0', c1', tB]; by_cases h0 : (Ag S).kind t = 0 <;> simp only [h0, ↓reduceIte, Nat.add_zero] <;>
      [rw [← hp2Kind_step_zero]; rw [← hp2Kind_step_nonzero]] <;>
      exact Nat.add_le_add_left ((Nat.add_le_add_left (Nat.min_le_right _ _) _).trans (by dsimp only [dK, pqCanonDeltaOffOn, sp, m0, tD_of, k0Lim, k1Lim]; omega)) _
  let rs := authRSer w []; let eq := (Ag S).encQ t; let fl := stepFuel w red.tStep F.sigKs (Ag S) t
  let pc := natHandlePC hw0 (pqCanonFB w nIO) (Compile.CompCompile.compReq E EC R.handle) F.sigXS (Compile.CompCompile.compLen E EC R.handle) (tD_of n) tS authQLay (layW_authQ hw64) rs 3
  have hfuel_ok : pc.tPre + tB + pc.tSuf + 1 ≤ fl := by
    have hklt : (Ag S).kind t < 2 := (authQueryKind t).isLt
    dsimp only [pc, natHandlePC, tB, tS, fl]
    change (tD_of n + 5) + _ + _ + 1 ≤ stepFuel w ((tD_of n + 5) + (35 * R.handle.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1))) + (7 + (2 + 2 * (26 * (n + 1) + 3400000000))) + 1) (PqCanonFuels.pqCanonKindListOffOn 10850 m0 n 280 100 6800050000 sp) (Ag S) t
    dsimp only [stepFuel, PqCanonFuels.pqCanonKindListOffOn]
    by_cases h0 : (Ag S).kind t = 0
    · rw [h0]; simp only [↓reduceIte]; exact flArith true n b.q_total R.handle.cost sp.cOn m0 _
    · rw [show (Ag S).kind t = 1 by omega]; simp only [show ¬(1 = 0) by decide, ↓reduceIte]; exact flArith false n b.q_total R.handle.cost sp.cOff m0 _
  have hCodeEq : red.handleP = Compile.CompileRed.compilePhase w E EC pc R.handle :=
    AuthGdhSimMidGsupp.compilePhase_natHandlePC_indep_t hw0 E EC _ _ _ _ _ _ (tD_of n) tS authQLay _ rs 3 R.handle
  have htS_ok (r) : Pser r → 5 + rs.time r + 5 ≤ tS := fun ⟨hnoDh, hrlen⟩ => by
    have := authRSer_time_le w (π := []) (by simp) t hnoDh; dsimp only [rs, tS, Ac] at hrlen ⊢; split_ifs with h0 <;> simp only [h0, ↓reduceIte] at hrlen <;> omega
  have hRun (B) (hBB : hmS S b n + tS ≤ B) (hst : ∀ a ∈ snap.touched, a < B) {β} (outFn : authRT.denote → β) (decFn : List Bool → β)
      (hOut : ∀ r, Pser r → decFn (rs.bits r) = outFn r) :
      PhOk hw0 red.handleP fl snap eq R.handle ρ (fun p v => decFn p.1 = outFn v.1 ∧ NatInvS S b w hw0 n c0' c1' p.2 v.2) ∧ InTouched hw0 red.handleP fl snap eq B := by
    dsimp only [PhOk, InTouched, InRun]; rw [hCodeEq]
    exact PqCanonTouchedAt.natStep_phaseOKG_and_touched_at (I := J w hw0) (B := B) hw0 _ sEnc _ E EC _ _ 3 _ _ _ _ F.sigXS tB (tD_of n) tS
      _ hBB authQLay (layW_authQ hw64) authQLay_noList rs (Compile.Touched.NativePhase.authRSer_t w [])
      R.handle hgS le_rfl outFn decFn Pser (fun v hv => (hStep.1 v hv).2) (nWOK hs htS_max)
      (pqCanonLayoutOK hLayS.2) hΔ_ok (Nat.le_of_add_right_le (hpFin hs hc0' hc1')) htS_ok hOut snap hst hInv _
      (inOK_pqCanonHB_of_len_le hw0 hs.2.2.2 (hlen.trans (PqCanonFuels.authNIO_ge_n n))) (authQ_layEnc S t) (authQ_layOK S t)
      (Native.PqPhaseLaySer.authQ_valFitsW_of_fits hs.2.2.1 hw64 t (lt_of_le_of_lt (hlen.trans (PqCanonFuels.authNIO_ge_n n)) (authNIO_lt_two_pow_w hs).2.1))
      (AuthGdhSimMidGsupp.authQLay_ndesSlopeTD_le hw192 t hlen) htB_ok hfuel_ok hStep.2.1
  have hAny {β} outFn decFn hOut := (hRun (max Bsp (snap.touched.sup id + 1)) (hBS.trans (Nat.le_max_left _ _)) (tchLtMax Bsp snap) (β := β) outFn decFn hOut).1
  have hDecOut (r) : Pser r → (Ag S).decR t (rs.bits r) = (Ac S).rdec t r := fun ⟨hnoDh, _⟩ => by rw [authRSer_bits w [] t hnoDh, authGame_decR_encode]
  refine ⟨hAny ((Ac S).rdec t) ((Ag S).decR t) hDecOut, fun hst => (hRun Bsp hBS hst ((Ac S).rdec t) ((Ag S).decR t) hDecOut).2, fun {out c_end} ho => ?_⟩
  obtain ⟨_, v, hvg, hrel⟩ := relInRun hw0 (hAny rs.bits id (fun _ _ => rfl)) ho
  have h1 : out = rs.bits v.1 := hrel.1; dsimp only [CanOut]; rw [h1, authRSer_bits w [] t (hStep.1 v hvg).2.1, authGame_decR_encode]

/-! ## §4. Unconditional Headline Closers -/

private theorem kind_add1 (c0 c1 k : ℕ) : (c0 + if k = 0 then 1 else 0) + (c1 + if k = 0 then 0 else 1) = c0 + c1 + 1 := by split_ifs <;> omega
private abbrev hReAns (w : ℕ) (hw0 : 0 < w) :=
  CanonAuthLeafOK.nativeAnsAG_reSamp_eq Native.PqAnsBridge.pqAuthSigDdhAnsBridge (pqBaseSampFn w hw0) (PqQuerySerG.auAuthSigDdhCapG PqCanonSimHoles.authAnsCap)

private theorem au_tsig_kernel_ans (S : Setup) (b : QueryBudget) {w n : ℕ} (hs : UnboundedAuthSide S b w n)
    (A : BoundedAdv (AuthAdversary S) b) (hFit : AllGameQueriesFit n A.1.run) (pk : Bytes) (hpk : SigInHonest pk)
    (Ans' : AnsPred (J w (by have := hs.1.1; omega)))
    (hSub : ∀ g x y, Ans' g x y → A1 w (by have := hs.1.1; omega) g x y) :
    KernelSim1 (CanonComp.pqAuthSigDdhWireSecW tightWidths) (pqBaseSampFn w (by have := hs.1.1; omega))
      Ans'
      (canonAuTruncR tightWidths (PqCanonClampIn.clampIn1 (a1s2KindProgH S b))) (sigWire (authGame S))
      (CanonAuHeadlineT.canonAuthHeadlineRedsT S b w n).sig w b.q_total A.1.run pk := by
  have hw64 := hs.1.1; have hSide := unboundedAuthSide_toNoWireMax hs; have hw0 := hw0_of hSide
  have hnMax := hs.2.2.1; have hq192 := q_total_le_two_pow_192_of_ramWidthOK hSide.1 hSide.2.2.2
  have hpk_le := sigInHonest_encode_le_authNIO S n hpk; rw [canonAuthHeadlineRedsT_of_ge64 S b hw64 n]
  let _ := (WS w hw0).domCodec; let _ := (WS w hw0).pairCodec
  let hDx s hSt t ht := auSig_handle_dx S b hw64 hSide.1.2 hw0 hnMax hq192 s hSt t ht
  obtain ⟨hQ, hQ0, hQ1⟩ := PqCanonAuthChalLeaf.authAdv_kind_bounds A
  obtain ⟨hRI, _, _, _⟩ := auSigReach2_init hSide pk hpk_le
  unfold KernelSim1 Form1.Pqxdh.Link.KernelSim1Aux
  exact AuthM5WBase.kernel_eq_phasesR_reach2 (RS S b hw0) w RAMMacros.none sEnc (A1 w hw0)
    (fun t => ((Ag S).encQ t).length ≤ n) _ _ _ _ _ _ _ (SigWB S w hw0) (NatInvS S b w hw0 n)
    (fun c0 c1 s => AuSigReach2 S b n (c0 + c1) s ∧ AuSigStShortT s) pk b.q_total (KC b 0) (KC b 1)
    (fun v hv => ⟨hRI v hv, auSigStShortT_init_canon S b hw0 pk hv⟩)
    (fun c0 c1 s t hklt _ _ _ _ ht ⟨hR2, hSt⟩ v hv =>
      ⟨by change AuSigReach2 S b n _ v.2; rw [kind_add1]; exact ((auSigReach2_step hSide hklt s hR2 t ht).1 v hv).1, (hDx s hSt t ht).2 v hv⟩)
    (initCore hSide pk hpk_le (pkLen200k hnMax hpk_le)).1
    (fun c0 c1 t snap s hklt hc0 hc1 hk0 hk1 ht hInv ⟨hR2, hSt⟩ => (stepCore hSide hc0 hc1 hklt snap s t hk0 hk1 ht hInv hR2 (hDx s hSt t ht).1).1)
    (fun c0 c1 snap s bv hc0 hc1 _ hInv ⟨hR2, _⟩ => (finCore hSide hc0 hc1 snap s bv hInv hR2).1)
    (fun _ => A.1.run) (fun _ => hQ) (fun _ => hQ0) (fun _ => hQ1) (fun _ => hFit)
    (Compile.StatefulChal.implA _ Ans')
    (fun g x y hy => hSub g x y (Compile.StatefulChal.answersIn_implA Ans' g x y hy))

theorem au_tsig_kernel (S : Setup) (b : QueryBudget) {w n : ℕ} (hs : UnboundedAuthSide S b w n)
    (A : BoundedAdv (AuthAdversary S) b) (hFit : AllGameQueriesFit n A.1.run) (pk : Bytes) (hpk : SigInHonest pk) :
    KernelSim1 (CanonComp.pqAuthSigDdhWireSecW tightWidths) (pqBaseSampFn w (by have := hs.1.1; omega))
      (PqQuerySerG.nativeAnsAG Native.PqAnsBridge.pqAuthSigDdhAnsBridge (PqQuerySerG.auAuthSigDdhCapG PqCanonSimHoles.authAnsCap))
      (canonAuTruncR tightWidths (PqCanonClampIn.clampIn1 (a1s2KindProgH S b))) (sigWire (authGame S))
      (CanonAuHeadlineT.canonAuthHeadlineRedsT S b w n).sig w b.q_total A.1.run pk := by
  have hw0 : 0 < w := by have := hs.1.1; omega
  rw [← hReAns w hw0]
  exact au_tsig_kernel_ans S b hs A hFit pk hpk (A1 w hw0) (fun _ _ _ h => h)

private abbrev natAns :=
  PqQuerySerG.nativeAnsAG Native.PqAnsBridge.pqAuthSigDdhAnsBridge (PqQuerySerG.auAuthSigDdhCapG PqCanonSimHoles.authAnsCap)

private theorem allGameQ {S : Setup} {n : ℕ} {oa : OracleComp (unifSpec + _root_.SignalPqxdh.authSpec S) Bool}
    (h : AllGameQueriesFit n oa) : Compile.CompileSim.AllGameQueries (fun t => ((Ag S).encQ t).length ≤ n) oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind t _ ih => rcases t with _ | _ ; exact fun v => ih v (h v); exact ⟨h.1, fun r => ih r (h.2 r)⟩

private theorem domReSamp {κ : Type} {G : OracleSpec.{0, 0} κ} {Cd : _root_.ReductionDsl.GameCodec pqAtomicSig G} {rIn out : Ty pqAtomicSig}
    {w : ℕ} (hw0 : 0 < w) (Q : ∀ g : IAu.Tag, (IAu.dom g).denote → Prop)
    (Rd : _root_.ReductionDsl.CostedReduction pqAtomicOps IAu G Cd rIn .unit .bool out)
    (Q_in : G.Domain → Prop) (Reach : ℕ → Rd.σ.denote → Prop) (qFuel : ℕ) (oa : OracleComp (unifSpec + G) Bool) (x : rIn.denote) :
    let Rd' := Compile.ReSamp.reSampR (pqBaseSampFn w hw0) Rd; let A := A1 w hw0
    IsQueryBoundP oa (fun q => q.isRight = true) qFuel → Compile.CompileSim.AllGameQueries Q_in oa →
    (∀ v ∈ gsupp (J w hw0) A (wireEval Rd'.init (.cons x .nil)), Reach 0 v.2) →
    (∀ k s, k < qFuel → Reach k s → ∀ t, Q_in t → ∀ v ∈ gsupp (J w hw0) A (wireEval Rd'.handle (.cons s (.cons (Cd.qenc t) .nil))), Reach (k + 1) v.2) →
    Compile.CompileSim.compQFit (I := J w hw0) A Q Rd'.init (.cons x .nil) →
    (∀ k t s, k < qFuel → Q_in t → Reach k s → Compile.CompileSim.compQFit (I := J w hw0) A Q Rd'.handle (.cons s (.cons (Cd.qenc t) .nil))) →
    (∀ k s (bv : Bool), k ≤ qFuel → Reach k s → Compile.CompileSim.compQFit (I := J w hw0) A Q Rd'.finish (.cons s (.cons bv .nil))) →
    KernelSimCompile.CanonDom1 (pqBaseSampFn w hw0) natAns Q Rd oa x := by
  intro Rd' A hQ hG hRi hRs hQi hQs hQf
  have hRe : (A : AnsPred (J w hw0)) = natAns := hReAns w hw0
  exact PqCanonAuthChalLeaf.canonDom1_of_reach_qfit (pqBaseSampFn w hw0) natAns Q Rd Q_in Reach qFuel oa x hQ hG
    (by rw [← hRe]; exact hRi) (fun k s hk hr t ht v hv => by rw [← hRe] at hv; exact hRs k s hk hr t ht v hv)
    (by rw [← hRe]; exact hQi) (fun k t s hk ht hr => by rw [← hRe]; exact hQs k t s hk ht hr)
    (fun k s bv hk hr => by rw [← hRe]; exact hQf k s bv hk hr)

theorem au_tsig_dom (S : Setup) (b : QueryBudget) {w n : ℕ} (hs : UnboundedAuthSide S b w n)
    (A : BoundedAdv (AuthAdversary S) b) (hFit : AllGameQueriesFit n A.1.run) (pk : Bytes) (hpk : SigInHonest pk) :
    KernelSimCompile.CanonDom1 (pqBaseSampFn w (by have := hs.1.1; omega))
      (PqQuerySerG.nativeAnsAG Native.PqAnsBridge.pqAuthSigDdhAnsBridge (PqQuerySerG.auAuthSigDdhCapG PqCanonSimHoles.authAnsCap))
      (KernelSimCompile.AuthSigDdhDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
      (canonAuTruncR tightWidths (PqCanonClampIn.clampIn1 (a1s2KindProgH S b))) A.1.run pk := by
  have hSide := unboundedAuthSide_toNoWireMax hs; have hw0 := hw0_of hSide
  obtain ⟨hRI, _, hQIDom, _⟩ := auSigReach2_init hSide pk (sigInHonest_encode_le_authNIO S n hpk)
  exact domReSamp hw0 QDom17 (canonAuTruncR tightWidths (RCl S b))
    (fun t => ((Ag S).encQ t).length ≤ n) (AuSigReach2 S b n) b.q_total A.1.run pk
    (PqCanonAuthChalLeaf.authAdv_kind_bounds A).1 (allGameQ hFit) hRI
    (fun _ _ hk hRs _ ht _ hv => ((auSigReach2_step hSide hk _ hRs _ ht).1 _ hv).1)
    (hQIDom hs.2.2.1) (fun _ _ _ hk ht hRs => (auSigReach2_step hSide hk _ hRs _ ht).2.2.1 hs.2.2.1)
    (fun _ _ _ _ hRs => (auSigReach2_finish hSide _ hRs _).2.2.1)

private theorem au_tsig_wireRedR_queryCaps (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w)
    {oa : OracleComp (unifSpec + _root_.SignalPqxdh.authSpec S) Bool}
    (hAdvOK : UnboundedAssembly.AuthAdvOK S b oa) (pk : Bytes) (j : Fin 3) :
    IsQueryBoundP
      (Compile.Simulation.wireRedR (Compile.ReSamp.reSampR (pqBaseSampFn w hw)
        (canonAuTruncR tightWidths (RCl S b))) (fun _ => oa) pk)
      (fun q => AuthC3aRes.wirePred ((CanonComp.pqAuthSigDdhWireSecW tightWidths).reSamp
        (pqBaseSampFn w hw)) (UnboundedAssembly.sigChalPreds j) q = true)
      (![2 * min S.N_spk_tot S.N_recv, _root_.SignalPqxdh.Security.authGdhQueryBudget S b,
        _root_.SignalPqxdh.Security.gdhPrimQueryBudget S b] j) := by
  have hf : ∀ s z,
      support ((pqBaseSampFn w hw : Compile.ReSamp.SampFn IAu) s z) =
        support (IAu.smp.samp s z) :=
    fun s z => OracleComp.support_eq_of_evalDistEq (Form1.Pqxdh.Link.pqBaseSampFn_deq w hw s z)
  refine AuthGdhSimCore.isQueryBoundP_of_wireBridge_sigDdh
    (pqBaseSampFn w hw : Compile.ReSamp.SampFn IAu) (UnboundedAssembly.sigChalPreds j) _ ?_
  rw [Compile.Simulation.simulateQ_wireRedR]
  refine (AuthGdhSimCore.isQueryBoundP_eval_reSampR_sigDdh_iff
    (pqBaseSampFn w hw : Compile.ReSamp.SampFn IAu) hf
    (canonAuTruncR tightWidths (RCl S b)) (fun _ => oa) pk _
    (fun _ => by simp [AuthGdhSimCore.assocSigDdhPred]) _).mpr ?_
  rw [AuthGdhSimMidCaps.canonKiTruncR_eval_eq_simulateQ_trunc]
  refine AuthGdhSimMidCaps.isQueryBoundP_simulateQ_truncChalImpl
    (AuthGdhSimCore.assocSigDdhPred (UnboundedAssembly.sigChalPreds j))
    (fun _ => by fin_cases j <;> rfl) (fun _ _ _ => by fin_cases j <;> rfl) _ ?_
  rw [CanonComp.canonAuthSigDdhR_eval tightWidths _
      (PqCanonClampIn.redQueriesIn_clampIn1 _ _ (CanonCompInst.a1s2H_inRange S b)),
    PqCanonClampIn.clampIn1_eval_eq_clamped]
  let A : BoundedAdv (AuthAdversary S) b := ⟨⟨oa⟩, hAdvOK⟩
  let pk' := PqCanonClampIn.clampFixedVal (PB 32) pk
  have hPrim : IsQueryBoundP ((a1s2KindProgH S b).eval (fun _ => A.1.run) pk')
      (fun q => _root_.SignalPqxdh.isPrimQuery q = true)
      (_root_.SignalPqxdh.Security.gdhPrimQueryBudget S b) :=
    SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhBoundsH.a1s2KindProgH_primBounded_gdhPrimQueryBudget S b A pk'
  rcases j with ⟨_ | _ | _ | k, hk⟩
  · refine UnboundedAssembly.isQueryBoundP_mono_pred _ (fun q hq => ?_)
      (SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhChalBoundsH.a1s2KindProgH_sigBounded S b A pk')
    rcases q with (_ | _) | (_ | _) <;> exact hq
  · refine UnboundedAssembly.isQueryBoundP_mono_pred _ (fun q hq => ?_)
      (SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhChalBoundsH.a1s2KindProgH_ddhBounded S b A pk')
    rcases q with (_ | _) | (_ | _) <;> exact hq
  · refine @UnboundedAssembly.isQueryBoundP_mono_pred _ _ _ _ _
      (fun q => _root_.SignalPqxdh.isPrimQuery q = true) _
      (fun q => instDecidableEqBool (_root_.SignalPqxdh.isPrimQuery q) true) _
      (fun q hq => ?_) hPrim
    rcases q with (_ | _) | (_ | _) <;> exact hq
  · omega

private abbrev SSh (w : ℕ) (hw0 : 0 < w) : AnsPred IAu :=
  fun g x y => AuthGdhDynXArms.auTGdhShortAns w hw0 g x y

private theorem au_tsig_shortAns_hAns {w : ℕ} (hw0 : 0 < w)
    (g : IAu.Tag) (x' : (IAu.dom g).denote)
    (a : (_root_.SignalPqxdh.primSpec + _root_.SignalPqxdh.sigAndDdhSpec).Range
      ((CanonComp.pqAuthSigDdhWireSecW tightWidths).toQ g x'))
    (hq : SDom g x')
    (ha : ShortAnsAt (_root_.SignalPqxdh.primSpec + _root_.SignalPqxdh.sigAndDdhSpec) pqChalAnsBudget
      ((CanonComp.pqAuthSigDdhWireSecW tightWidths).toQ g x') a) :
    SSh w hw0 g x' ((CanonComp.pqAuthSigDdhWireSecW tightWidths).ansBack g x' a) := by
  let _ := (WS w hw0).domCodec; let _ := (WS w hw0).pairCodec
  refine ⟨(PhaseQueriesLe.shortAnsAt_wireIso_iff (WS w hw0).wireIso pqChalAnsBudget ⟨g, x'⟩ a).mp ha, ?_⟩
  dsimp only [AuthGdhDynXArms.auTGdhAns]
  rw [CanonAuthLeafOK.nativeAnsAG_reSamp_eq]
  exact AuthGdhSimMidQFit.auSigDdh_hAns_shortDom g x' a hq ha

private theorem domReSamp_short {κ : Type} {G : OracleSpec.{0, 0} κ}
    {Cd : _root_.ReductionDsl.GameCodec pqAtomicSig G} {rIn out : Ty pqAtomicSig}
    {w : ℕ} (hw0 : 0 < w) (Q : ∀ g : IAu.Tag, (IAu.dom g).denote → Prop)
    (Rd : _root_.ReductionDsl.CostedReduction pqAtomicOps IAu G Cd rIn .unit .bool out)
    (Q_in : G.Domain → Prop) (Reach : ℕ → Rd.σ.denote → Prop) (qFuel : ℕ)
    (oa : OracleComp (unifSpec + G) Bool) (x : rIn.denote) :
    let Rd' := Compile.ReSamp.reSampR (pqBaseSampFn w hw0) Rd; let A := AuthGdhDynXArms.auTGdhShortAns w hw0
    IsQueryBoundP oa (fun q => q.isRight = true) qFuel → Compile.CompileSim.AllGameQueries Q_in oa →
    (∀ v ∈ gsupp (J w hw0) A (wireEval Rd'.init (.cons x .nil)), Reach 0 v.2) →
    (∀ k s, k < qFuel → Reach k s → ∀ t, Q_in t →
      ∀ v ∈ gsupp (J w hw0) A (wireEval Rd'.handle (.cons s (.cons (Cd.qenc t) .nil))), Reach (k + 1) v.2) →
    Compile.CompileSim.compQFit (I := J w hw0) A Q Rd'.init (.cons x .nil) →
    (∀ k t s, k < qFuel → Q_in t → Reach k s →
      Compile.CompileSim.compQFit (I := J w hw0) A Q Rd'.handle (.cons s (.cons (Cd.qenc t) .nil))) →
    (∀ k s (bv : Bool), k ≤ qFuel → Reach k s →
      Compile.CompileSim.compQFit (I := J w hw0) A Q Rd'.finish (.cons s (.cons bv .nil))) →
    KernelSimCompile.CanonDom1 (pqBaseSampFn w hw0) (SSh w hw0) Q Rd oa x := by
  intro Rd' A hQ hG hRi hRs hQi hQs hQf
  have hEq : (A : AnsPred (J w hw0)) = SSh w hw0 := rfl
  exact PqCanonAuthChalLeaf.canonDom1_of_reach_qfit (pqBaseSampFn w hw0) (SSh w hw0) Q Rd Q_in Reach qFuel oa x hQ hG
    (by rw [← hEq]; exact hRi) (fun k s hk hr t ht v hv => by rw [← hEq] at hv; exact hRs k s hk hr t ht v hv)
    (by rw [← hEq]; exact hQi) (fun k t s hk ht hr => by rw [← hEq]; exact hQs k t s hk ht hr)
    (fun k s bv hk hr => by rw [← hEq]; exact hQf k s bv hk hr)

private theorem au_tsig_shortAns_dom (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) (A : BoundedAdv (AuthAdversary S) b)
    (hFit : AllGameQueriesFit n A.1.run) (pk : Bytes) (hpk : SigInHonest pk) :
    KernelSimCompile.CanonDom1 (pqBaseSampFn w (by have := hs.1.1; omega))
      (SSh w (by have := hs.1.1; omega)) SDom
      (canonAuTruncR tightWidths (RCl S b)) A.1.run pk := by
  have hSide := unboundedAuthSide_toNoWireMax hs; have hw0 := hw0_of hSide
  have hSub : ∀ g x y, AuthGdhDynXArms.auTGdhShortAns w hw0 g x y → A1 w hw0 g x y := fun _ _ _ h => h.2
  have hLow : ∀ g x y, SDom g x → AuthGdhDynXArms.auTGdhShortAns w hw0 g x y → ALow w hw0 g x y := fun g x y hq h => by
    dsimp only [ALow]; rw [CanonAuthLeafOK.nativeAnsAG_reSamp_eq]
    exact AuthGdhDynXShort.auGdhLowCapG_of_shortAns hw0 g x y hq h
  obtain ⟨hRI, _, _, hQLI⟩ := auSigReach2_init hSide pk (sigInHonest_encode_le_authNIO S n hpk)
  exact domReSamp_short hw0 SDom (canonAuTruncR tightWidths (RCl S b))
    (fun t => ((Ag S).encQ t).length ≤ n) (AuSigReach2 S b n) b.q_total A.1.run pk
    (PqCanonAuthChalLeaf.authAdv_kind_bounds A).1 (allGameQ hFit)
    (fun v hv => hRI v (gsupp_mono_ans hSub _ hv))
    (fun _ _ hk hRs _ ht v hv =>
      ((auSigReach2_step hSide hk _ hRs _ ht).1 v (gsupp_mono_ans hSub _ hv)).1)
    (AuthGdhCompQFitRestrict.compQFit_restrict_ans (I := J w hw0) hLow _ _ hQLI)
    (fun _ _ _ hk ht hRs => AuthGdhCompQFitRestrict.compQFit_restrict_ans (I := J w hw0) hLow _ _
      ((auSigReach2_step hSide hk _ hRs _ ht).2.2.2 hs.2.2.1))
    (fun _ s bv _ hRs => AuthGdhCompQFitRestrict.compQFit_restrict_ans (I := J w hw0) hLow _ _
      (auSigReach2_finish hSide s hRs bv).2.2.2)

theorem authSigQCT_proved (S : Setup) : AuthSigQCT S where
  ok b w n hs := ⟨fun pk hpk _ oa hAGB hAdvOK j => by
    have hw0 : 0 < w := by have := hs.1.1; omega
    let A : BoundedAdv (AuthAdversary S) b := ⟨⟨oa⟩, hAdvOK⟩
    exact AuthC3aRes.isQueryBoundP_evalKernel_restrictAnsAt_of_kernelSim1_q
      (CanonComp.pqAuthSigDdhWireSecW tightWidths) (pqBaseSampFn w hw0)
      (SSh w hw0) SDom pqChalAnsBudget
      (UnboundedAssembly.sigChalPreds j) (canonAuTruncR tightWidths (RCl S b))
      (sigWire (authGame S)) (CanonAuHeadlineT.canonAuthHeadlineRedsT S b w n).sig w b.q_total
      oa pk (au_tsig_shortAns_hAns hw0)
      (au_tsig_kernel_ans S b hs A hAGB.2.2 pk hpk (SSh w hw0) (fun _ _ _ h => h.2))
      (au_tsig_shortAns_dom S b hs A hAGB.2.2 pk hpk)
      (au_tsig_wireRedR_queryCaps S b hw0 hAdvOK pk j)⟩

private abbrev RemOK (b : QueryBudget) (k : ℕ) (rem : Fin 2 → ℕ) : Prop :=
  rem 0 ≤ KC b 0 ∧ rem 1 ≤ KC b 1 ∧ (KC b 0 - rem 0) + (KC b 1 - rem 1) + k ≤ b.q_total
private def tInv {S : Setup} {b : QueryBudget} {w n : ℕ} (hw0 : 0 < w) (k : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs) (s : AuSt.denote) : Prop :=
  RemOK b k rem ∧ NatInvS S b w hw0 n (KC b 0 - rem 0) (KC b 1 - rem 1) snap s
private def tReach {S : Setup} {b : QueryBudget} {n : ℕ} (k : ℕ) (rem : Fin 2 → ℕ) (s : AuSt.denote) : Prop :=
  RemOK b k rem ∧ AuSigReach2 S b n ((KC b 0 - rem 0) + (KC b 1 - rem 1)) s ∧ AuSigStShortT s

private theorem tGq (w : ℕ) (hw0 : 0 < w) {Γ t} (cm : Comp pqAtomicOps (J w hw0) Γ t) (ρ : Env Γ) {M : ℕ}
    (hQLow : QLowS w hw0 cm ρ) (hM : IsQueryBoundP (wireEval cm ρ) (fun q => q.isRight = true) M) :
    let _ := (WS w hw0).domCodec; let _ := (WS w hw0).pairCodec
    Compile.CompileSim.GuardedQueriesWithin (J w hw0) (fun g x y => ShortAnsAt (wireSpec (J w hw0)) (pqChalAnsBudget ∘ (WS w hw0).wireIso.toQ) ⟨g, x⟩ y ∧ A1 w hw0 g x y)
      SDom (fun _ => 1) M (wireEval cm ρ) := by
  let _ := (WS w hw0).domCodec; let _ := (WS w hw0).pairCodec
  exact AuthGdhSimCore.guardedQueriesWithin_one_of_qfit_and_bound (I := J w hw0) _ SDom cm ρ
    (AuthGdhCompQFitRestrict.compQFit_restrict_ans (I := J w hw0) (fun g x y hq h => by
      dsimp only [ALow]; rw [CanonAuthLeafOK.nativeAnsAG_reSamp_eq]; exact AuthGdhDynXShort.auGdhLowCapG_of_shortAns hw0 g x y hq h) cm ρ hQLow) hM

theorem authSigCHT_proved (S : Setup) : AuthSigCHT S where
  ok b w n hs := by
    rw [canonAuthHeadlineRedsT_of_ge64 S b hs.1.1 n]
    have hw64 := hs.1.1; have hSide := unboundedAuthSide_toNoWireMax hs; have hw0 := hw0_of hSide
    have hnMax := hs.2.2.1; have hq192 := q_total_le_two_pow_192_of_ramWidthOK hSide.1 hSide.2.2.2
    let _ := (WS w hw0).domCodec; let _ := (WS w hw0).pairCodec
    let R := RS S b hw0; let Rsig := Form1.KindFuel.withKindFuels (auTSigRed S b hw64 n) (canonAuthHeadlineFuels S b n).sigKs; let Bsp := SpS S b n
    let Inv := tInv (S := S) (b := b) (n := n) hw0; let Reach := tReach (S := S) (b := b) (n := n)
    have hDx s hSt t hl := auSig_handle_dx S b hw64 hSide.1.2 hw0 hnMax hq192 s hSt t hl
    have hIR pk hpk := auSigReach2_init hSide pk hpk
    have hSR {k s t} hlt hR2 hl := auSigReach2_step hSide (k := k) hlt s hR2 t hl
    have hIC pk hpk := initCore hSide pk hpk (pkLen200k hnMax hpk)
    have hSup {Γ t} cm ρ hQ := supHonSub hw0 (Γ := Γ) (t := t) cm ρ hQ
    have hInitOK pk hpk := phaseOKG_mono_rel (hIC pk hpk).1
      (fun p z h => (⟨h.1, ⟨le_rfl, le_rfl, by simp⟩, by rw [Nat.sub_self, Nat.sub_self]; exact h.2⟩ :
        (SigWB S w hw0).cAIn.decodeOut p.1 = z.1 ∧ Inv b.q_total (KC b) p.2 z.2))
    have hInitRc pk hpk {v} (hvg : v ∈ gsupp (J w hw0) (A1 w hw0) (wireEval R.init (.cons pk .nil))) : Reach b.q_total (KC b) v.2 :=
      ⟨⟨le_rfl, le_rfl, by simp⟩, by simpa only [Nat.sub_self, Nat.add_zero] using (hIR pk hpk).1 _ hvg, auSigStShortT_init_canon S b hw0 pk hvg⟩
    have hRcStep {k rem s t kk} (hlen : ((Ag S).encQ t).length ≤ n) (hk : (Ag S).kind t = kk.val) (hrem : 0 < rem kk)
        (hRc : Reach (k + 1) rem s) {v} (hvg : v ∈ gsupp (J w hw0) (A1 w hw0) (wireEval R.handle (.cons s (.cons ((Ac S).qenc t) .nil)))) : Reach k (RemUpd rem kk) v.2 := by
      obtain ⟨⟨hr0, hr1, hsum⟩, hR2, hSt⟩ := hRc
      obtain ⟨hlt, _, _, hr0', hr1', hsum', he0, he1⟩ := AuthGdhSimMidQFit.rem_step_counts b hk hrem hr0 hr1 hsum
      exact ⟨⟨hr0', hr1', hsum'⟩, by rw [he0, he1, kind_add1]; exact ((hSR hlt hR2 hlen).1 v hvg).1, (hDx s hSt t hlen).2 v hvg⟩
    have hStepPkg k rem snap s (hI : Inv (k + 1) rem snap s) (hRc : Reach (k + 1) rem s) t kk (hk : (Ag S).kind t = kk.val) (hrem : 0 < rem kk) (hlen : ((Ag S).encQ t).length ≤ n) :
        let fl := stepFuel w Rsig.tStep Rsig.tStepK (Ag S) t
        PhOk hw0 Rsig.handleP fl snap ((Ag S).encQ t) R.handle (.cons s (.cons ((Ac S).qenc t) .nil))
          (fun p v => (Ag S).decR t p.1 = (Ac S).rdec t v.1 ∧ Inv k (RemUpd rem kk) p.2 v.2) ∧
        ((∀ a ∈ snap.touched, a < Bsp) → InTouched hw0 Rsig.handleP fl snap ((Ag S).encQ t) Bsp) ∧
        (∀ {out c_end}, InRun hw0 Rsig.handleP fl snap ((Ag S).encQ t) out c_end → CanOut S t out) ∧
        QLowS w hw0 R.handle (.cons s (.cons ((Ac S).qenc t) .nil)) := by
      obtain ⟨⟨hr0, hr1, hsum⟩, hN⟩ := hI; obtain ⟨_, hR2, hSt⟩ := hRc
      obtain ⟨hlt, hk0, hk1, hr0', hr1', hsum', he0, he1⟩ := AuthGdhSimMidQFit.rem_step_counts b hk hrem hr0 hr1 hsum
      obtain ⟨hCS1, hTchS, hCanS⟩ := stepCore hSide (Nat.sub_le _ _) (Nat.sub_le _ _) hlt snap s t hk0 hk1 hlen hN hR2 (hDx s hSt t hlen).1
      exact ⟨phaseOKG_mono_rel hCS1 (fun _ _ h => ⟨h.1, ⟨hr0', hr1', hsum'⟩, by rw [he0, he1]; exact h.2⟩), hTchS, hCanS, (hSR hlt hR2 hlen).2.2.2 hnMax⟩
    have hHaltsOut {Γ t prog fuel snap bs cm ρ M Rel OutP Post} hPh hQLow hM hIn hPost :=
      AuthMkIntRes.ramPhaseHaltsAt_of_phaseOKG_short_wireIso_out (I := J w hw0) (WS w hw0).wireIso w RAMMacros.none sEnc (A1 w hw0) SDom
        prog fuel M Bsp pqChalAnsBudget snap bs (cm : Comp pqAtomicOps (J w hw0) Γ t) ρ id Rel OutP Post hPh (hDomA hw0) (tGq w hw0 cm ρ hQLow hM) hIn hPost
    have hHonEv {Γ t prog fuel snap bs cm ρ M Rel OutP Post} hPh hQLow hM hIn hPost :=
      AuthMkIntRes.evalRAMPhase_honest_of_phaseOKG_short_wireIso (I := J w hw0) (WS w hw0).wireIso w RAMMacros.none sEnc (A1 w hw0) SDom
        prog fuel M pqChalAnsBudget SigDdhAnsHonest snap bs (cm : Comp pqAtomicOps (J w hw0) Γ t) ρ id Rel OutP Post hPh PqCanonKeyIndExec.sigDdhAnsHonest_shortAnsAt
        (hDomA hw0) (tGq w hw0 cm ρ hQLow hM) hIn hPost
    refine ⟨PqCanonExecBridge.handleChainHaltsByKind_of_inv (SigW S) Rsig w RAMMacros.none 2 b.q_total
        (KC b) (QFixS S b) (QKindS S b) (QFixS S b) n (authNIO n) Bsp pqChalAnsBudget
        (fun k rem snap => (∀ a ∈ snap.touched, a < Bsp) ∧ PqCanonArmHoles.armGood Inv Reach k rem snap)
        (fun pk hpk => hHaltsOut (OutP := fun _ => True) (hInitOK pk hpk) (hIR pk hpk).2.2.2 (canonAuTSig_init_nq_le S b hw0 pk)
          (fun ho => ⟨(hIC pk hpk).2 ho, trivial⟩) (fun out _ v ht _ _ hvg hrel => ⟨ht, ⟨(), out, rfl⟩, ht, v.2, hrel.2, hInitRc pk hpk hvg⟩))
        (fun k rem snap ⟨hT, s, hI, hRc⟩ bv _ => by
          obtain ⟨hCF1, hCF2, hCF3⟩ := finCore hSide (Nat.sub_le _ _) (Nat.sub_le _ _) snap s bv hI.2 hRc.2.1
          exact hHaltsOut (OutP := fun out => ∃ o' tail, (SigW S).cOut.decode out = some (o', tail))
            hCF1 (auSigReach2_finish hSide s hRc.2.1 bv).2.2.2 (AuthSigV2Certs.canonAuTSig_finish_nq_le S b hw0 s bv) (fun ho => ⟨hCF2 hT ho, hCF3 ho⟩) (fun _ _ _ ht hDec _ _ _ => ⟨ht, hDec⟩))
        (fun k rem snap ⟨hT, s, hI, hRc⟩ t kk hk hrem hlen => by
          obtain ⟨hOK_S, hTchS, hCanS, hQSLow⟩ := hStepPkg k rem snap s hI hRc t kk hk hrem hlen
          exact hHaltsOut (OutP := CanOut S t) hOK_S hQSLow (hNq S b hw0 s t kk hk) (fun ho => ⟨hTchS hT ho, hCanS ho⟩)
            (fun _ _ v ht hCanon _ hvg hrel => ⟨ht, hCanon, ht, v.2, hrel.2, hRcStep hlen hk hrem hRc hvg⟩)),
      let HInv k rem sn := ∃ s, Inv k rem sn s ∧ Reach k rem s ∧ HonSt n s
      PqCanonExecBridge.handleChainHonestResp_of_inv (SigW S) Rsig w RAMMacros.none 2 b.q_total (KC b) n SigInHonest SigDdhAnsHonest HInv
        (fun pk hpk => by
          have hpk_le := sigInHonest_encode_le_authNIO S n hpk; have hQILow := (hIR pk hpk_le).2.2.2
          exact hHonEv (OutP := fun _ => True) (Post := fun _ sn => HInv b.q_total (KC b) sn) (hInitOK pk hpk_le) hQILow
            (canonAuTSig_init_nq_le S b hw0 pk) (fun _ => trivial)
            (fun _ _ v _ hvW hvg hrel => ⟨v.2, hrel.2, hInitRc pk hpk_le hvg, honInit S b hw0 pk n v (hSup R.init _ hQILow hvW)⟩))
        (fun k rem snap ⟨s, hI, hRc, hHonS⟩ t kk hk hrem hlen => by
          obtain ⟨hOK_S, _, hCanS, hQSLow⟩ := hStepPkg k rem snap s hI hRc t kk hk hrem hlen
          exact hHonEv (OutP := CanOut S t) (Post := fun out sn => CanOut S t out ∧ out.length ≤ n ∧ HInv k (RemUpd rem kk) sn) hOK_S hQSLow
            (hNq S b hw0 s t kk hk) (fun ho => hCanS ho)
            (fun out _ v hCanon hvW hvg hrel => by
              obtain ⟨hlenV, hHon'⟩ := honStep hSide hlen hHonS v (hSup R.handle _ hQSLow hvW)
              exact ⟨hCanon, by rw [hCanon, hrel.1]; exact hlenV, v.2, hrel.2, hRcStep hlen hk hrem hRc hvg, hHon'⟩))⟩

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigV2Close
