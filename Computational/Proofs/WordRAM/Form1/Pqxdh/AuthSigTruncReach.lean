/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigTruncCaps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXStep  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXShort  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthChalLeaf  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiQueryCaps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkIntRes  -- proof-setup: allow-public-import
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.Soundness
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.CompileSimOn
import Computational.Proofs.WordRAM.Compile.Guard
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.PqMFNodesAuth1
import Computational.Proofs.WordRAM.Compile.PqMFNodesKeyInd
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Simulation
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Compile.StatefulChal
import Computational.Proofs.WordRAM.DslBitCodecProofs
import Computational.Proofs.WordRAM.Form1.ByteRange
import Computational.Proofs.WordRAM.Form1.QueryCapTransfer
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCanonDomShort
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuthLeafOK
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhLeafOK
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonTruncE
import Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile
import Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim
import Computational.Proofs.WordRAM.Form1.Pqxdh.Link
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves
import Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach
import Computational.Proofs.WordRAM.Native.DesTag
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqAnsBridge
import Computational.Proofs.WordRAM.Native.PqPhaseLaySer
import Computational.Proofs.WordRAM.Native.PqQuerySer
import Computational.Proofs.WordRAM.Session.LiftCompile
import Computational.Proofs.WordRAM.Session.WireTransport
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhBoundsH
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhChalBoundsH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshake
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshakeGapDh
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeySig
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndCore
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDhProofs

/-!
# Unconditional `AuSigReach2`, `CanonDom1`, & Challenger `queryCaps` on `canonAuTSigR` (`AuthSigTruncReach`)

Untrusted proof module (`std3` axioms only, `0` heartbeat/recursion raises). Establishes:
1. `AuthSigSideNoWireMax` word-width headroom, `CompCapsLe`/`compDelta` bounds across all 12 arms,
   and `AuSigReach2` reachability + `compFitsW` + `compQFit` across `init`, `handle`, and `finish`.
2. Unconditional `#14` `sig_dom` (`au_tsig_canonDom1`), `ramWireMax`-free `au_tsig_canonDom1_argLen`,
   conjoined-guard `au_tsig_dom_shortDom`, and unconditional `au_tsig_eval_queryCaps` (with
   `canonAuTruncR_eval_isQueryBoundP` and `res1_assoc_queryCaps_of_kernelSim1_short_q`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigTruncReach

open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec Fits OracleRAMTransducer RAMMacros ShortAnsAt
  TransducerWireSpec ramWireMax restrictAnsAt specAnsAt)
open _root_.MainSecurity.RAMBound (unifAssocBridge)
open _root_.ReductionDsl (AtomicSort Comp CostedReduction Env Expr GameCodec Iface Ops PB Sig Ty Var
  anyML consumeFirstML findML foldML handlerImpl iterM mapML bits pqAtomicOps pqAtomicSig)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigTruncArmCerts (auSigTightRespShp
  auSigTightSimShp auSigTightStShp auSigTightStShp_capOk auSig_cert_finish_cap auSig_cert_handle_cap
  auSig_cert_handle_short auSig_cert_init_cap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigTruncCerts (AuthSigSideNoWireMax auSigCapG30k
  auSigCapG30k_canon_eq auSigCapG30k_le auTSigAns canonAuTSig_handle_noDhSecrets
  gsupp_canonAuTruncReSamp_subset)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigTruncCaps (authNIO_lt_two_pow_w
  b_q_total_le_two_pow_192 compDelta_handle_le compDelta_rename_eq fits_of_linear_ramWidthOK
  sumCapsComp_rename_eq sumCaps_handle_le sumCaps_init_finish_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXArms (AuTruncArgLen)
open _root_.SignalPqxdh (AuthAdversary AuthQuery BoundedAdv Bytes PrimBaseSpec QueryBudget Setup
  SetupFits32 authSpec gdhPrimQueryBudget primSpec sigAndDdhSpec)
open _root_.SignalPqxdh.Costed (authCodec authQT authRT msgKeysT preKeyMsgT pqAuthSigAndDdhIface)
open _root_.SignalPqxdh.Security (authGdhQueryBudget authKindCounts)
open _root_.SignalPqxdh.Security.RAM (authGame sigWire)
open Computational.Proofs.SignalPqxdh.AtomicLift (compRename)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  authRespAtomicTy dispatchAuthQ)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (a1s2ShadowStTy
  a1sArm_corrupt a1sArm_genOPK a1sArm_initPrin a1sArm_recv a1sArm_registerKey a1sArm_revealDh
  a1sArm_roQuery)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH (a1s2KindHandleH
  a1s2KindProgH a1sArm_genSPKH a1sArm_roRootQueryH a1sArm_sendH)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bytes_len encode_nat_len_le)
open Computational.Proofs.WordRAM.DslBitCodecProofs (tyFlat)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries AnswersInQ GuardedQueriesWithin
  WireQueriesWithin compQFit run_simulateQ_ansGuard_inl run_simulateQ_ansGuard_inr)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred guardRun gsupp opFitsK wireBridge
  wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Simulation (simulateQ_wireRedR wireRedR)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Form1.QueryCapTransfer (run_simulateQ_stateT_query_bind)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGapDhReach (sEnc_pbytes_len sEnc_pu32_len)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkIntRes (compQFit_of_queries_zero
  eq_of_implA_short_q run_ansGuard_eq_guardRun_some)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev (AuSigShortDom BLen CheckPostGen
  EnvLevShp NatLN TyLev ValLev auSigFinShp auSigHdrShp auSigPkmShp auSigQShp baseLevConst compDelta
  envLevCapOk exprDelta natLN_of_noNatList sumCapsComp sumCapsExpr tyLevCapOk tyLevConst
  valLev_mono_L123)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT (canonAuTSigR canonAuTruncC
  canonAuTruncQuery canonAuTruncR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuthLeafOK (canonAuthSigDdhTag)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthSigDdhTagInRange CanonWidths PBT
  ansBridgeReSamp canonAuthPTag canonAuthPTagQuery canonAuthSigDdhQuery mapQueryComp mapQueryRed
  pqAuthSigDdhWireSecW tightWidths widenAeadDom widenDmkDom widenPBE widenPBE_eval widenSigDom
  widenSpqrRecvDom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (a1s2H_inRange)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc (canonKiTruncQuery truncQ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhLeafOK (AuthSigDdhArgLen WidenRoom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonTruncE (truncE)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (AuthSigDdhDomShort CanonDom1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (KernelSim1 WireCompat pqBaseSampFn
  pqBaseSampFn_deq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (shortAnsAt_wireIso_iff)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthChalLeaf (canonDom1_of_reach_qfit)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampFixedBounded_sig clampIn1
  clampIn1_eval redQueriesIn_clampIn1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (authNIO_ge_n)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiSdJ kiSdWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiInitFin (mapQueryComp_eq_self_of_noQB noQB
  noQB_reSampC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiQueryCaps (assocPred
  reSampR_eval_isQueryBoundP restrictAssoc)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthSigDdhCapG auAuthSigDdhCapG_le
  auAuthSigDdhCapG_of_shortAnsAt auPTagCapG isVarAuthPTag layEnc_le_of_shortAnsAt nativeAnsAG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded SigInHonest
  UnboundedAuthSide authNIO isQueryBoundP_mono_pred liftChalPred pqChalAnsBudget sigChalPreds)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (WireSec)
open Computational.Proofs.WordRAM.Native.Layout (Lay layEnc)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthSigDdhAnsBridge)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsAuth authQLay authQ_layEnc
  authRSer_bits hdrLay idxFlatArm pbPairSer pbPairSer_time_le pbPq_layEnc preKeyMsgLay regLen_ge13)
open Computational.Proofs.WordRAM.Native.PqQuerySer (flatSer flatSer_bits noTbl_of_tyFlat)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Session.WireTransport (simulateQ_evalKernel_transport)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhBoundsH (a1s2KindProgH_primBounded_gdhPrimQueryBudget)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhChalBoundsH (a1s2KindProgH_ddhBounded
  a1s2KindProgH_sigBounded)

/-! ### §2B. `canonAuTrunc` `compFitsW`/`compQFit` Transfer, `AuSigReach2`, & Wire Encoded Lengths -/

theorem widenRoom_truncArgLen_authSigSide {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : AuthSigSideNoWireMax S b w n) :
    WidenRoom w (4000000 + 10 * (n / 9)) := by
  have hw192 : w ≤ 192 := hs.1.2
  have hn : n + 2 ^ 18 ≤ authNIO n := (authNIO_lt_two_pow_w hs).1
  refine ⟨fits_mono ?_ (fits_of_linear_ramWidthOK hs (C := 2 ^ 38) (K_q := 0) (K_n := 50000)
      (by decide) (by decide) (by decide)),
    fits_mono ?_ (fits_of_linear_ramWidthOK hs (C := 2 ^ 34) (K_q := 0) (K_n := 15)
      (by decide) (by decide) (by decide))⟩
  · have hdiv : (4000000 + 10 * (n / 9) + 31) / 32 ≤ 125001 + n := by omega
    have hmul : opFitsK * w ≤ 3072 := by unfold opFitsK; omega
    calc opFitsK * w * (2 * ((4000000 + 10 * (n / 9) + 31) / 32 + 1) + 1)
        ≤ 3072 * (2 * (125001 + n + 1) + 1) := Nat.mul_le_mul hmul (by omega)
      _ ≤ 2 ^ 38 + 0 * b.q_total + 50000 * authNIO n := by omega
  · omega

theorem fits_and_widenRoom_of_capG_le {w : ℕ} (hw64 : 64 ≤ w) (_hw192 : w ≤ 192)
    (capG : pqAuthSigAndDdhIface.Tag → ℕ)
    (hAll : ∀ g, capG g ≤ auAuthSigDdhCapG authAnsCap g) (g : pqAuthSigAndDdhIface.Tag) :
    Fits w (capG g) ∧ WidenRoom w (capG g / 9) := by
  have h18 : 2 ^ 18 ≤ authAnsCap := by unfold authAnsCap; decide
  have hcg : capG g ≤ 8388608 := by
    have h := (hAll g).trans (auAuthSigDdhCapG_le h18 g)
    unfold authAnsCap at h; exact h
  have h64w : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  refine ⟨by unfold Fits; omega, ?_, by unfold Fits; omega⟩
  unfold Fits opFitsK
  have hdiv : (capG g / 9 + 31) / 32 ≤ 30000 := by omega
  have hw192 : w ≤ 192 := _hw192
  nlinarith

/-- **`compFitsW` transfer through `reSampC (pqBaseSampFn w hw0) (canonAuTruncC tightWidths c)`**
across ALL `pqAuthSigAndDdhIface` tags. -/
theorem compFitsW_canonAuTruncReSamp_auth {w N : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hN4 : 4 ≤ N)
    (capG : pqAuthSigAndDdhIface.Tag → ℕ)
    (hInv : ∀ g, capG (canonAuthSigDdhTag tightWidths g) ≤ capG g)
    (hAll : ∀ g, capG g ≤ auAuthSigDdhCapG authAnsCap g)
    (hN : WidenRoom w N)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t)
    (hR : QueriesIn (AuthSigDdhTagInRange tightWidths) c) (ρ : Env Γ)
    (hq : compQFit (nativeAnsAG pqAuthSigDdhAnsBridge capG) (AuTruncArgLen N) c ρ)
    (hc : compFitsW w sEnc (nativeAnsAG pqAuthSigDdhAnsBridge capG) c ρ) :
    compFitsW (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w (by omega))) w sEnc
      (nativeAnsAG (ansBridgeReSamp pqAuthSigDdhAnsBridge (pqBaseSampFn w (by omega))) capG)
      (reSampC (pqBaseSampFn w (by omega)) (canonAuTruncC tightWidths c)) ρ := by
  have hfs : ∀ s x, support (pqBaseSampFn w (by omega) s x) ⊆
      support (pqAuthSigAndDdhIface.smp.samp s x) := by
    intro s x; rw [support_eq_of_evalDistEq (pqBaseSampFn_deq w (by omega) s x)]
  exact AuthGdhDynXArms.compFitsW_canonKiTruncReSamp_authG tightWidths capG
    (pqBaseSampFn w (by omega)) hfs hInv hN4 hN
    (fun t0 => (fits_and_widenRoom_of_capG_le hw64 hw192 capG hAll (.inl (canonAuthPTag tightWidths t0))).2)
    (fun g _ => (fits_and_widenRoom_of_capG_le hw64 hw192 capG hAll g).1)
    (fun g _ => (fits_and_widenRoom_of_capG_le hw64 hw192 capG hAll g).2)
    c hR ρ hq hc

private theorem widenSigDom_eval_local {m M : ℕ+} (hm : m.val ≤ M.val) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PBT 32) (.prod (PBT m) (PBT 64)))) (ρ : Env Γ) :
    (widenSigDom m M e).eval ρ = e.eval ρ := by
  unfold widenSigDom; split_ifs with h
  · cases h; rfl
  · simp only [Expr.eval, Env.get, widenPBE_eval hm]

private theorem widenSpqrRecvDom_eval_local {c M : ℕ+} (hc : c.val ≤ M.val) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PBT 32) (PBT c))) (ρ : Env Γ) :
    (widenSpqrRecvDom c M e).eval ρ = e.eval ρ := by
  unfold widenSpqrRecvDom; split_ifs with h
  · cases h; rfl
  · simp only [Expr.eval, Env.get, widenPBE_eval hc]

private theorem widenDmkDom_eval_local {s M : ℕ+} (hs : s.val ≤ M.val) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PBT 32) (.opt (PBT s)))) (ρ : Env Γ) :
    (widenDmkDom s M e).eval ρ = e.eval ρ := by
  unfold widenDmkDom; split_ifs with h
  · cases h; rfl
  · simp only [Expr.eval, Env.get]
    rcases e.eval ρ with ⟨_, _ | _⟩
    · rfl
    · simp only [Expr.eval, Env.get, widenPBE_eval hs]

private theorem widenAeadDom_eval_local {a b A B : ℕ+} (ha : a.val ≤ A.val) (hb : b.val ≤ B.val)
    {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod msgKeysT (.prod (PBT a) (PBT b)))) (ρ : Env Γ) :
    (widenAeadDom a b A B e).eval ρ = e.eval ρ := by
  unfold widenAeadDom; split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h; rfl
  · simp only [Expr.eval, Env.get, widenPBE_eval ha, widenPBE_eval hb]

theorem compQFit_canonAuTruncReSamp_auth {w : ℕ} (hw0 : 0 < w)
    (capG : pqAuthSigAndDdhIface.Tag → ℕ)
    (hInv : ∀ g, capG (canonAuthSigDdhTag tightWidths g) ≤ capG g)
    (Q : ∀ g : pqAuthSigAndDdhIface.Tag, (pqAuthSigAndDdhIface.dom g).denote → Prop)
    (hQLeaf : ∀ {Γ : List (Ty pqAtomicSig)} (g : pqAuthSigAndDdhIface.Tag)
      (_hg : AuthSigDdhTagInRange tightWidths g)
      (e : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g)) (ρ : Env Γ),
      Q g (e.eval ρ) →
      compQFit (nativeAnsAG pqAuthSigDdhAnsBridge capG) Q (canonAuTruncQuery tightWidths g e) ρ)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t)
    (hR : QueriesIn (AuthSigDdhTagInRange tightWidths) c) (ρ : Env Γ)
    (hq : compQFit (nativeAnsAG pqAuthSigDdhAnsBridge capG) Q c ρ) :
    compQFit (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
      (nativeAnsAG (ansBridgeReSamp pqAuthSigDdhAnsBridge (pqBaseSampFn w hw0)) capG) Q
      (reSampC (pqBaseSampFn w hw0) (canonAuTruncC tightWidths c)) ρ := by
  let f : SampFn pqAuthSigAndDdhIface := pqBaseSampFn w hw0
  let A_out := nativeAnsAG pqAuthSigDdhAnsBridge capG
  have hRe : nativeAnsAG (ansBridgeReSamp pqAuthSigDdhAnsBridge f) capG = A_out := by
    funext g x y; rcases g with _ | (_ | ⟨⟩) <;> rfl
  rw [hRe]
  exact (RoBothAvlReach.compQFit_reSampC_iff f
    (fun s x => support_eq_of_evalDistEq (pqBaseSampFn_deq w hw0 s x)) A_out Q _ ρ).mpr
    (AuthCanonDomShort.compQFit_mapQueryComp_in
      (fun g e => canonAuTruncQuery tightWidths g e) (AuthSigDdhTagInRange tightWidths)
      A_out A_out Q Q
      (fun g hg e ρ' => AuthGdhDynXArms.canonKiTruncQuery_gsupp_leafG tightWidths capG hInv g hg e ρ')
      (fun g hg e ρ' hqg => hQLeaf g hg e ρ' hqg)
      c hR ρ hq)

private theorem qfit_leaf_argLen (N : ℕ) (capG : pqAuthSigAndDdhIface.Tag → ℕ)
    {Γ : List (Ty pqAtomicSig)} (g : pqAuthSigAndDdhIface.Tag)
    (hg : AuthSigDdhTagInRange tightWidths g)
    (e : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g)) (ρ : Env Γ)
    (hq : AuthSigDdhArgLen N g (e.eval ρ)) :
    compQFit (nativeAnsAG pqAuthSigDdhAnsBridge capG) (AuthSigDdhArgLen N)
      (canonAuTruncQuery tightWidths g e) ρ := by
  rcases g with (pt | ft) | (m | ⟨⟩)
  · cases pt with
    | isCanonical => exact ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩⟩
    | sigSign m0 =>
        refine ⟨?_, fun _ _ => trivial⟩
        show ((widenSigDom m0 tightWidths.sig e).eval ρ).2.1.length ≤ N
        rw [widenSigDom_eval_local hg]; exact hq
    | sigVerify m0 =>
        refine ⟨?_, fun _ _ => trivial⟩
        show ((widenSigDom m0 tightWidths.sig e).eval ρ).2.1.length ≤ N
        rw [widenSigDom_eval_local hg]; exact hq
    | hkdfDerive96 m0 =>
        refine ⟨?_, fun _ _ => trivial⟩
        show ((widenPBE m0 tightWidths.hkdf e).eval ρ).length ≤ N
        rw [widenPBE_eval hg]; exact hq
    | x25519 | x25519Base | pow8 | sigPkGen | kemKeyGen | kemEncaps | kemDecaps =>
        exact ⟨trivial, fun _ _ => trivial⟩
  · cases ft with
    | rootCreateChain | chainKdfSeed | chainKdfNext => trivial
    | spqrInitSend p c =>
        dsimp only [canonAuTruncQuery, canonKiTruncQuery, canonAuthSigDdhQuery, canonAuthPTagQuery]
        split_ifs with h
        · obtain ⟨rfl, rfl⟩ := h; trivial
        · exact ⟨trivial, fun _ _ => trivial⟩
    | spqrInitRecv p c =>
        dsimp only [canonAuTruncQuery, canonKiTruncQuery, canonAuthSigDdhQuery, canonAuthPTagQuery]
        have hev : ((widenSpqrRecvDom c tightWidths.spqrRecvC e).eval ρ).2.length ≤ N := by
          rw [widenSpqrRecvDom_eval_local hg.2]; exact hq
        split_ifs with hp
        · subst hp; exact hev
        · exact ⟨hev, fun _ _ => trivial⟩
    | deriveMsgKeys s =>
        dsimp only [canonAuTruncQuery, canonKiTruncQuery, canonAuthSigDdhQuery, canonAuthPTagQuery,
          compQFit, AuthSigDdhArgLen, CanonSigDdhLeafOK.AuthPTagArgLen]
        rw [widenDmkDom_eval_local hg]; exact hq
    | aeadEnc a m0 c =>
        dsimp only [canonAuTruncQuery, canonKiTruncQuery, canonAuthSigDdhQuery, canonAuthPTagQuery]
        have hev : AuthSigDdhArgLen N (.inl (.inr (.aeadEnc tightWidths.encA tightWidths.encM tightWidths.encC)))
            ((widenAeadDom a m0 tightWidths.encA tightWidths.encM e).eval ρ) := by
          dsimp only [AuthSigDdhArgLen, CanonSigDdhLeafOK.AuthPTagArgLen]
          rw [widenAeadDom_eval_local hg.1 hg.2.1]; exact hq
        split_ifs with hc
        · subst hc; exact hev
        · exact ⟨hev, fun _ _ => trivial⟩
    | aeadDec a c m0 =>
        dsimp only [canonAuTruncQuery, canonKiTruncQuery, canonAuthSigDdhQuery, canonAuthPTagQuery]
        have hev : AuthSigDdhArgLen N (.inl (.inr (.aeadDec tightWidths.decA tightWidths.decC tightWidths.decM)))
            ((widenAeadDom a c tightWidths.decA tightWidths.decC e).eval ρ) := by
          dsimp only [AuthSigDdhArgLen, CanonSigDdhLeafOK.AuthPTagArgLen]
          rw [widenAeadDom_eval_local hg.1 hg.2.1]; exact hq
        split_ifs with hm
        · subst hm; exact hev
        · exact ⟨hev, fun _ _ => trivial⟩
  · refine ⟨?_, fun _ _ => trivial⟩
    change Expr pqAtomicOps Γ (PBT m) at e
    show ((widenPBE m tightWidths.sig e).eval ρ).length ≤ N
    rw [widenPBE_eval hg]; exact hq
  · exact ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩⟩

private theorem qfit_leaf_domShort (B1 B2 B3 : ℕ) (capG : pqAuthSigAndDdhIface.Tag → ℕ)
    {Γ : List (Ty pqAtomicSig)} (g : pqAuthSigAndDdhIface.Tag)
    (hg : AuthSigDdhTagInRange tightWidths g)
    (e : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g)) (ρ : Env Γ)
    (hq : AuthSigDdhDomShort B1 B2 B3 g (e.eval ρ)) :
    compQFit (nativeAnsAG pqAuthSigDdhAnsBridge capG) (AuthSigDdhDomShort B1 B2 B3)
      (canonAuTruncQuery tightWidths g e) ρ :=
  AuthGdhDynXStep.compQFit_canonKiTruncQuery_domShort tightWidths _ B1 B2 B3 g hg e ρ hq

private theorem qfit_leaf_auSigShortDom (capG : pqAuthSigAndDdhIface.Tag → ℕ)
    {Γ : List (Ty pqAtomicSig)} (g : pqAuthSigAndDdhIface.Tag)
    (hg : AuthSigDdhTagInRange tightWidths g)
    (e : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g)) (ρ : Env Γ)
    (hq : AuSigShortDom g (e.eval ρ)) :
    compQFit (nativeAnsAG pqAuthSigDdhAnsBridge capG) AuSigShortDom
      (canonAuTruncQuery tightWidths g e) ρ :=
  AuthGdhDynXShort.compQFit_canonKiTruncQuery_shortDom tightWidths _ g hg e ρ hq

private theorem compQFit_mono_q {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface S₁ T₁} (A : AnsPred I₁) {Q₁ Q₂ : ∀ g : I₁.Tag, (I₁.dom g).denote → Prop}
    (hImp : ∀ g x, Q₁ g x → Q₂ g x) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (cm : Comp O₁ I₁ Γ t) (ρ : Env Γ),
      compQFit A Q₁ cm ρ → compQFit A Q₂ cm ρ
  | _, _, .ret _, _, _ | _, _, .sample _ _, _, _ => trivial
  | _, _, .query g e, ρ, h => hImp g (e.eval ρ) h
  | _, _, .bind c k, ρ, h =>
      ⟨compQFit_mono_q A hImp c ρ h.1, fun x hx => compQFit_mono_q A hImp k (.cons x ρ) (h.2 x hx)⟩
  | _, _, .ite b c d, ρ, h => by
      dsimp only [compQFit] at h ⊢
      split_ifs at h ⊢ <;> [exact compQFit_mono_q A hImp c ρ h; exact compQFit_mono_q A hImp d ρ h]
  | _, _, .caseOpt e n s, ρ, h => by
      dsimp only [compQFit] at h ⊢
      cases hev : e.eval ρ <;> simp only [hev] at h
      · exact compQFit_mono_q A hImp n ρ h
      · exact compQFit_mono_q A hImp s _ h
  | _, _, .caseSum e l r, ρ, h => by
      dsimp only [compQFit] at h ⊢
      cases hev : e.eval ρ <;> simp only [hev] at h
      · exact compQFit_mono_q A hImp l _ h
      · exact compQFit_mono_q A hImp r _ h
  | _, _, .iter _ _ body, ρ, h => fun j hj a ha => compQFit_mono_q A hImp body (.cons a ρ) (h j hj a ha)
  | _, _, .findM _ _ p, ρ, h => fun x hx => compQFit_mono_q A hImp p (.cons x ρ) (h x hx)
  | _, _, .anyM _ _ p, ρ, h => fun x hx => compQFit_mono_q A hImp p (.cons x ρ) (h x hx)
  | _, _, .mapM _ _ f, ρ, h => fun x hx => compQFit_mono_q A hImp f (.cons x ρ) (h x hx)
  | _, _, .consumeFirstM _ _ p _, ρ, h => fun x hx => compQFit_mono_q A hImp p (.cons x ρ) (h x hx)
  | _, _, .foldM _ _ _ f, ρ, h => fun j hj x hx acc hacc =>
      compQFit_mono_q A hImp f (.cons x (.cons acc ρ)) (h j hj x hx acc hacc)

/-! ### Wire Query/Response/Finish `ValLev` & Encoded Bit-Length Bounds -/

private def layOnlyPbytesOrPu32 : {t : Ty pqAtomicSig} → Lay t → Bool
  | _, .unit | _, .bool | _, .nat => true
  | _, .base s _ => match (s : AtomicSort) with | .pbytes _ | .pu32 => true | _ => false
  | _, .opt L => layOnlyPbytesOrPu32 L
  | _, .prod L M | _, .sum L M => layOnlyPbytesOrPu32 L && layOnlyPbytesOrPu32 M
  | _, .natFix _ | _, .list _ | _, .tag _ => false

private theorem valLev_L4_of_layOnlyPbytesOrPu32 (L1 L2 L3 n : ℕ) :
    ∀ {t0 : Ty pqAtomicSig} (L : Lay t0) (v : t0.denote),
      (layEnc (sEnc (S := pqAtomicSig)) L v).length ≤ n →
      layOnlyPbytesOrPu32 L = true →
      ValLev L1 L2 L3 (n / 9) t0 (tyLevConst ⟨0, 0, 0, 0, 1⟩ t0) v
  | _, .unit, _, _, _ | _, .bool, _, _, _ => trivial
  | _, .nat, _, _, _ => fun h => nomatch h
  | _, .base s _, v, hlen, hpb => by
      change AtomicSort at s
      cases s <;> simp [layOnlyPbytesOrPu32] at hpb
      · rename_i k
        dsimp only [ValLev, tyLevConst, baseLevConst, BLen.eval]
        simp only [layEnc, sEnc_pbytes_len] at hlen
        omega
      · trivial
  | _, .opt _, none, _, _ => trivial
  | _, .opt L, some a, hlen, hpb =>
      valLev_L4_of_layOnlyPbytesOrPu32 L1 L2 L3 n L a (le_trans (by simp [layEnc]) hlen) hpb
  | _, .prod L1' L2', v, hlen, hpb => by
      obtain ⟨hp1, hp2⟩ := (Bool.and_eq_true _ _).mp hpb
      exact ⟨valLev_L4_of_layOnlyPbytesOrPu32 L1 L2 L3 n L1' v.1 (le_trans (by simp [layEnc]) hlen) hp1,
        valLev_L4_of_layOnlyPbytesOrPu32 L1 L2 L3 n L2' v.2 (le_trans (by simp [layEnc]) hlen) hp2⟩
  | _, .sum L1' L2', v, hlen, hpb => by
      obtain ⟨hp1, hp2⟩ := (Bool.and_eq_true _ _).mp hpb
      cases v with
      | inl a => exact valLev_L4_of_layOnlyPbytesOrPu32 L1 L2 L3 n L1' a (le_trans (by simp [layEnc]) hlen) hp1
      | inr b => exact valLev_L4_of_layOnlyPbytesOrPu32 L1 L2 L3 n L2' b (le_trans (by simp [layEnc]) hlen) hp2
  | _, .natFix _, _, _, hpb | _, .list _, _, _, hpb | _, .tag _, _, _, hpb => by
      simp [layOnlyPbytesOrPu32] at hpb

private theorem valLev_pkm_of_layEnc_le {n : ℕ}
    (v : preKeyMsgT.denote)
    (hlen : (layEnc (sEnc (S := pqAtomicSig)) preKeyMsgLay v).length ≤ n) :
    ∃ L1 L2 L3 : ℕ, L1 + L2 + L3 ≤ n / 9 ∧
      ValLev L1 L2 L3 (n / 9) preKeyMsgT auSigPkmShp v := by
  rcases v with ⟨⟨ikA, ⟨ekA, ⟨spkId, ⟨opkId?, ⟨pqspkId, kemCt⟩⟩⟩⟩⟩, ⟨ephA, ⟨pqMsg, ct⟩⟩⟩
  simp only [preKeyMsgLay, hdrLay, layEnc, List.length_append, pbPq_layEnc, encode_bytes_len] at hlen
  refine ⟨ikA.length, ephA.length, pqMsg.length, by omega, ?_⟩
  dsimp only [auSigPkmShp, auSigHdrShp, ValLev, tyLevConst, baseLevConst, BLen.eval]
  refine ⟨⟨by omega, by omega, rfl, by cases opkId? <;> [exact trivial; exact rfl], rfl, by omega⟩,
    by omega, by omega, by omega⟩

/-- Extracts `(L1, L2, L3)` with `L1 + L2 + L3 ≤ n / 9` and
`ValLev L1 L2 L3 (n / 9) authQT auSigQShp ((authCodec S).qenc q)` from
`((authGame S).encQ q).length ≤ n` for EVERY `n : ℕ`! -/
theorem valLev_qenc_of_encQ_le (S : Setup) {n : ℕ} (q : AuthQuery S)
    (hq : ((authGame S).encQ q).length ≤ n) :
    ∃ L1 L2 L3 : ℕ, L1 + L2 + L3 ≤ n / 9 ∧
      ValLev L1 L2 L3 (n / 9) authQT auSigQShp ((authCodec S).qenc q) := by
  have hf : (BitCodec.encode q).length ≤ n := hq
  rw [authQ_layEnc S q] at hf
  cases q with
  | initPrin u =>
      exact ⟨0, 0, 0, Nat.zero_le _, Bool.noConfusion⟩
  | corruptIK u =>
      exact ⟨0, 0, 0, Nat.zero_le _, Bool.noConfusion⟩
  | genSPK u j =>
      refine ⟨0, 0, 0, Nat.zero_le _, ?_⟩
      dsimp only [authCodec, _root_.SignalPqxdh.Costed.authQenc, auSigQShp, ValLev, tyLevConst]
      exact ⟨Bool.noConfusion, Bool.noConfusion⟩
  | genOPK u j o =>
      refine ⟨0, 0, 0, Nat.zero_le _, ?_⟩
      dsimp only [authCodec, _root_.SignalPqxdh.Costed.authQenc, auSigQShp, ValLev, tyLevConst]
      exact ⟨Bool.noConfusion, Bool.noConfusion, Bool.noConfusion⟩
  | sendOPK u i b m0 m1 =>
      dsimp only [authCodec, _root_.SignalPqxdh.Costed.authQenc, authQLay, auSigQShp, ValLev] at hf ⊢
      rw [Native.DesTag.layEnc_tag] at hf
      repeat first | rw [Native.DesTag.tagPay_inr] at hf | rw [Native.DesTag.tagPay_inl] at hf
      rw [List.length_append] at hf
      exact ⟨0, 0, 0, Nat.zero_le _,
        valLev_L4_of_layOnlyPbytesOrPu32 0 0 0 n _ _ (le_trans (Nat.le_add_left _ _) hf) (by kernel_rfl)⟩
  | sendNoOPK u i b m0 m1 =>
      dsimp only [authCodec, _root_.SignalPqxdh.Costed.authQenc, authQLay, auSigQShp, ValLev] at hf ⊢
      rw [Native.DesTag.layEnc_tag] at hf
      repeat first | rw [Native.DesTag.tagPay_inr] at hf | rw [Native.DesTag.tagPay_inl] at hf
      rw [List.length_append] at hf
      exact ⟨0, 0, 0, Nat.zero_le _,
        valLev_L4_of_layOnlyPbytesOrPu32 0 0 0 n _ _ (le_trans (Nat.le_add_left _ _) hf) (by kernel_rfl)⟩
  | recvOPK k j o msg =>
      dsimp only [authCodec, _root_.SignalPqxdh.Costed.authQenc, authQLay] at hf ⊢
      rw [Native.DesTag.layEnc_tag] at hf
      repeat first | rw [Native.DesTag.tagPay_inr] at hf | rw [Native.DesTag.tagPay_inl] at hf
      simp only [layEnc, List.length_append] at hf
      obtain ⟨L1, L2, L3, hsum, hv⟩ :=
        valLev_pkm_of_layEnc_le (n := n) (_root_.SignalPqxdh.Costed.preKeyMsgV msg) (by omega)
      refine ⟨L1, L2, L3, hsum, ?_⟩
      dsimp only [auSigQShp, ValLev, tyLevConst]
      exact ⟨Bool.noConfusion, Bool.noConfusion, Bool.noConfusion, hv⟩
  | recvNoOPK k j l msg =>
      dsimp only [authCodec, _root_.SignalPqxdh.Costed.authQenc, authQLay] at hf ⊢
      rw [Native.DesTag.layEnc_tag] at hf
      repeat first | rw [Native.DesTag.tagPay_inr] at hf | rw [Native.DesTag.tagPay_inl] at hf
      simp only [layEnc, List.length_append] at hf
      obtain ⟨L1, L2, L3, hsum, hv⟩ :=
        valLev_pkm_of_layEnc_le (n := n) (_root_.SignalPqxdh.Costed.preKeyMsgV msg) (by omega)
      refine ⟨L1, L2, L3, hsum, ?_⟩
      dsimp only [auSigQShp, ValLev, tyLevConst]
      exact ⟨Bool.noConfusion, Bool.noConfusion, Bool.noConfusion, hv⟩
  | roQuery sec =>
      dsimp only [authCodec, _root_.SignalPqxdh.Costed.authQenc, authQLay, auSigQShp, ValLev] at hf ⊢
      rw [Native.DesTag.layEnc_tag] at hf
      repeat first | rw [Native.DesTag.tagPay_inr] at hf | rw [Native.DesTag.tagPay_inl] at hf
      rw [List.length_append] at hf
      exact ⟨0, 0, 0, Nat.zero_le _,
        valLev_L4_of_layOnlyPbytesOrPu32 0 0 0 n _ _ (le_trans (Nat.le_add_left _ _) hf) (by kernel_rfl)⟩
  | roRootQuery rk dh =>
      dsimp only [authCodec, _root_.SignalPqxdh.Costed.authQenc, authQLay, auSigQShp, ValLev] at hf ⊢
      rw [Native.DesTag.layEnc_tag] at hf
      repeat first | rw [Native.DesTag.tagPay_inr] at hf | rw [Native.DesTag.tagPay_inl] at hf
      rw [List.length_append] at hf
      exact ⟨0, 0, 0, Nat.zero_le _,
        valLev_L4_of_layOnlyPbytesOrPu32 0 0 0 n _ _ (le_trans (Nat.le_add_left _ _) hf) (by kernel_rfl)⟩
  | revealDhSecrets =>
      exact ⟨0, 0, 0, Nat.zero_le _, trivial⟩
  | registerKey sk =>
      dsimp only [authCodec, _root_.SignalPqxdh.Costed.authQenc, authQLay, auSigQShp, ValLev] at hf ⊢
      rw [Native.DesTag.layEnc_tag] at hf
      repeat first | rw [Native.DesTag.tagPay_inr] at hf | rw [Native.DesTag.tagPay_one] at hf
      rw [List.length_append] at hf
      exact ⟨0, 0, 0, Nat.zero_le _,
        valLev_L4_of_layOnlyPbytesOrPu32 0 0 0 n _ _ (le_trans (Nat.le_add_left _ _) hf) (by kernel_rfl)⟩

/-- Offline RO response shape (`BLen.const 0` on arms 0..8, `BLen.const 32` on arms 9..10) so every
offline `roQuery` / `roRootQuery` response has `≤ 3000` encoded bits at ALL `n`! -/
@[expose] def auSigOffRespShp : TyLev authRespAtomicTy :=
  let c0 := BLen.const 0
  let c32 := BLen.const 32
  ((),
  (tyLevConst c0 _,
  (c0,
  (tyLevConst c0 _,
  (tyLevConst c0 _,
  (tyLevConst c0 _,
  (tyLevConst c0 _,
  ((),
  (tyLevConst c0 _,
  (tyLevConst c32 _,
  ((c32, c32),
   tyLevConst c0 _)))))))))))

private theorem chk_arm9_off_tight (F : AuthKindFuels) :
    CheckPostGen 932068 false (.cons auSigQShp.2.2.2.2.2.2.2.2.1 (.cons auSigTightStShp (.cons auSigQShp .nil)))
      (a1sArm_roQuery F) (auSigOffRespShp, auSigTightStShp) := by
  refine .ite (by kernel_rfl) (.leaf (by kernel_rfl))
    (.ite (by kernel_rfl) (.leaf (by kernel_rfl))
      (.bind (by kernel_rfl : tyLevCapOk _ (auSigTightStShp, ()) = true) (.leaf (by kernel_rfl))
        (.bind (by kernel_rfl : tyLevCapOk _ (auSigOffRespShp, ((auSigTightSimShp, false), auSigTightStShp.2)) = true)
          (.leaf (by kernel_rfl))
          (.leaf (by kernel_rfl)))))

private theorem chk_arm10_off_tight (F : AuthKindFuels) :
    CheckPostGen 932068 false (.cons auSigQShp.2.2.2.2.2.2.2.2.2.1 (.cons auSigTightStShp (.cons auSigQShp .nil)))
      (a1sArm_roRootQueryH F) (auSigOffRespShp, auSigTightStShp) := by
  refine .ite (by kernel_rfl) (.leaf (by kernel_rfl))
    (.ite (by kernel_rfl) (.leaf (by kernel_rfl))
      (.bind (by kernel_rfl : tyLevCapOk _ (auSigTightStShp, ()) = true) (.leaf (by kernel_rfl))
        (.bind (by kernel_rfl : tyLevCapOk _ (auSigOffRespShp, ((auSigTightSimShp, false), auSigTightStShp.2)) = true)
          (.leaf (by kernel_rfl))
          (.leaf (by kernel_rfl)))))

private def constTyLev : (t : Ty pqAtomicSig) → TyLev t → Bool
  | .unit, _ | .bool, _ => true
  | .nat, _ => false
  | .base s, sh => match s with
      | .pbytes _ => sh.k1 == 0 && sh.k2 == 0 && sh.k3 == 0 && sh.k4 == 0
      | .pu32 => true
      | _ => false
  | .opt t, sh => constTyLev t sh
  | .prod t u, sh | .sum t u, sh => constTyLev t sh.1 && constTyLev u sh.2
  | .list _, _ | .tbl _, _ => false

private def flatBitsUpper : (t : Ty pqAtomicSig) → TyLev t → ℕ
  | .unit, _ => 0
  | .bool, _ => 1
  | .nat, _ => 0
  | .base s, sh => match s with
      | .pbytes _ => sh.c * 9 + 1
      | _ => 32
  | .opt t, sh => 1 + flatBitsUpper t sh
  | .prod t u, sh => flatBitsUpper t sh.1 + flatBitsUpper u sh.2
  | .sum t u, sh => 1 + max (flatBitsUpper t sh.1) (flatBitsUpper u sh.2)
  | .list _, _ | .tbl _, _ => 0

private theorem bitCodec_encode_le_upper {L4 : ℕ} :
    ∀ (t : Ty pqAtomicSig) (ht : t.NoTbl) (sh : TyLev t) (v : t.denote),
      constTyLev t sh = true →
      ValLev 0 0 0 L4 t sh v →
      ((t.bitCodec ht).encode v).length ≤ flatBitsUpper t sh
  | .unit, _, _, _, _, _ => by
      change ([] : List Bool).length ≤ 0; exact le_rfl
  | .bool, _, _, v, _, _ => by
      cases v <;> (change ([_] : List Bool).length ≤ 1; exact le_rfl)
  | .nat, _, _, _, hc, _ => by cases hc
  | .base s, _, sh, v, hc, hv => by
      cases s with
      | pbytes k =>
          simp [constTyLev] at hc
          dsimp only [ValLev, BLen.eval] at hv
          rw [hc.1.1.1, hc.1.1.2, hc.1.2, hc.2] at hv
          change (sEnc (S := pqAtomicSig) (.pbytes k) v).length ≤ sh.c * 9 + 1
          rw [sEnc_pbytes_len]
          omega
      | pu32 =>
          change (sEnc (S := pqAtomicSig) .pu32 v).length ≤ 32
          rw [sEnc_pu32_len]
      | _ => simp [constTyLev] at hc
  | .opt t, _, sh, none, _, _ => by
      change ([false] : List Bool).length ≤ 1 + flatBitsUpper t sh
      dsimp only [List.length]; omega
  | .opt t, ht, sh, some a, hc, hv => by
      have ih := bitCodec_encode_le_upper t ht sh a hc hv
      change (true :: (t.bitCodec ht).encode a).length ≤ 1 + flatBitsUpper t sh
      rw [List.length_cons]
      omega
  | .prod t u, ht, sh, v, hc, hv => by
      obtain ⟨hc1, hc2⟩ := (Bool.and_eq_true _ _).mp hc
      have ih1 := bitCodec_encode_le_upper t ht.1 sh.1 v.1 hc1 hv.1
      have ih2 := bitCodec_encode_le_upper u ht.2 sh.2 v.2 hc2 hv.2
      change ((t.bitCodec ht.1).encode v.1 ++ (u.bitCodec ht.2).encode v.2).length ≤
        flatBitsUpper t sh.1 + flatBitsUpper u sh.2
      rw [List.length_append]
      omega
  | .sum t u, ht, sh, .inl a, hc, hv => by
      obtain ⟨hc1, _⟩ := (Bool.and_eq_true _ _).mp hc
      have ih := bitCodec_encode_le_upper t ht.1 sh.1 a hc1 hv
      change (false :: (t.bitCodec ht.1).encode a).length ≤
        1 + max (flatBitsUpper t sh.1) (flatBitsUpper u sh.2)
      rw [List.length_cons]
      omega
  | .sum t u, ht, sh, .inr b, hc, hv => by
      obtain ⟨_, hc2⟩ := (Bool.and_eq_true _ _).mp hc
      have ih := bitCodec_encode_le_upper u ht.2 sh.2 b hc2 hv
      change (true :: (u.bitCodec ht.2).encode b).length ≤
        1 + max (flatBitsUpper t sh.1) (flatBitsUpper u sh.2)
      rw [List.length_cons]
      omega
  | .list _, _, _, _, hc, _ => by cases hc
  | .tbl _, ht, _, _, _, _ => ht.elim

private theorem flatSer_bits_le_upper {w L4 : ℕ}
    (t : Ty pqAtomicSig) (ht : tyFlat t) (π : List Bool) (sh : TyLev t) (v : t.denote)
    (hc : constTyLev t sh = true) (hv : ValLev 0 0 0 L4 t sh v) :
    ((flatSer (w := w) regLen_ge13 t ht π).bits v).length ≤ flatBitsUpper t sh := by
  rw [flatSer_bits]
  exact bitCodec_encode_le_upper t (noTbl_of_tyFlat t ht) sh v hc hv

private theorem encode_nat_lt12_len {k : ℕ} (hk : k < 12) :
    (BitCodec.encode k).length ≤ 10 := by
  have h1 := encode_nat_len_le k
  have h2 : Nat.log 2 (k + 1) < 4 := Nat.log_lt_of_lt_pow (by positivity) (by omega)
  omega

/-- Every `auSigTightRespShp` response with `NoDhSecretsAuth` has encoded wire bit-length
`≤ 30,000,000` (`O(1)`, independent of `n`!) for ALL `n : ℕ`! -/
theorem valLev_resp_online_bitlen_le {S : Setup} {L4 : ℕ} (q : AuthQuery S)
    {r : authRT.denote} (hDh : NoDhSecretsAuth r)
    (hv : ValLev 0 0 0 L4 authRespAtomicTy auSigTightRespShp r) :
    (BitCodec.encode ((authCodec S).rdec q r)).length ≤ 30000000 := by
  rw [← authRSer_bits 64 [] q hDh]
  have hpref : ∀ (idx : ℕ) (hi : idx < 12) (t : Ty pqAtomicSig) (ht : tyFlat t) (π : List Bool)
      (sh : TyLev t) (v : t.denote),
      constTyLev t sh = true → flatBitsUpper t sh ≤ 29999990 →
      ValLev 0 0 0 L4 t sh v →
      ((idxFlatArm 64 idx t ht (π := π)).bits v).length ≤ 30000000 := by
    intro idx hi t ht π sh v hc hub hvv
    have hidx := encode_nat_lt12_len hi
    have hfl := flatSer_bits_le_upper (w := 64) t ht π sh v hc hvv
    change (BitCodec.encode idx ++ (flatSer (w := 64) regLen_ge13 t ht π).bits v).length ≤ 30000000
    rw [List.length_append]
    omega
  rcases r with u0 | v1 | v2 | v3 | v4 | v5 | v6 | u7 | v8 | v9 | v10 | dh
  · exact hpref 0 (by decide) _ _ _ auSigTightRespShp.1 u0 (by kernel_rfl)
      (Nat.le_of_ble_eq_true (by kernel_rfl)) hv
  · exact hpref 1 (by decide) _ _ _ auSigTightRespShp.2.1 v1 (by kernel_rfl)
      (Nat.le_of_ble_eq_true (by kernel_rfl)) hv
  · exact hpref 2 (by decide) _ _ _ auSigTightRespShp.2.2.1 v2 (by kernel_rfl)
      (Nat.le_of_ble_eq_true (by kernel_rfl)) hv
  · exact hpref 3 (by decide) _ _ _ auSigTightRespShp.2.2.2.1 v3 (by kernel_rfl)
      (Nat.le_of_ble_eq_true (by kernel_rfl)) hv
  · exact hpref 4 (by decide) _ _ _ auSigTightRespShp.2.2.2.2.1 v4 (by kernel_rfl)
      (Nat.le_of_ble_eq_true (by kernel_rfl)) hv
  · exact hpref 5 (by decide) _ _ _ auSigTightRespShp.2.2.2.2.2.1 v5 (by kernel_rfl)
      (Nat.le_of_ble_eq_true (by kernel_rfl)) hv
  · exact hpref 6 (by decide) _ _ _ auSigTightRespShp.2.2.2.2.2.2.1 v6 (by kernel_rfl)
      (Nat.le_of_ble_eq_true (by kernel_rfl)) hv
  · exact hpref 7 (by decide) _ _ _ auSigTightRespShp.2.2.2.2.2.2.2.1 u7 (by kernel_rfl)
      (Nat.le_of_ble_eq_true (by kernel_rfl)) hv
  · exact hpref 8 (by decide) _ _ _ auSigTightRespShp.2.2.2.2.2.2.2.2.1 v8 (by kernel_rfl)
      (Nat.le_of_ble_eq_true (by kernel_rfl)) hv
  · exact hpref 9 (by decide) _ _ _ auSigTightRespShp.2.2.2.2.2.2.2.2.2.1 v9 (by kernel_rfl)
      (Nat.le_of_ble_eq_true (by kernel_rfl)) hv
  · exact hpref 10 (by decide) _ _ _ auSigTightRespShp.2.2.2.2.2.2.2.2.2.2.1 v10 (by kernel_rfl)
      (Nat.le_of_ble_eq_true (by kernel_rfl)) hv
  · exact hDh.elim

/-- Every `auSigOffRespShp` response with `NoDhSecretsAuth` has encoded wire bit-length
`≤ 3000` for ALL `n : ℕ`! -/
theorem valLev_resp_offline_bitlen_le {S : Setup} {L4 : ℕ} (q : AuthQuery S)
    {r : authRT.denote} (hDh : NoDhSecretsAuth r)
    (hv : ValLev 0 0 0 L4 authRespAtomicTy auSigOffRespShp r) :
    (BitCodec.encode ((authCodec S).rdec q r)).length ≤ 3000 := by
  rw [← authRSer_bits 64 [] q hDh]
  have hpref : ∀ (idx : ℕ) (hi : idx < 12) (t : Ty pqAtomicSig) (ht : tyFlat t) (π : List Bool)
      (sh : TyLev t) (v : t.denote),
      constTyLev t sh = true → flatBitsUpper t sh ≤ 2990 →
      ValLev 0 0 0 L4 t sh v →
      ((idxFlatArm 64 idx t ht (π := π)).bits v).length ≤ 3000 := by
    intro idx hi t ht π sh v hc hub hvv
    have hidx := encode_nat_lt12_len hi
    have hfl := flatSer_bits_le_upper (w := 64) t ht π sh v hc hvv
    change (BitCodec.encode idx ++ (flatSer (w := 64) regLen_ge13 t ht π).bits v).length ≤ 3000
    rw [List.length_append]
    omega
  rcases r with u0 | v1 | v2 | v3 | v4 | v5 | v6 | u7 | v8 | v9 | v10 | dh
  · exact hpref 0 (by decide) _ _ _ auSigOffRespShp.1 u0 (by kernel_rfl)
      (Nat.le_of_ble_eq_true (by kernel_rfl)) hv
  · exact hpref 1 (by decide) _ _ _ auSigOffRespShp.2.1 v1 (by kernel_rfl)
      (Nat.le_of_ble_eq_true (by kernel_rfl)) hv
  · exact hpref 2 (by decide) _ _ _ auSigOffRespShp.2.2.1 v2 (by kernel_rfl)
      (Nat.le_of_ble_eq_true (by kernel_rfl)) hv
  · exact hpref 3 (by decide) _ _ _ auSigOffRespShp.2.2.2.1 v3 (by kernel_rfl)
      (Nat.le_of_ble_eq_true (by kernel_rfl)) hv
  · exact hpref 4 (by decide) _ _ _ auSigOffRespShp.2.2.2.2.1 v4 (by kernel_rfl)
      (Nat.le_of_ble_eq_true (by kernel_rfl)) hv
  · exact hpref 5 (by decide) _ _ _ auSigOffRespShp.2.2.2.2.2.1 v5 (by kernel_rfl)
      (Nat.le_of_ble_eq_true (by kernel_rfl)) hv
  · exact hpref 6 (by decide) _ _ _ auSigOffRespShp.2.2.2.2.2.2.1 v6 (by kernel_rfl)
      (Nat.le_of_ble_eq_true (by kernel_rfl)) hv
  · exact hpref 7 (by decide) _ _ _ auSigOffRespShp.2.2.2.2.2.2.2.1 u7 (by kernel_rfl)
      (Nat.le_of_ble_eq_true (by kernel_rfl)) hv
  · exact hpref 8 (by decide) _ _ _ auSigOffRespShp.2.2.2.2.2.2.2.2.1 v8 (by kernel_rfl)
      (Nat.le_of_ble_eq_true (by kernel_rfl)) hv
  · exact hpref 9 (by decide) _ _ _ auSigOffRespShp.2.2.2.2.2.2.2.2.2.1 v9 (by kernel_rfl)
      (Nat.le_of_ble_eq_true (by kernel_rfl)) hv
  · exact hpref 10 (by decide) _ _ _ auSigOffRespShp.2.2.2.2.2.2.2.2.2.2.1 v10 (by kernel_rfl)
      (Nat.le_of_ble_eq_true (by kernel_rfl)) hv
  · exact hDh.elim

/-- Every `auSigFinShp` finish output `(m, sig)` satisfies
`5 + (pbPairSer w 1569 64 []).time o + 5 ≤ 100 * (authNIO n + 1) + 40000000` for ALL `n : ℕ`! -/
theorem valLev_finish_tS_le (w n : ℕ) (o : Bytes × Bytes)
    (hv : ValLev 0 0 0 (n / 9) (.prod (PB 1569) (PB 64)) auSigFinShp o) :
    5 + (pbPairSer w 1569 64 []).time o + 5 ≤ 100 * (authNIO n + 1) + 40000000 := by
  have h1 : o.1.length ≤ 30000 + n / 9 := by
    dsimp only [auSigFinShp, ValLev, BLen.eval] at hv; have := hv.1; omega
  have h2 : o.2.length ≤ 30000 + n / 9 := by
    dsimp only [auSigFinShp, ValLev, BLen.eval] at hv; have := hv.2; omega
  have henc : (BitCodec.encode o).length = (9 * o.1.length + 1) + (9 * o.2.length + 1) := by
    change (BitCodec.encode o.1 ++ BitCodec.encode o.2).length = _
    rw [List.length_append, encode_bytes_len, encode_bytes_len]
  have ht := pbPairSer_time_le w 1569 64 o
  have hn := authNIO_ge_n n
  omega

/-! ### Unconditional `AuSigReach2` & Per-Phase `compFitsW` / `compQFit` -/

/-- Step-indexed `.nat`/`.list` upper bound on `a1s2ShadowStTy` across `k ≤ b.q_total` queries. -/
@[expose] def auSigNatCap (b : QueryBudget) (n k : ℕ) : ℕ :=
  2 ^ 51 + 10 * (n / 9) + 300000 * b.q_total + 200000 * k

/-- **Unconditional 2-kind reachability invariant on `a1s2ShadowStTy`** (valid at BOTH Regime A
`w = 64, n = 2 ^ 20` AND `ramWireMax`-free Regime B `w = 192, n = 2 ^ 130`!). -/
@[expose] def AuSigReach2 (b : QueryBudget) (n k : ℕ) (s : a1s2ShadowStTy.denote) : Prop :=
  k ≤ b.q_total ∧
  ValLev 0 0 0 (n / 9) a1s2ShadowStTy auSigTightStShp s ∧
  NatLN (auSigNatCap b n k) a1s2ShadowStTy s

private theorem checkPostGen_fits_side {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : AuthSigSideNoWireMax S b w n) :
    n / 9 ≤ 2 ^ 192 ∧
    Fits w (9 * (4000000 + 10 * (n / 9)) + 512) ∧
    Fits w (opFitsK * w * (16 * (w + 4000000 + 10 * (n / 9) + 16) + 1)) := by
  have hw192 : w ≤ 192 := hs.1.2
  obtain ⟨hn_ge, _, hn192⟩ := authNIO_lt_two_pow_w hs
  refine ⟨by omega,
    fits_mono (by omega) (fits_of_linear_ramWidthOK hs (C := 2 ^ 30) (K_q := 0) (K_n := 20)
      (by decide) (by decide) (by decide)),
    fits_mono ?_ (fits_of_linear_ramWidthOK hs (C := 2 ^ 45) (K_q := 0) (K_n := 60000)
      (by decide) (by decide) (by decide))⟩
  calc
    opFitsK * w * (16 * (w + 4000000 + 10 * (n / 9) + 16) + 1)
        ≤ 3072 * (16 * (192 + 4000000 + 10 * (n / 9) + 16) + 1) := by
      unfold opFitsK
      exact Nat.mul_le_mul (by omega) (by omega)
    _ ≤ 2 ^ 45 + 0 * b.q_total + 60000 * authNIO n := by omega

/-- **Unconditional `init` reachability, `compFitsW`, & `compQFit` under `AuthSigSideNoWireMax`!** -/
theorem auSigReach2_init {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : AuthSigSideNoWireMax S b w n) (pk : Bytes)
    (hpk : (BitCodec.encode pk).length ≤ authNIO n) :
    let hw0 : 0 < w := by have := hs.1.1; omega
    let R := canonAuTSigR S b w hw0
    (∀ v ∈ gsupp (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
      (auTSigAns w hw0) (wireEval R.init (.cons pk .nil)),
      AuSigReach2 b n 0 v.2) ∧
    compFitsW (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0)) w sEnc
      (auTSigAns w hw0) R.init (.cons pk .nil) ∧
    compQFit (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
      (auTSigAns w hw0) (AuthSigDdhArgLen (1000000 + 2 * (n / 9))) R.init (.cons pk .nil) ∧
    (n ≤ ramWireMax →
      compQFit (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
        (auTSigAns w hw0) (AuthSigDdhDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) R.init (.cons pk .nil)) ∧
    compQFit (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
      (nativeAnsAG (ansBridgeReSamp pqAuthSigDdhAnsBridge (pqBaseSampFn w hw0)) auSigCapG30k)
      AuSigShortDom R.init (.cons pk .nil) := by
  have hw64 : 64 ≤ w := hs.1.1
  have hw192 : w ≤ 192 := hs.1.2
  have hw0 : 0 < w := by omega
  obtain ⟨hL192, hbFits, hioFits⟩ := checkPostGen_fits_side hs
  have hpk_len : pk.length ≤ 200000 + n / 9 := by
    rw [encode_bytes_len] at hpk
    have hn_eq : authNIO n = max (n + 2 ^ 18) (2 ^ 20) := rfl
    rw [hn_eq] at hpk
    omega
  have hpk_lev : ValLev 0 0 0 (n / 9) (PB 32) (⟨200000, 0, 0, 0, 1⟩ : TyLev (PB 32)) pk := by
    dsimp only [ValLev, BLen.eval]; omega
  let N0 := 2 ^ 50 + 10 * (n / 9)
  have hpk_ln : NatLN N0 (PB 32) pk := trivial
  have hB0 : 9000000000 + 10 * (n / 9) + sumCapsComp (clampIn1 (a1s2KindProgH S b)).init ≤ N0 := by
    have hsI := (sumCaps_init_finish_le S b hs.2.2.1).1
    change 9000000000 + 10 * (n / 9) + sumCapsComp (clampIn1 (a1s2KindProgH S b)).init ≤
      2 ^ 50 + 10 * (n / 9)
    omega
  have hdI : compDelta (clampIn1 (a1s2KindProgH S b)).init ≤ 100 :=
    Nat.le_of_ble_eq_true (by kernel_rfl)
  have hNF0 : Fits w (N0 + compDelta (clampIn1 (a1s2KindProgH S b)).init + 1) := by
    have hn := (authNIO_lt_two_pow_w hs).1
    refine fits_mono ?_
      (fits_of_linear_ramWidthOK hs (C := 2 ^ 52) (K_q := 0) (K_n := 20)
        (by decide) (by decide) (by decide))
    change (2 ^ 50 + 10 * (n / 9)) + compDelta (clampIn1 (a1s2KindProgH S b)).init + 1 ≤ _
    omega
  have hCert := auSig_cert_init_cap S b
  have hCapOk : envLevCapOk (EnvLevShp.cons (t := PB 32) (⟨200000, 0, 0, 0, 1⟩ : TyLev (PB 32)) .nil) =
      true := by kernel_rfl
  obtain ⟨hPost, hQRaw, hFitsRaw⟩ := CheckPostGen.sound (w := w) (L1 := 0) (L2 := 0) (L3 := 0)
    (L4 := n / 9) (L := n / 9) (spqrSendCap := 932068)
    (by decide) hL192 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) le_rfl (by omega)
    hbFits hioFits false (capG := auAuthSigDdhCapG authAnsCap)
    (fun _ _ => by dsimp [auAuthSigDdhCapG, auPTagCapG, authAnsCap]; omega)
    (fun _ => le_rfl) hCert.1 (.cons pk .nil) N0 hB0 hNF0 hCapOk
    ⟨hpk_lev, trivial⟩ ⟨hpk_ln, trivial⟩ hCert.2
  have hInR : QueriesIn (AuthSigDdhTagInRange tightWidths) (clampIn1 (a1s2KindProgH S b)).init :=
    (redQueriesIn_clampIn1 _ _ (a1s2H_inRange S b)).init
  have hCapInv : ∀ g, auAuthSigDdhCapG authAnsCap (canonAuthSigDdhTag tightWidths g) ≤
      auAuthSigDdhCapG authAnsCap g := by
    intro g; rcases g with (pt | ft) | (m | ⟨⟩) <;> [cases pt <;> exact le_rfl; cases ft <;> exact le_rfl; exact le_rfl; exact le_rfl]
  have hQArgRaw : compQFit (nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG authAnsCap))
      (AuthSigDdhArgLen (1000000 + 2 * (n / 9))) (clampIn1 (a1s2KindProgH S b)).init (.cons pk .nil) :=
    compQFit_mono_q _ (fun _ _ h => h.1) _ _ hQRaw
  have hNoQInit : (canonAuTSigR S b w hw0).init.queries (fun _ => 1) (fun _ => 0) = 0 := by
    have h0 : noQB (canonAuTSigR S b w hw0).init = true := by
      dsimp only [canonAuTSigR, reSampR, canonAuTruncR, mapQueryRed, canonAuTruncC]
      rw [noQB_reSampC, mapQueryComp_eq_self_of_noQB _ _ (by kernel_rfl)]
      kernel_rfl
    have hrec : ∀ {Γ' t'} (cm : Comp pqAtomicOps (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0)) Γ' t'),
        noQB cm = true → cm.queries (fun _ => 1) (fun _ => 0) = 0 := by
      intro Γ' t' cm
      induction cm with
      | ret _ | sample _ _ => intro _; rfl
      | query _ _ => intro h; cases h
      | bind c k ih1 ih2 | ite _ c k ih1 ih2 | caseOpt _ c k ih1 ih2 | caseSum _ c k ih1 ih2 =>
          intro h; simp only [noQB, Bool.and_eq_true] at h
          simp [Comp.queries, ih1 h.1, ih2 h.2]
      | iter _ _ bd ih | findM _ _ bd ih | anyM _ _ bd ih | mapM _ _ bd ih
      | consumeFirstM _ _ bd _ ih | foldM _ _ _ bd ih =>
          intro h; simp only [noQB] at h; simp [Comp.queries, ih h]
    exact hrec _ h0
  refine ⟨?_, ?_, ?_, ?_,
    compQFit_of_queries_zero _ _ (canonAuTSigR S b w hw0).init (.cons pk .nil) hNoQInit⟩
  · intro v hv
    have f_sub : ∀ sm x, support (pqBaseSampFn w hw0 sm x) ⊆
        support (pqAuthSigAndDdhIface.smp.samp sm x) := by
      intro sm x; rw [support_eq_of_evalDistEq (pqBaseSampFn_deq w hw0 sm x)]
    have hv0 := gsupp_canonAuTruncReSamp_subset (pqBaseSampFn w hw0) f_sub tightWidths
      (auAuthSigDdhCapG authAnsCap) hCapInv (clampIn1 (a1s2KindProgH S b)).init hInR (.cons pk .nil) hv
    obtain ⟨hvLev, hvLN⟩ := hPost v hv0
    refine ⟨Nat.zero_le _, hvLev.2, NatLN.mono ?_ _ hvLN.2⟩
    change (2 ^ 50 + 10 * (n / 9)) + compDelta (clampIn1 (a1s2KindProgH S b)).init ≤
      2 ^ 51 + 10 * (n / 9) + 300000 * b.q_total + 200000 * 0
    omega
  · have hQTruncInit := (AuthGdhDynXArms.checkPostGen_truncArgLen (L1 := 0) (L2 := 0) (L3 := 0)
      (L4 := n / 9) (L := n / 9) (spqrSendCap := 932068)
      (by decide) hL192 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) le_rfl (by omega)
      false (capG := auAuthSigDdhCapG authAnsCap)
      (fun _ _ => by dsimp [auAuthSigDdhCapG, auPTagCapG, authAnsCap]; omega)
      (fun _ => le_rfl) hCert.1 (.cons pk .nil) hCapOk ⟨hpk_lev, trivial⟩).2
    exact compFitsW_canonAuTruncReSamp_auth hw64 hw192 (by omega) (auAuthSigDdhCapG authAnsCap)
      hCapInv (fun _ => le_rfl) (widenRoom_truncArgLen_authSigSide hs)
      (clampIn1 (a1s2KindProgH S b)).init hInR (.cons pk .nil) hQTruncInit hFitsRaw
  · exact compQFit_canonAuTruncReSamp_auth hw0 (auAuthSigDdhCapG authAnsCap) hCapInv
      (AuthSigDdhArgLen (1000000 + 2 * (n / 9)))
      (fun g hg e ρ' hqg => qfit_leaf_argLen _ _ g hg e ρ' hqg)
      (clampIn1 (a1s2KindProgH S b)).init hInR (.cons pk .nil) hQArgRaw
  · intro _
    exact compQFit_of_queries_zero _ _ (canonAuTSigR S b w hw0).init (.cons pk .nil) hNoQInit

private theorem natLN_qenc_of_setupFits32 {S : Setup} (hS : SetupFits32 S) {N : ℕ}
    (hN : 2 ^ 32 ≤ N) (q : AuthQuery S) :
    NatLN N authQT ((authCodec S).qenc q) := by
  obtain ⟨hId, hRecv, hOpk, hNoOpk, hSOpk, hSNoOpk⟩ := hS
  cases q with
  | initPrin u => exact le_trans (le_of_lt u.isLt) (le_trans hId hN)
  | corruptIK u => exact le_trans (le_of_lt u.isLt) (le_trans hId hN)
  | genSPK u j =>
      exact ⟨le_trans (le_of_lt u.isLt) (le_trans hId hN),
        le_trans (le_of_lt j.isLt) (le_trans hRecv hN)⟩
  | genOPK u j o =>
      exact ⟨le_trans (le_of_lt u.isLt) (le_trans hId hN),
        le_trans (le_of_lt j.isLt) (le_trans hRecv hN),
        le_trans (le_of_lt o.isLt) (le_trans hOpk hN)⟩
  | sendOPK u i b m0 m1 =>
      exact ⟨le_trans (le_of_lt u.isLt) (le_trans hId hN),
        le_trans (le_of_lt i.isLt) (le_trans hSOpk hN),
        natLN_of_noNatList N _ _ (by kernel_rfl), trivial, trivial⟩
  | sendNoOPK u i b m0 m1 =>
      exact ⟨le_trans (le_of_lt u.isLt) (le_trans hId hN),
        le_trans (le_of_lt i.isLt) (le_trans hSNoOpk hN),
        natLN_of_noNatList N _ _ (by kernel_rfl), trivial, trivial⟩
  | recvOPK k j o msg =>
      exact ⟨le_trans (le_of_lt k.isLt) (le_trans hId hN),
        le_trans (le_of_lt j.isLt) (le_trans hRecv hN),
        le_trans (le_of_lt o.isLt) (le_trans hOpk hN),
        natLN_of_noNatList N _ _ (by kernel_rfl)⟩
  | recvNoOPK k j l msg =>
      exact ⟨le_trans (le_of_lt k.isLt) (le_trans hId hN),
        le_trans (le_of_lt j.isLt) (le_trans hRecv hN),
        le_trans (le_of_lt l.isLt) (le_trans hNoOpk hN),
        natLN_of_noNatList N _ _ (by kernel_rfl)⟩
  | roQuery _ => trivial
  | roRootQuery _ _ => exact ⟨trivial, trivial⟩
  | revealDhSecrets => trivial
  | registerKey _ => trivial

private theorem dispatchAuthQ_ro_abstract {S : Setup} {out : Ty pqAtomicSig}
    (a1 a2 : Comp pqAtomicOps pqAuthSigAndDdhIface [.nat, a1s2ShadowStTy, authQT] out)
    (a3 : Comp pqAtomicOps pqAuthSigAndDdhIface [.prod .nat .nat, a1s2ShadowStTy, authQT] out)
    (a4 : Comp pqAtomicOps pqAuthSigAndDdhIface [.prod .nat (.prod .nat .nat), a1s2ShadowStTy, authQT] out)
    (a5 a6 : Comp pqAtomicOps pqAuthSigAndDdhIface
      [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authSendQAtomicTy,
        a1s2ShadowStTy, authQT] out)
    (a7 a8 : Comp pqAtomicOps pqAuthSigAndDdhIface
      [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authRecvQAtomicTy,
        a1s2ShadowStTy, authQT] out)
    (a9 : Comp pqAtomicOps pqAuthSigAndDdhIface [PB 192, a1s2ShadowStTy, authQT] out)
    (a10 : Comp pqAtomicOps pqAuthSigAndDdhIface [.prod (PB 32) (PB 32), a1s2ShadowStTy, authQT] out)
    (a11 : Comp pqAtomicOps pqAuthSigAndDdhIface [.unit, a1s2ShadowStTy, authQT] out)
    (a12 : Comp pqAtomicOps pqAuthSigAndDdhIface [PB 32, a1s2ShadowStTy, authQT] out) :
    let d := dispatchAuthQ .v1 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
    (∀ s sec,
      wireEval d (.cons s (.cons ((authCodec S).qenc (.roQuery sec)) .nil)) =
        wireEval a9 (.cons sec (.cons s (.cons ((authCodec S).qenc (.roQuery sec)) .nil)))) ∧
    (∀ s rk dh,
      wireEval d (.cons s (.cons ((authCodec S).qenc (.roRootQuery rk dh)) .nil)) =
        wireEval a10 (.cons (rk, dh) (.cons s (.cons ((authCodec S).qenc (.roRootQuery rk dh)) .nil)))) ∧
    sumCapsComp a9 ≤ sumCapsComp d ∧
    compDelta a9 ≤ compDelta d ∧
    sumCapsComp a10 ≤ sumCapsComp d ∧
    compDelta a10 ≤ compDelta d := by
  have hren3 : ∀ {α : Ty pqAtomicSig} {Δ : List (Ty pqAtomicSig)}
      (arm : Comp pqAtomicOps pqAuthSigAndDdhIface [α, a1s2ShadowStTy, authQT] out)
      (ξ : ∀ {t}, Var [α, a1s2ShadowStTy, authQT] t → Var Δ t)
      (x : α.denote) (s : a1s2ShadowStTy.denote) (q0 : authQT.denote) (ρ' : Env Δ)
      (h0 : ρ'.get (ξ .zero) = x)
      (h1 : ρ'.get (ξ (.succ .zero)) = s)
      (h2 : ρ'.get (ξ (.succ (.succ .zero))) = q0),
      wireEval (compRename ξ arm) ρ' = wireEval arm (.cons x (.cons s (.cons q0 .nil))) := by
    intro α Δ arm ξ x s q0 ρ' h0 h1 h2
    refine Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore.wireEval_compRename
      arm ξ (.cons x (.cons s (.cons q0 .nil))) ρ' ?_
    intro _ v; cases v with
    | zero => exact h0
    | succ v => cases v with | zero => exact h1 | succ v => cases v with | zero => exact h2 | succ v => nomatch v
  have evS : ∀ {Δ} {t0 : Ty pqAtomicSig} (v : Var Δ t0),
      sumCapsExpr (Γ := Δ) (.var v) = 0 := fun _ => rfl
  have evD : ∀ {Δ} {t0 : Ty pqAtomicSig} (v : Var Δ t0),
      exprDelta (Γ := Δ) (.var v) = 0 := fun _ => rfl
  refine ⟨fun s sec => ?_, fun s rk dh => ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [dispatchAuthQ, authCodec, _root_.SignalPqxdh.Costed.authQenc, wireEval,
      Expr.v0, Expr.v1, Expr.eval, Env.get]
    exact hren3 a9 _ sec s _ _ rfl rfl rfl
  · dsimp only [dispatchAuthQ, authCodec, _root_.SignalPqxdh.Costed.authQenc, wireEval,
      Expr.v0, Expr.v1, Expr.eval, Env.get]
    exact hren3 a10 _ (rk, dh) s _ _ rfl rfl rfl
  · dsimp only [dispatchAuthQ, sumCapsComp]
    simp only [sumCapsComp_rename_eq, Expr.v0, Expr.v1, evS, Nat.zero_add]; omega
  · dsimp only [dispatchAuthQ, compDelta]
    simp only [compDelta_rename_eq, Expr.v0, Expr.v1, evD, Nat.zero_add]; omega
  · dsimp only [dispatchAuthQ, sumCapsComp]
    simp only [sumCapsComp_rename_eq, Expr.v0, Expr.v1, evS, Nat.zero_add]; omega
  · dsimp only [dispatchAuthQ, compDelta]
    simp only [compDelta_rename_eq, Expr.v0, Expr.v1, evD, Nat.zero_add]; omega

/-- **Unconditional `handle` reachability step, response bit-length (`online` & `offline`!),
`compFitsW`, & `compQFit` under `AuthSigSideNoWireMax`!** -/
theorem auSigReach2_step {S : Setup} {b : QueryBudget} {w n k : ℕ}
    (hs : AuthSigSideNoWireMax S b w n) (hk : k < b.q_total)
    (s : a1s2ShadowStTy.denote) (hR : AuSigReach2 b n k s)
    (q : AuthQuery S) (hq : ((authGame S).encQ q).length ≤ n) :
    let hw0 : 0 < w := by have := hs.1.1; omega
    let R := canonAuTSigR S b w hw0
    let ρ : Env [R.σ, (authCodec S).Q] := .cons s (.cons ((authCodec S).qenc q) .nil)
    (∀ v ∈ gsupp (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0)) (auTSigAns w hw0)
      (wireEval R.handle ρ),
      AuSigReach2 b n (k + 1) v.2 ∧
      NoDhSecretsAuth v.1 ∧
      (BitCodec.encode ((authCodec S).rdec q v.1)).length ≤
        if (authGame S).kind q = 0 then 30000000 else 3000) ∧
    compFitsW (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0)) w sEnc
      (auTSigAns w hw0) R.handle ρ ∧
    compQFit (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
      (auTSigAns w hw0) (AuthSigDdhArgLen (1000000 + 2 * (n / 9))) R.handle ρ ∧
    (n ≤ ramWireMax →
      compQFit (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
        (auTSigAns w hw0) (AuthSigDdhDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) R.handle ρ) ∧
    (n ≤ ramWireMax →
      compQFit (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
        (nativeAnsAG (ansBridgeReSamp pqAuthSigDdhAnsBridge (pqBaseSampFn w hw0)) auSigCapG30k)
        AuSigShortDom R.handle ρ) := by
  have hw64 : 64 ≤ w := hs.1.1
  have hw192 : w ≤ 192 := hs.1.2
  have hw0 : 0 < w := by omega
  obtain ⟨hL192, hbFits, hioFits⟩ := checkPostGen_fits_side hs
  obtain ⟨L1, L2, L3, hsum, hqLev⟩ := valLev_qenc_of_encQ_le S q hq
  have h1 : L1 ≤ n / 9 := by omega
  have h2 : L2 ≤ n / 9 := by omega
  have h3 : L3 ≤ n / 9 := by omega
  let N_k := auSigNatCap b n k
  have hsLev : ValLev L1 L2 L3 (n / 9) a1s2ShadowStTy auSigTightStShp s :=
    valLev_mono_L123 L1 L2 L3 (n / 9) a1s2ShadowStTy auSigTightStShp hR.2.1
  have hqLN : NatLN N_k authQT ((authCodec S).qenc q) :=
    natLN_qenc_of_setupFits32 hs.2.2.1 (by dsimp only [N_k, auSigNatCap]; omega) q
  have hBk : 9000000000 + 10 * (n / 9) + sumCapsComp (a1s2KindHandleH S b) ≤ N_k := by
    have hsH := sumCaps_handle_le S b hs.2.2.1 (b_q_total_le_two_pow_192 hs)
    dsimp only [N_k, auSigNatCap]; omega
  have hdH := compDelta_handle_le S b (b_q_total_le_two_pow_192 hs)
  have hNFk : Fits w (N_k + compDelta (a1s2KindHandleH S b) + 1) := by
    have hn := (authNIO_lt_two_pow_w hs).1
    exact fits_mono (by dsimp only [N_k, auSigNatCap]; omega)
      (fits_of_linear_ramWidthOK hs (C := 2 ^ 53) (K_q := 600000) (K_n := 20)
        (by decide) (by decide) (by decide))
  have hCapOk : envLevCapOk (.cons auSigTightStShp (.cons auSigQShp .nil)) = true := by
    simp [envLevCapOk, auSigTightStShp_capOk.1, auSigTightStShp_capOk.2]
  let ρ : Env [a1s2ShadowStTy, authQT] := .cons s (.cons ((authCodec S).qenc q) .nil)
  have hCertCap := auSig_cert_handle_cap S b
  obtain ⟨hPost, hQRaw, hFitsRaw⟩ := CheckPostGen.sound (w := w) (L1 := L1) (L2 := L2) (L3 := L3)
    (L4 := n / 9) (L := n / 9) (spqrSendCap := 932068)
    (by decide) hL192 h1 h2 h3 le_rfl hsum hbFits hioFits false
    (capG := auAuthSigDdhCapG authAnsCap)
    (fun _ _ => by dsimp [auAuthSigDdhCapG, auPTagCapG, authAnsCap]; omega)
    (fun _ => le_rfl) hCertCap.1 ρ N_k hBk hNFk hCapOk
    ⟨hsLev, hqLev, trivial⟩ ⟨hR.2.2, hqLN, trivial⟩ hCertCap.2
  have hCertShort := auSig_cert_handle_short S b
  obtain ⟨_, hQShortRaw, _⟩ := CheckPostGen.sound (w := w) (L1 := L1) (L2 := L2) (L3 := L3)
    (L4 := n / 9) (L := n / 9) (spqrSendCap := 30000)
    (by decide) hL192 h1 h2 h3 le_rfl hsum hbFits hioFits true
    (capG := auSigCapG30k)
    (fun _ _ => by simp [auSigCapG30k])
    auSigCapG30k_le hCertShort.1 ρ N_k hBk hNFk hCapOk
    ⟨hsLev, hqLev, trivial⟩ ⟨hR.2.2, hqLN, trivial⟩ hCertShort.2
  have hInR : QueriesIn (AuthSigDdhTagInRange tightWidths) (a1s2KindHandleH S b) :=
    (a1s2H_inRange S b).handle
  have hCapInv : ∀ g, auAuthSigDdhCapG authAnsCap (canonAuthSigDdhTag tightWidths g) ≤
      auAuthSigDdhCapG authAnsCap g := by
    intro g; rcases g with (pt | ft) | (m | ⟨⟩) <;> [cases pt <;> exact le_rfl; cases ft <;> exact le_rfl; exact le_rfl; exact le_rfl]
  have hCap30Inv : ∀ g, auSigCapG30k (canonAuthSigDdhTag tightWidths g) ≤ auSigCapG30k g :=
    fun g => le_of_eq (auSigCapG30k_canon_eq tightWidths g)
  have hQArgRaw : compQFit (nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG authAnsCap))
      (AuthSigDdhArgLen (1000000 + 2 * (n / 9))) (a1s2KindHandleH S b) ρ :=
    compQFit_mono_q _ (fun _ _ h => h.1) _ _ hQRaw
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    have f_sub : ∀ sm x, support (pqBaseSampFn w hw0 sm x) ⊆
        support (pqAuthSigAndDdhIface.smp.samp sm x) := by
      intro sm x; rw [support_eq_of_evalDistEq (pqBaseSampFn_deq w hw0 sm x)]
    have hv0 := gsupp_canonAuTruncReSamp_subset (pqBaseSampFn w hw0) f_sub tightWidths
      (auAuthSigDdhCapG authAnsCap) hCapInv (a1s2KindHandleH S b) hInR ρ hv
    obtain ⟨hvLev, hvLN⟩ := hPost v hv0
    have hDh := canonAuTSig_handle_noDhSecrets S b hw0 (auAuthSigDdhCapG authAnsCap) hCapInv
      s ((authCodec S).qenc q) v hv
    refine ⟨⟨by omega, hvLev.2, NatLN.mono (by dsimp only [N_k, auSigNatCap]; omega) _ hvLN.2⟩,
      hDh, ?_⟩
    split_ifs with hk0
    · exact valLev_resp_online_bitlen_le q hDh hvLev.1
    · have hOffLev : ValLev 0 0 0 (n / 9) authRespAtomicTy auSigOffRespShp v.1 := by
        let F := AuthKindFuels.ofBudget S b
        have hHdlEq : a1s2KindHandleH S b = dispatchAuthQ .v1 (a1sArm_initPrin F)
            (a1sArm_corrupt F) (a1sArm_genSPKH F) (a1sArm_genOPK F)
            (a1sArm_sendH S F true) (a1sArm_sendH S F false)
            (a1sArm_recv S F true) (a1sArm_recv S F false)
            (a1sArm_roQuery F) (a1sArm_roRootQueryH F)
            (a1sArm_revealDh F) (a1sArm_registerKey F) := rfl
        have hRoAbs := dispatchAuthQ_ro_abstract (S := S)
          (a1sArm_initPrin F) (a1sArm_corrupt F) (a1sArm_genSPKH F) (a1sArm_genOPK F)
          (a1sArm_sendH S F true) (a1sArm_sendH S F false)
          (a1sArm_recv S F true) (a1sArm_recv S F false)
          (a1sArm_roQuery F) (a1sArm_roRootQueryH F)
          (a1sArm_revealDh F) (a1sArm_registerKey F)
        rw [← hHdlEq] at hRoAbs
        cases q with
        | roQuery sec =>
            have hSubS : sumCapsComp (a1sArm_roQuery F) ≤ sumCapsComp (a1s2KindHandleH S b) :=
              hRoAbs.2.2.1
            have hSubD : compDelta (a1sArm_roQuery F) ≤ compDelta (a1s2KindHandleH S b) :=
              hRoAbs.2.2.2.1
            have hv9 : v ∈ gsupp pqAuthSigAndDdhIface
                (nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG authAnsCap))
                (wireEval (a1sArm_roQuery F)
                  (.cons sec (.cons s (.cons ((authCodec S).qenc (.roQuery sec)) .nil)))) := by
              rw [← hRoAbs.1 s sec]; exact hv0
            have hCapOk9 : envLevCapOk
                (.cons auSigQShp.2.2.2.2.2.2.2.2.1 (.cons auSigTightStShp (.cons auSigQShp .nil))) = true := by
              simp only [envLevCapOk, auSigTightStShp_capOk.1, auSigTightStShp_capOk.2, Bool.and_true]
              decide
            have hsec : ValLev L1 L2 L3 (n / 9) (PB 192) auSigQShp.2.2.2.2.2.2.2.2.1 sec := hqLev
            exact ((CheckPostGen.sound (w := w) (L1 := L1) (L2 := L2) (L3 := L3)
              (L4 := n / 9) (L := n / 9) (spqrSendCap := 932068)
              (by decide) hL192 h1 h2 h3 le_rfl hsum hbFits hioFits false
              (capG := auAuthSigDdhCapG authAnsCap)
              (fun _ _ => by dsimp [auAuthSigDdhCapG, auPTagCapG, authAnsCap]; omega)
              (fun _ => le_rfl) (chk_arm9_off_tight F)
              (.cons sec (.cons s (.cons ((authCodec S).qenc (.roQuery sec)) .nil)))
              N_k (by omega) (fits_mono (by omega) hNFk)
              hCapOk9 ⟨hsec, hsLev, hqLev, trivial⟩ ⟨trivial, hR.2.2, hqLN, trivial⟩
              (by kernel_rfl)).1 v hv9).1.1
        | roRootQuery rk dh =>
            have hSubS : sumCapsComp (a1sArm_roRootQueryH F) ≤ sumCapsComp (a1s2KindHandleH S b) :=
              hRoAbs.2.2.2.2.1
            have hSubD : compDelta (a1sArm_roRootQueryH F) ≤ compDelta (a1s2KindHandleH S b) :=
              hRoAbs.2.2.2.2.2
            have hv10 : v ∈ gsupp pqAuthSigAndDdhIface
                (nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG authAnsCap))
                (wireEval (a1sArm_roRootQueryH F)
                  (.cons (rk, dh) (.cons s (.cons ((authCodec S).qenc (.roRootQuery rk dh)) .nil)))) := by
              rw [← hRoAbs.2.1 s rk dh]; exact hv0
            have hCapOk10 : envLevCapOk
                (.cons auSigQShp.2.2.2.2.2.2.2.2.2.1 (.cons auSigTightStShp (.cons auSigQShp .nil))) = true := by
              simp only [envLevCapOk, auSigTightStShp_capOk.1, auSigTightStShp_capOk.2, Bool.and_true]
              decide
            have hrk : ValLev L1 L2 L3 (n / 9) (.prod (PB 32) (PB 32))
                auSigQShp.2.2.2.2.2.2.2.2.2.1 (rk, dh) := hqLev
            exact ((CheckPostGen.sound (w := w) (L1 := L1) (L2 := L2) (L3 := L3)
              (L4 := n / 9) (L := n / 9) (spqrSendCap := 932068)
              (by decide) hL192 h1 h2 h3 le_rfl hsum hbFits hioFits false
              (capG := auAuthSigDdhCapG authAnsCap)
              (fun _ _ => by dsimp [auAuthSigDdhCapG, auPTagCapG, authAnsCap]; omega)
              (fun _ => le_rfl) (chk_arm10_off_tight F)
              (.cons (rk, dh) (.cons s (.cons ((authCodec S).qenc (.roRootQuery rk dh)) .nil)))
              N_k (by omega) (fits_mono (by omega) hNFk)
              hCapOk10 ⟨hrk, hsLev, hqLev, trivial⟩ ⟨⟨trivial, trivial⟩, hR.2.2, hqLN, trivial⟩
              (by kernel_rfl)).1 v hv10).1.1
        | _ => exact absurd rfl hk0
      exact valLev_resp_offline_bitlen_le q hDh hOffLev
  · have hQTruncStep := (AuthGdhDynXArms.checkPostGen_truncArgLen (L1 := L1) (L2 := L2) (L3 := L3)
      (L4 := n / 9) (L := n / 9) (spqrSendCap := 932068)
      (by decide) hL192 h1 h2 h3 le_rfl hsum
      false (capG := auAuthSigDdhCapG authAnsCap)
      (fun _ _ => by dsimp [auAuthSigDdhCapG, auPTagCapG, authAnsCap]; omega)
      (fun _ => le_rfl) hCertCap.1 ρ hCapOk ⟨hsLev, hqLev, trivial⟩).2
    exact compFitsW_canonAuTruncReSamp_auth hw64 hw192 (by omega) (auAuthSigDdhCapG authAnsCap)
      hCapInv (fun _ => le_rfl) (widenRoom_truncArgLen_authSigSide hs)
      (a1s2KindHandleH S b) hInR ρ hQTruncStep hFitsRaw
  · exact compQFit_canonAuTruncReSamp_auth hw0 (auAuthSigDdhCapG authAnsCap) hCapInv
      (AuthSigDdhArgLen (1000000 + 2 * (n / 9)))
      (fun g hg e ρ' hqg => qfit_leaf_argLen _ _ g hg e ρ' hqg)
      (a1s2KindHandleH S b) hInR ρ hQArgRaw
  · intro hnMax
    have hL17 : n / 9 ≤ 2 ^ 17 := by unfold ramWireMax at hnMax; omega
    have hDomRaw := compQFit_mono_q _ (fun _ _ h => h.2.2.1 hL17) _ _ hQRaw
    exact compQFit_canonAuTruncReSamp_auth hw0 (auAuthSigDdhCapG authAnsCap) hCapInv
      (AuthSigDdhDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
      (fun g hg e ρ' hqg => qfit_leaf_domShort _ _ _ _ g hg e ρ' hqg)
      (a1s2KindHandleH S b) hInR ρ hDomRaw
  · intro hnMax
    have hL17 : n / 9 ≤ 2 ^ 17 := by unfold ramWireMax at hnMax; omega
    have hShortRaw := compQFit_mono_q _ (fun _ _ h => h.2.2.2 rfl hL17) _ _ hQShortRaw
    exact compQFit_canonAuTruncReSamp_auth hw0 auSigCapG30k hCap30Inv
      AuSigShortDom
      (fun g hg e ρ' hqg => qfit_leaf_auSigShortDom _ g hg e ρ' hqg)
      (a1s2KindHandleH S b) hInR ρ hShortRaw

/-- **Unconditional `finish` output `auSigFinShp`, `compFitsW`, & `compQFit` under `AuthSigSideNoWireMax`!** -/
theorem auSigReach2_finish {S : Setup} {b : QueryBudget} {w n k : ℕ}
    (hs : AuthSigSideNoWireMax S b w n)
    (s : a1s2ShadowStTy.denote) (hR : AuSigReach2 b n k s) (bv : Bool) :
    let hw0 : 0 < w := by have := hs.1.1; omega
    let R := canonAuTSigR S b w hw0
    let ρ : Env [R.σ, .bool] := .cons s (.cons bv .nil)
    (∀ o ∈ gsupp (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0)) (auTSigAns w hw0)
      (wireEval R.finish ρ),
      ValLev 0 0 0 (n / 9) (.prod (PB 1569) (PB 64)) auSigFinShp o) ∧
    compFitsW (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0)) w sEnc
      (auTSigAns w hw0) R.finish ρ ∧
    compQFit (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
      (auTSigAns w hw0) (AuthSigDdhArgLen (1000000 + 2 * (n / 9))) R.finish ρ ∧
    compQFit (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
      (auTSigAns w hw0) (AuthSigDdhDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) R.finish ρ ∧
    compQFit (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
      (nativeAnsAG (ansBridgeReSamp pqAuthSigDdhAnsBridge (pqBaseSampFn w hw0)) auSigCapG30k)
      AuSigShortDom R.finish ρ := by
  have hw64 : 64 ≤ w := hs.1.1
  have hw192 : w ≤ 192 := hs.1.2
  have hw0 : 0 < w := by omega
  obtain ⟨hL192, hbFits, hioFits⟩ := checkPostGen_fits_side hs
  let N_k := auSigNatCap b n k
  have hk_le := hR.1
  have hBF : 9000000000 + 10 * (n / 9) + sumCapsComp (clampIn1 (a1s2KindProgH S b)).finish ≤ N_k := by
    have hsF := (sumCaps_init_finish_le S b hs.2.2.1).2
    change 9000000000 + 10 * (n / 9) + sumCapsComp (clampIn1 (a1s2KindProgH S b)).finish ≤
      2 ^ 51 + 10 * (n / 9) + 300000 * b.q_total + 200000 * k
    omega
  have hdF : compDelta (clampIn1 (a1s2KindProgH S b)).finish = 0 := rfl
  have hNFF : Fits w (N_k + compDelta (clampIn1 (a1s2KindProgH S b)).finish + 1) := by
    have hn := (authNIO_lt_two_pow_w hs).1
    refine fits_mono ?_
      (fits_of_linear_ramWidthOK hs (C := 2 ^ 53) (K_q := 600000) (K_n := 20)
        (by decide) (by decide) (by decide))
    change (2 ^ 51 + 10 * (n / 9) + 300000 * b.q_total + 200000 * k) +
      compDelta (clampIn1 (a1s2KindProgH S b)).finish + 1 ≤ _
    omega
  have hCert := auSig_cert_finish_cap S b
  have hCapOk : envLevCapOk (.cons auSigTightStShp (EnvLevShp.cons (t := .bool) () .nil)) = true := by
    simp only [envLevCapOk, auSigTightStShp_capOk.1, Bool.true_and]
    decide
  obtain ⟨hPost, hQRaw, hFitsRaw⟩ := CheckPostGen.sound (w := w) (L1 := 0) (L2 := 0) (L3 := 0)
    (L4 := n / 9) (L := n / 9) (spqrSendCap := 932068)
    (by decide) hL192 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) le_rfl (by omega)
    hbFits hioFits false (capG := auAuthSigDdhCapG authAnsCap)
    (fun _ _ => by dsimp [auAuthSigDdhCapG, auPTagCapG, authAnsCap]; omega)
    (fun _ => le_rfl) hCert.1 (.cons s (.cons bv .nil)) N_k hBF hNFF hCapOk
    ⟨hR.2.1, trivial, trivial⟩ ⟨hR.2.2, trivial, trivial⟩ hCert.2
  have hInR : QueriesIn (AuthSigDdhTagInRange tightWidths) (clampIn1 (a1s2KindProgH S b)).finish :=
    (redQueriesIn_clampIn1 _ _ (a1s2H_inRange S b)).finish
  have hCapInv : ∀ g, auAuthSigDdhCapG authAnsCap (canonAuthSigDdhTag tightWidths g) ≤
      auAuthSigDdhCapG authAnsCap g := by
    intro g; rcases g with (pt | ft) | (m | ⟨⟩) <;> [cases pt <;> exact le_rfl; cases ft <;> exact le_rfl; exact le_rfl; exact le_rfl]
  have hNoQFin : (canonAuTSigR S b w hw0).finish.queries (fun _ => 1) (fun _ => 0) = 0 := by
    have h0 : noQB (canonAuTSigR S b w hw0).finish = true := by
      dsimp only [canonAuTSigR, reSampR, canonAuTruncR, mapQueryRed, canonAuTruncC]
      rw [noQB_reSampC, mapQueryComp_eq_self_of_noQB _ _ (by kernel_rfl)]
      kernel_rfl
    have hrec : ∀ {Γ' t'} (cm : Comp pqAtomicOps (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0)) Γ' t'),
        noQB cm = true → cm.queries (fun _ => 1) (fun _ => 0) = 0 := by
      intro Γ' t' cm
      induction cm with
      | ret _ | sample _ _ => intro _; rfl
      | query _ _ => intro h; cases h
      | bind c k ih1 ih2 | ite _ c k ih1 ih2 | caseOpt _ c k ih1 ih2 | caseSum _ c k ih1 ih2 =>
          intro h; simp only [noQB, Bool.and_eq_true] at h
          simp [Comp.queries, ih1 h.1, ih2 h.2]
      | iter _ _ bd ih | findM _ _ bd ih | anyM _ _ bd ih | mapM _ _ bd ih
      | consumeFirstM _ _ bd _ ih | foldM _ _ _ bd ih =>
          intro h; simp only [noQB] at h; simp [Comp.queries, ih h]
    exact hrec _ h0
  refine ⟨?_, ?_,
    compQFit_of_queries_zero _ _ (canonAuTSigR S b w hw0).finish (.cons s (.cons bv .nil)) hNoQFin,
    compQFit_of_queries_zero _ _ (canonAuTSigR S b w hw0).finish (.cons s (.cons bv .nil)) hNoQFin,
    compQFit_of_queries_zero _ _ (canonAuTSigR S b w hw0).finish (.cons s (.cons bv .nil)) hNoQFin⟩
  · intro o ho
    have f_sub : ∀ sm x, support (pqBaseSampFn w hw0 sm x) ⊆
        support (pqAuthSigAndDdhIface.smp.samp sm x) := by
      intro sm x; rw [support_eq_of_evalDistEq (pqBaseSampFn_deq w hw0 sm x)]
    have ho0 := gsupp_canonAuTruncReSamp_subset (pqBaseSampFn w hw0) f_sub tightWidths
      (auAuthSigDdhCapG authAnsCap) hCapInv (clampIn1 (a1s2KindProgH S b)).finish hInR
      (.cons s (.cons bv .nil)) ho
    exact (hPost o ho0).1
  · have hQTruncFin := (AuthGdhDynXArms.checkPostGen_truncArgLen (L1 := 0) (L2 := 0) (L3 := 0)
      (L4 := n / 9) (L := n / 9) (spqrSendCap := 932068)
      (by decide) hL192 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) le_rfl (by omega)
      false (capG := auAuthSigDdhCapG authAnsCap)
      (fun _ _ => by dsimp [auAuthSigDdhCapG, auPTagCapG, authAnsCap]; omega)
      (fun _ => le_rfl) hCert.1 (.cons s (.cons bv .nil)) hCapOk ⟨hR.2.1, trivial, trivial⟩).2
    exact compFitsW_canonAuTruncReSamp_auth hw64 hw192 (by omega) (auAuthSigDdhCapG authAnsCap)
      hCapInv (fun _ => le_rfl) (widenRoom_truncArgLen_authSigSide hs)
      (clampIn1 (a1s2KindProgH S b)).finish hInR (.cons s (.cons bv .nil)) hQTruncFin hFitsRaw

/-! ## §3. Unconditional `CanonDom1`, Conjoined-Guard `AuSigShortDom` Bridge, & Challenger `queryCaps` -/

private theorem enc_nat_14_18_le_local :
    (BitCodec.encode (14 : Nat)).length ≤ 12 ∧
    (BitCodec.encode (15 : Nat)).length ≤ 12 ∧
    (BitCodec.encode (17 : Nat)).length ≤ 12 ∧
    (BitCodec.encode (18 : Nat)).length ≤ 12 := by
  have hle : ∀ m : Nat, m < 2 ^ 5 - 1 → (BitCodec.encode m).length ≤ 12 := fun m hm => by
    have h1 := encode_nat_len_le m
    have h2 : Nat.log 2 (m + 1) < 5 := Nat.log_lt_of_lt_pow (by positivity) (by omega)
    omega
  exact ⟨hle 14 (by decide), hle 15 (by decide), hle 17 (by decide), hle 18 (by decide)⟩

/-- On `AuSigShortDom`, `pqChalAnsBudget` fits inside `auSigCapG30k` (`270,000` on `spqrInitSend`,
`authAnsCap = 8,388,608` on `spqrInitRecv` / `aeadEnc` / `aeadDec`)! -/
theorem auSigShortDom_budget_le (g : pqAuthSigAndDdhIface.Tag)
    (x : (pqAuthSigAndDdhIface.dom g).denote) (hx : AuSigShortDom g x) :
    (match g with
      | .inl (.inr (.spqrInitSend p c)) =>
          pqChalAnsBudget (pqAuthSigDdhAnsBridge.toQ (.inl (.inr (.spqrInitSend p c))) x) ≤ 270000
      | .inl t => isVarAuthPTag t = true →
          pqChalAnsBudget (pqAuthSigDdhAnsBridge.toQ (.inl t) x) ≤ authAnsCap
      | .inr _ => True) := by
  obtain ⟨h14, h15, h17, h18⟩ := enc_nat_14_18_le_local
  have hcap : authAnsCap = 8388608 := by unfold authAnsCap; decide
  rcases g with (pt | ft) | _
  · intro hVar; cases pt <;> cases hVar
  · cases ft with
    | spqrInitSend p c =>
        rcases x with ⟨k, r⟩
        dsimp only [AuSigShortDom] at hx
        obtain ⟨hk, hr⟩ := hx
        change 2 * (BitCodec.encode (14 : Nat) ++ BitCodec.encode k ++ BitCodec.encode r).length +
          2 ^ 18 ≤ 270000
        simp only [List.length_append]
        rw [encode_bytes_len k, encode_bytes_len r]
        omega
    | spqrInitRecv p c =>
        intro _
        rcases x with ⟨k, m⟩
        dsimp only [AuSigShortDom] at hx
        obtain ⟨hk, hm⟩ := hx
        change 2 * (BitCodec.encode (15 : Nat) ++ BitCodec.encode k ++ BitCodec.encode m).length +
          2 ^ 18 ≤ authAnsCap
        simp only [List.length_append, hcap]
        rw [encode_bytes_len k, encode_bytes_len m]
        omega
    | aeadEnc a m c =>
        intro _
        rcases x with ⟨⟨ck, mk, iv⟩, ad, pt⟩
        dsimp only [AuSigShortDom] at hx
        obtain ⟨⟨hck, hmk, hiv⟩, had, hpt⟩ := hx
        change 2 * (BitCodec.encode (17 : Nat) ++
          (BitCodec.encode ck ++ BitCodec.encode mk ++ BitCodec.encode iv) ++
          BitCodec.encode ad ++ BitCodec.encode pt).length + 2 ^ 18 ≤ authAnsCap
        simp only [List.length_append, hcap]
        rw [encode_bytes_len ck, encode_bytes_len mk, encode_bytes_len iv,
          encode_bytes_len ad, encode_bytes_len pt]
        omega
    | aeadDec a c m =>
        intro _
        rcases x with ⟨⟨ck, mk, iv⟩, ad, ct⟩
        dsimp only [AuSigShortDom] at hx
        obtain ⟨⟨hck, hmk, hiv⟩, had, hct⟩ := hx
        change 2 * (BitCodec.encode (18 : Nat) ++
          (BitCodec.encode ck ++ BitCodec.encode mk ++ BitCodec.encode iv) ++
          BitCodec.encode ad ++ BitCodec.encode ct).length + 2 ^ 18 ≤ authAnsCap
        simp only [List.length_append, hcap]
        rw [encode_bytes_len ck, encode_bytes_len mk, encode_bytes_len iv,
          encode_bytes_len ad, encode_bytes_len ct]
        omega
    | _ => intro hVar; cases hVar
  · trivial

set_option linter.style.haveILetI false in
/-- **`ShortAnsAt pqChalAnsBudget → nativeAnsAG ... auSigCapG30k`** (and hence `auTSigAns w hw0`)
on `AuSigShortDom`! -/
theorem auSig_shortAnsAt_to_capG30k (w : ℕ) (hw0 : 0 < w) :
    letI := (kiSdWS w hw0).domCodec
    letI := (kiSdWS w hw0).pairCodec
    ∀ g x y, AuSigShortDom g x →
      ShortAnsAt (wireSpec (kiSdJ w hw0)) (pqChalAnsBudget ∘ (kiSdWS w hw0).wireIso.toQ) ⟨g, x⟩ y →
      nativeAnsAG (ansBridgeReSamp pqAuthSigDdhAnsBridge (pqBaseSampFn w hw0)) auSigCapG30k g x y :=
  letI := (kiSdWS w hw0).domCodec
  letI := (kiSdWS w hw0).pairCodec
  fun g x y hDom hShort => by
    have hFwd : ShortAnsAt (primSpec + sigAndDdhSpec) pqChalAnsBudget
        (pqAuthSigDdhAnsBridge.toQ g x) (pqAuthSigDdhAnsBridge.ansFwd g x y) := by
      rcases g with _ | (_ | ⟨⟩) <;> exact hShort
    have hBud := auSigShortDom_budget_le g x hDom
    rcases g with (pt | ft) | (m | ⟨⟩)
    · exact auAuthSigDdhCapG_of_shortAnsAt (Sum.inl (Sum.inl pt)) x y hFwd hBud
    · cases ft with
      | spqrInitSend p c =>
          have hlen := layEnc_le_of_shortAnsAt pqAuthSigDdhAnsBridge hFwd
          exact hlen.trans hBud
      | _ =>
          exact auAuthSigDdhCapG_of_shortAnsAt (Sum.inl (Sum.inr _)) x y hFwd hBud
    · exact @auAuthSigDdhCapG_of_shortAnsAt authAnsCap (Sum.inr (Sum.inl m)) x y hFwd Bool.noConfusion
    · exact @auAuthSigDdhCapG_of_shortAnsAt authAnsCap (Sum.inr (Sum.inr ())) x y hFwd Bool.noConfusion

set_option linter.style.haveILetI false in
theorem auSig_shortAnsAt_to_auTSigAns (w : ℕ) (hw0 : 0 < w) :
    letI := (kiSdWS w hw0).domCodec
    letI := (kiSdWS w hw0).pairCodec
    ∀ g x y, AuSigShortDom g x →
      ShortAnsAt (wireSpec (kiSdJ w hw0)) (pqChalAnsBudget ∘ (kiSdWS w hw0).wireIso.toQ) ⟨g, x⟩ y →
      auTSigAns w hw0 g x y :=
  letI := (kiSdWS w hw0).domCodec
  letI := (kiSdWS w hw0).pairCodec
  fun g x y hDom hShort =>
    le_trans (auSig_shortAnsAt_to_capG30k w hw0 g x y hDom hShort) (auSigCapG30k_le g)

private theorem guardRun_inl {S₀ : Sig} {ι₀ : Type} {T₀ : OracleSpec ι₀}
    {I₁ : Iface S₀ T₀} (B : AnsPred I₁) {α : Type} (u : unifSpec.Domain)
    (mx : (unifSpec + wireSpec I₁).Range (.inl u) → OracleComp (unifSpec + wireSpec I₁) (Option α)) :
    guardRun I₁ B (liftM ((unifSpec + wireSpec I₁).query (.inl u)) >>= mx) =
      liftM ((unifSpec + wireSpec I₁).query (.inl u)) >>= fun v => guardRun I₁ B (mx v) := by
  unfold guardRun
  rw [run_simulateQ_ansGuard_inl, bind_assoc]

open Classical in
private theorem guardRun_inr {S₀ : Sig} {ι₀ : Type} {T₀ : OracleSpec ι₀}
    {I₁ : Iface S₀ T₀} (B : AnsPred I₁) {α : Type} (g : I₁.Tag)
    (x : (I₁.dom g).denote)
    (mx : (unifSpec + wireSpec I₁).Range (.inr ⟨g, x⟩) →
      OracleComp (unifSpec + wireSpec I₁) (Option α)) :
    guardRun I₁ B (liftM ((unifSpec + wireSpec I₁).query (.inr ⟨g, x⟩)) >>= mx) =
      liftM ((unifSpec + wireSpec I₁).query (.inr ⟨g, x⟩)) >>= fun y =>
        if B g x y then guardRun I₁ B (mx y) else pure none := by
  unfold guardRun
  rw [run_simulateQ_ansGuard_inr, bind_assoc]
  refine bind_congr fun y => ?_
  by_cases hy : B g x y <;> simp [hy]

open Classical in
private theorem gsupp_mono_ans {S₀ : Sig} {ι₀ : Type} {T₀ : OracleSpec ι₀} {J : Iface S₀ T₀}
    {A₁ A₂ : AnsPred J} (hA : ∀ g x y, A₁ g x y → A₂ g x y) {α : Type}
    (oa : OracleComp (unifSpec + wireSpec J) α) :
    gsupp J A₁ oa ⊆ gsupp J A₂ oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ hz; exact hz
  | query_bind q mx ih =>
    intro z hz
    rcases q with u | ⟨g, x⟩
    · simp only [gsupp, Set.mem_ofPred_eq, run_simulateQ_ansGuard_inl,
        support_bind, Set.mem_iUnion] at hz ⊢
      obtain ⟨v, hv, hmx⟩ := hz
      exact ⟨v, hv, ih v hmx⟩
    · simp only [gsupp, Set.mem_ofPred_eq, run_simulateQ_ansGuard_inr,
        support_bind, Set.mem_iUnion] at hz ⊢
      obtain ⟨y, hy, hmx⟩ := hz
      refine ⟨y, hy, ?_⟩
      by_cases h1 : A₁ g x y
      · rw [ite_eq_left h1] at hmx
        rw [ite_eq_left (hA g x y h1)]
        exact ih y hmx
      · rw [ite_eq_right h1] at hmx
        simp at hmx

private theorem isQueryBoundP_query_zero {ι : Type} (spec : OracleSpec ι)
    (P : ι → Prop) [DecidablePred P] (q : ι) (hq : ¬ P q) :
    IsQueryBoundP (query (spec := spec) q : OracleComp spec (spec.Range q)) P 0 := by
  change IsQueryBoundP ((liftM (spec.query q) : OracleComp spec (spec.Range q)) >>= pure) P 0
  rw [isQueryBoundP_query_bind_iff]
  exact ⟨Or.inl hq, fun _ => by simp⟩

private theorem isQueryBoundP_query_one {ι : Type} (spec : OracleSpec ι)
    (P : ι → Prop) [DecidablePred P] (q : ι) :
    IsQueryBoundP (query (spec := spec) q : OracleComp spec (spec.Range q)) P 1 := by
  change IsQueryBoundP ((liftM (spec.query q) : OracleComp spec (spec.Range q)) >>= pure) P 1
  rw [isQueryBoundP_query_bind_iff]
  exact ⟨Or.inr Nat.zero_lt_one, fun _ => by simp⟩

private theorem restrictAnsAt_eq_restrictAssoc_comp {ιX : Type} {X : OracleSpec ιX}
    [BitCodec X.Domain] [BitCodec (Σ q : X.Domain, X.Range q)] :
    restrictAnsAt (spec := primSpec + X) pqChalAnsBudget =
      restrictAssoc ∘ₛ (unifAssocBridge primSpec X).toQueryImpl := by
  funext q
  rcases q with u | (pq | xq)
  · change _ = simulateQ restrictAssoc
      (liftM ((PrimBaseSpec + X).query (.inl (.inl u))) :
        OracleComp (PrimBaseSpec + X) (unifSpec.Range u))
    rw [simulateQ_spec_query]
    rfl
  · change _ = simulateQ restrictAssoc
      (liftM ((PrimBaseSpec + X).query (.inl (.inr pq))) :
        OracleComp (PrimBaseSpec + X) (primSpec.Range pq))
    rw [simulateQ_spec_query]
    rfl
  · change _ = simulateQ restrictAssoc
      (liftM ((PrimBaseSpec + X).query (.inr xq)) :
        OracleComp (PrimBaseSpec + X) (X.Range xq))
    rw [simulateQ_spec_query]
    rfl

private theorem isQueryBoundP_simulateQ_restrictAssoc {ιX : Type} {X : OracleSpec ιX}
    [BitCodec X.Domain] [BitCodec (Σ q : X.Domain, X.Range q)]
    (p : (primSpec + X).Domain → Bool) {α : Type}
    (Z : OracleComp (PrimBaseSpec + X) α) {M : ℕ}
    (hZ : Z.IsQueryBoundP (fun t => assocPred p t = true) M) :
    (simulateQ restrictAssoc Z).IsQueryBoundP
      (fun q => liftChalPred (W := specAnsAt (primSpec + X) pqChalAnsBudget) p q = true) M := by
  induction Z using OracleComp.inductionOn generalizing M with
  | pure _ => simp
  | query_bind t mx ih =>
    rw [isQueryBoundP_query_bind_iff] at hZ
    simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query]
    rcases t with (u | pq) | xq
    · simp only [assocPred, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte,
        true_and] at hZ
      exact (isQueryBoundP_bind (m := M)
        (isQueryBoundP_query_zero
          (unifSpec + specAnsAt (primSpec + X) pqChalAnsBudget)
          (fun q => liftChalPred (W := specAnsAt (primSpec + X) pqChalAnsBudget) p q = true)
          (.inl u) (by simp [liftChalPred]))
        (fun v _ => ih v (hZ v))).mono (by omega)
    · dsimp only [restrictAssoc]
      simp only [monadLift_self, id_eq]
      rw [bind_map_left]
      cases hp : p (.inl pq)
      · simp only [assocPred, hp, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte,
          true_and] at hZ
        exact (isQueryBoundP_bind (m := M)
          (isQueryBoundP_query_zero
            (unifSpec + specAnsAt (primSpec + X) pqChalAnsBudget)
            (fun q => liftChalPred (W := specAnsAt (primSpec + X) pqChalAnsBudget) p q = true)
            (.inr (.inl pq)) (by simp [liftChalPred, hp]))
          (fun v _ => ih v.1 (hZ v.1))).mono (by omega)
      · simp only [assocPred, hp, not_true_eq_false, false_or, ↓reduceIte] at hZ
        rcases M with _ | M
        · omega
        · simp only [Nat.add_sub_cancel] at hZ
          exact (isQueryBoundP_bind (m := M)
            (isQueryBoundP_query_one
              (unifSpec + specAnsAt (primSpec + X) pqChalAnsBudget)
              (fun q => liftChalPred (W := specAnsAt (primSpec + X) pqChalAnsBudget) p q = true)
              (.inr (.inl pq)))
            (fun v _ => ih v.1 (hZ.2 v.1))).mono (by omega)
    · dsimp only [restrictAssoc]
      simp only [monadLift_self, id_eq]
      rw [bind_map_left]
      cases hx : p (.inr xq)
      · simp only [assocPred, hx, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte,
          true_and] at hZ
        exact (isQueryBoundP_bind (m := M)
          (isQueryBoundP_query_zero
            (unifSpec + specAnsAt (primSpec + X) pqChalAnsBudget)
            (fun q => liftChalPred (W := specAnsAt (primSpec + X) pqChalAnsBudget) p q = true)
            (.inr (.inr xq)) (by simp [liftChalPred, hx]))
          (fun v _ => ih v.1 (hZ v.1))).mono (by omega)
      · simp only [assocPred, hx, not_true_eq_false, false_or, ↓reduceIte] at hZ
        rcases M with _ | M
        · omega
        · simp only [Nat.add_sub_cancel] at hZ
          exact (isQueryBoundP_bind (m := M)
            (isQueryBoundP_query_one
              (unifSpec + specAnsAt (primSpec + X) pqChalAnsBudget)
              (fun q => liftChalPred (W := specAnsAt (primSpec + X) pqChalAnsBudget) p q = true)
              (.inr (.inr xq)))
            (fun v _ => ih v.1 (hZ.2 v.1))).mono (by omega)

open Classical in
/-- Domain-aware antitonicity of `GuardedQueriesWithin` in the answer guard `A`: whenever
`Q g x → A₁ g x y → A₂ g x y`, restricting `A₂` to `A₁` preserves `GuardedQueriesWithin`. -/
theorem guardedQueriesWithin_anti_ans_q {S₀ : Sig} {ι₀ : Type} {T₀ : OracleSpec ι₀}
    {I₁ : Iface S₀ T₀} {A₁ A₂ : AnsPred I₁}
    (Q : ∀ g : I₁.Tag, (I₁.dom g).denote → Prop)
    (hImp : ∀ g x y, Q g x → A₁ g x y → A₂ g x y)
    (wt : I₁.Tag → ℕ) {α : Type} (oa : OracleComp (unifSpec + wireSpec I₁) α) {rem : ℕ}
    (h : GuardedQueriesWithin I₁ A₂ Q wt rem oa) :
    GuardedQueriesWithin I₁ A₁ Q wt rem oa := by
  unfold GuardedQueriesWithin at h ⊢
  rw [run_ansGuard_eq_guardRun_some] at h ⊢
  suffices ∀ {β : Type} (ob : OracleComp (unifSpec + wireSpec I₁) (Option β)) {r : ℕ},
      WireQueriesWithin I₁ Q wt (guardRun I₁ A₂ ob) r →
      WireQueriesWithin I₁ Q wt (guardRun I₁ A₁ ob) r from this (some <$> oa) h
  intro β ob
  induction ob using OracleComp.inductionOn with
  | pure o => intro r _; cases o <;> simp [guardRun, WireQueriesWithin]
  | query_bind t mx ih =>
      intro r hr
      rcases t with u | ⟨g, x⟩
      · rw [guardRun_inl] at hr ⊢
        simp only [WireQueriesWithin, construct_query_bind] at hr ⊢
        exact fun v => ih v (hr v)
      · rw [guardRun_inr] at hr ⊢
        simp only [WireQueriesWithin, construct_query_bind] at hr ⊢
        refine ⟨hr.1, hr.2.1, fun y => ?_⟩
        by_cases h1 : A₁ g x y
        · have h2 : A₂ g x y := hImp g x y hr.2.1 h1
          have hy := hr.2.2 y
          simp only [h2, ↓reduceIte] at hy
          simp only [h1, ↓reduceIte]
          exact ih y hy
        · simp only [h1, ↓reduceIte]
          simp

open Classical in
/-- Upgrades `GuardedQueriesWithin I A Q (fun _ => 0) 0 oa` + `IsQueryBoundP oa (.isRight) M`
to `GuardedQueriesWithin I A Q (fun _ => 1) M oa`! -/
theorem guardedQueriesWithin_unit_of_zero_and_isRight {S₀ : Sig} {ι₀ : Type} {T₀ : OracleSpec ι₀}
    {I₁ : Iface S₀ T₀} (A : AnsPred I₁) (Q : ∀ g : I₁.Tag, (I₁.dom g).denote → Prop)
    {α : Type} (oa : OracleComp (unifSpec + wireSpec I₁) α) {M : ℕ}
    (h0 : GuardedQueriesWithin I₁ A Q (fun _ => 0) 0 oa)
    (hM : IsQueryBoundP oa (fun q => q.isRight = true) M) :
    GuardedQueriesWithin I₁ A Q (fun _ => 1) M oa := by
  unfold GuardedQueriesWithin at h0 ⊢
  rw [run_ansGuard_eq_guardRun_some] at h0 ⊢
  induction oa using OracleComp.inductionOn generalizing M with
  | pure a => simp [guardRun, WireQueriesWithin]
  | query_bind t mx ih =>
      rw [isQueryBoundP_query_bind_iff] at hM
      rcases t with u | ⟨g, x⟩
      · simp only [map_bind, guardRun_inl] at h0 ⊢
        simp only [WireQueriesWithin, construct_query_bind] at h0 ⊢
        simp only [Sum.isRight_inl, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte,
          true_and] at hM
        exact fun v => ih v (h0 v) (hM v)
      · simp only [map_bind, guardRun_inr] at h0 ⊢
        simp only [WireQueriesWithin, construct_query_bind] at h0 ⊢
        simp only [Sum.isRight_inr, not_true_eq_false, false_or, ↓reduceIte] at hM
        refine ⟨hM.1, h0.2.1, fun y => ?_⟩
        by_cases hy : A g x y
        · have h0y := h0.2.2 y
          simp only [hy, ↓reduceIte] at h0y ⊢
          exact ih y h0y (hM.2 y)
        · simp only [hy, ↓reduceIte]
          simp

set_option linter.style.haveILetI false in
open Classical in
/-- **Conjoined-guard 1-stage `queryCaps` closer over `primSpec + X`**: combines `KernelSim1`
at `Ans` with `GuardedQueriesWithin (ShortAnsAt ∧ Ans) Q` and `(reSampR f Rd).eval` query bounds! -/
theorem res1_assoc_queryCaps_of_kernelSim1_short_q {ιG ιX : Type} {G : OracleSpec.{0, 0} ιG}
    {X : OracleSpec.{0, 0} ιX} [BitCodec X.Domain] [BitCodec (Σ q : X.Domain, X.Range q)]
    {I : Iface pqAtomicSig (PrimBaseSpec + X)}
    (B_ws : WireSec (primSpec + X) (PrimBaseSpec + X) I)
    (hCompat : WireCompat B_ws (unifAssocBridge primSpec X))
    (f : SampFn I) (Ans : AnsPred I)
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    {Cd : GameCodec pqAtomicSig G} {rIn out : Ty pqAtomicSig}
    (Rd : CostedReduction pqAtomicOps I G Cd rIn .unit .bool out)
    (wire : TransducerWireSpec G (primSpec + X) (PrimBaseSpec + X) rIn.denote Unit Bool out.denote)
    (R : OracleRAMTransducer) (w qFuel : ℕ)
    {numClasses : ℕ} (ps : Fin numClasses → (primSpec + X).Domain → Bool)
    (caps : Fin numClasses → ℕ)
    (hAns : ∀ g x a, Q g x →
      ShortAnsAt (primSpec + X) pqChalAnsBudget (B_ws.toQ g x) a →
      Ans g x (B_ws.ansBack g x a))
    (oa : OracleComp (unifSpec + G) Bool) (x : rIn.denote)
    (hSim : KernelSim1 B_ws f Ans Rd wire R w qFuel oa x)
    (hQW : letI := (B_ws.reSamp f).domCodec; letI := (B_ws.reSamp f).pairCodec
      CanonDom1 f
        (fun g x' y =>
          ShortAnsAt (wireSpec (reSampI I f))
            (pqChalAnsBudget ∘ (B_ws.reSamp f).wireIso.toQ) ⟨g, x'⟩ y ∧ Ans g x' y)
        Q Rd oa x)
    (hEval : ∀ j : Fin numClasses,
      IsQueryBoundP ((reSampR f Rd).eval (fun _ => oa) x)
        (fun t => assocPred (ps j) t = true) (caps j))
    (j : Fin numClasses) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := primSpec + X) pqChalAnsBudget)
        (R.evalKernel w RAMMacros.none wire (fun _ => oa) x qFuel))
      (fun q => liftChalPred (W := specAnsAt (primSpec + X) pqChalAnsBudget) (ps j) q = true)
      (caps j) :=
  letI := (B_ws.reSamp f).domCodec
  letI := (B_ws.reSamp f).pairCodec
  by
    let J := reSampI I f
    let e := (B_ws.reSamp f).wireIso
    let impl₀ := restrictAnsAt (spec := primSpec + X) pqChalAnsBudget
    let P_short : AnsPred J :=
      fun g x' y => ShortAnsAt (wireSpec J) (pqChalAnsBudget ∘ e.toQ) ⟨g, x'⟩ y
    have hUnpack : ∀ g x' y,
        y ∈ support ((impl₀ ∘ₛ e.impl) (.inr ⟨g, x'⟩)) →
        ∃ a : (primSpec + X).Range (B_ws.toQ g x'),
          ShortAnsAt (primSpec + X) pqChalAnsBudget (B_ws.toQ g x') a ∧
          y = B_ws.ansBack g x' a := by
      intro g x' y hy
      change y ∈ support (simulateQ impl₀
        (B_ws.ansBack g x' <$>
          (query (spec := unifSpec + (primSpec + X)) (.inr (B_ws.toQ g x')) :
            OracleComp (unifSpec + (primSpec + X)) ((primSpec + X).Range (B_ws.toQ g x'))))) at hy
      rw [simulateQ_map, support_map] at hy
      obtain ⟨a0, ha0, rfl⟩ := hy
      have hsim : simulateQ impl₀
          (query (spec := unifSpec + (primSpec + X)) (.inr (B_ws.toQ g x')) :
            OracleComp (unifSpec + (primSpec + X)) ((primSpec + X).Range (B_ws.toQ g x'))) =
          Subtype.val <$>
            (query (spec := unifSpec + specAnsAt (primSpec + X) pqChalAnsBudget)
              (.inr (B_ws.toQ g x')) :
              OracleComp (unifSpec + specAnsAt (primSpec + X) pqChalAnsBudget)
                { a : (primSpec + X).Range (B_ws.toQ g x') //
                  ShortAnsAt (primSpec + X) pqChalAnsBudget (B_ws.toQ g x') a }) := by
        change simulateQ impl₀
          (liftM ((unifSpec + (primSpec + X)).query (.inr (B_ws.toQ g x')))) = _
        simp [impl₀, restrictAnsAt]
      rw [hsim, support_map] at ha0
      obtain ⟨⟨a, haShort⟩, -, rfl⟩ := ha0
      exact ⟨a, haShort, rfl⟩
    have hImplP : AnswersInQ (I := J) (impl₀ ∘ₛ e.impl) Q P_short := by
      intro g x' _ y hy
      obtain ⟨a, ha, rfl⟩ := hUnpack g x' y hy
      exact (shortAnsAt_wireIso_iff e pqChalAnsBudget ⟨g, x'⟩ a).mp ha
    have hImplA : AnswersInQ (I := J) (impl₀ ∘ₛ e.impl) Q Ans := by
      intro g x' hqx y hy
      obtain ⟨a, ha, rfl⟩ := hUnpack g x' y hy
      exact hAns g x' a hqx ha
    have hEq : simulateQ impl₀ (R.evalKernel w RAMMacros.none wire (fun _ => oa) x qFuel) =
        simulateQ (impl₀ ∘ₛ e.impl) (wireRedR (reSampR f Rd) (fun _ => oa) x) := by
      rw [simulateQ_evalKernel_transport e R w RAMMacros.none wire (wireBridgeT J)
        (fun _ => oa) x qFuel]
      exact eq_of_implA_short_q P_short Ans Q (fun _ => 0) 0 (impl₀ ∘ₛ e.impl)
        hImplP hImplA wire.cOut.defaultVal hSim hQW.out
    have hBr : impl₀ ∘ₛ e.impl = restrictAssoc ∘ₛ wireBridge J := by
      funext q
      show simulateQ impl₀ (e.impl q) = simulateQ restrictAssoc (wireBridge J q)
      rw [show impl₀ = restrictAssoc ∘ₛ (unifAssocBridge primSpec X).toQueryImpl from
            restrictAnsAt_eq_restrictAssoc_comp,
          QueryImpl.simulateQ_compose,
          show simulateQ (unifAssocBridge primSpec X).toQueryImpl (e.impl q) = wireBridge J q from
            B_ws.reSamp_bridgeCompat f hCompat q]
    rw [hEq, hBr, QueryImpl.simulateQ_compose, simulateQ_wireRedR]
    exact isQueryBoundP_simulateQ_restrictAssoc (ps j) _ (hEval j)

private theorem canonDom1_capG_of_reach_qfit {κ : Type} {G : OracleSpec.{0, 0} κ}
    {Cd : GameCodec pqAtomicSig G} {rIn out : Ty pqAtomicSig}
    (w : ℕ) (hw0 : 0 < w) (capG : pqAuthSigAndDdhIface.Tag → ℕ)
    (Q : ∀ g : pqAuthSigAndDdhIface.Tag, (pqAuthSigAndDdhIface.dom g).denote → Prop)
    (Rd : CostedReduction pqAtomicOps pqAuthSigAndDdhIface G Cd rIn .unit .bool out)
    (Q_in : G.Domain → Prop) (Reach : ℕ → Rd.σ.denote → Prop)
    (qFuel : ℕ) (oa : OracleComp (unifSpec + G) Bool) (x : rIn.denote)
    (hQ : IsQueryBoundP oa (fun q => q.isRight = true) qFuel)
    (hG : AllGameQueries Q_in oa)
    (hRinit : ∀ v ∈ gsupp (kiSdJ w hw0)
      (nativeAnsAG (ansBridgeReSamp pqAuthSigDdhAnsBridge (pqBaseSampFn w hw0)) capG)
      (wireEval (reSampR (pqBaseSampFn w hw0) Rd).init (.cons x .nil)),
      Reach 0 v.2)
    (hRstep : ∀ k s, k < qFuel → Reach k s → ∀ t, Q_in t →
      ∀ v ∈ gsupp (kiSdJ w hw0)
        (nativeAnsAG (ansBridgeReSamp pqAuthSigDdhAnsBridge (pqBaseSampFn w hw0)) capG)
        (wireEval (reSampR (pqBaseSampFn w hw0) Rd).handle (.cons s (.cons (Cd.qenc t) .nil))),
      Reach (k + 1) v.2)
    (hQinit : compQFit (I := kiSdJ w hw0)
      (nativeAnsAG (ansBridgeReSamp pqAuthSigDdhAnsBridge (pqBaseSampFn w hw0)) capG) Q
      (reSampR (pqBaseSampFn w hw0) Rd).init (.cons x .nil))
    (hQstep : ∀ k t s, k < qFuel → Q_in t → Reach k s →
      compQFit (I := kiSdJ w hw0)
        (nativeAnsAG (ansBridgeReSamp pqAuthSigDdhAnsBridge (pqBaseSampFn w hw0)) capG) Q
        (reSampR (pqBaseSampFn w hw0) Rd).handle (.cons s (.cons (Cd.qenc t) .nil)))
    (hQfin : ∀ k s (bv : Ty.bool.denote), k ≤ qFuel → Reach k s →
      compQFit (I := kiSdJ w hw0)
        (nativeAnsAG (ansBridgeReSamp pqAuthSigDdhAnsBridge (pqBaseSampFn w hw0)) capG) Q
        (reSampR (pqBaseSampFn w hw0) Rd).finish (.cons s (.cons bv .nil))) :
    CanonDom1 (pqBaseSampFn w hw0) (nativeAnsAG pqAuthSigDdhAnsBridge capG) Q Rd oa x ∧
    GuardedQueriesWithin (kiSdJ w hw0)
      (nativeAnsAG (ansBridgeReSamp pqAuthSigDdhAnsBridge (pqBaseSampFn w hw0)) capG)
      Q (fun _ => 0) 0 (wireRedR (reSampR (pqBaseSampFn w hw0) Rd) (fun _ => oa) x) := by
  have hRe : nativeAnsAG (ansBridgeReSamp pqAuthSigDdhAnsBridge (pqBaseSampFn w hw0)) capG =
      nativeAnsAG pqAuthSigDdhAnsBridge capG := by
    funext g x' y; rcases g with _ | (_ | ⟨⟩) <;> rfl
  have hDom : CanonDom1 (pqBaseSampFn w hw0) (nativeAnsAG pqAuthSigDdhAnsBridge capG) Q Rd oa x :=
    canonDom1_of_reach_qfit (pqBaseSampFn w hw0) (nativeAnsAG pqAuthSigDdhAnsBridge capG) Q Rd
      Q_in Reach qFuel oa x hQ hG
      (by rw [← hRe]; exact hRinit)
      (fun k s hk hRs t ht v hv => by rw [← hRe] at hv; exact hRstep k s hk hRs t ht v hv)
      (by rw [← hRe]; exact hQinit)
      (fun k t s hk ht hRs => by rw [← hRe]; exact hQstep k t s hk ht hRs)
      (fun k s bv hk hRs => by rw [← hRe]; exact hQfin k s bv hk hRs)
  refine ⟨hDom, ?_⟩
  rw [hRe]
  exact hDom.out

private theorem sigInHonest_encode_le_authNIO_local {n : ℕ} {pk : Bytes} (hpk : SigInHonest pk) :
    (BitCodec.encode pk).length ≤ authNIO n := by
  have h32 : pk.length ≤ 32 := hpk
  rw [encode_bytes_len]
  have h20 : 2 ^ 20 ≤ authNIO n := by unfold authNIO; exact Nat.le_max_right _ _
  omega

private theorem allGameQueries_encQ_of_fit {S : Setup} {n : ℕ}
    {oa : OracleComp (unifSpec + authSpec S) Bool} (hFit : AllGameQueriesFit n oa) :
    AllGameQueries (fun t => ((authGame S).encQ t).length ≤ n) oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind t mx ih =>
      rcases t with u | q
      · exact fun v => ih v (hFit v)
      · exact ⟨hFit.1, fun r => ih r (hFit.2 r)⟩

/-- **Unconditional `#14` `sig_dom` (`AuthCanonKernelSimGT.sig_dom`)!**
Matches `CanonAuFuelsT.lean:1020–1023` character-for-character with ZERO dynamic hypotheses! -/
theorem au_tsig_canonDom1 (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) (A : BoundedAdv (AuthAdversary S) b)
    (hFit : AllGameQueriesFit n A.1.run) (pk : Bytes) (hpk : SigInHonest pk) :
    CanonDom1 (pqBaseSampFn w (by have := hs.1.1; omega))
      (nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG authAnsCap))
      (AuthSigDdhDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
      (canonAuTruncR tightWidths (clampIn1 (a1s2KindProgH S b))) A.1.run pk := by
  have hw0 : 0 < w := by have := hs.1.1; omega
  have hSide := AuthSigSideNoWireMax.of_unbounded hs
  have hnMax : n ≤ ramWireMax := hs.2.2.1
  have hpk_le := sigInHonest_encode_le_authNIO_local (n := n) hpk
  have hQ_tot : IsQueryBoundP A.1.run (fun q => q.isRight = true) b.q_total :=
    isQueryBoundP_mono_pred _ (fun q hq => by cases q <;> exact hq) A.2.2.2.2.2.1
  obtain ⟨hRI, _, _, hQIDom, _⟩ := auSigReach2_init hSide pk hpk_le
  exact (canonDom1_capG_of_reach_qfit w hw0 (auAuthSigDdhCapG authAnsCap)
    (AuthSigDdhDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
    (canonAuTruncR tightWidths (clampIn1 (a1s2KindProgH S b)))
    (fun t => ((authGame S).encQ t).length ≤ n)
    (AuSigReach2 b n) b.q_total A.1.run pk hQ_tot (allGameQueries_encQ_of_fit hFit)
    hRI
    (fun k s hk hRs t ht v hv => ((auSigReach2_step hSide hk s hRs t ht).1 v hv).1)
    (hQIDom hnMax)
    (fun k t s hk ht hRs => (auSigReach2_step hSide hk s hRs t ht).2.2.2.1 hnMax)
    (fun k s bv _ hRs => (auSigReach2_finish hSide s hRs bv).2.2.2.1)).1

set_option linter.style.haveILetI false in
/-- Conjoined wire-level answer guard `ShortAnsAt pqChalAnsBudget ∧ nativeAnsAG ... (auAuthSigDdhCapG authAnsCap)`
on `pqAuthSigAndDdhIface` (packaged as a semireducible `def` so `@[reducible] ShortAnsAt` never triggers
`BitCodec` unfolding during `isDefEq` over `canonAuTruncR`). -/
@[expose] def auTSigShortAndAns (w : ℕ) (hw0 : 0 < w) : AnsPred pqAuthSigAndDdhIface :=
  letI := ((pqAuthSigDdhWireSecW tightWidths).reSamp (pqBaseSampFn w hw0)).domCodec
  letI := ((pqAuthSigDdhWireSecW tightWidths).reSamp (pqBaseSampFn w hw0)).pairCodec
  fun g x' y =>
    ShortAnsAt (wireSpec (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0)))
      (pqChalAnsBudget ∘
        ((pqAuthSigDdhWireSecW tightWidths).reSamp (pqBaseSampFn w hw0)).wireIso.toQ)
      ⟨g, x'⟩ y ∧
    nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG authAnsCap) g x' y

private theorem canonDom1_shortDom_of_out30 {S : Setup} (w : ℕ) (hw0 : 0 < w)
    (Rd : CostedReduction pqAtomicOps pqAuthSigAndDdhIface (authSpec S) (authCodec S)
      (PB 32) .unit .bool (.prod (PB 1569) (PB 64)))
    (oa : OracleComp (unifSpec + authSpec S) Bool) (pk : Bytes)
    (hOut30 : CanonDom1 (pqBaseSampFn w hw0)
      (nativeAnsAG pqAuthSigDdhAnsBridge auSigCapG30k)
      AuSigShortDom Rd oa pk) :
    CanonDom1 (pqBaseSampFn w hw0) (auTSigShortAndAns w hw0)
      AuSigShortDom Rd oa pk := by
  let A30 : AnsPred (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0)) :=
    fun g x' y => nativeAnsAG pqAuthSigDdhAnsBridge auSigCapG30k g x' y
  have hRe : ∀ g x' y,
      nativeAnsAG (ansBridgeReSamp pqAuthSigDdhAnsBridge (pqBaseSampFn w hw0)) auSigCapG30k g x' y →
      A30 g x' y := by
    intro g x' y h; rcases g with _ | (_ | ⟨⟩) <;> exact h
  refine ⟨guardedQueriesWithin_anti_ans_q
    (I₁ := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
    (A₁ := auTSigShortAndAns w hw0)
    (A₂ := A30)
    AuSigShortDom
    (fun g x y hq h => hRe g x y (auSig_shortAnsAt_to_capG30k w hw0 g x y hq h.1))
    (fun _ => 0) (wireRedR (reSampR (pqBaseSampFn w hw0) Rd) (fun _ => oa) pk) hOut30.out⟩

private theorem canonDom1_capG_of_reach_sub {κ : Type} {G : OracleSpec.{0, 0} κ}
    {Cd : GameCodec pqAtomicSig G} {rIn out : Ty pqAtomicSig}
    (w : ℕ) (hw0 : 0 < w)
    (capG₁ capG₂ : pqAuthSigAndDdhIface.Tag → ℕ) (hCapLe : ∀ g, capG₁ g ≤ capG₂ g)
    (Q : ∀ g : pqAuthSigAndDdhIface.Tag, (pqAuthSigAndDdhIface.dom g).denote → Prop)
    (Rd : CostedReduction pqAtomicOps pqAuthSigAndDdhIface G Cd rIn .unit .bool out)
    (Q_in : G.Domain → Prop) (Reach : ℕ → Rd.σ.denote → Prop)
    (qFuel : ℕ) (oa : OracleComp (unifSpec + G) Bool) (x : rIn.denote)
    (hQ : IsQueryBoundP oa (fun q => q.isRight = true) qFuel)
    (hG : AllGameQueries Q_in oa)
    (hRinit : ∀ v ∈ gsupp (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
      (nativeAnsAG (ansBridgeReSamp pqAuthSigDdhAnsBridge (pqBaseSampFn w hw0)) capG₂)
      (wireEval (reSampR (pqBaseSampFn w hw0) Rd).init (.cons x .nil)),
      Reach 0 v.2)
    (hRstep : ∀ k s, k < qFuel → Reach k s → ∀ t, Q_in t →
      ∀ v ∈ gsupp (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
        (nativeAnsAG (ansBridgeReSamp pqAuthSigDdhAnsBridge (pqBaseSampFn w hw0)) capG₂)
        (wireEval (reSampR (pqBaseSampFn w hw0) Rd).handle (.cons s (.cons (Cd.qenc t) .nil))),
      Reach (k + 1) v.2)
    (hQinit : compQFit (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
      (nativeAnsAG (ansBridgeReSamp pqAuthSigDdhAnsBridge (pqBaseSampFn w hw0)) capG₁) Q
      (reSampR (pqBaseSampFn w hw0) Rd).init (.cons x .nil))
    (hQstep : ∀ k t s, k < qFuel → Q_in t → Reach k s →
      compQFit (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
        (nativeAnsAG (ansBridgeReSamp pqAuthSigDdhAnsBridge (pqBaseSampFn w hw0)) capG₁) Q
        (reSampR (pqBaseSampFn w hw0) Rd).handle (.cons s (.cons (Cd.qenc t) .nil)))
    (hQfin : ∀ k s (bv : Ty.bool.denote), k ≤ qFuel → Reach k s →
      compQFit (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
        (nativeAnsAG (ansBridgeReSamp pqAuthSigDdhAnsBridge (pqBaseSampFn w hw0)) capG₁) Q
        (reSampR (pqBaseSampFn w hw0) Rd).finish (.cons s (.cons bv .nil))) :
    CanonDom1 (pqBaseSampFn w hw0) (nativeAnsAG pqAuthSigDdhAnsBridge capG₁) Q Rd oa x := by
  have hSub : ∀ {α : Type}
      (m : OracleComp (unifSpec + wireSpec (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))) α),
      gsupp (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
        (nativeAnsAG (ansBridgeReSamp pqAuthSigDdhAnsBridge (pqBaseSampFn w hw0)) capG₁) m ⊆
      gsupp (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
        (nativeAnsAG (ansBridgeReSamp pqAuthSigDdhAnsBridge (pqBaseSampFn w hw0)) capG₂) m :=
    fun m => gsupp_mono_ans
      (J := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
      (A₁ := nativeAnsAG (ansBridgeReSamp pqAuthSigDdhAnsBridge (pqBaseSampFn w hw0)) capG₁)
      (A₂ := nativeAnsAG (ansBridgeReSamp pqAuthSigDdhAnsBridge (pqBaseSampFn w hw0)) capG₂)
      (fun g _ _ hy => le_trans hy (hCapLe g)) m
  exact (canonDom1_capG_of_reach_qfit w hw0 capG₁ Q Rd Q_in Reach qFuel oa x hQ hG
    (fun v hv => hRinit v (hSub _ hv))
    (fun k s hk hRs t ht v hv => hRstep k s hk hRs t ht v (hSub _ hv))
    hQinit hQstep hQfin).1

private theorem au_tsig_out30_core (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n)
    (oa : OracleComp (unifSpec + authSpec S) Bool)
    (hQ : IsQueryBoundP oa (fun q => q.isRight = true) b.q_total)
    (hFit : AllGameQueriesFit n oa)
    (pk : Bytes) (hpk : (BitCodec.encode pk).length ≤ authNIO n) :
    CanonDom1 (pqBaseSampFn w (by have := hs.1.1; omega))
      (nativeAnsAG pqAuthSigDdhAnsBridge auSigCapG30k)
      AuSigShortDom
      (canonAuTruncR tightWidths (clampIn1 (a1s2KindProgH S b))) oa pk := by
  have hw0 : 0 < w := by have := hs.1.1; omega
  have hSide := AuthSigSideNoWireMax.of_unbounded hs
  have hnMax : n ≤ ramWireMax := hs.2.2.1
  obtain ⟨hRI, _, _, _, hQIShort⟩ := auSigReach2_init hSide pk hpk
  exact canonDom1_capG_of_reach_sub w hw0 auSigCapG30k (auAuthSigDdhCapG authAnsCap) auSigCapG30k_le
    AuSigShortDom
    (canonAuTruncR tightWidths (clampIn1 (a1s2KindProgH S b)))
    (fun t => ((authGame S).encQ t).length ≤ n)
    (AuSigReach2 b n) b.q_total oa pk hQ (allGameQueries_encQ_of_fit hFit)
    hRI
    (fun k s hk hRs t ht v hv => ((auSigReach2_step hSide hk s hRs t ht).1 v hv).1)
    hQIShort
    (fun k t s hk ht hRs => (auSigReach2_step hSide hk s hRs t ht).2.2.2.2 hnMax)
    (fun k s bv _ hRs => (auSigReach2_finish hSide s hRs bv).2.2.2.2)

/-- **Unconditional `CanonDom1` at `auSigCapG30k` & `AuSigShortDom`** on `canonAuTruncR` under
`UnboundedAuthSide`! -/
theorem au_tsig_out30 (S : Setup) (b : QueryBudget) {w n : ℕ} (hw0 : 0 < w)
    (hs : UnboundedAuthSide S b w n)
    (oa : OracleComp (unifSpec + authSpec S) Bool)
    (hQ : IsQueryBoundP oa (fun q => q.isRight = true) b.q_total)
    (hFit : AllGameQueriesFit n oa)
    (pk : Bytes) (hpk : (BitCodec.encode pk).length ≤ authNIO n) :
    CanonDom1 (pqBaseSampFn w hw0)
      (nativeAnsAG pqAuthSigDdhAnsBridge auSigCapG30k)
      AuSigShortDom
      (canonAuTruncR tightWidths (clampIn1 (a1s2KindProgH S b))) oa pk := by
  have heq : hw0 = (by have := hs.1.1; omega) := Subsingleton.elim _ _
  exact heq ▸ au_tsig_out30_core S b hs oa hQ hFit pk hpk

/-- **Unconditional conjoined-guard `CanonDom1` (`auTSigShortAndAns w hw0` & `AuSigShortDom`)**
along `canonAuTruncR` under `UnboundedAuthSide`! -/
theorem au_tsig_dom_shortDom (S : Setup) (b : QueryBudget) {w n : ℕ} (hw0 : 0 < w)
    (hs : UnboundedAuthSide S b w n)
    (oa : OracleComp (unifSpec + authSpec S) Bool)
    (hAdv : AdvGameBounded (sigWire (authGame S)).game b.q_total (authKindCounts b) n oa)
    (pk : Bytes) (hpk : ((sigWire (authGame S)).cIn.encode pk).length ≤ authNIO n) :
    CanonDom1 (pqBaseSampFn w hw0) (auTSigShortAndAns w hw0)
      AuSigShortDom
      (canonAuTruncR tightWidths (clampIn1 (a1s2KindProgH S b))) oa pk :=
  canonDom1_shortDom_of_out30 w hw0
    (canonAuTruncR tightWidths (clampIn1 (a1s2KindProgH S b))) oa pk
    (au_tsig_out30 S b hw0 hs oa hAdv.1 hAdv.2.2 pk hpk)

section QueryCapsSection

set_option allowUnsafeReducibility true in
attribute [local implicit_reducible] _root_.SignalPqxdh.Costed.sigAndDdhOracle
  _root_.SignalPqxdh.Costed.pqAuthChalIface
  _root_.SignalPqxdh.Costed.pqAuthSigAndDdhIface

private theorem simulateQ_coin_bind_isQueryBoundP_iff_local {ιX : Type} {X : OracleSpec ιX}
    (P : (PrimBaseSpec + X).Domain → Prop) [DecidablePred P] (hP0 : ∀ u, ¬ P (.inl (.inl u)))
    {α β : Type} (p : ProbComp α) (k : α → OracleComp (PrimBaseSpec + X) β) (M : ℕ) :
    ((simulateQ (fun u =>
        (query (spec := PrimBaseSpec + X) (.inl (.inl u)) :
          OracleComp (PrimBaseSpec + X) (unifSpec.Range u))) p >>= k).IsQueryBoundP P M) ↔
      ∀ a ∈ support p, (k a).IsQueryBoundP P M := by
  induction p using OracleComp.inductionOn generalizing M with
  | pure a => simp
  | query_bind u mx ih =>
    simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, bind_assoc]
    change (liftM ((PrimBaseSpec + X).query (.inl (.inl u))) >>= fun r =>
      simulateQ (fun n =>
          (query (spec := PrimBaseSpec + X) (.inl (.inl n)) :
            OracleComp (PrimBaseSpec + X) (unifSpec.Range n)))
        (mx r) >>= k).IsQueryBoundP P M ↔ _
    rw [isQueryBoundP_query_bind_iff]
    simp only [hP0 u, not_false_eq_true, true_or, ↓reduceIte, true_and]
    constructor
    · intro h a ha
      rw [mem_support_bind_iff] at ha
      obtain ⟨r, -, hr⟩ := ha
      exact (ih r M).mp (h r) a hr
    · intro h r
      refine (ih r M).mpr fun a ha => h a ?_
      rw [mem_support_bind_iff]
      exact ⟨r, by simp, ha⟩

private theorem iterM_bind_isQueryBoundP_local {ι : Type} {T : OracleSpec ι}
    (P : ι → Prop) [DecidablePred P] {α β : Type}
    (f₁ f₂ : α → OracleComp T α)
    (hf : ∀ a {γ : Type} (k₁ k₂ : α → OracleComp T γ),
      (∀ x N, (k₂ x).IsQueryBoundP P N → (k₁ x).IsQueryBoundP P N) →
      ∀ M, (f₂ a >>= k₂).IsQueryBoundP P M → (f₁ a >>= k₁).IsQueryBoundP P M) :
    ∀ (n : ℕ) (a : α) (k₁ k₂ : α → OracleComp T β),
      (∀ x N, (k₂ x).IsQueryBoundP P N → (k₁ x).IsQueryBoundP P N) →
      ∀ M, (iterM f₂ n a >>= k₂).IsQueryBoundP P M → (iterM f₁ n a >>= k₁).IsQueryBoundP P M
  | 0, a, k₁, k₂, hk, M, h => by simp only [iterM, pure_bind] at h ⊢; exact hk a M h
  | n + 1, a, k₁, k₂, hk, M, h => by
      simp only [iterM, bind_assoc] at h ⊢
      exact hf a _ _ (fun b N => iterM_bind_isQueryBoundP_local P f₁ f₂ hf n b k₁ k₂ hk N) M h

private theorem findML_bind_isQueryBoundP_local {ι : Type} {T : OracleSpec ι}
    (P : ι → Prop) [DecidablePred P] {α β : Type}
    (f₁ f₂ : α → OracleComp T Bool)
    (hf : ∀ a {γ : Type} (k₁ k₂ : Bool → OracleComp T γ),
      (∀ x N, (k₂ x).IsQueryBoundP P N → (k₁ x).IsQueryBoundP P N) →
      ∀ M, (f₂ a >>= k₂).IsQueryBoundP P M → (f₁ a >>= k₁).IsQueryBoundP P M) :
    ∀ (l : List α) (k₁ k₂ : Option α → OracleComp T β),
      (∀ x N, (k₂ x).IsQueryBoundP P N → (k₁ x).IsQueryBoundP P N) →
      ∀ M, (findML f₂ l >>= k₂).IsQueryBoundP P M → (findML f₁ l >>= k₁).IsQueryBoundP P M
  | [], k₁, k₂, hk, M, h => by simp only [findML, pure_bind] at h ⊢; exact hk none M h
  | x :: xs, k₁, k₂, hk, M, h => by
      simp only [findML, bind_assoc] at h ⊢
      refine hf x _ _ (fun b N hb => ?_) M h
      cases b
      · simpa using findML_bind_isQueryBoundP_local P f₁ f₂ hf xs k₁ k₂ hk N (by simpa using hb)
      · simp only [↓reduceIte, pure_bind] at hb ⊢; exact hk (some x) N hb

private theorem anyML_bind_isQueryBoundP_local {ι : Type} {T : OracleSpec ι}
    (P : ι → Prop) [DecidablePred P] {α β : Type}
    (f₁ f₂ : α → OracleComp T Bool)
    (hf : ∀ a {γ : Type} (k₁ k₂ : Bool → OracleComp T γ),
      (∀ x N, (k₂ x).IsQueryBoundP P N → (k₁ x).IsQueryBoundP P N) →
      ∀ M, (f₂ a >>= k₂).IsQueryBoundP P M → (f₁ a >>= k₁).IsQueryBoundP P M) :
    ∀ (l : List α) (k₁ k₂ : Bool → OracleComp T β),
      (∀ x N, (k₂ x).IsQueryBoundP P N → (k₁ x).IsQueryBoundP P N) →
      ∀ M, (anyML f₂ l >>= k₂).IsQueryBoundP P M → (anyML f₁ l >>= k₁).IsQueryBoundP P M
  | [], k₁, k₂, hk, M, h => by simp only [anyML, pure_bind] at h ⊢; exact hk false M h
  | x :: xs, k₁, k₂, hk, M, h => by
      simp only [anyML, bind_assoc] at h ⊢
      refine hf x _ _ (fun b N hb => ?_) M h
      cases b
      · simpa using anyML_bind_isQueryBoundP_local P f₁ f₂ hf xs k₁ k₂ hk N (by simpa using hb)
      · simp only [↓reduceIte, pure_bind] at hb ⊢; exact hk true N hb

private theorem mapML_bind_isQueryBoundP_local {ι : Type} {T : OracleSpec ι}
    (P : ι → Prop) [DecidablePred P] {α δ β : Type}
    (f₁ f₂ : α → OracleComp T δ)
    (hf : ∀ a {γ : Type} (k₁ k₂ : δ → OracleComp T γ),
      (∀ x N, (k₂ x).IsQueryBoundP P N → (k₁ x).IsQueryBoundP P N) →
      ∀ M, (f₂ a >>= k₂).IsQueryBoundP P M → (f₁ a >>= k₁).IsQueryBoundP P M) :
    ∀ (l : List α) (k₁ k₂ : List δ → OracleComp T β),
      (∀ x N, (k₂ x).IsQueryBoundP P N → (k₁ x).IsQueryBoundP P N) →
      ∀ M, (mapML f₂ l >>= k₂).IsQueryBoundP P M → (mapML f₁ l >>= k₁).IsQueryBoundP P M
  | [], k₁, k₂, hk, M, h => by simp only [mapML, pure_bind] at h ⊢; exact hk [] M h
  | x :: xs, k₁, k₂, hk, M, h => by
      simp only [mapML, bind_assoc] at h ⊢
      exact hf x _ _ (fun y N hy =>
        mapML_bind_isQueryBoundP_local P f₁ f₂ hf xs
          (fun ys => k₁ (y :: ys)) (fun ys => k₂ (y :: ys))
          (fun ys K => hk (y :: ys) K) N (by simpa [bind_assoc] using hy)) M h

private theorem consumeFirstML_bind_isQueryBoundP_local {ι : Type} {T : OracleSpec ι}
    (P : ι → Prop) [DecidablePred P] {α β : Type}
    (f₁ f₂ : α → OracleComp T Bool) (mark : α → α)
    (hf : ∀ a {γ : Type} (k₁ k₂ : Bool → OracleComp T γ),
      (∀ x N, (k₂ x).IsQueryBoundP P N → (k₁ x).IsQueryBoundP P N) →
      ∀ M, (f₂ a >>= k₂).IsQueryBoundP P M → (f₁ a >>= k₁).IsQueryBoundP P M) :
    ∀ (l : List α) (k₁ k₂ : Bool × List α → OracleComp T β),
      (∀ x N, (k₂ x).IsQueryBoundP P N → (k₁ x).IsQueryBoundP P N) →
      ∀ M, (consumeFirstML f₂ mark l >>= k₂).IsQueryBoundP P M →
        (consumeFirstML f₁ mark l >>= k₁).IsQueryBoundP P M
  | [], k₁, k₂, hk, M, h => by simp only [consumeFirstML, pure_bind] at h ⊢; exact hk (false, []) M h
  | x :: xs, k₁, k₂, hk, M, h => by
      simp only [consumeFirstML, bind_assoc] at h ⊢
      refine hf x _ _ (fun b N hb => ?_) M h
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind] at hb ⊢
        exact consumeFirstML_bind_isQueryBoundP_local P f₁ f₂ mark hf xs
          (fun r => k₁ (r.1, x :: r.2)) (fun r => k₂ (r.1, x :: r.2))
          (fun r K => hk (r.1, x :: r.2) K) N hb
      · simp only [↓reduceIte, pure_bind] at hb ⊢
        exact hk (true, mark x :: xs) N hb

private theorem foldML_bind_isQueryBoundP_local {ι : Type} {T : OracleSpec ι}
    (P : ι → Prop) [DecidablePred P] {α δ β : Type}
    (f₁ f₂ : α → δ → OracleComp T δ)
    (hf : ∀ a acc {γ : Type} (k₁ k₂ : δ → OracleComp T γ),
      (∀ x N, (k₂ x).IsQueryBoundP P N → (k₁ x).IsQueryBoundP P N) →
      ∀ M, (f₂ a acc >>= k₂).IsQueryBoundP P M → (f₁ a acc >>= k₁).IsQueryBoundP P M) :
    ∀ (l : List α) (z : δ) (k₁ k₂ : δ → OracleComp T β),
      (∀ x N, (k₂ x).IsQueryBoundP P N → (k₁ x).IsQueryBoundP P N) →
      ∀ M, (foldML f₂ z l >>= k₂).IsQueryBoundP P M → (foldML f₁ z l >>= k₁).IsQueryBoundP P M
  | [], z, k₁, k₂, hk, M, h => by simp only [foldML, pure_bind] at h ⊢; exact hk z M h
  | x :: xs, z, k₁, k₂, hk, M, h => by
      simp only [foldML, bind_assoc] at h ⊢
      exact hf x z _ _ (fun z' N => foldML_bind_isQueryBoundP_local P f₁ f₂ hf xs z' k₁ k₂ hk N) M h

private theorem pqAuthSigAndDdhIface_dec_surj_local (g : pqAuthSigAndDdhIface.Tag)
    (x : (pqAuthSigAndDdhIface.dom g).denote) (v : (pqAuthSigAndDdhIface.cod g).denote) :
    ∃ u : (PrimBaseSpec + sigAndDdhSpec).Range (pqAuthSigAndDdhIface.enc g x),
      pqAuthSigAndDdhIface.dec g x u = v := by
  rcases g with (t | t) | (m | u)
  · cases t <;> first | exact ⟨v, rfl⟩ | exact ⟨⟨v.1, v.2.1, v.2.2⟩, rfl⟩
  · cases t <;> first | exact ⟨v, rfl⟩ | exact ⟨⟨v.1, v.2.1, v.2.2⟩, rfl⟩
  · exact ⟨v, rfl⟩
  · exact ⟨v, rfl⟩

private theorem truncQ_query_bind_isQueryBoundP (W : CanonWidths)
    (P : (PrimBaseSpec + sigAndDdhSpec).Domain → Prop) [DecidablePred P]
    {Γ : List (Ty pqAtomicSig)} (g : pqAuthSigAndDdhIface.Tag)
    (e : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g))
    (hg : AuthSigDdhTagInRange W g) (ρ : Env Γ) {β : Type}
    (k₁ k₂ : (pqAuthSigAndDdhIface.cod g).denote → OracleComp (PrimBaseSpec + sigAndDdhSpec) β)
    (hk : ∀ a N, (k₂ a).IsQueryBoundP P N → (k₁ a).IsQueryBoundP P N)
    (M : ℕ) (h : ((Comp.query g e).eval ρ >>= k₂).IsQueryBoundP P M) :
    ((truncQ (canonAuthSigDdhQuery W g e)).eval ρ >>= k₁).IsQueryBoundP P M := by
  have hc : (canonAuthSigDdhQuery W g e).eval ρ = (Comp.query g e).eval ρ :=
    CanonComp.canonAuthSigDdhC_eval W (.query g e) hg ρ
  change ((pqAuthSigAndDdhIface.dec g (e.eval ρ) <$>
      (liftM ((PrimBaseSpec + sigAndDdhSpec).query (pqAuthSigAndDdhIface.enc g (e.eval ρ))) :
        OracleComp (PrimBaseSpec + sigAndDdhSpec) _)) >>= k₂).IsQueryBoundP P M at h
  rw [bind_map_left, isQueryBoundP_query_bind_iff] at h
  have hTrunc : (truncQ (canonAuthSigDdhQuery W g e)).eval ρ >>= k₁ =
      ((Comp.query g e).eval ρ >>= fun y =>
        k₁ ((truncE (pqAuthSigAndDdhIface.cod g) (.var .zero)).eval (.cons y ρ))) := by
    change (((canonAuthSigDdhQuery W g e).eval ρ >>= fun y =>
      pure ((truncE (pqAuthSigAndDdhIface.cod g) (.var .zero)).eval (.cons y ρ))) >>= k₁) = _
    rw [hc, bind_assoc]; simp only [pure_bind]
  rw [hTrunc]
  change ((pqAuthSigAndDdhIface.dec g (e.eval ρ) <$>
      (liftM ((PrimBaseSpec + sigAndDdhSpec).query (pqAuthSigAndDdhIface.enc g (e.eval ρ))) :
        OracleComp (PrimBaseSpec + sigAndDdhSpec) _)) >>= _).IsQueryBoundP P M
  rw [bind_map_left, isQueryBoundP_query_bind_iff]
  refine ⟨h.1, fun u => ?_⟩
  obtain ⟨u', hu'⟩ := pqAuthSigAndDdhIface_dec_surj_local g (e.eval ρ)
    ((truncE (pqAuthSigAndDdhIface.cod g) (.var .zero)).eval
      (.cons (pqAuthSigAndDdhIface.dec g (e.eval ρ) u) ρ))
  exact hk _ _ (hu' ▸ h.2 u')

private theorem isCan_query_bind_isQueryBoundP (W : CanonWidths)
    (P : (PrimBaseSpec + sigAndDdhSpec).Domain → Prop) [DecidablePred P]
    (hPCan : ∀ pk1 pk2, P (.inl (.inr (.isCanonical pk1))) ↔ P (.inl (.inr (.isCanonical pk2))))
    {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (PB 32)) (ρ : Env Γ) {β : Type}
    (k₁ k₂ : (pqAuthSigAndDdhIface.cod (.inl (.inl .isCanonical))).denote → OracleComp (PrimBaseSpec + sigAndDdhSpec) β)
    (hk : ∀ a N, (k₂ a).IsQueryBoundP P N → (k₁ a).IsQueryBoundP P N)
    (M : ℕ)
    (h : ((Comp.query (I := pqAuthSigAndDdhIface) (.inl (.inl .isCanonical)) e).eval ρ >>= k₂).IsQueryBoundP P M) :
    ((canonAuTruncQuery W (.inl (.inl .isCanonical)) e).eval ρ >>= k₁).IsQueryBoundP P M := by
  let g : pqAuthSigAndDdhIface.Tag := .inl (.inl .isCanonical)
  change ((pqAuthSigAndDdhIface.dec g (e.eval ρ) <$>
      (liftM ((PrimBaseSpec + sigAndDdhSpec).query (pqAuthSigAndDdhIface.enc g (e.eval ρ))) :
        OracleComp (PrimBaseSpec + sigAndDdhSpec) _)) >>= k₂).IsQueryBoundP P M at h
  rw [bind_map_left, isQueryBoundP_query_bind_iff] at h
  let okB : Bool := decide ((e.eval ρ).length = 32)
  let x' : Bytes := if okB then e.eval ρ else []
  have hEval : (canonAuTruncQuery W g e).eval ρ >>= k₁ =
      ((pqAuthSigAndDdhIface.dec g x' <$>
        (liftM ((PrimBaseSpec + sigAndDdhSpec).query (pqAuthSigAndDdhIface.enc g x')) :
          OracleComp (PrimBaseSpec + sigAndDdhSpec) _)) >>=
        fun y => k₁ (okB && y)) := by
    dsimp only [g, canonAuTruncQuery, Comp.eval]
    simp only [pure_bind, bind_assoc]
    congr 2
  rw [hEval, bind_map_left, isQueryBoundP_query_bind_iff]
  have hPeq : P (pqAuthSigAndDdhIface.enc g x') ↔ P (pqAuthSigAndDdhIface.enc g (e.eval ρ)) :=
    hPCan x' (e.eval ρ)
  refine ⟨h.1.imp (fun hn hp => hn (hPeq.mp hp)) id, fun u0 => ?_⟩
  have hSub : (if P (pqAuthSigAndDdhIface.enc g x') then M - 1 else M) =
      (if P (pqAuthSigAndDdhIface.enc g (e.eval ρ)) then M - 1 else M) :=
    if_ctx_congr hPeq (fun _ => rfl) (fun _ => rfl)
  rw [hSub]
  obtain ⟨u', hu'⟩ := pqAuthSigAndDdhIface_dec_surj_local g (e.eval ρ)
    (okB && pqAuthSigAndDdhIface.dec g x' u0)
  exact hk _ _ (hu' ▸ h.2 u')

private theorem ddh_query_bind_isQueryBoundP (W : CanonWidths)
    (P : (PrimBaseSpec + sigAndDdhSpec).Domain → Prop) [DecidablePred P]
    (hPDdh : ∀ t1 t2, P (.inr (.inr t1)) ↔ P (.inr (.inr t2)))
    {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PB 32) (.prod (PB 32) (PB 32)))) (ρ : Env Γ) {β : Type}
    (k₁ k₂ : (pqAuthSigAndDdhIface.cod (.inr (.inr ()))).denote → OracleComp (PrimBaseSpec + sigAndDdhSpec) β)
    (hk : ∀ a N, (k₂ a).IsQueryBoundP P N → (k₁ a).IsQueryBoundP P N)
    (M : ℕ)
    (h : ((Comp.query (I := pqAuthSigAndDdhIface) (.inr (.inr ())) e).eval ρ >>= k₂).IsQueryBoundP P M) :
    ((canonAuTruncQuery W (.inr (.inr ())) e).eval ρ >>= k₁).IsQueryBoundP P M := by
  let g : pqAuthSigAndDdhIface.Tag := .inr (.inr ())
  change ((pqAuthSigAndDdhIface.dec g (e.eval ρ) <$>
      (liftM ((PrimBaseSpec + sigAndDdhSpec).query (pqAuthSigAndDdhIface.enc g (e.eval ρ))) :
        OracleComp (PrimBaseSpec + sigAndDdhSpec) _)) >>= k₂).IsQueryBoundP P M at h
  rw [bind_map_left, isQueryBoundP_query_bind_iff] at h
  let okB : Bool := decide ((e.eval ρ).1.length = 32) && decide ((e.eval ρ).2.1.length = 32)
  let x' : Bytes × (Bytes × Bytes) := if okB then e.eval ρ else ([], ([], (e.eval ρ).2.2))
  have hEval : (canonAuTruncQuery W g e).eval ρ >>= k₁ =
      ((pqAuthSigAndDdhIface.dec g x' <$>
        (liftM ((PrimBaseSpec + sigAndDdhSpec).query (pqAuthSigAndDdhIface.enc g x')) :
          OracleComp (PrimBaseSpec + sigAndDdhSpec) _)) >>=
        fun y => k₁ (okB && y)) := by
    dsimp only [g, canonAuTruncQuery, Comp.eval]
    simp only [pure_bind, bind_assoc]
    congr 2
  rw [hEval, bind_map_left, isQueryBoundP_query_bind_iff]
  have hPeq : P (pqAuthSigAndDdhIface.enc g x') ↔ P (pqAuthSigAndDdhIface.enc g (e.eval ρ)) :=
    hPDdh ⟨x'.1, x'.2.1, x'.2.2⟩ ⟨(e.eval ρ).1, (e.eval ρ).2.1, (e.eval ρ).2.2⟩
  refine ⟨h.1.imp (fun hn hp => hn (hPeq.mp hp)) id, fun u0 => ?_⟩
  have hSub : (if P (pqAuthSigAndDdhIface.enc g x') then M - 1 else M) =
      (if P (pqAuthSigAndDdhIface.enc g (e.eval ρ)) then M - 1 else M) :=
    if_ctx_congr hPeq (fun _ => rfl) (fun _ => rfl)
  rw [hSub]
  obtain ⟨u', hu'⟩ := pqAuthSigAndDdhIface_dec_surj_local g (e.eval ρ)
    (okB && pqAuthSigAndDdhIface.dec g x' u0)
  exact hk _ _ (hu' ▸ h.2 u')

private theorem canonAuTruncC_bind_isQueryBoundP (W : CanonWidths)
    (P : (PrimBaseSpec + sigAndDdhSpec).Domain → Prop) [DecidablePred P]
    (hP0 : ∀ u, ¬ P (.inl (.inl u)))
    (hPCan : ∀ pk1 pk2, P (.inl (.inr (.isCanonical pk1))) ↔ P (.inl (.inr (.isCanonical pk2))))
    (hPDdh : ∀ t1 t2, P (.inr (.inr t1)) ↔ P (.inr (.inr t2))) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t),
      QueriesIn (AuthSigDdhTagInRange W) c →
      ∀ (ρ : Env Γ) {β : Type}
        (k₁ k₂ : t.denote → OracleComp (PrimBaseSpec + sigAndDdhSpec) β),
        (∀ a N, (k₂ a).IsQueryBoundP P N → (k₁ a).IsQueryBoundP P N) →
        ∀ M, (c.eval ρ >>= k₂).IsQueryBoundP P M →
          ((canonAuTruncC W c).eval ρ >>= k₁).IsQueryBoundP P M
  | _, _, .ret e, _, ρ, _, k₁, k₂, hk, M, h => by
      simp only [canonAuTruncC, mapQueryComp, Comp.eval, pure_bind] at h ⊢
      exact hk (e.eval ρ) M h
  | _, _, .bind c d, hQ, ρ, _, k₁, k₂, hk, M, h => by
      simp only [canonAuTruncC, mapQueryComp, Comp.eval, bind_assoc] at h ⊢
      exact canonAuTruncC_bind_isQueryBoundP W P hP0 hPCan hPDdh c hQ.1 ρ _ _
        (fun x N => canonAuTruncC_bind_isQueryBoundP W P hP0 hPCan hPDdh d hQ.2 (.cons x ρ) k₁ k₂ hk N) M h
  | _, _, .ite b c d, hQ, ρ, _, k₁, k₂, hk, M, h => by
      simp only [canonAuTruncC, mapQueryComp, Comp.eval] at h ⊢
      split_ifs with hb
      · simp only [hb, ↓reduceIte] at h
        exact canonAuTruncC_bind_isQueryBoundP W P hP0 hPCan hPDdh c hQ.1 ρ k₁ k₂ hk M h
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
        exact canonAuTruncC_bind_isQueryBoundP W P hP0 hPCan hPDdh d hQ.2 ρ k₁ k₂ hk M h
  | _, _, .caseOpt e n s, hQ, ρ, _, k₁, k₂, hk, M, h => by
      simp only [canonAuTruncC, mapQueryComp, Comp.eval] at h ⊢
      rcases he : e.eval ρ with _ | v
      · rw [he] at h; exact canonAuTruncC_bind_isQueryBoundP W P hP0 hPCan hPDdh n hQ.1 ρ k₁ k₂ hk M h
      · rw [he] at h; exact canonAuTruncC_bind_isQueryBoundP W P hP0 hPCan hPDdh s hQ.2 (.cons v ρ) k₁ k₂ hk M h
  | _, _, .caseSum e l r, hQ, ρ, _, k₁, k₂, hk, M, h => by
      simp only [canonAuTruncC, mapQueryComp, Comp.eval] at h ⊢
      rcases he : e.eval ρ with vl | vr
      · rw [he] at h; exact canonAuTruncC_bind_isQueryBoundP W P hP0 hPCan hPDdh l hQ.1 (.cons vl ρ) k₁ k₂ hk M h
      · rw [he] at h; exact canonAuTruncC_bind_isQueryBoundP W P hP0 hPCan hPDdh r hQ.2 (.cons vr ρ) k₁ k₂ hk M h
  | _, _, .sample s e, _, ρ, _, k₁, k₂, hk, M, h => by
      have hfwd : pqAuthSigAndDdhIface.fwdU = fun u =>
          (query (spec := PrimBaseSpec + sigAndDdhSpec) (.inl (.inl u)) :
            OracleComp (PrimBaseSpec + sigAndDdhSpec) (unifSpec.Range u)) := rfl
      change (simulateQ pqAuthSigAndDdhIface.fwdU (pqAuthSigAndDdhIface.smp.samp s (e.eval ρ)) >>=
        k₂).IsQueryBoundP P M at h
      change (simulateQ pqAuthSigAndDdhIface.fwdU (pqAuthSigAndDdhIface.smp.samp s (e.eval ρ)) >>=
        k₁).IsQueryBoundP P M
      rw [hfwd, simulateQ_coin_bind_isQueryBoundP_iff_local P hP0] at h ⊢
      exact fun a ha => hk a M (h a ha)
  | _, _, .query g e, hg, ρ, _, k₁, k₂, hk, M, h => by
      rcases g with (t | t) | (m | u)
      · cases t with
        | isCanonical =>
            exact isCan_query_bind_isQueryBoundP W P hPCan e ρ k₁ k₂ hk M h
        | _ =>
            exact truncQ_query_bind_isQueryBoundP W P _ e hg ρ k₁ k₂ hk M h
      · have hc : (canonAuthSigDdhQuery W (.inl (.inr t)) e).eval ρ =
            (Comp.query (I := pqAuthSigAndDdhIface) (.inl (.inr t)) e).eval ρ :=
          CanonComp.canonAuthSigDdhC_eval W (.query (I := pqAuthSigAndDdhIface) (.inl (.inr t)) e) hg ρ
        change ((canonAuthSigDdhQuery W (.inl (.inr t)) e).eval ρ >>= k₁).IsQueryBoundP P M
        rw [hc]; exact (by
          change ((pqAuthSigAndDdhIface.dec (.inl (.inr t)) (e.eval ρ) <$>
              (liftM ((PrimBaseSpec + sigAndDdhSpec).query
                (pqAuthSigAndDdhIface.enc (.inl (.inr t)) (e.eval ρ))) :
                OracleComp (PrimBaseSpec + sigAndDdhSpec) _)) >>= _) |>.IsQueryBoundP P M at h ⊢
          rw [bind_map_left, isQueryBoundP_query_bind_iff] at h ⊢
          exact ⟨h.1, fun u => hk _ _ (h.2 u)⟩)
      · exact truncQ_query_bind_isQueryBoundP W P (.inr (.inl m)) e hg ρ k₁ k₂ hk M h
      · cases u
        exact ddh_query_bind_isQueryBoundP W P hPDdh e ρ k₁ k₂ hk M h
  | _, _, .iter n e body, hQ, ρ, _, k₁, k₂, hk, M, h => by
      simp only [canonAuTruncC, mapQueryComp, Comp.eval] at h ⊢
      exact iterM_bind_isQueryBoundP_local P
        (fun a => (canonAuTruncC W body).eval (.cons a ρ))
        (fun a => body.eval (.cons a ρ))
        (fun a _ c₁ c₂ hc => canonAuTruncC_bind_isQueryBoundP W P hP0 hPCan hPDdh body hQ (.cons a ρ) c₁ c₂ hc)
        n (e.eval ρ) k₁ k₂ hk M h
  | _, _, .findM K l p, hQ, ρ, _, k₁, k₂, hk, M, h => by
      simp only [canonAuTruncC, mapQueryComp, Comp.eval] at h ⊢
      exact findML_bind_isQueryBoundP_local P
        (fun a => (canonAuTruncC W p).eval (.cons a ρ))
        (fun a => p.eval (.cons a ρ))
        (fun a _ c₁ c₂ hc => canonAuTruncC_bind_isQueryBoundP W P hP0 hPCan hPDdh p hQ (.cons a ρ) c₁ c₂ hc)
        ((l.eval ρ).take K) k₁ k₂ hk M h
  | _, _, .anyM K l p, hQ, ρ, _, k₁, k₂, hk, M, h => by
      simp only [canonAuTruncC, mapQueryComp, Comp.eval] at h ⊢
      exact anyML_bind_isQueryBoundP_local P
        (fun a => (canonAuTruncC W p).eval (.cons a ρ))
        (fun a => p.eval (.cons a ρ))
        (fun a _ c₁ c₂ hc => canonAuTruncC_bind_isQueryBoundP W P hP0 hPCan hPDdh p hQ (.cons a ρ) c₁ c₂ hc)
        ((l.eval ρ).take K) k₁ k₂ hk M h
  | _, _, .mapM K l g, hQ, ρ, _, k₁, k₂, hk, M, h => by
      simp only [canonAuTruncC, mapQueryComp, Comp.eval] at h ⊢
      exact mapML_bind_isQueryBoundP_local P
        (fun a => (canonAuTruncC W g).eval (.cons a ρ))
        (fun a => g.eval (.cons a ρ))
        (fun a _ c₁ c₂ hc => canonAuTruncC_bind_isQueryBoundP W P hP0 hPCan hPDdh g hQ (.cons a ρ) c₁ c₂ hc)
        ((l.eval ρ).take K) k₁ k₂ hk M h
  | _, _, .consumeFirstM K l p mk, hQ, ρ, _, k₁, k₂, hk, M, h => by
      simp only [canonAuTruncC, mapQueryComp, Comp.eval] at h ⊢
      exact consumeFirstML_bind_isQueryBoundP_local P
        (fun a => (canonAuTruncC W p).eval (.cons a ρ))
        (fun a => p.eval (.cons a ρ))
        (fun a => mk.eval (.cons a ρ))
        (fun a _ c₁ c₂ hc => canonAuTruncC_bind_isQueryBoundP W P hP0 hPCan hPDdh p hQ (.cons a ρ) c₁ c₂ hc)
        ((l.eval ρ).take K) k₁ k₂ hk M h
  | _, _, .foldM K l z g, hQ, ρ, _, k₁, k₂, hk, M, h => by
      simp only [canonAuTruncC, mapQueryComp, Comp.eval] at h ⊢
      exact foldML_bind_isQueryBoundP_local P
        (fun a acc => (canonAuTruncC W g).eval (.cons a (.cons acc ρ)))
        (fun a acc => g.eval (.cons a (.cons acc ρ)))
        (fun a acc _ c₁ c₂ hc =>
          canonAuTruncC_bind_isQueryBoundP W P hP0 hPCan hPDdh g hQ (.cons a (.cons acc ρ)) c₁ c₂ hc)
        ((l.eval ρ).take K) (z.eval ρ) k₁ k₂ hk M h

private theorem canonAuTruncHandler_bind_isQueryBoundP {κ : Type} {G : OracleSpec κ}
    {C : GameCodec pqAtomicSig G} (W : CanonWidths)
    (P : (PrimBaseSpec + sigAndDdhSpec).Domain → Prop) [DecidablePred P]
    (hP0 : ∀ u, ¬ P (.inl (.inl u)))
    (hPCan : ∀ pk1 pk2, P (.inl (.inr (.isCanonical pk1))) ↔ P (.inl (.inr (.isCanonical pk2))))
    (hPDdh : ∀ t1 t2, P (.inr (.inr t1)) ↔ P (.inr (.inr t2)))
    {σ : Ty pqAtomicSig} (hnd : Comp pqAtomicOps pqAuthSigAndDdhIface [σ, C.Q] (.prod C.R σ))
    (hQ : QueriesIn (AuthSigDdhTagInRange W) hnd)
    {α β : Type} (oa : OracleComp (unifSpec + G) α) :
    ∀ (s : σ.denote) (k₁ k₂ : α × σ.denote → OracleComp (PrimBaseSpec + sigAndDdhSpec) β),
      (∀ p N, (k₂ p).IsQueryBoundP P N → (k₁ p).IsQueryBoundP P N) →
      ∀ M, ((simulateQ (handlerImpl (I := pqAuthSigAndDdhIface) (C := C) hnd) oa).run s >>=
          k₂).IsQueryBoundP P M →
        (((simulateQ (handlerImpl (I := pqAuthSigAndDdhIface) (C := C) (canonAuTruncC W hnd)) oa).run s >>= k₁).IsQueryBoundP P M) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
      intro s k₁ k₂ hk M h
      simp only [simulateQ_pure, StateT.run_pure] at h ⊢
      exact hk (a, s) M h
  | query_bind q mx ih =>
      intro s k₁ k₂ hk M h
      rw [run_simulateQ_stateT_query_bind, bind_assoc] at h ⊢
      rcases q with u | t
      · have hL : ∀ h0 : Comp pqAtomicOps pqAuthSigAndDdhIface [σ, C.Q] (.prod C.R σ),
            ((handlerImpl (I := pqAuthSigAndDdhIface) (C := C) h0) (.inl u)).run s =
              (fun r => (r, s)) <$>
                (liftM ((PrimBaseSpec + sigAndDdhSpec).query (.inl (.inl u))) :
                  OracleComp (PrimBaseSpec + sigAndDdhSpec) (unifSpec.Range u)) := by
          intro h0
          change (StateT.lift (pqAuthSigAndDdhIface.fwdU u)).run s = _
          have hu : pqAuthSigAndDdhIface.fwdU u =
              (query (spec := PrimBaseSpec + sigAndDdhSpec) (.inl (.inl u)) :
                OracleComp (PrimBaseSpec + sigAndDdhSpec) (unifSpec.Range u)) := rfl
          rw [hu, StateT.run_lift]
          simp [map_eq_bind_pure_comp]
        rw [hL hnd, bind_map_left, isQueryBoundP_query_bind_iff] at h
        rw [hL (canonAuTruncC W hnd), bind_map_left, isQueryBoundP_query_bind_iff]
        simp only [hP0 u, not_false_eq_true, true_or, ↓reduceIte, true_and] at h ⊢
        exact fun r => ih r s k₁ k₂ hk M (h r)
      · dsimp only [handlerImpl, StateT.run, StateT.mk] at h ⊢
        simp only [bind_assoc, pure_bind] at h ⊢
        exact canonAuTruncC_bind_isQueryBoundP W P hP0 hPCan hPDdh hnd hQ
          (.cons s (.cons (C.qenc t) .nil)) _ _
          (fun p N => ih (C.rdec t p.1) p.2 k₁ k₂ hk N) M h

/-- **Exact `IsQueryBoundP` preservation under `canonAuTruncR`** for any coin-ignoring,
payload-independent (tag-only on `.isCanonical`/`.ddh`) query predicate `P`. -/
theorem canonAuTruncR_eval_isQueryBoundP {κ : Type} {G : OracleSpec κ}
    {C : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig} (W : CanonWidths)
    (P : (PrimBaseSpec + sigAndDdhSpec).Domain → Prop) [DecidablePred P]
    (hP0 : ∀ u, ¬ P (.inl (.inl u)))
    (hPCan : ∀ pk1 pk2, P (.inl (.inr (.isCanonical pk1))) ↔ P (.inl (.inr (.isCanonical pk2))))
    (hPDdh : ∀ t1 t2, P (.inr (.inr t1)) ↔ P (.inr (.inr t2)))
    (R : CostedReduction pqAtomicOps pqAuthSigAndDdhIface G C rIn aIn aOut out)
    (hQ : RedQueriesIn (AuthSigDdhTagInRange W) R)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) {M : ℕ}
    (hR : IsQueryBoundP (spec := PrimBaseSpec + sigAndDdhSpec) (R.eval Adv x) P M) :
    IsQueryBoundP (spec := PrimBaseSpec + sigAndDdhSpec) ((canonAuTruncR W R).eval Adv x) P M := by
  unfold CostedReduction.eval CostedReduction.impl at hR ⊢
  dsimp only [canonAuTruncR, mapQueryRed] at hR ⊢
  change ((canonAuTruncC W R.init).eval (.cons x .nil) >>= _).IsQueryBoundP P M
  rw [← bind_pure ((canonAuTruncC W R.init).eval (.cons x .nil) >>= _)]
  rw [← bind_pure (R.init.eval (.cons x .nil) >>= _)] at hR
  simp only [bind_assoc] at hR ⊢
  exact canonAuTruncC_bind_isQueryBoundP W P hP0 hPCan hPDdh R.init hQ.init (.cons x .nil) _ _
    (fun p N => canonAuTruncHandler_bind_isQueryBoundP W P hP0 hPCan hPDdh R.handle hQ.handle
      (Adv p.1) p.2 _ _
      (fun q K => canonAuTruncC_bind_isQueryBoundP W P hP0 hPCan hPDdh R.finish hQ.finish
        (.cons q.2 (.cons q.1 .nil)) pure pure (fun _ _ hz => hz) K) N) M hR

private theorem au_tsig_clamp_eval_queryCaps_abstract {S : Setup}
    {pk : Bytes} (hpk : SigInHonest pk) {oa : OracleComp (unifSpec + authSpec S) Bool}
    {P : (PrimBaseSpec + sigAndDdhSpec).Domain → Prop} [DecidablePred P] {M : ℕ}
    (R : CostedReduction pqAtomicOps pqAuthSigAndDdhIface (authSpec S) (authCodec S)
      (PB 32) .unit .bool (.prod (PB 1569) (PB 64)))
    (hRaw : IsQueryBoundP (spec := PrimBaseSpec + sigAndDdhSpec)
      (R.eval (fun _ => oa) pk) P M) :
    IsQueryBoundP (spec := PrimBaseSpec + sigAndDdhSpec)
      ((clampIn1 R).eval (fun _ => oa) pk) P M := by
  rw [clampIn1_eval _ _ (clampFixedBounded_sig hpk)]
  exact hRaw

private theorem au_tsig_clamp_eval_queryCaps (S : Setup) (b : QueryBudget)
    (pk : Bytes) (hpk : SigInHonest pk)
    (oa : OracleComp (unifSpec + authSpec S) Bool)
    (hAdvOK : UnboundedAssembly.AuthAdvOK S b oa)
    (j : Fin 3) :
    IsQueryBoundP (spec := PrimBaseSpec + sigAndDdhSpec)
      ((clampIn1 (a1s2KindProgH S b)).eval (fun _ => oa) pk)
      (fun t => assocPred (sigChalPreds j) t = true)
      (![2 * min S.N_spk_tot S.N_recv, authGdhQueryBudget S b, gdhPrimQueryBudget S b] j) := by
  let A : BoundedAdv (AuthAdversary S) b := ⟨⟨oa⟩, hAdvOK⟩
  refine au_tsig_clamp_eval_queryCaps_abstract hpk (a1s2KindProgH S b) ?_
  rcases j with ⟨_ | _ | _ | k, hk⟩
  · refine isQueryBoundP_mono_pred _ (fun t ht => ?_) (a1s2KindProgH_sigBounded S b A pk)
    rcases t with (_ | _) | (_ | _) <;> exact ht
  · refine isQueryBoundP_mono_pred _ (fun t ht => ?_) (a1s2KindProgH_ddhBounded S b A pk)
    rcases t with (_ | _) | (_ | _) <;> exact ht
  · refine isQueryBoundP_mono_pred _ (fun t ht => ?_)
      (a1s2KindProgH_primBounded_gdhPrimQueryBudget S b A pk)
    rcases t with (_ | _) | (_ | _) <;> exact ht
  · omega

private theorem reSampR_canonAuTruncR_eval_isQueryBoundP {κ : Type} {G : OracleSpec κ}
    {C : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig}
    {w : ℕ} (hw0 : 0 < w)
    (P : (PrimBaseSpec + sigAndDdhSpec).Domain → Prop) [DecidablePred P]
    (hP0 : ∀ u, ¬ P (.inl (.inl u)))
    (hPCan : ∀ pk1 pk2, P (.inl (.inr (.isCanonical pk1))) ↔ P (.inl (.inr (.isCanonical pk2))))
    (hPDdh : ∀ t1 t2, P (.inr (.inr t1)) ↔ P (.inr (.inr t2)))
    (R0 : CostedReduction pqAtomicOps pqAuthSigAndDdhIface G C rIn aIn aOut out)
    (hInR : RedQueriesIn (AuthSigDdhTagInRange tightWidths) R0)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) {M : ℕ}
    (hEv : IsQueryBoundP (spec := PrimBaseSpec + sigAndDdhSpec) (R0.eval Adv x) P M) :
    IsQueryBoundP (spec := PrimBaseSpec + sigAndDdhSpec)
      ((reSampR (pqBaseSampFn w hw0) (canonAuTruncR tightWidths R0)).eval Adv x) P M :=
  reSampR_eval_isQueryBoundP (pqBaseSampFn w hw0) (pqBaseSampFn_deq w hw0)
    (fun _ => rfl) P hP0 (canonAuTruncR tightWidths R0) Adv x
    (canonAuTruncR_eval_isQueryBoundP tightWidths P hP0 hPCan hPDdh R0 hInR Adv x hEv)

/-- **Unconditional challenger query caps on `(canonAuTSigR S b w hw0).eval`** (valid at ALL `w, n`,
including Regime B `w = 192, n = 2 ^ 130`!). -/
theorem au_tsig_eval_queryCaps (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w)
    (pk : Bytes) (hpk : SigInHonest pk)
    (oa : OracleComp (unifSpec + authSpec S) Bool)
    (hAdvOK : UnboundedAssembly.AuthAdvOK S b oa)
    (j : Fin 3) :
    IsQueryBoundP (spec := PrimBaseSpec + sigAndDdhSpec)
      ((canonAuTSigR S b w hw0).eval (fun _ => oa) pk)
      (fun t => assocPred (sigChalPreds j) t = true)
      (![2 * min S.N_spk_tot S.N_recv, authGdhQueryBudget S b, gdhPrimQueryBudget S b] j) := by
  unfold canonAuTSigR
  exact reSampR_canonAuTruncR_eval_isQueryBoundP hw0
    (fun t => assocPred (sigChalPreds j) t = true)
    (fun _ => Bool.noConfusion)
    (fun _ _ => by fin_cases j <;> rfl)
    (fun _ _ => by fin_cases j <;> rfl)
    (clampIn1 (a1s2KindProgH S b))
    (redQueriesIn_clampIn1 _ _ (a1s2H_inRange S b))
    (fun _ => oa) pk
    (au_tsig_clamp_eval_queryCaps S b pk hpk oa hAdvOK j)

end QueryCapsSection

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigTruncReach
