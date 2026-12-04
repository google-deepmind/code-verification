/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigTruncPhase  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntSim
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuHeadlineT  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigTruncCerts  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigTruncHonCerts  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigTruncCaps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigTruncReach  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigTruncHonResp  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqAuthSigDX  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGapDhReach  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthChalLeaf  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTruncFitsW  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArmHolesQ  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkIntRes  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiInitFin  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiQueryCaps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthKernelSim  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.GsuppFiniteA  -- proof-setup: allow-public-import
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.CostAlg.CompSites
import Computational.Proofs.ReductionDsl.CostAlg.CompSitesV
import Computational.Proofs.ReductionDsl.CostAlg.IoWork
import Computational.Proofs.WordRAM.Compile.Guard
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.PqMFSampR
import Computational.Proofs.WordRAM.Compile.StatefulChal
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.Compile.PqMFTable
import Computational.Proofs.WordRAM.Compile.PqAuthMFTable
import Computational.Proofs.WordRAM.Compile.PqMFTightAuth
import Computational.Proofs.WordRAM.Compile.PqMFTightAuthCodec
import Computational.Proofs.WordRAM.Compile.PqMFNodesKeyInd
import Computational.Proofs.WordRAM.Compile.PqMFNodesAuth1
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.InlineOps
import Computational.Proofs.WordRAM.Compile.InlineBlobEq
import Computational.Proofs.WordRAM.Compile.LoopBaseExt
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.CompXBExactV
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.CompileCodec2
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt
import Computational.Proofs.WordRAM.Compile.Touched.ExprComp
import Computational.Proofs.WordRAM.Compile.Touched.Queries
import Computational.Proofs.WordRAM.Compile.Touched.Samplers
import Computational.Proofs.WordRAM.Compile.Touched.CompLoops
import Computational.Proofs.WordRAM.Compile.Touched.NativePhase
import Computational.Proofs.WordRAM.DslBitCodecProofs
import Computational.Proofs.WordRAM.DslWordCodecProofs
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain
import Computational.Proofs.WordRAM.Form1.RestrictSupport
import Computational.Proofs.WordRAM.Session.WireTransport
import Computational.Proofs.WordRAM.Native.PqAnsBridge
import Computational.Proofs.WordRAM.Native.PqQuerySer
import Computational.Proofs.WordRAM.Native.PqPhaseLaySer
import Computational.Proofs.WordRAM.Native.DesTag
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.PqPhaseCodec
import Computational.Proofs.WordRAM.Native.PqPhaseCodecAt
import Computational.Proofs.WordRAM.Native.SerI
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Form1.ByteRange
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful
import Computational.Proofs.WordRAM.Form1.AuthNoDhSecrets
import Computational.Proofs.WordRAM.Form1.PqTagCapLeavesClosed
import Computational.Proofs.WordRAM.Form1.Pqxdh.Desc
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonTruncE
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonGsuppTransfer
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhLeafOK
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuthLeafOK
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthC3aRes
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSharedArmsReach
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArmHoles
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiGdhPhase
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonQueryCaps
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhBoundsH
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhChalBoundsH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshake
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshakeGapDh
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeySig
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshakeHoist
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDhProofs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeyGapDhBounds
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndCore
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostRo

/-!
# End-to-End Closers for `#14 PQ-AU-SIM-sig` & `#4 PQ-AU-RES-sig` (`AuthSigSimRes`)

Untrusted proof module (`std3` axioms only, `0` heartbeat/recursion raises). Closes:
1. **`#14 PQ-AU-SIM-sig`**: unconditional `au_tsig_kernel`, `au_tsig_dom`, and
   `au_tsig_kernel_pqMFRedsT` on `canonAuTruncR tightWidths (clampIn1 (a1s2KindProgH S b))` /
   `canonAuthHeadlineRedsT.sig`;
2. **`#4 PQ-AU-RES-sig`**: unconditional `authSigQCT_proved : AuthSigQCT S` and
   `authSigCHT_proved : AuthSigCHT S` on `canonAuthHeadlineRedsT.sig`;
3. **Named Dual-Regime Real-Hook Witnesses**: `authSigSimRes_witness_regimeA_w64_n20` (`w = 64,
   n = 2 ^ 20`) and `ramWireMax`-free `authSigSimRes_witness_regimeB_w192_n130` (`w = 192, n = 2 ^ 130`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigSimRes

open Computational.Proofs.WordRAM.Compile.StatefulChal (answersIn_implA)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntSim (kernel_eq_phasesR_reach2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigTruncPhase (auTSigDelta0 auTSigDelta1
  auTSigDeltaInit auTSigHm auTSig_fin_core auTSig_init_core auTSig_step_core
  pk_len_le_200000_of_wireMax)
open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec RAMMacros RAMSnapshot ShortAnsAt ramWireMax
  stepFuel)
open _root_.ReductionDsl (Comp Env Iface Ops Sig Ty pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthAdversary AuthQuery BoundedAdv Bytes QueryBudget Setup authSpec
  gdhPrimQueryBudget)
open _root_.SignalPqxdh.Costed (authCodec)
open _root_.SignalPqxdh.Security (authGdhQueryBudget authKindCounts authQueryKind)
open _root_.SignalPqxdh.Security.RAM (authGame sigWire)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (a1s2KindFinish
  a1s2KindInit a1s2ShadowStTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH (a1s2KindHandleH
  a1s2KindProgH)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bytes_len)
open Computational.Proofs.WordRAM.Compile.CompileRed (compilePhase phaseFuel)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries GuardedQueriesWithin compQFit
  compileRedB wireEval_queriesWithin)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp numRegs wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Compile.StatefulChal (implA)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (phaseOKG_mono_rel)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiSdJ kiSdWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkIntRes (evalRAMPhase_honest_of_phaseOKG_short_wireIso
  guardedQueriesWithin_mono ramPhaseHaltsAt_of_phaseOKG_short_wireIso
  ramPhaseHaltsAt_of_phaseOKG_short_wireIso_out)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev (AuSigShortDom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT (canonAuTSigNatRCG canonAuTSigR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuHeadlineT (AuthSigCHT AuthSigQCT
  canonAuthHeadlineRedsT canonAuthHeadlineRedsT_of_ge64)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (ansBridgeReSamp pqAuthSigDdhWireSecW
  tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (AuthSigDdhDomShort CanonDom1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (pqAuthSigDdh_tight_wireCompat)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (KernelSim1 pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (shortAnsAt_wireIso_iff)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArmHoles (armGood)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthChalLeaf (isGameKind0B isGameKindNonzeroB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampIn1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge (handleChainHaltsByKind_of_inv)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (canonAuthHeadlineFuels
  canonAuthSplitNums)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec (canonSpace
  sigDdhAnsHonest_shortAnsAt)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (pqCanonQFix pqCanonQKind)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (pqCanonHB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthSigDdhCapG nativeAnsAG
  pqECNatAuthSigDdhCapG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded
  RAMHandleChainHaltsByKind RAMHandleChainHonestResp RAMHandleLoopHonestResp SigDdhAnsHonest
  SigInHonest UnboundedAuthSide authNIO isGameKind isQueryBoundP_mono_pred pqChalAnsBudget
  sigChalPreds)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthSigDdhAnsBridge)
open Computational.Proofs.WordRAM.Native.PqPhaseCodecAt (NatInv2Kind)

open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (authBoundedAdv_advGameBounded)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT (canonAuTruncR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigTruncCerts (AuthSigSideNoWireMax auSigCapG30k
  auTSigAns canonAuTSig_finish_nq_le canonAuTSig_handle_nq_le canonAuTSig_init_nq_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigTruncHonCerts (AuTSigHonestSt)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigTruncCaps (b_q_total_le_two_pow_192)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigTruncReach (AuSigReach2 auSigReach2_finish
  auSigReach2_init auSigReach2_step auSig_shortAnsAt_to_auTSigAns auSig_shortAnsAt_to_capG30k
  au_tsig_canonDom1 au_tsig_dom_shortDom au_tsig_eval_queryCaps guardedQueriesWithin_anti_ans_q
  guardedQueriesWithin_unit_of_zero_and_isRight res1_assoc_queryCaps_of_kernelSim1_short_q)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigTruncHonResp (auTSig_honInit_gsupp
  auTSig_honStep auTSig_supportWhere_subset_honGsupp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqAuthSigDX (AuSigStShortT
  auSigStShortT_handle_canon auSigStShortT_init_canon auTSigStepXOK_proved)

attribute [local irreducible] a1s2KindInit a1s2KindHandleH a1s2KindFinish canonAuthSplitNums

/-! ### `(k, rem)` 2-Kind State/Reachability Wrappers & Zero-Raise `#14` / `#4` Headline Closers -/

@[expose] def auTSigInv {S : Setup} {b : QueryBudget} {w n : ℕ} (hw0 : 0 < w)
    (k : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs)
    (s : a1s2ShadowStTy.denote) : Prop :=
  rem 0 ≤ authKindCounts b 0 ∧
  rem 1 ≤ authKindCounts b 1 ∧
  (authKindCounts b 0 - rem 0) + (authKindCounts b 1 - rem 1) + k ≤ b.q_total ∧
  NatInv2Kind w sEnc (pqCanonHB w (authNIO n)) (auTSigDeltaInit S b w hw0 n)
    (auTSigDelta0 S b n) (auTSigDelta1 S b n)
    (authKindCounts b 0 - rem 0) (authKindCounts b 1 - rem 1)
    (auTSigHm S b n) a1s2ShadowStTy snap s

/-- Conjoined 2-kind reachability invariant carrying BOTH `AuSigReach2` AND `AuSigStShortT`! -/
@[expose] def auTSigReach {b : QueryBudget} {n : ℕ}
    (k : ℕ) (rem : Fin 2 → ℕ) (s : a1s2ShadowStTy.denote) : Prop :=
  rem 0 ≤ authKindCounts b 0 ∧
  rem 1 ≤ authKindCounts b 1 ∧
  (authKindCounts b 0 - rem 0) + (authKindCounts b 1 - rem 1) + k ≤ b.q_total ∧
  AuSigReach2 b n ((authKindCounts b 0 - rem 0) + (authKindCounts b 1 - rem 1)) s ∧
  AuSigStShortT s

private theorem rem_step_counts {S : Setup} (b : QueryBudget) {k : ℕ} {rem : Fin 2 → ℕ}
    {t : AuthQuery S} {kk : Fin 2}
    (hkind : (authGame S).kind t = kk.val) (hrem : 0 < rem kk)
    (hr0 : rem 0 ≤ authKindCounts b 0) (hr1 : rem 1 ≤ authKindCounts b 1)
    (hsum : (authKindCounts b 0 - rem 0) + (authKindCounts b 1 - rem 1) + (k + 1) ≤ b.q_total) :
    let c0 := authKindCounts b 0 - rem 0
    let c1 := authKindCounts b 1 - rem 1
    let rem' := Function.update rem kk (rem kk - 1)
    c0 + c1 < b.q_total ∧
    ((authGame S).kind t = 0 → c0 < authKindCounts b 0) ∧
    ((authGame S).kind t ≠ 0 → c1 < authKindCounts b 1) ∧
    rem' 0 ≤ authKindCounts b 0 ∧
    rem' 1 ≤ authKindCounts b 1 ∧
    (authKindCounts b 0 - rem' 0) + (authKindCounts b 1 - rem' 1) + k ≤ b.q_total ∧
    authKindCounts b 0 - rem' 0 = c0 + (if (authGame S).kind t = 0 then 1 else 0) ∧
    authKindCounts b 1 - rem' 1 = c1 + (if (authGame S).kind t = 0 then 0 else 1) := by
  fin_cases kk
  · simp only [Fin.zero_eta] at hkind hrem ⊢
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have hu0 : Function.update rem 0 (rem 0 - 1) 0 = rem 0 - 1 := Function.update_self 0 _ rem
    have hu1 : Function.update rem 0 (rem 0 - 1) 1 = rem 1 :=
      Function.update_of_ne h01.symm _ rem
    rw [hu0, hu1]
    have hkind0 : (authGame S).kind t = 0 := hkind
    simp only [hkind0, ↓reduceIte]
    refine ⟨by omega, fun _ => by omega, fun hne => absurd rfl hne, by omega, hr1, by omega,
      by omega, by omega⟩
  · simp only [Fin.mk_one] at hkind hrem ⊢
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hu1 : Function.update rem 1 (rem 1 - 1) 1 = rem 1 - 1 := Function.update_self 1 _ rem
    have hu0 : Function.update rem 1 (rem 1 - 1) 0 = rem 0 :=
      Function.update_of_ne h10.symm _ rem
    rw [hu0, hu1]
    have hne : (authGame S).kind t ≠ 0 := by
      have : (authGame S).kind t = 1 := hkind
      omega
    simp only [hne, ↓reduceIte]
    refine ⟨by omega, False.elim, fun _ => by omega, hr0, by omega, by omega,
      by omega, by omega⟩

private theorem sigInHonest_encode_le_authNIO {n : ℕ} {pk : Bytes} (hpk : SigInHonest pk) :
    (BitCodec.encode pk).length ≤ authNIO n := by
  have h32 : pk.length ≤ 32 := hpk
  rw [encode_bytes_len]
  have h20 : 2 ^ 20 ≤ authNIO n := by unfold authNIO; exact Nat.le_max_right _ _
  omega

private theorem allGameQueries_encQ_of_fit_local {S : Setup} {n : ℕ}
    {oa : OracleComp (unifSpec + authSpec S) Bool} (hFit : AllGameQueriesFit n oa) :
    AllGameQueries (fun t => ((authGame S).encQ t).length ≤ n) oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind t mx ih =>
      rcases t with u | q
      · exact fun v => ih v (hFit v)
      · exact ⟨hFit.1, fun r => ih r (hFit.2 r)⟩

private theorem auTSig_reach_step_cb (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : AuthSigSideNoWireMax S b w n) (hw0 : 0 < w) (hnMax : n ≤ ramWireMax)
    (k : ℕ) (rem : Fin 2 → ℕ) (s : a1s2ShadowStTy.denote)
    (t : AuthQuery S) (kk : Fin 2)
    (hQt : ((authGame S).encQ t).length ≤ n)
    (hkk : (authGame S).kind t = kk.val) (hrem : 0 < rem kk)
    (hRc : auTSigReach (b := b) (n := n) (k + 1) rem s)
    {v : (authCodec S).R.denote × a1s2ShadowStTy.denote}
    (hv : v ∈ gsupp (kiSdJ w hw0) (auTSigAns w hw0)
      (wireEval (canonAuTSigR S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil)))) :
    auTSigReach (b := b) (n := n) k (Function.update rem kk (rem kk - 1)) v.2 := by
  obtain ⟨hr0, hr1, hsum, hR2, hSt⟩ := hRc
  obtain ⟨hlt, _, _, hr0', hr1', hsum', he0, he1⟩ := rem_step_counts b hkk hrem hr0 hr1 hsum
  refine ⟨hr0', hr1', hsum', ?_,
    auSigStShortT_handle_canon S b hs.1.1 hs.1.2 hw0 hnMax (b_q_total_le_two_pow_192 hs) s hSt t hQt hv⟩
  rw [he0, he1, show (authKindCounts b 0 - rem 0 + if (authGame S).kind t = 0 then 1 else 0) +
    (authKindCounts b 1 - rem 1 + if (authGame S).kind t = 0 then 0 else 1) =
    (authKindCounts b 0 - rem 0 + (authKindCounts b 1 - rem 1)) + 1 by split_ifs <;> omega]
  exact ((auSigReach2_step hs hlt s hR2 t hQt).1 v hv).1

set_option linter.style.haveILetI false in
/-- **Unconditional `KernelSim1` on `canonAuTruncR` (`auTSig_kernel_adv`)** under `UnboundedAuthSide`! -/
theorem auTSig_kernel_adv (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n)
    (oa : OracleComp (unifSpec + authSpec S) Bool)
    (hAdv : AdvGameBounded (sigWire (authGame S)).game b.q_total (authKindCounts b) n oa)
    (pk : Bytes) (hpk : ((sigWire (authGame S)).cIn.encode pk).length ≤ authNIO n) :
    KernelSim1 (pqAuthSigDdhWireSecW tightWidths) (pqBaseSampFn w (by have := hs.1.1; omega))
      (nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG authAnsCap))
      (canonAuTruncR tightWidths (clampIn1 (a1s2KindProgH S b)))
      (sigWire (authGame S)) (canonAuthHeadlineRedsT S b w n).sig w b.q_total oa pk := by
  have hSide := AuthSigSideNoWireMax.of_unbounded hs
  have hw64 : 64 ≤ w := hs.1.1
  have hnMax : n ≤ ramWireMax := hs.2.2.1
  let hw0 : 0 < w := by have := hSide.1.1; omega
  let B_ws := pqAuthSigDdhWireSecW tightWidths
  let f := pqBaseSampFn w hw0
  letI := B_ws.domCodec
  letI := B_ws.pairCodec
  letI := (B_ws.reSamp f).domCodec
  letI := (B_ws.reSamp f).pairCodec
  rw [canonAuthHeadlineRedsT_of_ge64 S b hw64 n]
  have hRe : auTSigAns w hw0 =
      nativeAnsAG (ansBridgeReSamp pqAuthSigDdhAnsBridge f)
        (auAuthSigDdhCapG authAnsCap) := rfl
  have hRe0 : nativeAnsAG (ansBridgeReSamp pqAuthSigDdhAnsBridge f)
        (auAuthSigDdhCapG authAnsCap) =
      nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG authAnsCap) := by
    funext g x y; rcases g with _ | (_ | ⟨⟩) <;> rfl
  have hAnsEq : auTSigAns w hw0 = nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG authAnsCap) :=
    hRe.trans hRe0
  have hQ0 : IsQueryBoundP oa (fun q => isGameKind0B (authGame S) q = true) (authKindCounts b 0) :=
    isQueryBoundP_mono_pred oa
      (fun q hq => by rcases q with _ | t <;> [cases hq; exact hq])
      (hAdv.2.1 0)
  have hQ1 : IsQueryBoundP oa (fun q => isGameKindNonzeroB (authGame S) q = true)
      (authKindCounts b 1) := by
    refine isQueryBoundP_mono_pred oa (fun q hq => ?_) (hAdv.2.1 1)
    rcases q with _ | t
    · cases hq
    · simp only [isGameKindNonzeroB, decide_eq_true_eq] at hq
      have hlt : (authGame S).kind t < 2 := (authQueryKind t).isLt
      have hk1 : (authGame S).kind t = 1 := by omega
      simp only [isGameKind, decide_eq_true_eq]
      exact hk1
  have hG := allGameQueries_encQ_of_fit_local hAdv.2.2
  let nIO := authNIO n
  let F := canonAuthHeadlineFuels S b n
  let rc := canonAuTSigNatRCG S b hw64 n F
  let R := canonAuTSigR S b w hw0
  let ws := (sigWire (authGame S)).withBridge (wireBridgeT (kiSdJ w hw0))
  have hws_game : ws.game = authGame S := rfl
  have hpk200 := pk_len_le_200000_of_wireMax hnMax hpk
  obtain ⟨hRI, _, _, _, _⟩ := auSigReach2_init hSide pk hpk
  unfold KernelSim1 Computational.Proofs.WordRAM.Form1.Pqxdh.Link.KernelSim1Aux
  rw [← hAnsEq]
  exact kernel_eq_phasesR_reach2 R w RAMMacros.none sEnc (auTSigAns w hw0)
    (fun t => ((authGame S).encQ t).length ≤ n)
    (compilePhase w (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap) rc.init R.init)
    (compilePhase w (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap) rc.step R.handle)
    (compilePhase w (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap) rc.fin R.finish)
    (phaseFuel 35 rc.init R.init)
    (phaseFuel 35 rc.step R.handle)
    (phaseFuel 35 rc.fin R.finish)
    F.sigKs ws
    (fun c0 c1 snap s => NatInv2Kind w sEnc (pqCanonHB w nIO) (auTSigDeltaInit S b w hw0 n)
      (auTSigDelta0 S b n) (auTSigDelta1 S b n) c0 c1 (auTSigHm S b n) R.σ snap s)
    (fun c0 c1 s => AuSigReach2 b n (c0 + c1) s ∧ AuSigStShortT s)
    pk b.q_total (authKindCounts b 0) (authKindCounts b 1)
    (fun v hv => ⟨hRI v hv, auSigStShortT_init_canon S b hw0 pk hv⟩)
    (fun c0 c1 s t hklt _ _ _ _ ht ⟨hR2, hSt⟩ v hv => by
      rw [hws_game]
      refine ⟨?_, auSigStShortT_handle_canon S b hw64 hSide.1.2 hw0 hnMax
        (b_q_total_le_two_pow_192 hSide) s hSt t ht hv⟩
      rw [show (c0 + if (authGame S).kind t = 0 then 1 else 0) +
          (c1 + if (authGame S).kind t = 0 then 0 else 1) = (c0 + c1) + 1 by
        split_ifs <;> omega]
      exact ((auSigReach2_step hSide hklt s hR2 t ht).1 v hv).1)
    (auTSig_init_core hSide pk hpk hpk200).1
    (fun c0 c1 t snap s hklt hc0 hc1 hk0 hk1 ht hInv ⟨hR2, hSt⟩ => by
      rw [hws_game] at hk0 hk1 ⊢
      have hStepX := auTSigStepXOK_proved S b hw64 hSide.1.2 hw0 hnMax
        (b_q_total_le_two_pow_192 hSide) s hSt t ht
      exact (auTSig_step_core hSide hc0 hc1 hklt snap s t hk0 hk1 ht hInv hR2 hStepX).1)
    (fun c0 c1 snap s bv hc0 hc1 hsum hInv ⟨hR2, _⟩ =>
      (auTSig_fin_core hSide hc0 hc1 hsum snap s bv hInv hR2).1)
    (fun _ => oa)
    (fun _ => hAdv.1) (fun _ => hQ0) (fun _ => hQ1) (fun _ => hG)
    (implA (kiSdJ w hw0) (auTSigAns w hw0))
    (answersIn_implA (auTSigAns w hw0))

/-- **Unconditional `#14 PQ-AU-SIM-sig` `sig_kernel` (`AuthCanonKernelSimGT.sig_kernel`)!**
Matches `CanonAuFuelsT.lean:1494–1498` character-for-character with ZERO residual hypotheses! -/
theorem au_tsig_kernel (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) (A : BoundedAdv (AuthAdversary S) b)
    (hFit : AllGameQueriesFit n A.1.run) (pk : Bytes) (hpk : SigInHonest pk) :
    KernelSim1 (pqAuthSigDdhWireSecW tightWidths) (pqBaseSampFn w (by have := hs.1.1; omega))
      (nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG authAnsCap))
      (canonAuTruncR tightWidths (clampIn1 (a1s2KindProgH S b)))
      (sigWire (authGame S)) (canonAuthHeadlineRedsT S b w n).sig w b.q_total A.1.run pk :=
  auTSig_kernel_adv S b hs A.1.run (authBoundedAdv_advGameBounded A hFit) pk
    (sigInHonest_encode_le_authNIO hpk)

/-- **Unconditional `#14 PQ-AU-SIM-sig` `sig_dom` (`AuthCanonKernelSimGT.sig_dom`)!**
Matches `CanonAuFuelsT.lean:1500–1502` character-for-character! -/
theorem au_tsig_dom (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) (A : BoundedAdv (AuthAdversary S) b)
    (hFit : AllGameQueriesFit n A.1.run) (pk : Bytes) (hpk : SigInHonest pk) :
    CanonDom1 (pqBaseSampFn w (by have := hs.1.1; omega))
      (nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG authAnsCap))
      (AuthSigDdhDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
      (canonAuTruncR tightWidths (clampIn1 (a1s2KindProgH S b))) A.1.run pk :=
  au_tsig_canonDom1 S b hs A hFit pk hpk

set_option linter.style.haveILetI false in
open Classical in
/-- **Unconditional `#4 PQ-AU-RES-sig` `AuthSigQCT S` closer (`authSigQCT_proved`)!** -/
theorem authSigQCT_proved (S : Setup) : AuthSigQCT S where
  ok b w n hs :=
    { queryCaps := fun pk hpk hpk_le oa hAdv hAdvOK j => by
        let hw0 : 0 < w := by have := hs.1.1; omega
        exact res1_assoc_queryCaps_of_kernelSim1_short_q
          (pqAuthSigDdhWireSecW tightWidths) pqAuthSigDdh_tight_wireCompat
          (pqBaseSampFn w hw0)
          (nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG authAnsCap))
          AuSigShortDom
          (canonAuTruncR tightWidths (clampIn1 (a1s2KindProgH S b)))
          (sigWire (authGame S))
          (canonAuthHeadlineRedsT S b w n).sig w b.q_total
          sigChalPreds
          ![2 * min S.N_spk_tot S.N_recv, authGdhQueryBudget S b, gdhPrimQueryBudget S b]
          (fun g x a hDom ha => by
            letI := (kiSdWS w hw0).domCodec
            letI := (kiSdWS w hw0).pairCodec
            have hShortIso :=
              (shortAnsAt_wireIso_iff (kiSdWS w hw0).wireIso pqChalAnsBudget ⟨g, x⟩ a).mp ha
            exact auSig_shortAnsAt_to_auTSigAns w hw0 g x _ hDom hShortIso)
          oa pk
          (auTSig_kernel_adv S b hs oa hAdv pk hpk_le)
          (au_tsig_dom_shortDom S b hw0 hs oa hAdv pk hpk_le)
          (au_tsig_eval_queryCaps S b hw0 pk hpk oa hAdvOK)
          j }

private theorem comp_queries_zero_wt {S₀ : Sig} {O₀ : Ops S₀} {ι₀ : Type} {T₀ : OracleSpec ι₀}
    {I₀ : Iface S₀ T₀} :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O₀ I₀ Γ t),
      cm.queries (fun _ => 0) (fun _ => 0) = 0
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      simp [Comp.queries, comp_queries_zero_wt c, comp_queries_zero_wt k]
  | _, _, .iter _ _ bd | _, _, .findM _ _ bd | _, _, .anyM _ _ bd | _, _, .mapM _ _ bd
  | _, _, .consumeFirstM _ _ bd _ | _, _, .foldM _ _ _ bd => by
      simp [Comp.queries, comp_queries_zero_wt bd]

set_option linter.style.haveILetI false in
private def auTSigPA (w : ℕ) (hw0 : 0 < w) : AnsPred (kiSdJ w hw0) :=
  letI := (kiSdWS w hw0).domCodec
  letI := (kiSdWS w hw0).pairCodec
  fun g x y =>
    ShortAnsAt (wireSpec (kiSdJ w hw0))
      (pqChalAnsBudget ∘ (kiSdWS w hw0).wireIso.toQ) ⟨g, x⟩ y ∧ auTSigAns w hw0 g x y

set_option linter.style.haveILetI false in
private theorem auTSig_gq_of_capG30k_and_isRight (w : ℕ) (hw0 : 0 < w)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps (kiSdJ w hw0) Γ t) (ρ : Env Γ) {M : ℕ}
    (hQ30 : compQFit (I := kiSdJ w hw0)
      (nativeAnsAG (ansBridgeReSamp pqAuthSigDdhAnsBridge (pqBaseSampFn w hw0)) auSigCapG30k)
      AuSigShortDom cm ρ)
    (hM : IsQueryBoundP (wireEval cm ρ) (fun q => q.isRight = true) M) :
    letI := (kiSdWS w hw0).domCodec
    letI := (kiSdWS w hw0).pairCodec
    GuardedQueriesWithin (kiSdJ w hw0) (auTSigPA w hw0) AuSigShortDom (fun _ => 1) M
      (wireEval cm ρ) :=
  letI := (kiSdWS w hw0).domCodec
  letI := (kiSdWS w hw0).pairCodec
  by
    have h0 := guardedQueriesWithin_mono
      (nativeAnsAG (ansBridgeReSamp pqAuthSigDdhAnsBridge (pqBaseSampFn w hw0)) auSigCapG30k)
      AuSigShortDom (fun _ => 0) (wireEval cm ρ) (le_of_eq (comp_queries_zero_wt cm))
      (wireEval_queriesWithin
        (nativeAnsAG (ansBridgeReSamp pqAuthSigDdhAnsBridge (pqBaseSampFn w hw0)) auSigCapG30k)
        AuSigShortDom (fun _ => 0) (fun _ => 0) cm ρ hQ30)
    have hPA0 := guardedQueriesWithin_anti_ans_q (I₁ := kiSdJ w hw0) (A₁ := auTSigPA w hw0)
      AuSigShortDom
      (fun g x y hq ⟨hShort, _⟩ => auSig_shortAnsAt_to_capG30k w hw0 g x y hq hShort)
      (fun _ => 0) (wireEval cm ρ) h0
    exact guardedQueriesWithin_unit_of_zero_and_isRight (auTSigPA w hw0) AuSigShortDom
      (wireEval cm ρ) hPA0 hM

set_option linter.style.haveILetI false in
private theorem authSigCHT_chain_halts (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) :
    let hw64 : 64 ≤ w := hs.1.1
    let hw0 : 0 < w := by omega
    let F := canonAuthHeadlineFuels S b n
    let rc := canonAuTSigNatRCG S b hw64 n F
    let R := canonAuTSigR S b w hw0
    let Rsig := withKindFuels
      (compileRedB 35 w (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap) R rc) F.sigKs
    RAMHandleChainHaltsByKind (sigWire (authGame S)) Rsig w RAMMacros.none 2
      b.q_total (authKindCounts b)
      (pqCanonQFix S b (b.q_ro + b.q_roRoot))
      (pqCanonQKind S b (b.q_ro + b.q_roRoot))
      (pqCanonQFix S b (b.q_ro + b.q_roRoot)) n (authNIO n)
      (canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)) pqChalAnsBudget := by
  have hw64 : 64 ≤ w := hs.1.1
  have hSide := AuthSigSideNoWireMax.of_unbounded hs
  let hw0 : 0 < w := by have := hSide.1.1; omega
  have hnMax : n ≤ ramWireMax := hs.2.2.1
  letI := (kiSdWS w hw0).domCodec
  letI := (kiSdWS w hw0).pairCodec
  let F := canonAuthHeadlineFuels S b n
  let rc := canonAuTSigNatRCG S b hw64 n F
  let R := canonAuTSigR S b w hw0
  let Rsig := withKindFuels
    (compileRedB 35 w (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap) R rc) F.sigKs
  let Sp := canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)
  let Inv := auTSigInv (S := S) (b := b) (n := n) hw0
  let Reach := auTSigReach (b := b) (n := n)
  exact handleChainHaltsByKind_of_inv (sigWire (authGame S)) Rsig w RAMMacros.none 2
    b.q_total (authKindCounts b)
    (pqCanonQFix S b (b.q_ro + b.q_roRoot))
    (pqCanonQKind S b (b.q_ro + b.q_roRoot))
    (pqCanonQFix S b (b.q_ro + b.q_roRoot)) n (authNIO n) Sp pqChalAnsBudget
    (fun k rem snap => (∀ a ∈ snap.touched, a < Sp) ∧ armGood Inv Reach k rem snap)
    (fun pk hpk => by
      obtain ⟨hRI, _, _, _, hQ30I⟩ := auSigReach2_init hSide pk hpk
      have hCoreI := auTSig_init_core hSide pk hpk (pk_len_le_200000_of_wireMax hnMax hpk)
      have hOK_I := phaseOKG_mono_rel
        (Rel₂ := fun p z =>
          ((sigWire (authGame S)).withBridge (wireBridgeT (kiSdJ w hw0))).cAIn.decodeOut p.1 = z.1 ∧
          Inv b.q_total (authKindCounts b) p.2 z.2)
        (fun _ _ h =>
          ⟨h.1, le_rfl, le_rfl, by simp, by rw [Nat.sub_self, Nat.sub_self]; exact h.2⟩)
        hCoreI.1
      exact ramPhaseHaltsAt_of_phaseOKG_short_wireIso (kiSdWS w hw0).wireIso w RAMMacros.none
        sEnc (auTSigAns w hw0) AuSigShortDom Rsig.initP Rsig.tInit
        (pqCanonQFix S b (b.q_ro + b.q_roRoot)) Sp pqChalAnsBudget
        (RAMSnapshot.empty numRegs) ((sigWire (authGame S)).cIn.encode pk)
        R.init (.cons pk .nil) id _
        (fun outBits snap₀ =>
          (∀ a ∈ snap₀.touched, a < Sp) ∧
          (∃ a tail, (sigWire (authGame S)).cAIn.decode outBits = some (a, tail)) ∧
          ((∀ a ∈ snap₀.touched, a < Sp) ∧ armGood Inv Reach b.q_total (authKindCounts b) snap₀))
        hOK_I
        (auSig_shortAnsAt_to_auTSigAns w hw0)
        (auTSig_gq_of_capG30k_and_isRight w hw0 R.init (.cons pk .nil) hQ30I
          (canonAuTSig_init_nq_le S b hw0 pk))
        (fun ho => hCoreI.2 ho)
        (fun out _ v ht _ hvg hrel =>
          ⟨ht, ⟨(), out, rfl⟩, ht, v.2, hrel.2,
            le_rfl, le_rfl, by simp, by simpa only [Nat.sub_self, Nat.add_zero] using hRI v hvg,
            auSigStShortT_init_canon S b hw0 pk hvg⟩))
    (fun k rem snap ⟨hT, s, hI, hRc⟩ bv _ => by
      obtain ⟨_, _, hsum, hN⟩ := hI
      obtain ⟨_, _, _, hR2, _⟩ := hRc
      obtain ⟨_, _, _, _, hQ30F⟩ := auSigReach2_finish hSide s hR2 bv
      have hCoreF := auTSig_fin_core hSide (Nat.sub_le _ _) (Nat.sub_le _ _) (by omega)
        snap s bv hN hR2
      exact ramPhaseHaltsAt_of_phaseOKG_short_wireIso_out (kiSdWS w hw0).wireIso w
        RAMMacros.none sEnc (auTSigAns w hw0) AuSigShortDom Rsig.finishP Rsig.tFin
        (pqCanonQFix S b (b.q_ro + b.q_roRoot)) Sp pqChalAnsBudget snap
        ((sigWire (authGame S)).cAOut.encode bv)
        R.finish (.cons s (.cons bv .nil)) id _
        (fun out => ∃ o' tail, (sigWire (authGame S)).cOut.decode out = some (o', tail)) _
        hCoreF.1 (auSig_shortAnsAt_to_auTSigAns w hw0)
        (auTSig_gq_of_capG30k_and_isRight w hw0 R.finish (.cons s (.cons bv .nil)) hQ30F
          (canonAuTSig_finish_nq_le S b hw0 s bv))
        (fun ho => ⟨hCoreF.2.1 hT ho, hCoreF.2.2 ho⟩)
        (fun _ _ _ ht hDec _ _ _ => ⟨ht, hDec⟩))
    (fun k rem snap ⟨hT, s, hI, hRc⟩ t kk hk hrem hlen => by
      obtain ⟨hr0, hr1, hsum, hN⟩ := hI
      have ⟨_, _, _, hR2, hSt⟩ := hRc
      obtain ⟨hlt, hk0, hk1, hr0', hr1', hsum', he0, he1⟩ :=
        rem_step_counts b hk hrem hr0 hr1 hsum
      obtain ⟨hPostS, _, _, _, hQ30S⟩ := auSigReach2_step hSide hlt s hR2 t hlen
      have hStepX := auTSigStepXOK_proved S b hw64 hSide.1.2 hw0 hnMax
        (b_q_total_le_two_pow_192 hSide) s hSt t hlen
      have hCoreS := auTSig_step_core hSide (Nat.sub_le _ _) (Nat.sub_le _ _) hlt snap s t
        hk0 hk1 hlen hN hR2 hStepX
      have hOK_S := phaseOKG_mono_rel
        (Rel₂ := fun p v =>
          (authGame S).decR t p.1 = (authCodec S).rdec t v.1 ∧
          Inv k (Function.update rem kk (rem kk - 1)) p.2 v.2)
        (fun _ _ h => ⟨h.1, hr0', hr1', hsum', by rw [he0, he1]; exact h.2⟩)
        hCoreS.1
      exact ramPhaseHaltsAt_of_phaseOKG_short_wireIso_out (kiSdWS w hw0).wireIso w
        RAMMacros.none sEnc (auTSigAns w hw0) AuSigShortDom Rsig.handleP
        (stepFuel w Rsig.tStep Rsig.tStepK (authGame S) t)
        (pqCanonQKind S b (b.q_ro + b.q_roRoot) kk) Sp pqChalAnsBudget snap
        ((authGame S).encQ t)
        R.handle (.cons s (.cons ((authCodec S).qenc t) .nil)) id _
        (fun out => out = BitCodec.encode ((authGame S).decR t out))
        (fun outBits snap' =>
          (∀ a ∈ snap'.touched, a < Sp) ∧
          outBits = BitCodec.encode ((authGame S).decR t outBits) ∧
          ((∀ a ∈ snap'.touched, a < Sp) ∧
            armGood Inv Reach k (Function.update rem kk (rem kk - 1)) snap'))
        hOK_S
        (auSig_shortAnsAt_to_auTSigAns w hw0)
        (auTSig_gq_of_capG30k_and_isRight w hw0 R.handle
          (.cons s (.cons ((authCodec S).qenc t) .nil)) (hQ30S hnMax)
          (canonAuTSig_handle_nq_le S b hw0 s t kk hk))
        (fun ho => ⟨hCoreS.2.1 hT ho, hCoreS.2.2 ho⟩)
        (fun _ _ v ht hCanon _ hvg hrel =>
          ⟨ht, hCanon, ht, v.2, hrel.2,
            auTSig_reach_step_cb S b hSide hw0 hnMax k rem s t kk hlen hk hrem hRc hvg⟩))

set_option linter.style.haveILetI false in
private theorem authSigCHT_honestResp (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) :
    let hw64 : 64 ≤ w := hs.1.1
    let hw0 : 0 < w := by omega
    let F := canonAuthHeadlineFuels S b n
    let rc := canonAuTSigNatRCG S b hw64 n F
    let R := canonAuTSigR S b w hw0
    let Rsig := withKindFuels
      (compileRedB 35 w (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap) R rc) F.sigKs
    RAMHandleChainHonestResp (sigWire (authGame S)) Rsig w RAMMacros.none 2
      b.q_total (authKindCounts b) n SigInHonest SigDdhAnsHonest := by
  have hw64 : 64 ≤ w := hs.1.1
  have hSide := AuthSigSideNoWireMax.of_unbounded hs
  let hw0 : 0 < w := by have := hSide.1.1; omega
  have hnMax : n ≤ ramWireMax := hs.2.2.1
  letI := (kiSdWS w hw0).domCodec
  letI := (kiSdWS w hw0).pairCodec
  let F := canonAuthHeadlineFuels S b n
  let rc := canonAuTSigNatRCG S b hw64 n F
  let R := canonAuTSigR S b w hw0
  let Rsig := withKindFuels
    (compileRedB 35 w (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap) R rc) F.sigKs
  let Inv := auTSigInv (S := S) (b := b) (n := n) hw0
  let Reach := auTSigReach (b := b) (n := n)
  have hLoop : ∀ k rem snap, (∃ s, Inv k rem snap s ∧ Reach k rem s ∧ AuTSigHonestSt n s) →
      RAMHandleLoopHonestResp (sigWire (authGame S)) Rsig w RAMMacros.none 2 n
        SigDdhAnsHonest k rem snap := by
    intro k
    induction k with
    | zero => intro _ _ _; trivial
    | succ k ih =>
        rintro rem snap ⟨s, hI, hRc, hHonS⟩ t kk hk hrem hlen p hp
        obtain ⟨hr0, hr1, hsum, hN⟩ := hI
        have ⟨_, _, _, hR2, hSt⟩ := hRc
        obtain ⟨hlt, hk0, hk1, hr0', hr1', hsum', he0, he1⟩ :=
          rem_step_counts b hk hrem hr0 hr1 hsum
        obtain ⟨_, _, _, _, hQ30S⟩ := auSigReach2_step hSide hlt s hR2 t hlen
        have hStepX := auTSigStepXOK_proved S b hw64 hSide.1.2 hw0 hnMax
          (b_q_total_le_two_pow_192 hSide) s hSt t hlen
        have hCoreS := auTSig_step_core hSide (Nat.sub_le _ _) (Nat.sub_le _ _) hlt snap s t
          hk0 hk1 hlen hN hR2 hStepX
        have hOK_S := phaseOKG_mono_rel
          (Rel₂ := fun p v =>
            (authGame S).decR t p.1 = (authCodec S).rdec t v.1 ∧
            Inv k (Function.update rem kk (rem kk - 1)) p.2 v.2)
          (fun _ _ h => ⟨h.1, hr0', hr1', hsum', by rw [he0, he1]; exact h.2⟩)
          hCoreS.1
        obtain ⟨hcan, hlenR, hG'⟩ :=
          evalRAMPhase_honest_of_phaseOKG_short_wireIso (kiSdWS w hw0).wireIso w RAMMacros.none
            sEnc (auTSigAns w hw0) AuSigShortDom Rsig.handleP
            (stepFuel w Rsig.tStep Rsig.tStepK (authGame S) t)
            (pqCanonQKind S b (b.q_ro + b.q_roRoot) kk) pqChalAnsBudget SigDdhAnsHonest
            snap ((authGame S).encQ t)
            R.handle (.cons s (.cons ((authCodec S).qenc t) .nil)) id _
            (fun out => out = BitCodec.encode ((authGame S).decR t out))
            (fun out snap' => out = BitCodec.encode ((authGame S).decR t out) ∧ out.length ≤ n ∧
              (∃ s', Inv k (Function.update rem kk (rem kk - 1)) snap' s' ∧
                Reach k (Function.update rem kk (rem kk - 1)) s' ∧ AuTSigHonestSt n s'))
            hOK_S
            sigDdhAnsHonest_shortAnsAt (auSig_shortAnsAt_to_auTSigAns w hw0)
            (auTSig_gq_of_capG30k_and_isRight w hw0 R.handle
              (.cons s (.cons ((authCodec S).qenc t) .nil)) (hQ30S hnMax)
              (canonAuTSig_handle_nq_le S b hw0 s t kk hk))
            (fun ho => hCoreS.2.2 ho)
            (fun out _ v hCanon hvW hvg hrel => by
              have hvHon := auTSig_supportWhere_subset_honGsupp hw0 R.handle
                (.cons s (.cons ((authCodec S).qenc t) .nil)) (hQ30S hnMax) hvW
              obtain ⟨hlenV, hHon'⟩ := auTSig_honStep hSide hlen hHonS v hvHon
              have hDec : (authGame S).decR t out = (authCodec S).rdec t v.1 := hrel.1
              exact ⟨hCanon, by rw [hCanon, hDec]; exact hlenV, v.2, hrel.2,
                auTSig_reach_step_cb S b hSide hw0 hnMax k rem s t kk hlen hk hrem hRc hvg, hHon'⟩)
            p hp
        exact ⟨hcan, hlenR, ih _ _ hG'⟩
  show ∀ pk : Bytes, SigInHonest pk → _
  intro pk hpk p₀ hp₀
  have hpk_le := sigInHonest_encode_le_authNIO (n := n) hpk
  obtain ⟨hRI, _, _, _, hQ30I⟩ := auSigReach2_init hSide pk hpk_le
  have hCoreI := auTSig_init_core hSide pk hpk_le (by have : pk.length ≤ 32 := hpk; omega)
  have hOK_I := phaseOKG_mono_rel
    (Rel₂ := fun p z =>
      ((sigWire (authGame S)).withBridge (wireBridgeT (kiSdJ w hw0))).cAIn.decodeOut p.1 = z.1 ∧
      Inv b.q_total (authKindCounts b) p.2 z.2)
    (fun _ _ h =>
      ⟨h.1, le_rfl, le_rfl, by simp, by rw [Nat.sub_self, Nat.sub_self]; exact h.2⟩)
    hCoreI.1
  refine hLoop b.q_total (authKindCounts b) p₀.2 ?_
  exact evalRAMPhase_honest_of_phaseOKG_short_wireIso (kiSdWS w hw0).wireIso w RAMMacros.none
    sEnc (auTSigAns w hw0) AuSigShortDom Rsig.initP Rsig.tInit
    (pqCanonQFix S b (b.q_ro + b.q_roRoot)) pqChalAnsBudget SigDdhAnsHonest
    (RAMSnapshot.empty numRegs) ((sigWire (authGame S)).cIn.encode pk)
    R.init (.cons pk .nil) id _ (fun _ => True)
    (fun _ snap₀ => ∃ s, Inv b.q_total (authKindCounts b) snap₀ s ∧
      Reach b.q_total (authKindCounts b) s ∧ AuTSigHonestSt n s)
    hOK_I
    sigDdhAnsHonest_shortAnsAt (auSig_shortAnsAt_to_auTSigAns w hw0)
    (auTSig_gq_of_capG30k_and_isRight w hw0 R.init (.cons pk .nil) hQ30I
      (canonAuTSig_init_nq_le S b hw0 pk))
    (fun _ => trivial)
    (fun _ _ v _ hvW hvg hrel => by
      have hvHon := auTSig_supportWhere_subset_honGsupp hw0 R.init
        (.cons pk .nil) hQ30I hvW
      exact ⟨v.2, hrel.2,
        ⟨le_rfl, le_rfl, by simp, by simpa only [Nat.sub_self, Nat.add_zero] using hRI v hvg,
          auSigStShortT_init_canon S b hw0 pk hvg⟩,
        auTSig_honInit_gsupp S b hw0 pk n v hvHon⟩)
    p₀ hp₀

/-- **Unconditional `#4 PQ-AU-RES-sig` `AuthSigCHT S` closer (`authSigCHT_proved`)!** -/
theorem authSigCHT_proved (S : Setup) : AuthSigCHT S where
  ok b w n hs := by
    rw [canonAuthHeadlineRedsT_of_ge64 S b hs.1.1 n]
    exact ⟨authSigCHT_chain_halts S b hs, authSigCHT_honestResp S b hs⟩

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigSimRes
