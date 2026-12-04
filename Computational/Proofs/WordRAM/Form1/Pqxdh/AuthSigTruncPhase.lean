/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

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
# 2-Kind Phase Closers for `canonAuTSigR` (`AuthSigTruncPhase`)

Untrusted proof module (`std3` axioms only, `0` heartbeat/recursion raises). Proves parametric
`auTSig_init_core`, `auTSig_fin_core`, and `auTSig_step_core` (`PhaseOKG`, `canonSpace` memory-touch
bounds, and wire-codec output roundtrip) under `AuthSigSideNoWireMax`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigTruncPhase

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMCfg RAMMacros RAMSnapshot RAMWidthOK ramRunPhase
  ramWireMax runnerIOK stepFuel wordsFor)
open _root_.ReductionDsl (Comp Env Iface Ops PB Sig Ty bits pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery Bytes QueryBudget Setup)
open _root_.SignalPqxdh.Costed (authCodec authQT authRT pqAuthSigAndDdhIface)
open _root_.SignalPqxdh.Security (authKindCounts authQueryKind)
open _root_.SignalPqxdh.Security.RAM (authGame sigWire)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (a1s2KindFinish
  a1s2KindInit a1s2ShadowStTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH (a1s2KindHandleH)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bytes_len)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (desSerOKG_of_V)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode compilePhase phaseFuel)
open Computational.Proofs.WordRAM.Compile.CompileSim (PhaseOKG compileRedB)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.Interface (ValFitsW gsupp numRegs wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (InOK LayoutOK regLen)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.MainSecurity.BitCodecProofs (lawfulBitCodec_prod)
open Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt (GenOKCFHT)
open Computational.Proofs.WordRAM.Compile.Touched.NativePhase (authRSer_t pbPairSer_t unitSer_t)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (phaseOKG_mono_rel)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (costAtS costAtS_le_cost)
open Computational.Proofs.WordRAM.Form1.NativeCodecsLawful (dec_enc lawful_bytes)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGapDhReach (sEnc_pbytes_len)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiSdJ kiSdWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev (ValLev auSigFinShp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT (canonAuTSigNatRCG canonAuTSigR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (PBT)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (compQFit_true
  phaseOKG_q_where_halts_queries)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (ArmSplitNums authNIO_ge_n
  pqCanonKindListOffOn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (canonAuthHeadlineFuels
  canonAuthSplitNums)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec (canonSpace)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (AuthNatFuels authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (canonSpace_lt_two_pow_w_of_ramWidthOK
  natFin_phaseOKG_and_touched_at natInit_phaseOKG_and_touched_at natStep_phaseOKG_and_touched_at
  phaseOKG_of_genOKCF pqCanon1HpOffOn pqCanonDeltaOffOn pqCanonFB pqCanonHB pqCanonHm
  pqCanonHm_add_ts_le pqCanonHm_natWidthAt_of_ramWidthOK pqCanonLayoutOK pqCanonTSMax wireAnsPred)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (pqECNatAuthSigDdhCapG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (authNIO pqxdhRAMTimeMin)
open Computational.Proofs.WordRAM.Native.Des (LayW)
open Computational.Proofs.WordRAM.Native.DesSlope (layConst laySlope ndesSlopeTD)
open Computational.Proofs.WordRAM.Native.Layout (Lay layEnc)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (authQ_ndesSlopeTD_le layW_authQ layW_bool
  layW_pb natFinishPC natHandlePC unitSer_tS_le)
open Computational.Proofs.WordRAM.Native.PqPhaseCodecAt (NatInv2Kind hp2Kind hp2Kind_step_nonzero
  hp2Kind_step_zero hp2Kind_zero natDesSerOK_finishVR_at)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsAuth authGame_decR_encode
  authQLay authQLay_noList authQ_layEnc authQ_layOK authQ_valFitsW_of_fits authRSer authRSer_bits
  authRSer_time_le boolLay bool_layEnc bool_layOK pbPairSer pbPairSer_bits pbPqLay pbPq_layEnc
  pbPq_layOK unitSer)

open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigTruncCerts (AuthSigSideNoWireMax auTSigAns
  auTSig_compXB auTSig_xFin auTSig_xInit canonAuTSig_hp_le_hm canonAuTSig_phases_le_cap
  canonAuTSig_redGenOK1HT_cap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigTruncCaps (authNIO_lt_two_pow_w
  b_q_total_le_two_pow_192)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigTruncReach (AuSigReach2 auSigReach2_finish
  auSigReach2_init auSigReach2_step valLev_finish_tS_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqAuthSigDX (AuTSigStepXOK)

attribute [local irreducible] a1s2KindInit a1s2KindHandleH a1s2KindFinish canonAuthSplitNums

private theorem stepFuel_arith_on (n' qtot hCost cOn m0 rio : ℕ) :
    ((70 * (n' + 1) + 30000) + 5) +
      min (35 * hCost + (4000000000 * (qtot + 1) + 202 * (n' + 1) + 5350000000))
        (10850 * cOn + 4000000000 * (m0 + 1) + 210 * (n' + 1) + 5350000000) +
      (7 + (2 + 2 * 725000000)) + 1 ≤
    min (((70 * (n' + 1) + 30000) + 5) +
          (35 * hCost + (4000000000 * (qtot + 1) + 150 * (n' + 1))) +
          (7 + (2 + 2 * (26 * (n' + 1) + 3400000000))) + 1)
      ((10850 * cOn + 4000000000 * (m0 + 1) + 280 * (n' + 1) + 6800050000) + rio) := by
  have hb1 := Nat.min_le_left
    (35 * hCost + (4000000000 * (qtot + 1) + 202 * (n' + 1) + 5350000000))
    (10850 * cOn + 4000000000 * (m0 + 1) + 210 * (n' + 1) + 5350000000)
  have hb2 := Nat.min_le_right
    (35 * hCost + (4000000000 * (qtot + 1) + 202 * (n' + 1) + 5350000000))
    (10850 * cOn + 4000000000 * (m0 + 1) + 210 * (n' + 1) + 5350000000)
  exact le_min (by omega) (by omega)

private theorem stepFuel_arith_off (n' qtot hCost cOff m0 rio : ℕ) :
    ((70 * (n' + 1) + 30000) + 5) +
      min (35 * hCost + (4000000000 * (qtot + 1) + 202 * (n' + 1) + 5350000000))
        (10850 * cOff + 160000000 * m0 + 400000000 + 30 * (n' + 1) + 69000) +
      (7 + (2 + 2 * 150000)) + 1 ≤
    min (((70 * (n' + 1) + 30000) + 5) +
          (35 * hCost + (4000000000 * (qtot + 1) + 150 * (n' + 1))) +
          (7 + (2 + 2 * (26 * (n' + 1) + 3400000000))) + 1)
      ((10850 * cOff + 160000000 * m0 + 400000000 + 100 * (n' + 1) + 400000) + rio) := by
  have hb1 := Nat.min_le_left
    (35 * hCost + (4000000000 * (qtot + 1) + 202 * (n' + 1) + 5350000000))
    (10850 * cOff + 160000000 * m0 + 400000000 + 30 * (n' + 1) + 69000)
  have hb2 := Nat.min_le_right
    (35 * hCost + (4000000000 * (qtot + 1) + 202 * (n' + 1) + 5350000000))
    (10850 * cOff + 160000000 * m0 + 400000000 + 30 * (n' + 1) + 69000)
  exact le_min (by omega) (by omega)

private theorem delta0_arith (n' qtot hCost cOn m0' : ℕ) :
    (70 * (n' + 1) + 30000) +
      min (35 * hCost + (4000000000 * (qtot + 1) + 202 * (n' + 1) + 5350000000))
        (10850 * cOn + 4000000000 * (m0' + 1) + 210 * (n' + 1) + 5350000000) ≤
    (10850 * cOn + 4000000000 * (m0' + 1) + 280 * (n' + 1) + 6800050000) + 18 * (n' + 1) := by
  have hm := Nat.min_le_right
    (35 * hCost + (4000000000 * (qtot + 1) + 202 * (n' + 1) + 5350000000))
    (10850 * cOn + 4000000000 * (m0' + 1) + 210 * (n' + 1) + 5350000000)
  omega

private theorem delta1_arith (n' qtot hCost cOff m0' : ℕ) :
    (70 * (n' + 1) + 30000) +
      min (35 * hCost + (4000000000 * (qtot + 1) + 202 * (n' + 1) + 5350000000))
        (10850 * cOff + 160000000 * m0' + 400000000 + 30 * (n' + 1) + 69000) ≤
    (10850 * cOff + 160000000 * m0' + 400000000 + 100 * (n' + 1) + 400000) + 18 * (n' + 1) := by
  have hm := Nat.min_le_right
    (35 * hCost + (4000000000 * (qtot + 1) + 202 * (n' + 1) + 5350000000))
    (10850 * cOff + 160000000 * m0' + 400000000 + 30 * (n' + 1) + 69000)
  omega

private theorem ndes_authQ_arith {w : ℕ} (hw192 : w ≤ 192) (n : ℕ) :
    67 * n + w + 25020 ≤ 70 * (n + 1) + 30000 := by omega

private theorem ts_le_max_on (nIO : ℕ) : 725000000 ≤ pqCanonTSMax nIO := by
  unfold pqCanonTSMax; omega

private theorem ts_le_max_off (nIO : ℕ) : 150000 ≤ pqCanonTSMax nIO := by
  unfold pqCanonTSMax; omega

private theorem authRSer_on_arith {tm L : ℕ} (ht : tm ≤ 24 * L + 5000) (hL : L ≤ 30000000) :
    5 + tm + 5 ≤ 725000000 := by omega

private theorem authRSer_off_arith {tm L : ℕ} (ht : tm ≤ 24 * L + 5000) (hL : L ≤ 3000) :
    5 + tm + 5 ≤ 150000 := by omega

/-! ## §4. 2-Kind Phase Closers & Parametric `#14` / `#4` Headline Closers -/

abbrev auTSigDeltaInit (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w) (n : ℕ) : ℕ :=
  (70 * (authNIO n + 1) + 30000) + (35 * (canonAuTSigR S b w hw0).init.cost + 1000000000)

abbrev auTSigDelta0 (S : Setup) (b : QueryBudget) (n : ℕ) : ℕ :=
  pqCanonDeltaOffOn 10850 (authKindCounts b 0) n 280 100 6800050000 (canonAuthSplitNums S b).sig 0

abbrev auTSigDelta1 (S : Setup) (b : QueryBudget) (n : ℕ) : ℕ :=
  pqCanonDeltaOffOn 10850 (authKindCounts b 0) n 280 100 6800050000 (canonAuthSplitNums S b).sig 1

abbrev auTSigHm (S : Setup) (b : QueryBudget) (n : ℕ) : ℕ :=
  pqCanonHm S b (b.q_ro + b.q_roRoot) (authNIO n) n

theorem auTSig_hp2Kind_add_fin_le_hm {S : Setup} {b : QueryBudget} {w n c0 c1 : ℕ}
    (hs : AuthSigSideNoWireMax S b w n)
    (hc0 : c0 ≤ authKindCounts b 0) (hc1 : c1 ≤ authKindCounts b 1) :
    let hw0 : 0 < w := by have := hs.1.1; omega
    hp2Kind (pqCanonHB w (authNIO n)) (auTSigDeltaInit S b w hw0 n)
      (auTSigDelta0 S b n) (auTSigDelta1 S b n) c0 c1 +
      ((70 * (authNIO n + 1) + 30000) +
        (35 * (canonAuTSigR S b w hw0).finish.cost +
          (canonAuthHeadlineFuels S b n).sigXF)) ≤
      auTSigHm S b n := by
  have hw0 : 0 < w := by have := hs.1.1; omega
  have h := canonAuTSig_hp_le_hm S b (n := n) hw0 (b_q_total_le_two_pow_192 hs) hc0 hc1
  dsimp only [hp2Kind, auTSigDeltaInit, auTSigDelta0, auTSigDelta1, auTSigHm,
    canonAuthHeadlineFuels, pqCanon1HpOffOn] at h ⊢
  exact h

private theorem auTSig_compXB_exactX (w : ℕ) (hw0 : 0 < w)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0)) Γ t) :
    CompXB (auTSigAns w hw0) (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap) cm
      (exactX (auTSigAns w hw0) (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap) cm) :=
  auTSig_compXB hw0 cm

private theorem pbPqLay_ndesSlopeTD_le {w nIO : ℕ} (hw192 : w ≤ 192) (k : ℕ+) (bs : List Bool)
    (hbs : bs.length ≤ nIO) :
    ndesSlopeTD (pbPqLay k) w bs.length ≤ 70 * (nIO + 1) + 30000 := by
  have h1 : laySlope (pbPqLay k) = 65 := rfl
  have h2 : layConst (pbPqLay k) = 147 := rfl
  unfold ndesSlopeTD
  rw [h1, h2]
  nlinarith [hw192, hbs]

private theorem boolLay_ndesSlopeTD_le {w nIO : ℕ} (hw192 : w ≤ 192) (bs : List Bool)
    (hbs : bs.length ≤ 1) :
    ndesSlopeTD boolLay w bs.length ≤ 70 * (nIO + 1) + 30000 := by
  have h1 : laySlope boolLay = 0 := rfl
  have h2 : layConst boolLay = 25 := rfl
  unfold ndesSlopeTD
  rw [h1, h2]
  nlinarith [hw192, hbs]

theorem pk_len_le_200000_of_wireMax {n : ℕ} (hn : n ≤ ramWireMax) {pk : Bytes}
    (hpk : (BitCodec.encode pk).length ≤ authNIO n) :
    pk.length ≤ 200000 := by
  rw [encode_bytes_len] at hpk
  have hmax : ramWireMax = 2 ^ 20 := rfl
  have hn_eq : authNIO n = max (n + 2 ^ 18) (2 ^ 20) := rfl
  rw [hn_eq] at hpk
  omega

private theorem inOK_pqCanonHB_of_len_le {S : Setup} {b : QueryBudget} {w q_off nIO : ℕ}
    (hw0 : 0 < w) (hw : RAMWidthOK w (2 * pqxdhRAMTimeMin S b q_off nIO) nIO)
    {bs : List Bool} (hbs : bs.length ≤ nIO) :
    InOK w (pqCanonHB w nIO) bs := by
  have hsp := canonSpace_lt_two_pow_w_of_ramWidthOK hw
  have hn_lt : bs.length < 2 ^ w := by
    unfold canonSpace at hsp
    omega
  refine ⟨hn_lt, ?_⟩
  rw [packBits_length hw0]
  have hwf : wordsFor w bs.length ≤ wordsFor w nIO := by
    unfold wordsFor
    split_ifs <;> [exact le_rfl; exact Nat.div_le_div_right (by omega)]
  dsimp only [pqCanonHB, pqCanonFB]
  omega

private theorem pbPq_valFitsW_of_len_le {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : AuthSigSideNoWireMax S b w n) (k : ℕ+) (pk : Bytes)
    (hpk : (BitCodec.encode pk).length ≤ authNIO n) :
    ValFitsW w sEnc (PBT k) pk := by
  show Fits w (sEnc (S := pqAtomicSig) (.pbytes k) pk).length
  rw [sEnc_pbytes_len]
  have henc := encode_bytes_len pk
  have hnlt := (authNIO_lt_two_pow_w hs).2.1
  unfold Fits
  omega

set_option linter.style.haveILetI false in
/-- **Unconditional `init` `PhaseOKG ∧ (touched < canonSpace)`** under `AuthSigSideNoWireMax`
(valid at BOTH Regime A `w = 64, n = 2 ^ 20` AND Regime B `w = 192, n = 2 ^ 130`!). -/
theorem auTSig_init_core {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : AuthSigSideNoWireMax S b w n) (pk : Bytes)
    (hpk : ((sigWire (authGame S)).cIn.encode pk).length ≤ authNIO n)
    (hpk200 : pk.length ≤ 200000) :
    let hw64 : 64 ≤ w := hs.1.1
    let hw0 : 0 < w := by omega
    letI := (kiSdWS w hw0).domCodec
    letI := (kiSdWS w hw0).pairCodec
    let nIO := authNIO n
    let R := canonAuTSigR S b w hw0
    let R0 := compileRedB 35 w (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap) R
      (canonAuTSigNatRCG S b hw64 n (canonAuthHeadlineFuels S b n))
    PhaseOKG w RAMMacros.none sEnc (auTSigAns w hw0) R0.initP R0.tInit
      (RAMSnapshot.empty numRegs) ((sigWire (authGame S)).cIn.encode pk) R.init (.cons pk .nil) id
      (fun (p : List Bool × RAMSnapshot numRegs) (z : Unit × R.σ.denote) =>
        ((sigWire (authGame S)).withBridge (wireBridgeT (kiSdJ w hw0))).cAIn.decodeOut p.1 = z.1 ∧
          NatInv2Kind w sEnc (pqCanonHB w nIO) (auTSigDeltaInit S b w hw0 n)
            (auTSigDelta0 S b n) (auTSigDelta1 S b n) 0 0 (auTSigHm S b n) R.σ p.2 z.2) ∧
    (∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred (auTSigAns w hw0))
        (ramRunPhase (spec := wireSpec (kiSdJ w hw0)) w RAMMacros.none R0.initP R0.tInit
          (RAMSnapshot.empty numRegs) ((sigWire (authGame S)).cIn.encode pk)) →
      ∀ a ∈ c_end.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) nIO) := by
  have hw64 : 64 ≤ w := hs.1.1
  have hw192 : w ≤ 192 := hs.1.2
  have hw0 : 0 < w := by omega
  letI := (kiSdWS w hw0).domCodec
  letI := (kiSdWS w hw0).pairCodec
  let nIO := authNIO n
  let R := canonAuTSigR S b w hw0
  let E := pqAuthEMF w
  let EC := pqECNatAuthSigDdhCapG w hw0 authAnsCap
  have hGen := canonAuTSig_redGenOK1HT_cap S b hw64 hw192
  have hgI := hGen.init (auTSig_compXB_exactX w hw0 R.init)
  obtain ⟨hLayI, _, _⟩ := canonAuTSig_phases_le_cap S b hw64
  have hLayIOK : LayoutOK (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq E EC R.init) :=
    pqCanonLayoutOK hLayI.2
  have htSI_max : 10000 ≤ pqCanonTSMax nIO := by unfold pqCanonTSMax; omega
  have hWI := pqCanonHm_natWidthAt_of_ramWidthOK (n := n) hw0 htSI_max hs.2.2.2
  have hB := pqCanonHm_add_ts_le S b (q_off := b.q_ro + b.q_roRoot) (n := n) htSI_max
  have hHm0 : pqCanonHB w nIO + auTSigDeltaInit S b w hw0 n ≤ auTSigHm S b n := by
    have h0 := auTSig_hp2Kind_add_fin_le_hm hs (Nat.zero_le _) (Nat.zero_le _)
    dsimp only at h0
    rw [hp2Kind_zero] at h0
    exact Nat.le_of_add_right_le h0
  have hinI : InOK w (pqCanonHB w nIO) ((sigWire (authGame S)).cIn.encode pk) :=
    inOK_pqCanonHB_of_len_le hw0 hs.2.2.2 hpk
  have hpkEnc : (sigWire (authGame S)).cIn.encode pk = layEnc sEnc (pbPqLay 32) pk :=
    (pbPq_layEnc 32 pk).symm
  have htDI : ndesSlopeTD (pbPqLay 32) w ((sigWire (authGame S)).cIn.encode pk).length ≤
      70 * (nIO + 1) + 30000 := pbPqLay_ndesSlopeTD_le hw192 32 _ hpk
  have hxFit : ValFitsW w sEnc (PBT 32) pk := pbPq_valFitsW_of_len_le hs 32 pk hpk
  have htBI : 35 * R.init.cost + exactX (auTSigAns w hw0) E EC R.init (.cons pk .nil) ≤
      35 * R.init.cost + 1000000000 :=
    Nat.add_le_add_left (auTSig_xInit S b hw64 hpk200) _
  obtain ⟨_, hFitsInit, _, _, _⟩ := auSigReach2_init hs pk hpk
  have hBoth := natInit_phaseOKG_and_touched_at (I := kiSdJ w hw0)
    (B := canonSpace S b (b.q_ro + b.q_roRoot) nIO) hw0 RAMMacros.none sEnc (auTSigAns w hw0) E EC
    (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq E EC R.init)
    (pqCanonHB w nIO + auTSigDeltaInit S b w hw0 n) (auTSigHm S b n) 1000000000
    (35 * R.init.cost + 1000000000) (70 * (nIO + 1) + 30000) 10000
    (phaseFuel 35 (canonAuTSigNatRCG S b hw64 n (canonAuthHeadlineFuels S b n)).init R.init)
    hB (pbPqLay 32) (layW_pb (by omega) 32) rfl (unitSer w []) (unitSer_t w []) R.init hgI le_rfl
    ((sigWire (authGame S)).withBridge (wireBridgeT (kiSdJ w hw0))).cAIn.decodeOut
    hWI hLayIOK le_rfl hHm0
    ((sigWire (authGame S)).cIn.encode pk) hinI hpkEnc (pbPq_layOK 32 pk) hxFit htDI
    (unitSer_tS_le w) (fun _ => rfl) htBI le_rfl hFitsInit
  refine ⟨?_, hBoth.2⟩
  exact phaseOKG_mono_rel
    (fun _ _ ⟨hd, hinv⟩ => ⟨hd, by dsimp only [NatInv2Kind]; rw [hp2Kind_zero]; exact hinv⟩)
    hBoth.1

set_option linter.style.haveILetI false in
/-- **Unconditional `fin` `PhaseOKG ∧ (touched < canonSpace) ∧ decode-some`** under
`AuthSigSideNoWireMax` (valid at BOTH Regime A `w = 64, n = 2 ^ 20` AND Regime B
`w = 192, n = 2 ^ 130`!). -/
theorem auTSig_fin_core {S : Setup} {b : QueryBudget} {w n c0 c1 : ℕ}
    (hs : AuthSigSideNoWireMax S b w n)
    (hc0 : c0 ≤ authKindCounts b 0) (hc1 : c1 ≤ authKindCounts b 1)
    (_hsum : c0 + c1 ≤ b.q_total)
    (snap : RAMSnapshot numRegs) (s : a1s2ShadowStTy.denote) (bv : Bool)
    (hInv : NatInv2Kind w sEnc (pqCanonHB w (authNIO n))
      (auTSigDeltaInit S b w (by have := hs.1.1; omega) n)
      (auTSigDelta0 S b n) (auTSigDelta1 S b n) c0 c1 (auTSigHm S b n)
      (canonAuTSigR S b w (by have := hs.1.1; omega)).σ snap s)
    (hR : AuSigReach2 b n (c0 + c1) s) :
    let hw64 : 64 ≤ w := hs.1.1
    let hw0 : 0 < w := by omega
    letI := (kiSdWS w hw0).domCodec
    letI := (kiSdWS w hw0).pairCodec
    let nIO := authNIO n
    let R := canonAuTSigR S b w hw0
    let R0 := compileRedB 35 w (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap) R
      (canonAuTSigNatRCG S b hw64 n (canonAuthHeadlineFuels S b n))
    PhaseOKG w RAMMacros.none sEnc (auTSigAns w hw0) R0.finishP R0.tFin
      snap ((sigWire (authGame S)).cAOut.encode bv) R.finish (.cons s (.cons bv .nil)) id
      (fun (p : List Bool × RAMSnapshot numRegs) (o : Bytes × Bytes) =>
        ((sigWire (authGame S)).withBridge (wireBridgeT (kiSdJ w hw0))).cOut.decodeOut p.1 = o) ∧
    ((∀ a ∈ snap.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) nIO) →
      ∀ {out : List Bool} {c_end : RAMCfg numRegs},
        some (out, c_end) ∈ supportWhere (wireAnsPred (auTSigAns w hw0))
          (ramRunPhase (spec := wireSpec (kiSdJ w hw0)) w RAMMacros.none R0.finishP R0.tFin
            snap ((sigWire (authGame S)).cAOut.encode bv)) →
        ∀ a ∈ c_end.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) nIO) ∧
    (∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred (auTSigAns w hw0))
        (ramRunPhase (spec := wireSpec (kiSdJ w hw0)) w RAMMacros.none R0.finishP R0.tFin
          snap ((sigWire (authGame S)).cAOut.encode bv)) →
      ∃ o' tail, (sigWire (authGame S)).cOut.decode out = some (o', tail)) := by
  have hw64 : 64 ≤ w := hs.1.1
  have hw192 : w ≤ 192 := hs.1.2
  have hw0 : 0 < w := by omega
  letI := (kiSdWS w hw0).domCodec
  letI := (kiSdWS w hw0).pairCodec
  let nIO := authNIO n
  let R := canonAuTSigR S b w hw0
  let E := pqAuthEMF w
  let EC := pqECNatAuthSigDdhCapG w hw0 authAnsCap
  let F := canonAuthHeadlineFuels S b n
  have hGen := canonAuTSig_redGenOK1HT_cap S b hw64 hw192
  have hgF := hGen.finish (auTSig_compXB_exactX w hw0 R.finish)
  obtain ⟨_, _, hLayF⟩ := canonAuTSig_phases_le_cap S b hw64
  have hLayFOK : LayoutOK (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq E EC R.finish) :=
    pqCanonLayoutOK hLayF.2
  let tSF := 100 * (nIO + 1) + 40000000
  have htSF_max : tSF ≤ pqCanonTSMax nIO := by unfold tSF pqCanonTSMax; omega
  have hWF := pqCanonHm_natWidthAt_of_ramWidthOK (n := n) hw0 htSF_max hs.2.2.2
  have hBF := pqCanonHm_add_ts_le S b (q_off := b.q_ro + b.q_roRoot) (n := n) htSF_max
  have hHmF := auTSig_hp2Kind_add_fin_le_hm hs hc0 hc1
  dsimp only at hHmF
  have hbvLen1 : ((sigWire (authGame S)).cAOut.encode bv).length ≤ 1 := by
    change (BitCodec.encode bv).length ≤ 1
    cases bv <;> decide
  have hbvLenNIO : ((sigWire (authGame S)).cAOut.encode bv).length ≤ nIO := by
    have : 2 ^ 20 ≤ nIO := by unfold nIO authNIO; exact Nat.le_max_right _ _
    omega
  have hinF : InOK w (pqCanonHB w nIO) ((sigWire (authGame S)).cAOut.encode bv) :=
    inOK_pqCanonHB_of_len_le hw0 hs.2.2.2 hbvLenNIO
  have hbvEnc : (sigWire (authGame S)).cAOut.encode bv = layEnc sEnc boolLay bv :=
    (bool_layEnc bv).symm
  have htDF : ndesSlopeTD boolLay w ((sigWire (authGame S)).cAOut.encode bv).length ≤
      70 * (nIO + 1) + 30000 := boolLay_ndesSlopeTD_le hw192 _ hbvLen1
  have htBF : 35 * R.finish.cost + exactX (auTSigAns w hw0) E EC R.finish (.cons s (.cons bv .nil)) ≤
      35 * R.finish.cost + F.sigXF :=
    Nat.add_le_add_left ((auTSig_xFin S b hw64 s bv).trans (Nat.le_add_right 1000000000 _)) _
  obtain ⟨hPserF, hFitsFin, _, _, _⟩ := auSigReach2_finish hs s hR bv
  let Pser : (Bytes × Bytes) → Prop :=
    ValLev 0 0 0 (n / 9) (.prod (PB 1569) (PB 64)) auSigFinShp
  have hOutDec : ∀ o : Bytes × Bytes,
      ((sigWire (authGame S)).withBridge (wireBridgeT (kiSdJ w hw0))).cOut.decodeOut
        ((pbPairSer w 1569 64 []).bits o) = o := by
    intro o
    rw [pbPairSer_bits]
    have hdec : BitCodec.decode (BitCodec.encode o) = some (o, []) := by
      simpa using dec_enc (lawfulBitCodec_prod lawful_bytes lawful_bytes) o []
    change (MainSecurity.RAMBound.nativeWire ([], [])).decodeOut (BitCodec.encode o) = o
    unfold MainSecurity.WireCodec.decodeOut MainSecurity.RAMBound.nativeWire
    simp [hdec]
  let pc := natFinishPC hw0 (pqCanonFB w nIO) (compReq E EC R.finish) F.sigXF
    (compLen E EC R.finish) (70 * (nIO + 1) + 30000) tSF boolLay (layW_bool w)
    (pbPairSer w 1569 64 []) 3
  have hlBF : (compileComp w E EC R.finish pc.offs pc.dst pc.pre.length).length =
      compLen E EC R.finish := hgF.toGenOKCF.1 _ _ _
  have hdsBits := desSerOKG_of_V (O := pqAtomicOps) (A := auTSigAns w hw0) (cm := R.finish)
    (natDesSerOK_finishVR_at (I := kiSdJ w hw0) hw0 RAMMacros.none
      sEnc (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq E EC R.finish)
      (hp2Kind (pqCanonHB w nIO) (auTSigDeltaInit S b w hw0 n) (auTSigDelta0 S b n)
        (auTSigDelta1 S b n) c0 c1)
      (auTSigHm S b n) F.sigXF (compLen E EC R.finish)
      (35 * R.finish.cost + F.sigXF) (70 * (nIO + 1) + 30000) tSF
      boolLay (layW_bool w) rfl (pbPairSer w 1569 64 [])
      (compileComp w E EC R.finish pc.offs pc.dst pc.pre.length) hlBF
      (fun bs' o => bs' = (pbPairSer w 1569 64 []).bits o) Pser
      (fun v => v ∈ gsupp (kiSdJ w hw0) (auTSigAns w hw0)
        (wireEval R.finish (.cons s (.cons bv .nil))))
      hPserF hWF hLayFOK hHmF (fun o ho => valLev_finish_tS_le w n o ho) (fun _ _ => rfl)
      snap s hInv ((sigWire (authGame S)).cAOut.encode bv) hinF hbvEnc (bool_layOK bv)
      trivial htDF)
  have hPhaseBits := phaseOKG_of_genOKCF hgF.toGenOKCF pc le_rfl snap
    ((sigWire (authGame S)).cAOut.encode bv) (.cons s (.cons bv .nil)) htBF
    (le_rfl : pc.tPre + (35 * R.finish.cost + F.sigXF) + pc.tSuf + 1 ≤
      phaseFuel 35 (canonAuTSigNatRCG S b hw64 n F).fin R.finish)
    id (fun (p : List Bool × RAMSnapshot numRegs) (o : Bytes × Bytes) =>
      p.1 = (pbPairSer w 1569 64 []).bits o)
    hdsBits hFitsFin
  refine ⟨phaseOKG_mono_rel (fun p o heq => by rw [heq]; exact hOutDec o) hPhaseBits,
    fun hsnap_tch out c_end ho => ?_, fun {out c_end} ho => ?_⟩
  · exact (natFin_phaseOKG_and_touched_at (I := kiSdJ w hw0)
      (B := canonSpace S b (b.q_ro + b.q_roRoot) nIO) hw0 RAMMacros.none sEnc (auTSigAns w hw0) E EC
      (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq E EC R.finish)
      (hp2Kind (pqCanonHB w nIO) (auTSigDeltaInit S b w hw0 n) (auTSigDelta0 S b n)
        (auTSigDelta1 S b n) c0 c1)
      (auTSigHm S b n) F.sigXF (35 * R.finish.cost + F.sigXF) (70 * (nIO + 1) + 30000) tSF
      (phaseFuel 35 (canonAuTSigNatRCG S b hw64 n F).fin R.finish)
      hBF boolLay (layW_bool w) rfl (pbPairSer w 1569 64 []) (pbPairSer_t w 1569 64 [])
      R.finish hgF le_rfl
      ((sigWire (authGame S)).withBridge (wireBridgeT (kiSdJ w hw0))).cOut.decodeOut
      Pser hPserF hWF hLayFOK hHmF (fun o ho => valLev_finish_tS_le w n o ho)
      (fun o _ => hOutDec o) snap hsnap_tch hInv ((sigWire (authGame S)).cAOut.encode bv) hinF
      hbvEnc (bool_layOK bv) trivial htDF htBF le_rfl hFitsFin).2 ho
  · obtain ⟨out', c', hsome, -, -, o, -, -, hout⟩ :=
      phaseOKG_q_where_halts_queries w RAMMacros.none sEnc (auTSigAns w hw0) (fun _ _ => True) _ _
        snap ((sigWire (authGame S)).cAOut.encode bv) R.finish (.cons s (.cons bv .nil)) id _
        hPhaseBits (compQFit_true _ _ _) (wireAnsPred (auTSigAns w hw0)) (fun _ _ _ _ hy => hy)
        (some (out, c_end)) ho
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsome)
    refine ⟨o, [], ?_⟩
    dsimp only [id] at hout
    rw [hout, pbPairSer_bits]
    change BitCodec.decode (BitCodec.encode o) = some (o, [])
    simpa using dec_enc (lawfulBitCodec_prod lawful_bytes lawful_bytes) o []

private theorem compilePhase_natHandlePC_indep_t {S₀ : Sig} {O : Ops S₀} {ι : Type}
    {T : OracleSpec ι} {I : Iface S₀ T} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    (hw : 0 < w) (E : ExtCode O) (EC : ExtCodeC O I)
    (FB room xMax₁ xMax₂ lB tD₁ tS₁ tD₂ tS₂ : ℕ) {Qt Rt : Ty S₀}
    (LQ : Lay Qt) (hLQ : LayW w LQ)
    (SR : Native.SerI.NSerI w enc regLen Rt []) (dst : ℕ)
    {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) :
    compilePhase w E EC (natHandlePC hw FB room xMax₁ lB tD₁ tS₁ LQ hLQ SR dst) cm =
      compilePhase w E EC (natHandlePC hw FB room xMax₂ lB tD₂ tS₂ LQ hLQ SR dst) cm :=
  rfl

private theorem phaseFuel_canonAuTSigNatRCG_step (S : Setup) (b : QueryBudget) {w : ℕ}
    (hw64 : 64 ≤ w) (n : ℕ)
    {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps I Γ t) :
    phaseFuel 35 (canonAuTSigNatRCG S b hw64 n (canonAuthHeadlineFuels S b n)).step cm =
      ((70 * (n + 1) + 30000) + 5) +
        (35 * cm.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1))) +
        (7 + (2 + 2 * (26 * (n + 1) + 3400000000))) + 1 :=
  rfl

private theorem stepFuel_pqCanonKindListOffOn_zero_local {ιG : Type} {G : OracleSpec ιG}
    (w tStep mult mOn n k0 k1 cA : ℕ) (sp : ArmSplitNums)
    (game : MainSecurity.GameWireCodec G) (t : G.Domain) (hk0 : game.kind t = 0) :
    stepFuel w tStep (pqCanonKindListOffOn mult mOn n k0 k1 cA sp) game t =
      min tStep ((mult * sp.cOn + 4000000000 * (mOn + 1) + k0 * (n + 1) + cA) +
        runnerIOK * ((game.encQ t).length / w + 1)) := by
  dsimp only [stepFuel, pqCanonKindListOffOn]
  rw [hk0]
  rfl

private theorem stepFuel_pqCanonKindListOffOn_one_local {ιG : Type} {G : OracleSpec ιG}
    (w tStep mult mOn n k0 k1 cA : ℕ) (sp : ArmSplitNums)
    (game : MainSecurity.GameWireCodec G) (t : G.Domain) (hk1 : game.kind t = 1) :
    stepFuel w tStep (pqCanonKindListOffOn mult mOn n k0 k1 cA sp) game t =
      min tStep ((mult * sp.cOff + 160000000 * mOn + 400000000 + k1 * (n + 1) + 400000) +
        runnerIOK * ((game.encQ t).length / w + 1)) := by
  dsimp only [stepFuel, pqCanonKindListOffOn]
  rw [hk1]
  rfl

private theorem auTSig_stepFuel_ge_on (S : Setup) (b : QueryBudget) {w : ℕ} (hw64 : 64 ≤ w)
    (n : ℕ) {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {rTy : Ty pqAtomicSig} (cm : Comp pqAtomicOps I Γ rTy)
    (t : AuthQuery S) (hk0 : (authGame S).kind t = 0) :
    ((70 * (n + 1) + 30000) + 5) +
      min (35 * cm.cost + (4000000000 * (b.q_total + 1) + 202 * (n + 1) + 5350000000))
        (10850 * (canonAuthSplitNums S b).sig.cOn +
          4000000000 * (authKindCounts b 0 + 1) + 210 * (n + 1) + 5350000000) +
      (7 + (2 + 2 * 725000000)) + 1 ≤
      stepFuel w
        (phaseFuel 35 (canonAuTSigNatRCG S b hw64 n (canonAuthHeadlineFuels S b n)).step cm)
        (canonAuthHeadlineFuels S b n).sigKs (authGame S) t := by
  have h1 := phaseFuel_canonAuTSigNatRCG_step S b hw64 n cm
  have h2 : (canonAuthHeadlineFuels S b n).sigKs =
      pqCanonKindListOffOn 10850 (authKindCounts b 0) n 280 100 6800050000
        (canonAuthSplitNums S b).sig := rfl
  have h3 := stepFuel_pqCanonKindListOffOn_zero_local w
    (((70 * (n + 1) + 30000) + 5) +
      (35 * cm.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1))) +
      (7 + (2 + 2 * (26 * (n + 1) + 3400000000))) + 1)
    10850 (authKindCounts b 0) n 280 100 6800050000 (canonAuthSplitNums S b).sig (authGame S) t hk0
  have heq : stepFuel w
      (phaseFuel 35 (canonAuTSigNatRCG S b hw64 n (canonAuthHeadlineFuels S b n)).step cm)
      (canonAuthHeadlineFuels S b n).sigKs (authGame S) t =
    min (((70 * (n + 1) + 30000) + 5) +
          (35 * cm.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1))) +
          (7 + (2 + 2 * (26 * (n + 1) + 3400000000))) + 1)
      ((10850 * (canonAuthSplitNums S b).sig.cOn +
        4000000000 * (authKindCounts b 0 + 1) + 280 * (n + 1) + 6800050000) +
        runnerIOK * (((authGame S).encQ t).length / w + 1)) :=
    (congrArg₂ (fun x y => stepFuel w x y (authGame S) t) h1 h2).trans h3
  exact le_of_le_of_eq
    (stepFuel_arith_on n b.q_total cm.cost (canonAuthSplitNums S b).sig.cOn
      (authKindCounts b 0) (runnerIOK * (((authGame S).encQ t).length / w + 1)))
    heq.symm

private theorem auTSig_stepFuel_ge_off (S : Setup) (b : QueryBudget) {w : ℕ} (hw64 : 64 ≤ w)
    (n : ℕ) {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {rTy : Ty pqAtomicSig} (cm : Comp pqAtomicOps I Γ rTy)
    (t : AuthQuery S) (hk1 : (authGame S).kind t ≠ 0) :
    ((70 * (n + 1) + 30000) + 5) +
      min (35 * cm.cost + (4000000000 * (b.q_total + 1) + 202 * (n + 1) + 5350000000))
        (10850 * (canonAuthSplitNums S b).sig.cOff + 160000000 * authKindCounts b 0 +
          400000000 + 30 * (n + 1) + 69000) +
      (7 + (2 + 2 * 150000)) + 1 ≤
      stepFuel w
        (phaseFuel 35 (canonAuTSigNatRCG S b hw64 n (canonAuthHeadlineFuels S b n)).step cm)
        (canonAuthHeadlineFuels S b n).sigKs (authGame S) t := by
  have hk1_eq : (authGame S).kind t = 1 := by
    have hlt : (authGame S).kind t < 2 := (authQueryKind t).isLt
    omega
  have h1 := phaseFuel_canonAuTSigNatRCG_step S b hw64 n cm
  have h2 : (canonAuthHeadlineFuels S b n).sigKs =
      pqCanonKindListOffOn 10850 (authKindCounts b 0) n 280 100 6800050000
        (canonAuthSplitNums S b).sig := rfl
  have h3 := stepFuel_pqCanonKindListOffOn_one_local w
    (((70 * (n + 1) + 30000) + 5) +
      (35 * cm.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1))) +
      (7 + (2 + 2 * (26 * (n + 1) + 3400000000))) + 1)
    10850 (authKindCounts b 0) n 280 100 6800050000 (canonAuthSplitNums S b).sig (authGame S) t
    hk1_eq
  have heq : stepFuel w
      (phaseFuel 35 (canonAuTSigNatRCG S b hw64 n (canonAuthHeadlineFuels S b n)).step cm)
      (canonAuthHeadlineFuels S b n).sigKs (authGame S) t =
    min (((70 * (n + 1) + 30000) + 5) +
          (35 * cm.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1))) +
          (7 + (2 + 2 * (26 * (n + 1) + 3400000000))) + 1)
      ((10850 * (canonAuthSplitNums S b).sig.cOff + 160000000 * authKindCounts b 0 +
        400000000 + 100 * (n + 1) + 400000) +
        runnerIOK * (((authGame S).encQ t).length / w + 1)) :=
    (congrArg₂ (fun x y => stepFuel w x y (authGame S) t) h1 h2).trans h3
  exact le_of_le_of_eq
    (stepFuel_arith_off n b.q_total cm.cost (canonAuthSplitNums S b).sig.cOff
      (authKindCounts b 0) (runnerIOK * (((authGame S).encQ t).length / w + 1)))
    heq.symm

private theorem canonAuTSigNatRCG_step_eq (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w)
    (hw0 : 0 < w) (n : ℕ) (F : AuthNatFuels) :
    (canonAuTSigNatRCG S b hw n F).step =
      natHandlePC hw0 (pqCanonFB w (authNIO n))
        (compReq (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap)
          (canonAuTSigR S b w hw0).handle)
        F.sigXS
        (compLen (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap)
          (canonAuTSigR S b w hw0).handle)
        F.sigTDS F.sigTSS authQLay (layW_authQ hw) (authRSer w []) 3 := by
  rfl

set_option linter.style.haveILetI false in
private theorem auTSig_step_core_of_hnd {S : Setup} {b : QueryBudget} {w n c0 c1 : ℕ}
    (hs : AuthSigSideNoWireMax S b w n) (hw0 : 0 < w)
    (hc0 : c0 ≤ authKindCounts b 0) (hc1 : c1 ≤ authKindCounts b 1)
    (snap : RAMSnapshot numRegs) (s : a1s2ShadowStTy.denote) (t : AuthQuery S)
    (hk0 : (authGame S).kind t = 0 → c0 < authKindCounts b 0)
    (hk1 : (authGame S).kind t ≠ 0 → c1 < authKindCounts b 1)
    (hlen : ((authGame S).encQ t).length ≤ n)
    (dInit : ℕ)
    (hHm_all : ∀ c0' c1', c0' ≤ authKindCounts b 0 → c1' ≤ authKindCounts b 1 →
      hp2Kind (pqCanonHB w (authNIO n)) dInit
        (auTSigDelta0 S b n) (auTSigDelta1 S b n) c0' c1' ≤ auTSigHm S b n)
    (hInv : NatInv2Kind w sEnc (pqCanonHB w (authNIO n)) dInit
      (auTSigDelta0 S b n) (auTSigDelta1 S b n) c0 c1 (auTSigHm S b n) a1s2ShadowStTy snap s)
    (hnd : Comp pqAtomicOps (kiSdJ w hw0)
      [a1s2ShadowStTy, (authCodec S).Q] ((authCodec S).R.prod a1s2ShadowStTy))
    (rcStep : PhaseCode)
    (hrcEq : rcStep = natHandlePC hw0 (pqCanonFB w (authNIO n))
      (compReq (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap) hnd)
      (canonAuthHeadlineFuels S b n).sigXS
      (compLen (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap) hnd)
      (canonAuthHeadlineFuels S b n).sigTDS (canonAuthHeadlineFuels S b n).sigTSS
      authQLay (layW_authQ hs.1.1) (authRSer w []) 3)
    (hgS :
      letI := (kiSdWS w hw0).domCodec
      letI := (kiSdWS w hw0).pairCodec
      let E := pqAuthEMF w
      let EC := pqECNatAuthSigDdhCapG w hw0 authAnsCap
      GenOKCFHT (wireAnsPred (auTSigAns w hw0)) w RAMMacros.none sEnc (auTSigAns w hw0)
        (compileComp w E EC hnd) (compLen E EC hnd) (compReq E EC hnd)
        (fun ρ => 35 * costAtS hnd ρ + exactX (auTSigAns w hw0) E EC hnd ρ) hnd)
    (hLaySOK : LayoutOK (pqCanonFB w (authNIO n)) (pqCanonHB w (authNIO n)) 3
      (compReq (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap) hnd))
    (hPG : ∀ v ∈ gsupp (kiSdJ w hw0) (auTSigAns w hw0)
      (wireEval hnd (.cons s (.cons ((authCodec S).qenc t) .nil))),
      NoDhSecretsAuth v.1 ∧
        (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤
          if (authGame S).kind t = 0 then 30000000 else 3000)
    (hFitsS : compFitsW (I := kiSdJ w hw0) w sEnc
      (auTSigAns w hw0) hnd (.cons s (.cons ((authCodec S).qenc t) .nil)))
    (hxLeXS : exactX (auTSigAns w hw0) (pqAuthEMF w)
      (pqECNatAuthSigDdhCapG w hw0 authAnsCap) hnd
      (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
        4000000000 * (b.q_total + 1) + 202 * (n + 1) + 5350000000)
    (htBSplit :
      35 * costAtS hnd (.cons s (.cons ((authCodec S).qenc t) .nil)) +
        exactX (auTSigAns w hw0) (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap) hnd
          (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
      if (authGame S).kind t = 0 then
        10850 * (canonAuthSplitNums S b).sig.cOn +
          4000000000 * (authKindCounts b 0 + 1) + 210 * (n + 1) + 5350000000
      else
        10850 * (canonAuthSplitNums S b).sig.cOff + 160000000 * authKindCounts b 0 +
          400000000 + 30 * (n + 1) + 69000)
    (hStepFuelOn : (authGame S).kind t = 0 →
      ((70 * (n + 1) + 30000) + 5) +
        min (35 * hnd.cost + (4000000000 * (b.q_total + 1) + 202 * (n + 1) + 5350000000))
          (10850 * (canonAuthSplitNums S b).sig.cOn +
            4000000000 * (authKindCounts b 0 + 1) + 210 * (n + 1) + 5350000000) +
        (7 + (2 + 2 * 725000000)) + 1 ≤
      stepFuel w (phaseFuel 35 rcStep hnd) (canonAuthHeadlineFuels S b n).sigKs (authGame S) t)
    (hStepFuelOff : (authGame S).kind t ≠ 0 →
      ((70 * (n + 1) + 30000) + 5) +
        min (35 * hnd.cost + (4000000000 * (b.q_total + 1) + 202 * (n + 1) + 5350000000))
          (10850 * (canonAuthSplitNums S b).sig.cOff + 160000000 * authKindCounts b 0 +
            400000000 + 30 * (n + 1) + 69000) +
        (7 + (2 + 2 * 150000)) + 1 ≤
      stepFuel w (phaseFuel 35 rcStep hnd) (canonAuthHeadlineFuels S b n).sigKs (authGame S) t) :
    letI := (kiSdWS w hw0).domCodec
    letI := (kiSdWS w hw0).pairCodec
    let nIO := authNIO n
    let F := canonAuthHeadlineFuels S b n
    let fuel := stepFuel w (phaseFuel 35 rcStep hnd) F.sigKs (authGame S) t
    let c0' := c0 + if (authGame S).kind t = 0 then 1 else 0
    let c1' := c1 + if (authGame S).kind t = 0 then 0 else 1
    PhaseOKG w RAMMacros.none sEnc (auTSigAns w hw0)
      (compilePhase w (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap) rcStep hnd)
      fuel snap ((authGame S).encQ t) hnd (.cons s (.cons ((authCodec S).qenc t) .nil)) id
      (fun (p : List Bool × RAMSnapshot numRegs) (v : (authCodec S).R.denote × a1s2ShadowStTy.denote) =>
        (authGame S).decR t p.1 = (authCodec S).rdec t v.1 ∧
          NatInv2Kind w sEnc (pqCanonHB w nIO) dInit
            (auTSigDelta0 S b n) (auTSigDelta1 S b n) c0' c1' (auTSigHm S b n) a1s2ShadowStTy p.2 v.2) ∧
    ((∀ a ∈ snap.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) nIO) →
      ∀ {out : List Bool} {c_end : RAMCfg numRegs},
        some (out, c_end) ∈ supportWhere (wireAnsPred (auTSigAns w hw0))
          (ramRunPhase (spec := wireSpec (kiSdJ w hw0)) w RAMMacros.none
            (compilePhase w (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap) rcStep hnd)
            fuel snap ((authGame S).encQ t)) →
        ∀ a ∈ c_end.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) nIO) ∧
    (∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred (auTSigAns w hw0))
        (ramRunPhase (spec := wireSpec (kiSdJ w hw0)) w RAMMacros.none
          (compilePhase w (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap) rcStep hnd)
          fuel snap ((authGame S).encQ t)) →
      out = BitCodec.encode ((authGame S).decR t out)) := by
  have hw64 : 64 ≤ w := hs.1.1
  let nIO := authNIO n
  let c0' := c0 + if (authGame S).kind t = 0 then 1 else 0
  let c1' := c1 + if (authGame S).kind t = 0 then 0 else 1
  have hc0' : c0' ≤ authKindCounts b 0 := by
    dsimp only [c0']; split_ifs with h0
    · exact Nat.succ_le_of_lt (hk0 h0)
    · exact hc0
  have hc1' : c1' ≤ authKindCounts b 1 := by
    dsimp only [c1']; split_ifs with h0
    · exact hc1
    · exact Nat.succ_le_of_lt (hk1 h0)
  have hn_le_nIO := authNIO_ge_n n
  have hinS : InOK w (pqCanonHB w nIO) ((authGame S).encQ t) :=
    inOK_pqCanonHB_of_len_le hw0 hs.2.2.2 (le_trans hlen hn_le_nIO)
  have htDS : ndesSlopeTD authQLay w ((authGame S).encQ t).length ≤ 70 * (n + 1) + 30000 :=
    le_trans (authQ_ndesSlopeTD_le (w := w) t hlen) (ndes_authQ_arith hs.1.2 n)
  have hsp := (authNIO_lt_two_pow_w hs).2.1
  have hqFit : ValFitsW w sEnc authQT ((authCodec S).qenc t) :=
    authQ_valFitsW_of_fits hs.2.2.1 hw64 t (lt_of_le_of_lt (le_trans hlen hn_le_nIO) hsp)
  let tD := 70 * (n + 1) + 30000
  let tS := if (authGame S).kind t = 0 then 725000000 else 150000
  let Pser : authRT.denote → Prop := fun r =>
    NoDhSecretsAuth r ∧
      (BitCodec.encode ((authCodec S).rdec t r)).length ≤
        if (authGame S).kind t = 0 then 30000000 else 3000
  have htS_max : tS ≤ pqCanonTSMax nIO := by
    dsimp only [tS]
    split_ifs
    · exact ts_le_max_on nIO
    · exact ts_le_max_off nIO
  have hWS := pqCanonHm_natWidthAt_of_ramWidthOK (n := n) hw0 htS_max hs.2.2.2
  have hBS := pqCanonHm_add_ts_le S b (q_off := b.q_ro + b.q_roRoot) (n := n) htS_max
  have htS_ok : ∀ r, Pser r → 5 + (authRSer w []).time r + 5 ≤ tS := by
    intro r ⟨hnoDh, hrlen⟩
    have htime := authRSer_time_le w (π := []) (by simp) t hnoDh
    dsimp only [tS]
    split_ifs with h0 <;> simp only [h0, ↓reduceIte] at hrlen
    · exact authRSer_on_arith htime hrlen
    · exact authRSer_off_arith htime hrlen
  letI := (kiSdWS w hw0).domCodec
  letI := (kiSdWS w hw0).pairCodec
  let E := pqAuthEMF w
  let EC := pqECNatAuthSigDdhCapG w hw0 authAnsCap
  let F := canonAuthHeadlineFuels S b n
  let sp := (canonAuthSplitNums S b).sig
  let m0 := authKindCounts b 0
  let ρ : Env [a1s2ShadowStTy, (authCodec S).Q] := .cons s (.cons ((authCodec S).qenc t) .nil)
  have hHm' := hHm_all c0' c1' hc0' hc1'
  have hCostUnif := Nat.mul_le_mul_left 35 (costAtS_le_cost hnd ρ)
  let tB := if (authGame S).kind t = 0 then
      min (35 * hnd.cost + (4000000000 * (b.q_total + 1) + 202 * (n + 1) + 5350000000))
        (10850 * sp.cOn + 4000000000 * (m0 + 1) + 210 * (n + 1) + 5350000000)
    else
      min (35 * hnd.cost + (4000000000 * (b.q_total + 1) + 202 * (n + 1) + 5350000000))
        (10850 * sp.cOff + 160000000 * m0 + 400000000 + 30 * (n + 1) + 69000)
  have htB_ok : 35 * costAtS hnd ρ + exactX (auTSigAns w hw0) E EC hnd ρ ≤ tB := by
    dsimp only [tB]
    by_cases h0 : (authGame S).kind t = 0
    · simp only [h0, ↓reduceIte] at htBSplit ⊢
      exact le_min (Nat.add_le_add hCostUnif hxLeXS) htBSplit
    · simp only [h0, ↓reduceIte] at htBSplit ⊢
      exact le_min (Nat.add_le_add hCostUnif hxLeXS) htBSplit
  have hΔ_ok : hp2Kind (pqCanonHB w nIO) dInit
      (auTSigDelta0 S b n) (auTSigDelta1 S b n) c0 c1 + (tD + tB) ≤
      hp2Kind (pqCanonHB w nIO) dInit
        (auTSigDelta0 S b n) (auTSigDelta1 S b n) c0' c1' := by
    dsimp only [c0', c1', tB, tD]
    by_cases h0 : (authGame S).kind t = 0
    · simp only [h0, ↓reduceIte, Nat.add_zero]
      refine le_trans ?_ (le_of_eq (hp2Kind_step_zero _ _ _ _ _ _))
      refine Nat.add_le_add_left ?_ _
      exact delta0_arith n b.q_total hnd.cost sp.cOn m0
    · simp only [h0, ↓reduceIte, Nat.add_zero]
      refine le_trans ?_ (le_of_eq (hp2Kind_step_nonzero _ _ _ _ _ _))
      refine Nat.add_le_add_left ?_ _
      exact delta1_arith n b.q_total hnd.cost sp.cOff m0
  have hfuel_ok :
      (natHandlePC hw0 (pqCanonFB w nIO) (compReq E EC hnd) F.sigXS (compLen E EC hnd)
        tD tS authQLay (layW_authQ hw64) (authRSer w []) 3).tPre + tB +
      (natHandlePC hw0 (pqCanonFB w nIO) (compReq E EC hnd) F.sigXS (compLen E EC hnd)
        tD tS authQLay (layW_authQ hw64) (authRSer w []) 3).tSuf + 1 ≤
      stepFuel w (phaseFuel 35 rcStep hnd) F.sigKs (authGame S) t := by
    by_cases h0 : (authGame S).kind t = 0
    · exact le_trans
        (by dsimp only [natHandlePC, tD, tB, tS]; simp only [h0, ↓reduceIte]; exact le_rfl)
        (hStepFuelOn h0)
    · exact le_trans
        (by dsimp only [natHandlePC, tD, tB, tS]; simp only [h0, ↓reduceIte]; exact le_rfl)
        (hStepFuelOff h0)
  have hCodeEq : compilePhase w E EC rcStep hnd =
      compilePhase w E EC
        (natHandlePC hw0 (pqCanonFB w nIO) (compReq E EC hnd) F.sigXS (compLen E EC hnd)
          tD tS authQLay (layW_authQ hw64) (authRSer w []) 3) hnd := by
    rw [hrcEq]
    exact compilePhase_natHandlePC_indep_t hw0 E EC (pqCanonFB w nIO) (compReq E EC hnd)
      F.sigXS F.sigXS (compLen E EC hnd) F.sigTDS F.sigTSS tD tS authQLay (layW_authQ hw64)
      (authRSer w []) 3 hnd
  have hOut_dec : ∀ r, Pser r → (authGame S).decR t ((authRSer w []).bits r) =
      (authCodec S).rdec t r := by
    intro r ⟨hnoDh, _⟩
    rw [authRSer_bits w [] t hnoDh, authGame_decR_encode]
  let B_any := max (canonSpace S b (b.q_ro + b.q_roRoot) nIO) (snap.touched.sup id + 1)
  have hsnap_any : ∀ a ∈ snap.touched, a < B_any := fun a ha =>
    lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) ha)) (Nat.le_max_right _ _)
  have hBS_any : auTSigHm S b n + tS ≤ B_any := le_trans hBS (Nat.le_max_left _ _)
  have hStepDec := natStep_phaseOKG_and_touched_at (I := kiSdJ w hw0)
    (B := B_any) hw0 RAMMacros.none sEnc (auTSigAns w hw0) E EC
    (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq E EC hnd)
    (hp2Kind (pqCanonHB w nIO) dInit (auTSigDelta0 S b n) (auTSigDelta1 S b n) c0 c1)
    (hp2Kind (pqCanonHB w nIO) dInit (auTSigDelta0 S b n) (auTSigDelta1 S b n) c0' c1')
    (auTSigHm S b n) F.sigXS tB tD tS
    (stepFuel w (phaseFuel 35 rcStep hnd) F.sigKs (authGame S) t)
    hBS_any authQLay (layW_authQ hw64) authQLay_noList (authRSer w []) (authRSer_t w [])
    hnd hgS le_rfl ((authCodec S).rdec t) ((authGame S).decR t) Pser hPG
    hWS hLaySOK hΔ_ok hHm' htS_ok hOut_dec snap hsnap_any hInv
    ((authGame S).encQ t) hinS (authQ_layEnc S t) (authQ_layOK S t) hqFit
    htDS htB_ok hfuel_ok hFitsS
  have hStepRaw := natStep_phaseOKG_and_touched_at (I := kiSdJ w hw0)
    (B := B_any) hw0 RAMMacros.none sEnc (auTSigAns w hw0) E EC
    (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq E EC hnd)
    (hp2Kind (pqCanonHB w nIO) dInit (auTSigDelta0 S b n) (auTSigDelta1 S b n) c0 c1)
    (hp2Kind (pqCanonHB w nIO) dInit (auTSigDelta0 S b n) (auTSigDelta1 S b n) c0' c1')
    (auTSigHm S b n) F.sigXS tB tD tS
    (stepFuel w (phaseFuel 35 rcStep hnd) F.sigKs (authGame S) t)
    hBS_any authQLay (layW_authQ hw64) authQLay_noList (authRSer w []) (authRSer_t w [])
    hnd hgS le_rfl (fun r => (authRSer w []).bits r) id Pser hPG
    hWS hLaySOK hΔ_ok hHm' htS_ok (fun _ _ => rfl) snap hsnap_any hInv
    ((authGame S).encQ t) hinS (authQ_layEnc S t) (authQ_layOK S t) hqFit
    htDS htB_ok hfuel_ok hFitsS
  refine ⟨?_, ?_, ?_⟩
  · rw [hCodeEq]
    exact hStepDec.1
  · intro hsnap_tch out c_end ho
    rw [hCodeEq] at ho
    exact (natStep_phaseOKG_and_touched_at (I := kiSdJ w hw0)
      (B := canonSpace S b (b.q_ro + b.q_roRoot) nIO) hw0 RAMMacros.none sEnc (auTSigAns w hw0) E EC
      (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq E EC hnd)
      (hp2Kind (pqCanonHB w nIO) dInit (auTSigDelta0 S b n) (auTSigDelta1 S b n) c0 c1)
      (hp2Kind (pqCanonHB w nIO) dInit (auTSigDelta0 S b n) (auTSigDelta1 S b n) c0' c1')
      (auTSigHm S b n) F.sigXS tB tD tS
      (stepFuel w (phaseFuel 35 rcStep hnd) F.sigKs (authGame S) t)
      hBS authQLay (layW_authQ hw64) authQLay_noList (authRSer w []) (authRSer_t w [])
      hnd hgS le_rfl ((authCodec S).rdec t) ((authGame S).decR t) Pser hPG
      hWS hLaySOK hΔ_ok hHm' htS_ok hOut_dec snap hsnap_tch hInv
      ((authGame S).encQ t) hinS (authQ_layEnc S t) (authQ_layOK S t) hqFit
      htDS htB_ok hfuel_ok hFitsS).2 ho
  · intro out c_end ho
    rw [hCodeEq] at ho
    obtain ⟨out', c', hsome, -, -, v, -, hvg, hrel⟩ :=
      phaseOKG_q_where_halts_queries w RAMMacros.none sEnc (auTSigAns w hw0) (fun _ _ => True) _ _
        snap ((authGame S).encQ t) hnd ρ id _ hStepRaw.1 (compQFit_true _ _ _)
        (wireAnsPred (auTSigAns w hw0)) (fun _ _ _ _ hy => hy) (some (out, c_end)) ho
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsome)
    have hout_eq : out = (authRSer w []).bits v.1 := hrel.1
    have hnoDh := (hPG v hvg).1
    rw [hout_eq, authRSer_bits w [] t hnoDh, authGame_decR_encode]

set_option linter.style.haveILetI false in
/-- **2-Kind `step` `PhaseOKG ∧ (touched < canonSpace) ∧ canonical output bit-roundtrip`** under
`AuthSigSideNoWireMax` + `AuTSigStepXOK`! -/
theorem auTSig_step_core {S : Setup} {b : QueryBudget} {w n c0 c1 : ℕ}
    (hs : AuthSigSideNoWireMax S b w n)
    (hc0 : c0 ≤ authKindCounts b 0) (hc1 : c1 ≤ authKindCounts b 1)
    (hk : c0 + c1 < b.q_total)
    (snap : RAMSnapshot numRegs) (s : a1s2ShadowStTy.denote) (t : AuthQuery S)
    (hk0 : (authGame S).kind t = 0 → c0 < authKindCounts b 0)
    (hk1 : (authGame S).kind t ≠ 0 → c1 < authKindCounts b 1)
    (hlen : ((authGame S).encQ t).length ≤ n)
    (hInv : NatInv2Kind w sEnc (pqCanonHB w (authNIO n))
      (auTSigDeltaInit S b w (by have := hs.1.1; omega) n)
      (auTSigDelta0 S b n) (auTSigDelta1 S b n) c0 c1 (auTSigHm S b n)
      (canonAuTSigR S b w (by have := hs.1.1; omega)).σ snap s)
    (hR : AuSigReach2 b n (c0 + c1) s)
    (hStepX : AuTSigStepXOK S b w (by have := hs.1.1; omega) n s t) :
    let hw64 : 64 ≤ w := hs.1.1
    let hw0 : 0 < w := by omega
    letI := (kiSdWS w hw0).domCodec
    letI := (kiSdWS w hw0).pairCodec
    let nIO := authNIO n
    let R := canonAuTSigR S b w hw0
    let F := canonAuthHeadlineFuels S b n
    let rc := canonAuTSigNatRCG S b hw64 n F
    let fuel := stepFuel w (phaseFuel 35 rc.step R.handle) F.sigKs (authGame S) t
    let c0' := c0 + if (authGame S).kind t = 0 then 1 else 0
    let c1' := c1 + if (authGame S).kind t = 0 then 0 else 1
    PhaseOKG w RAMMacros.none sEnc (auTSigAns w hw0)
      (compilePhase w (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap) rc.step R.handle)
      fuel snap ((authGame S).encQ t) R.handle (.cons s (.cons ((authCodec S).qenc t) .nil)) id
      (fun (p : List Bool × RAMSnapshot numRegs) (v : (authCodec S).R.denote × R.σ.denote) =>
        (authGame S).decR t p.1 = (authCodec S).rdec t v.1 ∧
          NatInv2Kind w sEnc (pqCanonHB w nIO) (auTSigDeltaInit S b w hw0 n)
            (auTSigDelta0 S b n) (auTSigDelta1 S b n) c0' c1' (auTSigHm S b n) R.σ p.2 v.2) ∧
    ((∀ a ∈ snap.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) nIO) →
      ∀ {out : List Bool} {c_end : RAMCfg numRegs},
        some (out, c_end) ∈ supportWhere (wireAnsPred (auTSigAns w hw0))
          (ramRunPhase (spec := wireSpec (kiSdJ w hw0)) w RAMMacros.none
            (compilePhase w (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap) rc.step R.handle)
            fuel snap ((authGame S).encQ t)) →
        ∀ a ∈ c_end.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) nIO) ∧
    (∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred (auTSigAns w hw0))
        (ramRunPhase (spec := wireSpec (kiSdJ w hw0)) w RAMMacros.none
          (compilePhase w (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap) rc.step R.handle)
          fuel snap ((authGame S).encQ t)) →
      out = BitCodec.encode ((authGame S).decR t out)) := by
  have hw64 : 64 ≤ w := hs.1.1
  have hw192 : w ≤ 192 := hs.1.2
  have hw0 : 0 < w := by omega
  letI := (kiSdWS w hw0).domCodec
  letI := (kiSdWS w hw0).pairCodec
  have hGen := canonAuTSig_redGenOK1HT_cap S b hw64 hw192
  obtain ⟨_, hLayS, _⟩ := canonAuTSig_phases_le_cap S b hw64
  obtain ⟨hStepPost, hFitsS, _, _, _⟩ := auSigReach2_step hs hk s hR t hlen
  exact auTSig_step_core_of_hnd hs hw0 hc0 hc1 snap s t hk0 hk1 hlen
    (auTSigDeltaInit S b w hw0 n)
    (fun _ _ hc0' hc1' => Nat.le_of_add_right_le (auTSig_hp2Kind_add_fin_le_hm hs hc0' hc1'))
    hInv
    (canonAuTSigR S b w hw0).handle
    (canonAuTSigNatRCG S b hw64 n (canonAuthHeadlineFuels S b n)).step
    (canonAuTSigNatRCG_step_eq S b hw64 hw0 n (canonAuthHeadlineFuels S b n))
    (hGen.handleAt (auTSig_compXB_exactX w hw0 (canonAuTSigR S b w hw0).handle))
    (pqCanonLayoutOK hLayS.2)
    (fun v hv => (hStepPost v hv).2)
    hFitsS
    hStepX.1
    hStepX.2
    (auTSig_stepFuel_ge_on S b hw64 n (canonAuTSigR S b w hw0).handle t)
    (auTSig_stepFuel_ge_off S b hw64 n (canonAuTSigR S b w hw0).handle t)

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigTruncPhase
