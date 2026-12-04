/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidCost  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidNq  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidCaps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidGsupp  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimCore  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXArms  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonestReach  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuHeadlineT  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGapDhReach  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthChalLeaf  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthC3aRes  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompXBExact  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.GsuppFiniteA  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.Guard
import Computational.Proofs.WordRAM.Compile.StatefulChal
import Computational.Proofs.WordRAM.Compile.CompileCodec2
import Computational.Proofs.WordRAM.Compile.Compiled
import Computational.Proofs.WordRAM.Compile.NatRangeCut
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.Compile.PqAuthMFTable
import Computational.Proofs.WordRAM.Compile.PqMFTightAuth
import Computational.Proofs.WordRAM.Compile.PqMFNodesKeyInd
import Computational.Proofs.WordRAM.Compile.PqMFNodesAuth1
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Compile.PqSampR
import Computational.Proofs.WordRAM.Compile.CompXBExactV
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.Touched.NativePhase
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful
import Computational.Proofs.WordRAM.Form1.Pqxdh.Desc
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonGsuppTransfer
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuthLeafOK
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonTruncE
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTruncFitsW
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiInitFin
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSplitCosts
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSharedArmsReach
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiGdhPhase
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonQueryCaps
import Computational.Proofs.WordRAM.Form1.PqTagCapLeavesClosed
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhBoundsH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDhProofs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeyGapDhBounds
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostRo

/-!
# Canonical `Auth.gdh` (`canonAuTGdhR`) `handle` (`step`) & `finish` `PhaseOKG` Cores (`AuthGdhSimMidStepFin`)

Untrusted, proofs only (`Computational/Proofs/`). Sub-module of the `AuthGdhSimMid`
`Auth.gdh` (`canonAuTGdhR`) simulation and resource bridge.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidStepFin

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMCfg RAMMacros RAMSnapshot ramRunPhase stepFuel)
open _root_.ReductionDsl (Env)
open _root_.SignalPqxdh (AuthQuery Bytes QueryBudget Setup)
open _root_.SignalPqxdh.Costed (authCodec authQT authRT pqAuthSigAndDdhIface)
open _root_.SignalPqxdh.Security (authKindCounts)
open _root_.SignalPqxdh.Security.RAM (authGame authWireMin gdhWire)
open Computational.Proofs.WordRAM.Compile.Interface (ValFitsW gsupp numRegs wireEval wireSpec)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Compile.Phase (InOK)
open Computational.Proofs.WordRAM.Compile.CompCompile (compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompileRed (compilePhase phaseFuel)
open Computational.Proofs.WordRAM.Compile.CompileSim (PhaseOKG compileRedB)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Native.DesSlope (ndesSlopeTD)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsAuth authGame_decR_encode
  authQLay authQLay_noList authQ_layEnc authQ_layOK authRSer authRSer_bits boolLay pbSer)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (layW_authQ layW_bool natFinishPC natHandlePC)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (canonAuthHeadlineFuels
  canonAuthSplitNums)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec (canonSpace)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (pqECNatAuthSigDdhCapG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (authNIO)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimCore (AuthGdhSideNoWireMax)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (desSerOKG_of_V)
open Computational.Proofs.WordRAM.Compile.Touched.NativePhase (authRSer_t pbSer_t)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (bool_layOK)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (authQ_valFitsW_of_fits
  authRSer_worstCase_ansCap23_le bool_layEnc nativeWire_bytes_decodeOut pbSer_bits pbSer_time_le)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (authRSer_tS_le)
open Computational.Proofs.WordRAM.Native.PqPhaseCodecAt (NatInv2Kind hp2Kind hp2Kind_step_nonzero
  hp2Kind_step_zero natDesSerOK_finishVR_at)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT (canonAuTGdhNatRCG canonAuTGdhR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (authNIO_ge_n)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiSdJ kiSdWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (phaseOKG_q_where_halts_queries)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (canonSpace_lt_two_pow_w_of_ramWidthOK
  natFin_phaseOKG_and_touched_at natStep_phaseOKG_and_touched_at phaseOKG_of_genOKCF pqCanonFB
  pqCanonHB pqCanonHm_add_ts_le pqCanonHm_natWidthAt_of_ramWidthOK pqCanonTSMax wireAnsPred)

open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXArms (auTGdhAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonestReach (hw0_of_side)

open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidCost (localCanonAuTGdh_redGenOK1HT_cap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidNq (localCanonAuTGdh_handle_noDhSecrets)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidCaps (localCanonAuTGdh_finish_len_le_32)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidGsupp (AuTGdhDynReachG auTGdhDelta0
  auTGdhDelta1 auTGdhDeltaInit auTGdhHm auTGdh_compXB_exactX auTGdh_hp2Kind_add_fin_le_hm
  auTGdh_layoutOK auTGdh_stepFuel_ge_off auTGdh_stepFuel_ge_on auTGdh_tB_off_le_delta1
  auTGdh_tB_on_le_delta0 authQLay_ndesSlopeTD_le boolLay_ndesSlopeTD_le compQFit_true
  compilePhase_natHandlePC_indep_t inOK_pqCanonHB_of_len_le phaseOKG_mono_rel)

set_option linter.style.haveILetI false in
/-- **Core `step` (`handle`) `PhaseOKG` (decoded & raw bits) + `touched < canonSpace` +
`out = encode (decR t out)`** at 2-kind `(c0, c1)` state under `AuthGdhSideNoWireMax`. -/
theorem auTGdh_step_core {S : Setup} {b : QueryBudget} {w n q_cap c0 c1 : ℕ}
    {Q_bare Q_short : (g : pqAuthSigAndDdhIface.Tag) → (pqAuthSigAndDdhIface.dom g).denote → Prop}
    (hSide : AuthGdhSideNoWireMax S b w n) (hq_cap : q_cap ≤ n)
    (D : AuTGdhDynReachG S b Q_bare Q_short q_cap hSide)
    (snap : RAMSnapshot numRegs) (s : (canonAuTGdhR S b w (hw0_of_side hSide)).σ.denote)
    (t : AuthQuery S)
    (hc0 : c0 ≤ authKindCounts b 0) (hc1 : c1 ≤ authKindCounts b 1)
    (hsum : c0 + c1 < b.q_total)
    (hk0 : (authGame S).kind t = 0 → c0 < authKindCounts b 0)
    (hk1 : (authGame S).kind t ≠ 0 → c1 < authKindCounts b 1)
    (hlen : ((authGame S).encQ t).length ≤ q_cap)
    (hInv : NatInv2Kind w sEnc (pqCanonHB w (authNIO n))
      (auTGdhDeltaInit S b w (hw0_of_side hSide) n)
      (auTGdhDelta0 S b n) (auTGdhDelta1 S b n) c0 c1 (auTGdhHm S b n)
      (canonAuTGdhR S b w (hw0_of_side hSide)).σ snap s)
    (hR : D.Reach2 c0 c1 s) :
    let hw64 : 64 ≤ w := hSide.1.1
    let hw0 : 0 < w := hw0_of_side hSide
    letI := (kiSdWS w hw0).domCodec
    letI := (kiSdWS w hw0).pairCodec
    let nIO := authNIO n
    let R := canonAuTGdhR S b w hw0
    let F := canonAuthHeadlineFuels S b n
    let rc := canonAuTGdhNatRCG S b hw64 n F
    let fuel := stepFuel w (phaseFuel 35 rc.step R.handle) F.gdhKs (authGame S) t
    let c0' := c0 + if (authGame S).kind t = 0 then 1 else 0
    let c1' := c1 + if (authGame S).kind t = 0 then 0 else 1
    PhaseOKG w RAMMacros.none sEnc (auTGdhAns w hw0)
      (compilePhase w (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap) rc.step R.handle)
      fuel snap ((authGame S).encQ t) R.handle (.cons s (.cons ((authCodec S).qenc t) .nil)) id
      (fun (p : List Bool × RAMSnapshot numRegs) (v : (authCodec S).R.denote × R.σ.denote) =>
        (authGame S).decR t p.1 = (authCodec S).rdec t v.1 ∧
          NatInv2Kind w sEnc (pqCanonHB w nIO) (auTGdhDeltaInit S b w hw0 n)
            (auTGdhDelta0 S b n) (auTGdhDelta1 S b n) c0' c1' (auTGdhHm S b n) R.σ p.2 v.2) ∧
    PhaseOKG w RAMMacros.none sEnc (auTGdhAns w hw0)
      (compilePhase w (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap) rc.step R.handle)
      fuel snap ((authGame S).encQ t) R.handle (.cons s (.cons ((authCodec S).qenc t) .nil)) id
      (fun (p : List Bool × RAMSnapshot numRegs) (v : (authCodec S).R.denote × R.σ.denote) =>
        p.1 = (authRSer w []).bits v.1 ∧
          NatInv2Kind w sEnc (pqCanonHB w nIO) (auTGdhDeltaInit S b w hw0 n)
            (auTGdhDelta0 S b n) (auTGdhDelta1 S b n) c0' c1' (auTGdhHm S b n) R.σ p.2 v.2) ∧
    ((∀ a ∈ snap.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) nIO) →
      ∀ {out : List Bool} {c_end : RAMCfg numRegs},
        some (out, c_end) ∈ supportWhere (wireAnsPred (auTGdhAns w hw0))
          (ramRunPhase (spec := wireSpec (kiSdJ w hw0)) w RAMMacros.none
            (compilePhase w (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap) rc.step R.handle)
            fuel snap ((authGame S).encQ t)) →
        ∀ a ∈ c_end.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) nIO) ∧
    (∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred (auTGdhAns w hw0))
        (ramRunPhase (spec := wireSpec (kiSdJ w hw0)) w RAMMacros.none
          (compilePhase w (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap) rc.step R.handle)
          fuel snap ((authGame S).encQ t)) →
      out = BitCodec.encode ((authGame S).decR t out)) := by
  have hw64 : 64 ≤ w := hSide.1.1
  have hw192 : w ≤ 192 := hSide.1.2
  let hw0 : 0 < w := hw0_of_side hSide
  let nIO := authNIO n
  let c0' := c0 + if (authGame S).kind t = 0 then 1 else 0
  let c1' := c1 + if (authGame S).kind t = 0 then 0 else 1
  have hc0' : c0' ≤ authKindCounts b 0 := by
    dsimp only [c0']; split_ifs with h0
    · have := hk0 h0; omega
    · exact hc0
  have hc1' : c1' ≤ authKindCounts b 1 := by
    dsimp only [c1']; split_ifs with h0
    · omega
    · have := hk1 h0; omega
  have hlen_n : ((authGame S).encQ t).length ≤ n := le_trans hlen hq_cap
  have hn_le_nIO := authNIO_ge_n n
  have hinS : InOK w (pqCanonHB w nIO) ((authGame S).encQ t) :=
    inOK_pqCanonHB_of_len_le hw0 hSide.2.2.2 (le_trans hlen_n hn_le_nIO)
  have htDS : ndesSlopeTD authQLay w ((authGame S).encQ t).length ≤ 70 * (n + 1) + 30000 :=
    authQLay_ndesSlopeTD_le hw192 t hlen_n
  have hsp := canonSpace_lt_two_pow_w_of_ramWidthOK hSide.2.2.2
  have hqFit : ValFitsW w sEnc authQT ((authCodec S).qenc t) :=
    authQ_valFitsW_of_fits hSide.2.2.1 hw64 t (by
      unfold Fits canonSpace at *
      have : (BitCodec.encode t).length ≤ n := hlen_n
      omega)
  let tD := 70 * (n + 1) + 30000
  let tS := if (authGame S).kind t = 0 then 26 * (n + 1) + 3400000000 else 150000
  let Pser : authRT.denote → Prop := fun r =>
    NoDhSecretsAuth r ∧
      (BitCodec.encode ((authCodec S).rdec t r)).length ≤
        if (authGame S).kind t = 0 then n + 8 * 2 ^ 23 + 2048 else 3000
  have htS_max : tS ≤ pqCanonTSMax nIO := by
    dsimp only [tS, pqCanonTSMax]
    split_ifs <;> omega
  have hWS := pqCanonHm_natWidthAt_of_ramWidthOK (n := n) hw0 htS_max hSide.2.2.2
  have hBS := pqCanonHm_add_ts_le S b (q_off := b.q_ro + b.q_roRoot) (n := n) htS_max
  have htS_ok : ∀ r, Pser r → 5 + (authRSer w []).time r + 5 ≤ tS := by
    intro r ⟨hnoDh, hrlen⟩
    dsimp only [tS]
    split_ifs with h0
    · simp only [h0, ↓reduceIte] at hrlen
      have h23 := authRSer_worstCase_ansCap23_le w (π := []) (by simp) t hnoDh hrlen
      omega
    · simp only [h0, ↓reduceIte] at hrlen
      have h24 := authRSer_tS_le w t hnoDh hrlen
      omega
  letI := (kiSdWS w hw0).domCodec
  letI := (kiSdWS w hw0).pairCodec
  let R := canonAuTGdhR S b w hw0
  let E := pqAuthEMF w
  let EC := pqECNatAuthSigDdhCapG w hw0 authAnsCap
  let F := canonAuthHeadlineFuels S b n
  let rc := canonAuTGdhNatRCG S b hw64 n F
  let sp := (canonAuthSplitNums S b).gdh
  let m0 := authKindCounts b 0
  let ρ : Env [R.σ, (authCodec S).Q] := .cons s (.cons ((authCodec S).qenc t) .nil)
  have hHm' : hp2Kind (pqCanonHB w nIO) (auTGdhDeltaInit S b w hw0 n)
      (auTGdhDelta0 S b n) (auTGdhDelta1 S b n) c0' c1' ≤ auTGdhHm S b n :=
    Nat.le_of_add_right_le (auTGdh_hp2Kind_add_fin_le_hm hSide hc0' hc1')
  have hcap : Fits w authAnsCap :=
    lt_of_lt_of_le (by unfold authAnsCap; decide : authAnsCap < 2 ^ 64)
      (Nat.pow_le_pow_right (by decide) hw64)
  have hGen := localCanonAuTGdh_redGenOK1HT_cap S b hw64 hw192 (by unfold authAnsCap; decide) hcap
  have hgS := hGen.handleAt (auTGdh_compXB_exactX w hw0 R.handle)
  obtain ⟨_, hLayS, _⟩ := auTGdh_layoutOK S b hw64 nIO
  have hFitsS := D.fitsStep hc0 hc1 hsum hk0 hk1 hlen hR
  have htB_ok := D.costXStep hw64 hc0 hc1 hsum hk0 hk1 hlen hR
  have hResp := D.respStep hc0 hc1 hsum hk0 hk1 hlen hR
  let tB := if (authGame S).kind t = 0 then
      min (35 * R.handle.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
        (10850 * sp.cOn + 4000000000 * (m0 + 1) + 150 * (n + 1))
    else
      min (35 * R.handle.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
        (10850 * sp.cOff + 160000000 * m0 + 400000000 + 30 * (n + 1))
  have hPG : ∀ v ∈ gsupp (kiSdJ w hw0) (auTGdhAns w hw0) (wireEval R.handle ρ), Pser v.1 :=
    fun v hv => ⟨localCanonAuTGdh_handle_noDhSecrets S b hw0 authAnsCap s _ v hv, hResp v hv⟩
  have hΔ_ok : hp2Kind (pqCanonHB w nIO) (auTGdhDeltaInit S b w hw0 n)
      (auTGdhDelta0 S b n) (auTGdhDelta1 S b n) c0 c1 + (tD + tB) ≤
      hp2Kind (pqCanonHB w nIO) (auTGdhDeltaInit S b w hw0 n)
        (auTGdhDelta0 S b n) (auTGdhDelta1 S b n) c0' c1' := by
    dsimp only [c0', c1', tB, tD]
    by_cases h0 : (authGame S).kind t = 0
    · simp only [h0, ↓reduceIte, Nat.add_zero]
      rw [← hp2Kind_step_zero]
      exact Nat.add_le_add_left (auTGdh_tB_on_le_delta0 S b n _ (Nat.min_le_right _ _)) _
    · simp only [h0, ↓reduceIte, Nat.add_zero]
      rw [← hp2Kind_step_nonzero]
      exact Nat.add_le_add_left (auTGdh_tB_off_le_delta1 S b n _ (Nat.min_le_right _ _)) _
  have hfuel_ok :
      (natHandlePC hw0 (pqCanonFB w nIO) (compReq E EC R.handle) 0 (compLen E EC R.handle)
        tD tS authQLay (layW_authQ hw64) (authRSer w []) 3).tPre + tB +
      (natHandlePC hw0 (pqCanonFB w nIO) (compReq E EC R.handle) 0 (compLen E EC R.handle)
        tD tS authQLay (layW_authQ hw64) (authRSer w []) 3).tSuf + 1 ≤
      stepFuel w (phaseFuel 35 rc.step R.handle) F.gdhKs (authGame S) t := by
    dsimp only [natHandlePC, tD, tB, tS]
    by_cases h0 : (authGame S).kind t = 0
    · simp only [h0, ↓reduceIte]
      exact auTGdh_stepFuel_ge_on S b hw64 hw0 n t h0
    · simp only [h0, ↓reduceIte]
      exact auTGdh_stepFuel_ge_off S b hw64 hw0 n t h0
  have hCodeEq : compilePhase w E EC rc.step R.handle =
      compilePhase w E EC
        (natHandlePC hw0 (pqCanonFB w nIO) (compReq E EC R.handle) 0 (compLen E EC R.handle)
          tD tS authQLay (layW_authQ hw64) (authRSer w []) 3) R.handle :=
    compilePhase_natHandlePC_indep_t hw0 E EC (pqCanonFB w nIO) (compReq E EC R.handle) F.gdhXS
      (compLen E EC R.handle) F.gdhTDS F.gdhTSS tD tS authQLay (layW_authQ hw64) (authRSer w []) 3
      R.handle
  have hOut_dec : ∀ r, Pser r → (authGame S).decR t ((authRSer w []).bits r) =
      (authCodec S).rdec t r := by
    intro r ⟨hnoDh, _⟩
    rw [authRSer_bits w [] t hnoDh, authGame_decR_encode]
  let B_any := max (canonSpace S b (b.q_ro + b.q_roRoot) nIO) (snap.touched.sup id + 1)
  have hsnap_any : ∀ a ∈ snap.touched, a < B_any := fun a ha =>
    lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) ha)) (Nat.le_max_right _ _)
  have hBS_any : auTGdhHm S b n + tS ≤ B_any := le_trans hBS (Nat.le_max_left _ _)
  have hStepDec := natStep_phaseOKG_and_touched_at (I := kiSdJ w hw0)
    (B := B_any) hw0 RAMMacros.none sEnc (auTGdhAns w hw0) E EC
    (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq E EC R.handle)
    (hp2Kind (pqCanonHB w nIO) (auTGdhDeltaInit S b w hw0 n) (auTGdhDelta0 S b n)
      (auTGdhDelta1 S b n) c0 c1)
    (hp2Kind (pqCanonHB w nIO) (auTGdhDeltaInit S b w hw0 n) (auTGdhDelta0 S b n)
      (auTGdhDelta1 S b n) c0' c1')
    (auTGdhHm S b n) 0 tB tD tS
    (stepFuel w (phaseFuel 35 rc.step R.handle) F.gdhKs (authGame S) t)
    hBS_any authQLay (layW_authQ hw64) authQLay_noList (authRSer w []) (authRSer_t w [])
    R.handle hgS le_rfl ((authCodec S).rdec t) ((authGame S).decR t) Pser hPG
    hWS hLayS hΔ_ok hHm' htS_ok hOut_dec snap hsnap_any hInv
    ((authGame S).encQ t) hinS (authQ_layEnc S t) (authQ_layOK S t) hqFit
    htDS htB_ok hfuel_ok hFitsS
  have hStepRaw := natStep_phaseOKG_and_touched_at (I := kiSdJ w hw0)
    (B := B_any) hw0 RAMMacros.none sEnc (auTGdhAns w hw0) E EC
    (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq E EC R.handle)
    (hp2Kind (pqCanonHB w nIO) (auTGdhDeltaInit S b w hw0 n) (auTGdhDelta0 S b n)
      (auTGdhDelta1 S b n) c0 c1)
    (hp2Kind (pqCanonHB w nIO) (auTGdhDeltaInit S b w hw0 n) (auTGdhDelta0 S b n)
      (auTGdhDelta1 S b n) c0' c1')
    (auTGdhHm S b n) 0 tB tD tS
    (stepFuel w (phaseFuel 35 rc.step R.handle) F.gdhKs (authGame S) t)
    hBS_any authQLay (layW_authQ hw64) authQLay_noList (authRSer w []) (authRSer_t w [])
    R.handle hgS le_rfl (fun r => (authRSer w []).bits r) id Pser hPG
    hWS hLayS hΔ_ok hHm' htS_ok (fun _ _ => rfl) snap hsnap_any hInv
    ((authGame S).encQ t) hinS (authQ_layEnc S t) (authQ_layOK S t) hqFit
    htDS htB_ok hfuel_ok hFitsS
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hCodeEq]
    exact hStepDec.1
  · rw [hCodeEq]
    exact hStepRaw.1
  · intro hsnap_tch out c_end ho
    rw [hCodeEq] at ho
    exact (natStep_phaseOKG_and_touched_at (I := kiSdJ w hw0)
      (B := canonSpace S b (b.q_ro + b.q_roRoot) nIO) hw0 RAMMacros.none sEnc (auTGdhAns w hw0) E EC
      (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq E EC R.handle)
      (hp2Kind (pqCanonHB w nIO) (auTGdhDeltaInit S b w hw0 n) (auTGdhDelta0 S b n)
        (auTGdhDelta1 S b n) c0 c1)
      (hp2Kind (pqCanonHB w nIO) (auTGdhDeltaInit S b w hw0 n) (auTGdhDelta0 S b n)
        (auTGdhDelta1 S b n) c0' c1')
      (auTGdhHm S b n) 0 tB tD tS
      (stepFuel w (phaseFuel 35 rc.step R.handle) F.gdhKs (authGame S) t)
      hBS authQLay (layW_authQ hw64) authQLay_noList (authRSer w []) (authRSer_t w [])
      R.handle hgS le_rfl ((authCodec S).rdec t) ((authGame S).decR t) Pser hPG
      hWS hLayS hΔ_ok hHm' htS_ok hOut_dec snap hsnap_tch hInv
      ((authGame S).encQ t) hinS (authQ_layEnc S t) (authQ_layOK S t) hqFit
      htDS htB_ok hfuel_ok hFitsS).2 ho
  · intro out c_end ho
    rw [hCodeEq] at ho
    obtain ⟨out', c', hsome, -, -, v, -, hvg, hrel⟩ :=
      phaseOKG_q_where_halts_queries w RAMMacros.none sEnc (auTGdhAns w hw0) (fun _ _ => True) _ _
        snap ((authGame S).encQ t) R.handle ρ id _ hStepRaw.1 (compQFit_true _ _ _)
        (wireAnsPred (auTGdhAns w hw0)) (fun _ _ _ _ hy => hy) (some (out, c_end)) ho
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsome)
    have hout_eq : out = (authRSer w []).bits v.1 := hrel.1
    have hnoDh := localCanonAuTGdh_handle_noDhSecrets S b hw0 authAnsCap s _ v hvg
    rw [hout_eq, authRSer_bits w [] t hnoDh, authGame_decR_encode]

private theorem auTGdh_cAOut_len_le {S : Setup} {n : ℕ} (hn_min : authWireMin ≤ n) (bv : Bool) :
    ((gdhWire (authGame S)).cAOut.encode bv).length ≤ authNIO n := by
  have h1 : ((gdhWire (authGame S)).cAOut.encode bv).length = 1 := by cases bv <;> rfl
  have h512 : 512 ≤ n := le_trans (by unfold authWireMin; decide) hn_min
  have hn := authNIO_ge_n n
  omega

private theorem auTGdh_pbSer32_tS_le (w nIO : ℕ) {o : Bytes} (ho : o.length ≤ 32) :
    5 + (pbSer w 32 []).time o + 5 ≤ 100 * (nIO + 1) + 40000000 := by
  have ht := pbSer_time_le w 32 o
  have hl : (BitCodec.encode o).length = 9 * o.length + 1 :=
    Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_bytes_len o
  omega

set_option linter.style.haveILetI false in
/-- **Core `finish` `PhaseOKG` (decoded & raw `pbSer` bits) + `touched < canonSpace`** at 2-kind
`(c0, c1)` state under `AuthGdhSideNoWireMax` (`hPG` `o.length ≤ 32` is discharged UNCONDITIONALLY
via `localCanonAuTGdh_finish_len_le_32`!). -/
theorem auTGdh_fin_core {S : Setup} {b : QueryBudget} {w n q_cap c0 c1 : ℕ}
    {Q_bare Q_short : (g : pqAuthSigAndDdhIface.Tag) → (pqAuthSigAndDdhIface.dom g).denote → Prop}
    (hSide : AuthGdhSideNoWireMax S b w n) (D : AuTGdhDynReachG S b Q_bare Q_short q_cap hSide)
    (snap : RAMSnapshot numRegs) (s : (canonAuTGdhR S b w (hw0_of_side hSide)).σ.denote)
    (bv : Bool)
    (hc0 : c0 ≤ authKindCounts b 0) (hc1 : c1 ≤ authKindCounts b 1)
    (hsum : c0 + c1 ≤ b.q_total)
    (hInv : NatInv2Kind w sEnc (pqCanonHB w (authNIO n))
      (auTGdhDeltaInit S b w (hw0_of_side hSide) n)
      (auTGdhDelta0 S b n) (auTGdhDelta1 S b n) c0 c1 (auTGdhHm S b n)
      (canonAuTGdhR S b w (hw0_of_side hSide)).σ snap s)
    (hR : D.Reach2 c0 c1 s) :
    let hw64 : 64 ≤ w := hSide.1.1
    let hw0 : 0 < w := hw0_of_side hSide
    letI := (kiSdWS w hw0).domCodec
    letI := (kiSdWS w hw0).pairCodec
    let nIO := authNIO n
    let R := canonAuTGdhR S b w hw0
    let R0 := compileRedB 35 w (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap) R
      (canonAuTGdhNatRCG S b hw64 n (canonAuthHeadlineFuels S b n))
    PhaseOKG w RAMMacros.none sEnc (auTGdhAns w hw0) R0.finishP R0.tFin snap
      ((gdhWire (authGame S)).cAOut.encode bv) R.finish (.cons s (.cons bv .nil)) id
      (fun (p : List Bool × RAMSnapshot numRegs) (o : Bytes) =>
        ((gdhWire (authGame S)).withBridge (wireBridgeT (kiSdJ w hw0))).cOut.decodeOut p.1 = o) ∧
    PhaseOKG w RAMMacros.none sEnc (auTGdhAns w hw0) R0.finishP R0.tFin snap
      ((gdhWire (authGame S)).cAOut.encode bv) R.finish (.cons s (.cons bv .nil)) id
      (fun (p : List Bool × RAMSnapshot numRegs) (o : Bytes) =>
        p.1 = (pbSer w 32 []).bits o) ∧
    ((∀ a ∈ snap.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) nIO) →
      ∀ {out : List Bool} {c_end : RAMCfg numRegs},
        some (out, c_end) ∈ supportWhere (wireAnsPred (auTGdhAns w hw0))
          (ramRunPhase (spec := wireSpec (kiSdJ w hw0)) w RAMMacros.none R0.finishP R0.tFin snap
            ((gdhWire (authGame S)).cAOut.encode bv)) →
        ∀ a ∈ c_end.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) nIO) := by
  have hw64 : 64 ≤ w := hSide.1.1
  have hw192 : w ≤ 192 := hSide.1.2
  let hw0 : 0 < w := hw0_of_side hSide
  let nIO := authNIO n
  have htSF_max : 100 * (nIO + 1) + 40000000 ≤ pqCanonTSMax nIO := by unfold pqCanonTSMax; omega
  have hWF := pqCanonHm_natWidthAt_of_ramWidthOK (n := n) hw0 htSF_max hSide.2.2.2
  have hBF := pqCanonHm_add_ts_le S b (q_off := b.q_ro + b.q_roRoot) (n := n) htSF_max
  have hbs_len := auTGdh_cAOut_len_le (S := S) hSide.2.1 bv
  have hinF := inOK_pqCanonHB_of_len_le hw0 hSide.2.2.2 hbs_len
  have htDF : ndesSlopeTD boolLay w ((gdhWire (authGame S)).cAOut.encode bv).length ≤
      70 * (nIO + 1) + 30000 := boolLay_ndesSlopeTD_le hw192 bv
  letI := (kiSdWS w hw0).domCodec
  letI := (kiSdWS w hw0).pairCodec
  let R := canonAuTGdhR S b w hw0
  let E := pqAuthEMF w
  let EC := pqECNatAuthSigDdhCapG w hw0 authAnsCap
  let F := canonAuthHeadlineFuels S b n
  have hcap : Fits w authAnsCap :=
    lt_of_lt_of_le (by unfold authAnsCap; decide : authAnsCap < 2 ^ 64)
      (Nat.pow_le_pow_right (by decide) hw64)
  have hGen := localCanonAuTGdh_redGenOK1HT_cap S b hw64 hw192 (by unfold authAnsCap; decide) hcap
  have hgF := hGen.finish (auTGdh_compXB_exactX w hw0 R.finish)
  obtain ⟨_, _, hLayF⟩ := auTGdh_layoutOK S b hw64 nIO
  have hΔF := auTGdh_hp2Kind_add_fin_le_hm hSide hc0 hc1
  dsimp only at hΔF
  have htBF : 35 * R.finish.cost + exactX (auTGdhAns w hw0) E EC R.finish (.cons s (.cons bv .nil)) ≤
      35 * R.finish.cost + F.gdhXF :=
    Nat.add_le_add_left (D.xFin hw64 bv hc0 hc1 hsum hR) _
  have hFitsF := D.fitsFin bv hc0 hc1 hsum hR
  have hPGF : ∀ o ∈ gsupp (kiSdJ w hw0) (auTGdhAns w hw0) (wireEval R.finish (.cons s (.cons bv .nil))),
      o.length ≤ 32 :=
    localCanonAuTGdh_finish_len_le_32 S b hw0 (auTGdhAns w hw0) s bv
  let pc := natFinishPC hw0 (pqCanonFB w nIO) (compReq E EC R.finish) F.gdhXF
    (compLen E EC R.finish) (70 * (nIO + 1) + 30000) (100 * (nIO + 1) + 40000000)
    boolLay (layW_bool w) (pbSer w 32 []) 3
  have hlBF : (compileComp w E EC R.finish pc.offs pc.dst pc.pre.length).length =
      compLen E EC R.finish := hgF.toGenOKCF.1 _ _ _
  have hdsBits := desSerOKG_of_V (natDesSerOK_finishVR_at (I := kiSdJ w hw0) hw0 RAMMacros.none
    sEnc (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq E EC R.finish)
    (hp2Kind (pqCanonHB w nIO) (auTGdhDeltaInit S b w hw0 n) (auTGdhDelta0 S b n)
      (auTGdhDelta1 S b n) c0 c1)
    (auTGdhHm S b n) F.gdhXF (compLen E EC R.finish)
    (35 * R.finish.cost + F.gdhXF) (70 * (nIO + 1) + 30000) (100 * (nIO + 1) + 40000000)
    boolLay (layW_bool w) rfl (pbSer w 32 [])
    (compileComp w E EC R.finish pc.offs pc.dst pc.pre.length) hlBF
    (fun bs' o => bs' = (pbSer w 32 []).bits o) (fun o : Bytes => o.length ≤ 32) _ hPGF
    hWF hLayF hΔF (fun o ho => auTGdh_pbSer32_tS_le w nIO ho) (fun _ _ => rfl) snap s hInv
    ((gdhWire (authGame S)).cAOut.encode bv) hinF
    (bool_layEnc bv).symm (bool_layOK bv) trivial htDF)
  have hPhaseBits := phaseOKG_of_genOKCF hgF.toGenOKCF pc le_rfl snap
    ((gdhWire (authGame S)).cAOut.encode bv) (.cons s (.cons bv .nil)) htBF
    (le_rfl : pc.tPre + (35 * R.finish.cost + F.gdhXF) + pc.tSuf + 1 ≤
      phaseFuel 35 (canonAuTGdhNatRCG S b hw64 n F).fin R.finish)
    id (fun (p : List Bool × RAMSnapshot numRegs) (o : Bytes) => p.1 = (pbSer w 32 []).bits o)
    hdsBits hFitsF
  have hDecOut : ∀ o : Bytes,
      ((gdhWire (authGame S)).withBridge (wireBridgeT (kiSdJ w hw0))).cOut.decodeOut
        ((pbSer w 32 []).bits o) = o := by
    intro o
    rw [pbSer_bits]
    exact nativeWire_bytes_decodeOut [] o
  refine ⟨phaseOKG_mono_rel hPhaseBits fun p o heq => by rw [heq, hDecOut], hPhaseBits,
    fun hsnap_tch out c_end ho => ?_⟩
  exact (natFin_phaseOKG_and_touched_at (I := kiSdJ w hw0)
    (B := canonSpace S b (b.q_ro + b.q_roRoot) nIO) hw0 RAMMacros.none sEnc (auTGdhAns w hw0) E EC
    (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq E EC R.finish)
    (hp2Kind (pqCanonHB w nIO) (auTGdhDeltaInit S b w hw0 n) (auTGdhDelta0 S b n)
      (auTGdhDelta1 S b n) c0 c1)
    (auTGdhHm S b n) F.gdhXF (35 * R.finish.cost + F.gdhXF)
    (70 * (nIO + 1) + 30000) (100 * (nIO + 1) + 40000000)
    (phaseFuel 35 (canonAuTGdhNatRCG S b hw64 n F).fin R.finish)
    hBF boolLay (layW_bool w) rfl (pbSer w 32 []) (pbSer_t w 32 []) R.finish hgF le_rfl
    ((gdhWire (authGame S)).withBridge (wireBridgeT (kiSdJ w hw0))).cOut.decodeOut
    (fun o : Bytes => o.length ≤ 32) hPGF hWF hLayF hΔF
    (fun o ho => auTGdh_pbSer32_tS_le w nIO ho) (fun o _ => hDecOut o) snap hsnap_tch hInv
    ((gdhWire (authGame S)).cAOut.encode bv) hinF
    (bool_layEnc bv).symm (bool_layOK bv) trivial htDF htBF le_rfl hFitsF).2 ho

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidStepFin
