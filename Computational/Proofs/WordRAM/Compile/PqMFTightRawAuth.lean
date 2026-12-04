/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.PqMFTightRawKeyInd  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.PqMFTightAuthCodec
import Computational.Proofs.WordRAM.Form1.AuthGapDhKHSize
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostShcrH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostCpaH

/-!
# Tight Raw-Program Statistics for all 7 `Auth` Reductions (`PqMFTightRawAuth`)

Untrusted, proofs only (`Computational/Proofs/WordRAM/Compile/`).
Exports `RawStats1` / `RawStats2` at `N₀ = 2 ^ 22` for all 7 `Auth` reductions of `authPqMFRedsTOf`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqMFTightRawAuth

open OracleSpec
open _root_.MainSecurity (BitCodec natFieldBits)
open _root_.ReductionDsl (Comp CostedReduction GameCodec Iface TwoStageCostedReduction Ty bits
  pqAtomicOps pqAtomicSig reductionSizeBudget)
open _root_.SignalPqxdh (QueryBudget Setup authMaxAdLen authMaxMsgLen authMaxWireLen)
open _root_.SignalPqxdh.Costed (pqAuthPrimIface pqAuthSigAndDdhIface pqPrfHmacIface pqPrfMkIface)
open _root_.SignalPqxdh.Security (stepCostBudget)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (aeadCpa1KeyKindProgH prfCk1KeyKindProgH prfHmac1KeyKindProgH prfMsgKeys1KeyKindProgH
   shcrAuth1KeyKindProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostCpaH
  (aeadCpa1KeyKindProgH_size_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostH
  (prfCk1KeyKindProgH_size_le prfHmac1KeyKindProgH_size_le prfMsgKeys1KeyKindProgH_size_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostShcrH
  (shcrAuth1KeyKindProgH_size_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH
  (a1g2KindProgH a1s2KindProgH)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes wideSum)
open Computational.Proofs.WordRAM.Compile.CompCompile (compLen compReq)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode RedCode compilePhase)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (compileRed2B)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Compile.PqMFNodesAuth1 (a1g2H_finish_nb a1g2H_handle_nb
  a1g2H_init_nb a1s2H_finish_nb a1s2H_handle_nb a1s2H_init_nb ckH_finish_nb ckH_handle_nb
  ckH_init_nb hmH_finish_nb hmH_handle_nb hmH_init_nb mkH_finish_nb mkH_handle_nb mkH_init_nb)
open Computational.Proofs.WordRAM.Compile.PqMFNodesAuth2 (cpaH_chDone_nb cpaH_finish_nb
  cpaH_handlePost_nb cpaH_handlePre_nb cpaH_init_nb cpaH_resume_nb shcrAH_chDone_nb
  shcrAH_finish_nb shcrAH_handlePost_nb shcrAH_handlePre_nb shcrAH_init_nb shcrAH_resume_nb)
open Computational.Proofs.WordRAM.Compile.PqMFNodesKeyInd (compNB compNodes_le_of_nb)
open Computational.Proofs.WordRAM.Compile.PqMFTightAuth (PhaseCodeSmall22 RedCode2Small22 RedCodeSmall22
  a1g2H_finish_pb a1g2H_handle_pb a1g2H_init_pb a1s2H_finish_pb a1s2H_handle_pb a1s2H_init_pb
  authPhaseB authPhaseB_clampPhase1 authPhaseB_clampPhase3 canonAuthPrimC_stats
  canonPrfHmacC_stats canonPrfMkC_stats ckH_finish_pb ckH_handle_pb ckH_init_pb compNB_clampPhase1
  compNB_clampPhase3 compNodes_reSampC compQueries_reSampC compSamps_reSampC cpaH_chDone_pb
  cpaH_finish_pb cpaH_handlePost_pb cpaH_handlePre_pb cpaH_init_pb cpaH_resume_pb hmH_finish_pb
  hmH_handle_pb hmH_init_pb mkH_finish_pb mkH_handle_pb mkH_init_pb of_authPhaseB
  pqAuthTightCompLen pqAuthTightCompLen_reSampC shcrAH_chDone_pb shcrAH_finish_pb
  shcrAH_handlePost_pb shcrAH_handlePre_pb shcrAH_init_pb shcrAH_resume_pb)
open Computational.Proofs.WordRAM.Compile.PqMFTightAuthCodec (auth_cpa_prePC_small22
  auth_handlePC_small22 auth_shcr_prePC_small22 compLen_asmExtCodeC_le
  compReq_asmExtCodeC_le_7_nodes natCdPC_small22 natFin2PC_small22 natFinishPC_small22
  natInitPC_small22 natResPC_small22 wordsFor_fb_hb2M_le_two_pow_192)
open Computational.Proofs.WordRAM.Compile.PqMFTightNoQHM (PhaseCodeNoQHM QuerySerNoQHM
  noQHM_authRSer noQHM_boolSer noQHM_natCdPC noQHM_natFin2PC noQHM_natFinishPC noQHM_natHandlePC
  noQHM_natInitPC noQHM_natPrePC noQHM_natResPC noQHM_pbPairSer noQHM_pbSer noQHM_pbTripleSer
  noQHM_pqAuthPrimQuerySer noQHM_pqAuthSigDdhQuerySer noQHM_pqPrfHmacQuerySer noQHM_pqPrfMkQuerySer
  noQHM_unitSer)
open Computational.Proofs.WordRAM.Compile.PqMFTightRawKeyInd (compilePhase_raw_pqAuthEMF_G
  rawStats1_of_compileRedB rawStats2_of_compileRed2B)
open Computational.Proofs.WordRAM.Compile.PqMFTightReloc (RawStats1 RawStats2 countHalt countMacro
  countQuery)
open Computational.Proofs.WordRAM.Compile.PqSampR (pqSampR)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI reSampR reSampR2
  size_reSampR size_reSampR2)
open Computational.Proofs.WordRAM.Compile.UnifSamp (wordCap wordCap_ge_two_pow_35)
open Computational.Proofs.WordRAM.Form1.AuthGapDhKHSize (a1g2KindProgH_size_le
  a1s2KindProgH_size_le)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels withKindFuels2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT (authPqMFRedsTOf canonAuTGdhNatRCG
  canonAuTGdhR canonAuTSigNatRCG canonAuTSigR canonAuTruncR canonKiTruncC_auth_stats)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonAuthPrimR canonAuthPrimR2
  canonPrfHmacR canonPrfMkR querySerReSamp tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Desc (compQueries compSamps
  natFieldBits_le_386_of_lt_w192)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampExprSize clampIn1 clampIn2
  size_clampIn1_le size_clampIn2_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (AuthNatFuels authAnsCap
  bits_stepCostBudget_le_408_of_unboundedAuthSide
  canonAuCkNatRC canonAuCpaNatRC2 canonAuHmNatRC canonAuMkNatRC canonAuShcrNatRC2
  fits_of_le_two_pow_24 wordCap_lt_two_pow_w)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthPrimCapG auAuthSigDdhCapG
  auAuthSigDdhCapG_le auPTagCapG_le auPrfHmacCapG auPrfHmacCapG_le auPrfMkCapG auPrfMkCapG_le
  pqECNatReSampG queryLG queryRG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (UnboundedAuthSide)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (PqIfaceAnsBridge)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (boolLay_phaseDesLen boolSer_len
  fin2Pair_optPb_phaseDesLen fin2Pair_pbPair_phaseDesLen layW_authQ layW_bool layW_fin2Pair
  layW_optPb layW_pb layW_pbPair layW_unit optPbLay_phaseDesLen pbPairLay_phaseDesLen
  pbPairSer_root_len pbPqLay_phaseDesLen pbSer_len pbTripleSer_root_len sp_boolSer sp_pbPairSer
  sp_pbSer sp_pbTripleSer sp_unitSer unitLay_phaseDesLen unitSer_len)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (authRSer boolLay boolSer fin2PairLay
  optPbLay pbPairLay pbPairSer pbPqLay pbSer pbTripleSer unitLay unitSer)
open Computational.Proofs.WordRAM.Native.PqQuerySer (PqIfaceQuerySer pqAuthPrimQuerySer
  pqAuthSigDdhQuerySer pqPrfHmacQuerySer pqPrfMkQuerySer)

/-! ## §1. Generic 1-Stage & 2-Stage `Auth` `RawStats` Builders -/

private abbrev PhaseCanonStats {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ0 Γ1 : List (Ty pqAtomicSig)} {t0 t1 : Ty pqAtomicSig} (Ksz Kn Klen : Nat)
    (c0 : Comp pqAtomicOps I Γ0 t0) (c1 : Comp pqAtomicOps I Γ1 t1) : Prop :=
  compSamps c1 = compSamps c0 ∧ compQueries c1 = compQueries c0 ∧
    c1.size ≤ c0.size + Ksz * compQueries c0 ∧
    compNodes c1 ≤ compNodes c0 + Kn * compQueries c0 ∧
    pqAuthTightCompLen c1 ≤ pqAuthTightCompLen c0 + Klen * compQueries c0

private theorem phase_len_req_pqAuthG {ιT ιW : Type} {T : OracleSpec ιT}
    {I : Iface pqAtomicSig T} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] {B : PqIfaceAnsBridge I W}
    {w L0 S0 Q0 N0 Ksz Kn Klen : Nat} (hw : 64 ≤ w) (hw0 : 0 < w)
    (f : SampFn I) (hI : (reSampI I f).smp = pqSampR w hw0)
    (Sr : PqIfaceQuerySer B w) (capG : I.Tag → Nat)
    {Γ0 Γ1 : List (Ty pqAtomicSig)} {t0 t1 : Ty pqAtomicSig}
    {c0 : Comp pqAtomicOps I Γ0 t0} {c1 : Comp pqAtomicOps I Γ1 t1}
    (hst : PhaseCanonStats Ksz Kn Klen c0 c1)
    (hPB : authPhaseB L0 S0 Q0 c0 = true) (hNB : compNB N0 c0 = true) :
    let EC := pqECNatReSampG w hw0 f hI Sr capG
    compLen (pqAuthEMF w) EC (reSampC f c1) ≤ L0 + Klen * Q0 ∧
      compReq (pqAuthEMF w) EC (reSampC f c1) ≤ 7 * (N0 + Kn * Q0) := by
  intro EC; obtain ⟨pL, _, pQ⟩ := of_authPhaseB hPB; have mN := compNodes_le_of_nb hNB
  obtain ⟨_, _, _, hN, hT⟩ := hst
  have cL := compLen_asmExtCodeC_le hw hw0 f hI _ (queryLG (querySerReSamp Sr f) hw0 capG) (reSampC f c1)
  have cR := compReq_asmExtCodeC_le_7_nodes hw hw0 f hI _ (queryRG (querySerReSamp Sr f) hw0 capG) (reSampC f c1)
  simp only [pqAuthTightCompLen_reSampC] at cL; simp only [compNodes_reSampC] at cR
  have := Nat.mul_le_mul_left Klen pQ; have := Nat.mul_le_mul_left Kn pQ
  dsimp only [EC, pqECNatReSampG]; exact ⟨by omega, by omega⟩

private theorem phase_raw_pqAuthG {ιT ιW : Type} {T : OracleSpec ιT}
    {I : Iface pqAtomicSig T} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] {B : PqIfaceAnsBridge I W}
    {S : Setup} {b : QueryBudget} {w n : Nat} (hs : UnboundedAuthSide S b w n)
    (f : SampFn I) (hI : (reSampI I f).smp = pqSampR w (by have := hs.1.1; omega))
    (capG : I.Tag → Nat) (hcapLe : ∀ g, capG g ≤ authAnsCap)
    (Sr : PqIfaceQuerySer B w) (hSr : QuerySerNoQHM Sr)
    (pc : PhaseCode) (hpc : PhaseCodeSmall22 12000 776 pc) (hno : PhaseCodeNoQHM pc)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t)
    (hl : compLen (pqAuthEMF w) (pqECNatReSampG w (by have := hs.1.1; omega) f hI Sr capG) (reSampC f c) ≤ 4150000)
    (hr : compReq (pqAuthEMF w) (pqECNatReSampG w (by have := hs.1.1; omega) f hI Sr capG) (reSampC f c) ≤ 2000000) :
    let EC := pqECNatReSampG w (by have := hs.1.1; omega) f hI Sr capG
    let p := compilePhase w (pqAuthEMF w) EC pc (reSampC f c)
    p.length ≤ 12000 + compLen (pqAuthEMF w) EC (reSampC f c) + 1 ∧
      wideSum (2 ^ 22) p ≤ 776 + 4 * (reSampC f c).size + 41 * pqAuthTightCompLen c +
        compSamps c * (47 * natFieldBits (wordCap w)) + compQueries c * (5 * natFieldBits (wordCap w)) ∧
      countQuery p = compQueries c ∧ countHalt p = compQueries c + 1 ∧ countMacro p = 0 := by
  have hcap : ∀ g, capG g ≤ wordCap w := fun g =>
    le_trans (hcapLe g) (fits_of_le_two_pow_24 hs.1.1 (by decide)).2
  have hNN : 2 ^ 22 ≤ wordCap w :=
    le_trans (by decide : 2 ^ 22 ≤ 2 ^ 35 - 1) (wordCap_ge_two_pow_35 (by have := hs.1.1; omega))
  have h := compilePhase_raw_pqAuthEMF_G (N₀ := 2 ^ 22) (N := wordCap w) hs.1.1 hs.1.2
    (by decide) (by have := hs.1.2; omega) hNN le_rfl hcap f hI Sr hSr pc hno (reSampC f c)
    (hpc.toShiftOK le_rfl hl hr)
  simp only [pqAuthTightCompLen_reSampC, compSamps_reSampC, compQueries_reSampC] at h
  exact h

private theorem generic_auth_raw1 {ιT ιW κ : Type} {T : OracleSpec ιT}
    {I : Iface pqAtomicSig T} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] {B : PqIfaceAnsBridge I W}
    {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig}
    {S : Setup} {b : QueryBudget} {w n : Nat}
    (hs : UnboundedAuthSide S b w n)
    (f : SampFn I) (hI : (reSampI I f).smp = pqSampR w (by have := hs.1.1; omega))
    (capG : I.Tag → Nat) (hcapLe : ∀ g, capG g ≤ authAnsCap)
    (Sr : PqIfaceQuerySer B w) (hSr : QuerySerNoQHM Sr)
    (P0 P1 : CostedReduction pqAtomicOps I G Cd rIn aIn aOut out)
    {Ksz Kn Klen : Nat}
    (st1 : PhaseCanonStats Ksz Kn Klen P0.init P1.init)
    (st2 : PhaseCanonStats Ksz Kn Klen P0.handle P1.handle)
    (st3 : PhaseCanonStats Ksz Kn Klen P0.finish P1.finish)
    (rc : RedCode) (ks : List Nat)
    {L1 S1 Q1 N1 L2 S2 Q2 N2 L3 S3 Q3 N3 L1B L2B L3B WB QB HB : Nat}
    (pb1 : authPhaseB L1 S1 Q1 P0.init = true) (pb2 : authPhaseB L2 S2 Q2 P0.handle = true)
    (pb3 : authPhaseB L3 S3 Q3 P0.finish = true)
    (nb1 : compNB N1 P0.init = true) (nb2 : compNB N2 P0.handle = true) (nb3 : compNB N3 P0.finish = true)
    (hSz0 : P0.size ≤ reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) + 100)
    (hrc : let hw0 : 0 < w := by have := hs.1.1; omega
      let EC := pqECNatReSampG w hw0 f hI Sr capG
      compLen (pqAuthEMF w) EC (reSampC f P1.init) ≤ 4150000 →
      compLen (pqAuthEMF w) EC (reSampC f P1.handle) ≤ 4150000 →
      compLen (pqAuthEMF w) EC (reSampC f P1.finish) ≤ 4150000 →
      RedCodeSmall22 12000 776 rc)
    (hno1 : PhaseCodeNoQHM rc.init) (hno2 : PhaseCodeNoQHM rc.step) (hno3 : PhaseCodeNoQHM rc.fin)
    (hl1 : L1 + Klen * Q1 ≤ 4150000 := by decide) (hr1 : 7 * (N1 + Kn * Q1) ≤ 2000000 := by decide)
    (hl2 : L2 + Klen * Q2 ≤ 4150000 := by decide) (hr2 : 7 * (N2 + Kn * Q2) ≤ 2000000 := by decide)
    (hl3 : L3 + Klen * Q3 ≤ 4150000 := by decide) (hr3 : 7 * (N3 + Kn * Q3) ≤ 2000000 := by decide)
    (hL1B : 12000 + (L1 + Klen * Q1) + 1 ≤ L1B := by decide)
    (hL2B : 12000 + (L2 + Klen * Q2) + 1 ≤ L2B := by decide)
    (hL3B : 12000 + (L3 + Klen * Q3) + 1 ≤ L3B := by decide)
    (hWB : 3 * 776 + 4 * (2 ^ 24 + 2 ^ 12 * 408 + 100 + Ksz * (Q1 + Q2 + Q3)) +
      41 * (L1 + L2 + L3 + Klen * (Q1 + Q2 + Q3)) +
      (S1 + S2 + S3) * (47 * 386) + (Q1 + Q2 + Q3) * (5 * 386) ≤ WB := by decide)
    (hQB : Q1 + Q2 + Q3 ≤ QB := by decide) (hHB : Q1 + Q2 + Q3 + 3 ≤ HB := by decide) :
    let hw0 : 0 < w := by have := hs.1.1; omega
    let EC := pqECNatReSampG w hw0 f hI Sr capG
    RawStats1 (2 ^ 22) L1B L2B L3B WB QB HB 0
      (withKindFuels (compileRedB 35 w (pqAuthEMF w) EC (reSampR f P1) rc) ks) := by
  intro hw0 EC
  have hB := bits_stepCostBudget_le_408_of_unboundedAuthSide hs
  have hnfbN : natFieldBits (wordCap w) ≤ 386 :=
    natFieldBits_le_386_of_lt_w192 (wordCap_lt_two_pow_w hs.1.1) hs.1.2
  obtain ⟨cl1, cr1⟩ := phase_len_req_pqAuthG hs.1.1 hw0 f hI Sr capG st1 pb1 nb1
  obtain ⟨cl2, cr2⟩ := phase_len_req_pqAuthG hs.1.1 hw0 f hI Sr capG st2 pb2 nb2
  obtain ⟨cl3, cr3⟩ := phase_len_req_pqAuthG hs.1.1 hw0 f hI Sr capG st3 pb3 nb3
  have hrc' := hrc (le_trans cl1 hl1) (le_trans cl2 hl2) (le_trans cl3 hl3)
  obtain ⟨pl1, pw1, pq1, ph1, pm1⟩ := phase_raw_pqAuthG hs f hI capG hcapLe Sr hSr rc.init hrc'.init hno1 P1.init (le_trans cl1 hl1) (le_trans cr1 hr1)
  obtain ⟨pl2, pw2, pq2, ph2, pm2⟩ := phase_raw_pqAuthG hs f hI capG hcapLe Sr hSr rc.step hrc'.step hno2 P1.handle (le_trans cl2 hl2) (le_trans cr2 hr2)
  obtain ⟨pl3, pw3, pq3, ph3, pm3⟩ := phase_raw_pqAuthG hs f hI capG hcapLe Sr hSr rc.fin hrc'.fin hno3 P1.finish (le_trans cl3 hl3) (le_trans cr3 hr3)
  obtain ⟨s1, q1, sz1, _, t1⟩ := st1; obtain ⟨s2, q2, sz2, _, t2⟩ := st2; obtain ⟨s3, q3, sz3, _, t3⟩ := st3
  obtain ⟨p1L, p1S, p1Q⟩ := of_authPhaseB pb1; obtain ⟨p2L, p2S, p2Q⟩ := of_authPhaseB pb2; obtain ⟨p3L, p3S, p3Q⟩ := of_authPhaseB pb3
  have hSz1 : (reSampC f P1.init).size + (reSampC f P1.handle).size + (reSampC f P1.finish).size = P1.size := size_reSampR f P1
  have hSz0' : P0.init.size + P0.handle.size + P0.finish.size ≤ 2 ^ 24 + 2 ^ 12 * 408 + 100 := by
    unfold CostedReduction.size reductionSizeBudget at hSz0; omega
  have hKszM : Ksz * compQueries P0.init + Ksz * compQueries P0.handle + Ksz * compQueries P0.finish ≤ Ksz * (Q1 + Q2 + Q3) := by
    simpa [Nat.mul_add] using Nat.mul_le_mul_left Ksz (show compQueries P0.init + compQueries P0.handle + compQueries P0.finish ≤ Q1 + Q2 + Q3 by omega)
  have hKlenM : Klen * compQueries P0.init + Klen * compQueries P0.handle + Klen * compQueries P0.finish ≤ Klen * (Q1 + Q2 + Q3) := by
    simpa [Nat.mul_add] using Nat.mul_le_mul_left Klen (show compQueries P0.init + compQueries P0.handle + compQueries P0.finish ≤ Q1 + Q2 + Q3 by omega)
  have hP1Sz : P1.size ≤ 2 ^ 24 + 2 ^ 12 * 408 + 100 + Ksz * (Q1 + Q2 + Q3) := by unfold CostedReduction.size; omega
  have hSM : (compSamps P1.init + compSamps P1.handle + compSamps P1.finish) * (47 * natFieldBits (wordCap w)) ≤ (S1 + S2 + S3) * (47 * 386) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left 47 hnfbN)
  have hQM : (compQueries P1.init + compQueries P1.handle + compQueries P1.finish) * (5 * natFieldBits (wordCap w)) ≤ (Q1 + Q2 + Q3) * (5 * 386) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left 5 hnfbN)
  simp only [Nat.add_mul] at hSM hQM
  exact rawStats1_of_compileRedB 35 w (pqAuthEMF w) EC (reSampR f P1) rc ks
    (by dsimp only [EC, reSampR]; omega) (by dsimp only [EC, reSampR]; omega)
    (by dsimp only [EC, reSampR]; omega) (by dsimp only [EC, reSampR]; omega)
    (by dsimp only [EC, reSampR]; omega) (by dsimp only [EC, reSampR]; omega)
    (by dsimp only [EC, reSampR]; omega)

private theorem generic_auth_raw2 {ιT ιW κ : Type} {T : OracleSpec ιT}
    {I : Iface pqAtomicSig T} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] {B : PqIfaceAnsBridge I W}
    {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}
    {S : Setup} {b : QueryBudget} {w n : Nat}
    (hs : UnboundedAuthSide S b w n)
    (f : SampFn I) (hI : (reSampI I f).smp = pqSampR w (by have := hs.1.1; omega))
    (capG : I.Tag → Nat) (hcapLe : ∀ g, capG g ≤ authAnsCap)
    (Sr : PqIfaceQuerySer B w) (hSr : QuerySerNoQHM Sr)
    (P0 P1 : TwoStageCostedReduction pqAtomicOps I G Cd rIn aIn aOut ch rIn2 out)
    {Ksz Kn Klen : Nat}
    (st1 : PhaseCanonStats Ksz Kn Klen P0.init P1.init)
    (st2 : PhaseCanonStats Ksz Kn Klen P0.handlePre P1.handlePre)
    (st3 : PhaseCanonStats Ksz Kn Klen P0.chDone P1.chDone)
    (st4 : PhaseCanonStats Ksz Kn Klen P0.resume P1.resume)
    (st5 : PhaseCanonStats Ksz Kn Klen P0.handlePost P1.handlePost)
    (st6 : PhaseCanonStats Ksz Kn Klen P0.finish P1.finish)
    (rc : RedCode2) (ksPre ksPost : List Nat)
    {L1 S1 Q1 N1 L2 S2 Q2 N2 L3 S3 Q3 N3 L4 S4 Q4 N4 L5 S5 Q5 N5 L6 S6 Q6 N6
     L1B L2B L3B L4B L5B L6B WB Q1B Q2B H1B H2B : Nat}
    (pb1 : authPhaseB L1 S1 Q1 P0.init = true) (pb2 : authPhaseB L2 S2 Q2 P0.handlePre = true)
    (pb3 : authPhaseB L3 S3 Q3 P0.chDone = true) (pb4 : authPhaseB L4 S4 Q4 P0.resume = true)
    (pb5 : authPhaseB L5 S5 Q5 P0.handlePost = true) (pb6 : authPhaseB L6 S6 Q6 P0.finish = true)
    (nb1 : compNB N1 P0.init = true) (nb2 : compNB N2 P0.handlePre = true)
    (nb3 : compNB N3 P0.chDone = true) (nb4 : compNB N4 P0.resume = true)
    (nb5 : compNB N5 P0.handlePost = true) (nb6 : compNB N6 P0.finish = true)
    (hSz0 : P0.size ≤ reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) + 100)
    (hrc : let hw0 : 0 < w := by have := hs.1.1; omega
      let EC := pqECNatReSampG w hw0 f hI Sr capG
      compLen (pqAuthEMF w) EC (reSampC f P1.init) ≤ 4150000 →
      compLen (pqAuthEMF w) EC (reSampC f P1.handlePre) ≤ 4150000 →
      compLen (pqAuthEMF w) EC (reSampC f P1.chDone) ≤ 4150000 →
      compLen (pqAuthEMF w) EC (reSampC f P1.resume) ≤ 4150000 →
      compLen (pqAuthEMF w) EC (reSampC f P1.handlePost) ≤ 4150000 →
      compLen (pqAuthEMF w) EC (reSampC f P1.finish) ≤ 4150000 →
      RedCode2Small22 12000 776 rc)
    (hno1 : PhaseCodeNoQHM rc.init) (hno2 : PhaseCodeNoQHM rc.pre) (hno3 : PhaseCodeNoQHM rc.cd)
    (hno4 : PhaseCodeNoQHM rc.res) (hno5 : PhaseCodeNoQHM rc.post) (hno6 : PhaseCodeNoQHM rc.fin)
    (hl1 : L1 + Klen * Q1 ≤ 4150000 := by decide) (hr1 : 7 * (N1 + Kn * Q1) ≤ 2000000 := by decide)
    (hl2 : L2 + Klen * Q2 ≤ 4150000 := by decide) (hr2 : 7 * (N2 + Kn * Q2) ≤ 2000000 := by decide)
    (hl3 : L3 + Klen * Q3 ≤ 4150000 := by decide) (hr3 : 7 * (N3 + Kn * Q3) ≤ 2000000 := by decide)
    (hl4 : L4 + Klen * Q4 ≤ 4150000 := by decide) (hr4 : 7 * (N4 + Kn * Q4) ≤ 2000000 := by decide)
    (hl5 : L5 + Klen * Q5 ≤ 4150000 := by decide) (hr5 : 7 * (N5 + Kn * Q5) ≤ 2000000 := by decide)
    (hl6 : L6 + Klen * Q6 ≤ 4150000 := by decide) (hr6 : 7 * (N6 + Kn * Q6) ≤ 2000000 := by decide)
    (hL1B : 12000 + (L1 + Klen * Q1) + 1 ≤ L1B := by decide)
    (hL2B : 12000 + (L2 + Klen * Q2) + 1 ≤ L2B := by decide)
    (hL3B : 12000 + (L3 + Klen * Q3) + 1 ≤ L3B := by decide)
    (hL4B : 12000 + (L4 + Klen * Q4) + 1 ≤ L4B := by decide)
    (hL5B : 12000 + (L5 + Klen * Q5) + 1 ≤ L5B := by decide)
    (hL6B : 12000 + (L6 + Klen * Q6) + 1 ≤ L6B := by decide)
    (hWB : 6 * 776 + 4 * (2 ^ 24 + 2 ^ 12 * 408 + 100 + Ksz * (Q1 + Q2 + Q3 + Q4 + Q5 + Q6)) +
      41 * (L1 + L2 + L3 + L4 + L5 + L6 + Klen * (Q1 + Q2 + Q3 + Q4 + Q5 + Q6)) +
      (S1 + S2 + S3 + S4 + S5 + S6) * (47 * 386) +
      (Q1 + Q2 + Q3 + Q4 + Q5 + Q6) * (5 * 386) ≤ WB := by decide)
    (hQ1B : Q1 + Q2 + Q3 ≤ Q1B := by decide) (hQ2B : Q4 + Q5 + Q6 ≤ Q2B := by decide)
    (hH1B : Q1 + Q2 + Q3 + 3 ≤ H1B := by decide) (hH2B : Q4 + Q5 + Q6 + 3 ≤ H2B := by decide) :
    let hw0 : 0 < w := by have := hs.1.1; omega
    let EC := pqECNatReSampG w hw0 f hI Sr capG
    RawStats2 (2 ^ 22) L1B L2B L3B L4B L5B L6B WB Q1B Q2B H1B H2B 0
      (withKindFuels2 (compileRed2B 35 w (pqAuthEMF w) EC (reSampR2 f P1) rc) ksPre ksPost) := by
  intro hw0 EC
  have hB := bits_stepCostBudget_le_408_of_unboundedAuthSide hs
  have hnfbN : natFieldBits (wordCap w) ≤ 386 :=
    natFieldBits_le_386_of_lt_w192 (wordCap_lt_two_pow_w hs.1.1) hs.1.2
  obtain ⟨cl1, cr1⟩ := phase_len_req_pqAuthG hs.1.1 hw0 f hI Sr capG st1 pb1 nb1
  obtain ⟨cl2, cr2⟩ := phase_len_req_pqAuthG hs.1.1 hw0 f hI Sr capG st2 pb2 nb2
  obtain ⟨cl3, cr3⟩ := phase_len_req_pqAuthG hs.1.1 hw0 f hI Sr capG st3 pb3 nb3
  obtain ⟨cl4, cr4⟩ := phase_len_req_pqAuthG hs.1.1 hw0 f hI Sr capG st4 pb4 nb4
  obtain ⟨cl5, cr5⟩ := phase_len_req_pqAuthG hs.1.1 hw0 f hI Sr capG st5 pb5 nb5
  obtain ⟨cl6, cr6⟩ := phase_len_req_pqAuthG hs.1.1 hw0 f hI Sr capG st6 pb6 nb6
  have hrc' := hrc (le_trans cl1 hl1) (le_trans cl2 hl2) (le_trans cl3 hl3)
    (le_trans cl4 hl4) (le_trans cl5 hl5) (le_trans cl6 hl6)
  obtain ⟨pl1, pw1, pq1, ph1, pm1⟩ := phase_raw_pqAuthG hs f hI capG hcapLe Sr hSr rc.init hrc'.init hno1 P1.init (le_trans cl1 hl1) (le_trans cr1 hr1)
  obtain ⟨pl2, pw2, pq2, ph2, pm2⟩ := phase_raw_pqAuthG hs f hI capG hcapLe Sr hSr rc.pre hrc'.pre hno2 P1.handlePre (le_trans cl2 hl2) (le_trans cr2 hr2)
  obtain ⟨pl3, pw3, pq3, ph3, pm3⟩ := phase_raw_pqAuthG hs f hI capG hcapLe Sr hSr rc.cd hrc'.cd hno3 P1.chDone (le_trans cl3 hl3) (le_trans cr3 hr3)
  obtain ⟨pl4, pw4, pq4, ph4, pm4⟩ := phase_raw_pqAuthG hs f hI capG hcapLe Sr hSr rc.res hrc'.res hno4 P1.resume (le_trans cl4 hl4) (le_trans cr4 hr4)
  obtain ⟨pl5, pw5, pq5, ph5, pm5⟩ := phase_raw_pqAuthG hs f hI capG hcapLe Sr hSr rc.post hrc'.post hno5 P1.handlePost (le_trans cl5 hl5) (le_trans cr5 hr5)
  obtain ⟨pl6, pw6, pq6, ph6, pm6⟩ := phase_raw_pqAuthG hs f hI capG hcapLe Sr hSr rc.fin hrc'.fin hno6 P1.finish (le_trans cl6 hl6) (le_trans cr6 hr6)
  obtain ⟨s1, q1, sz1, _, t1⟩ := st1; obtain ⟨s2, q2, sz2, _, t2⟩ := st2; obtain ⟨s3, q3, sz3, _, t3⟩ := st3
  obtain ⟨s4, q4, sz4, _, t4⟩ := st4; obtain ⟨s5, q5, sz5, _, t5⟩ := st5; obtain ⟨s6, q6, sz6, _, t6⟩ := st6
  obtain ⟨p1L, p1S, p1Q⟩ := of_authPhaseB pb1; obtain ⟨p2L, p2S, p2Q⟩ := of_authPhaseB pb2
  obtain ⟨p3L, p3S, p3Q⟩ := of_authPhaseB pb3; obtain ⟨p4L, p4S, p4Q⟩ := of_authPhaseB pb4
  obtain ⟨p5L, p5S, p5Q⟩ := of_authPhaseB pb5; obtain ⟨p6L, p6S, p6Q⟩ := of_authPhaseB pb6
  have hSz1 : (reSampC f P1.init).size + (reSampC f P1.handlePre).size + (reSampC f P1.chDone).size +
      (reSampC f P1.resume).size + (reSampC f P1.handlePost).size + (reSampC f P1.finish).size = P1.size := size_reSampR2 f P1
  have hSz0' : P0.init.size + P0.handlePre.size + P0.chDone.size +
      P0.resume.size + P0.handlePost.size + P0.finish.size ≤ 2 ^ 24 + 2 ^ 12 * 408 + 100 := by
    unfold TwoStageCostedReduction.size reductionSizeBudget at hSz0; omega
  have hKszM : Ksz * compQueries P0.init + Ksz * compQueries P0.handlePre + Ksz * compQueries P0.chDone +
      Ksz * compQueries P0.resume + Ksz * compQueries P0.handlePost + Ksz * compQueries P0.finish ≤
      Ksz * (Q1 + Q2 + Q3 + Q4 + Q5 + Q6) := by
    simpa [Nat.mul_add] using Nat.mul_le_mul_left Ksz (show compQueries P0.init + compQueries P0.handlePre +
      compQueries P0.chDone + compQueries P0.resume + compQueries P0.handlePost + compQueries P0.finish ≤ Q1 + Q2 + Q3 + Q4 + Q5 + Q6 by omega)
  have hKlenM : Klen * compQueries P0.init + Klen * compQueries P0.handlePre + Klen * compQueries P0.chDone +
      Klen * compQueries P0.resume + Klen * compQueries P0.handlePost + Klen * compQueries P0.finish ≤
      Klen * (Q1 + Q2 + Q3 + Q4 + Q5 + Q6) := by
    simpa [Nat.mul_add] using Nat.mul_le_mul_left Klen (show compQueries P0.init + compQueries P0.handlePre +
      compQueries P0.chDone + compQueries P0.resume + compQueries P0.handlePost + compQueries P0.finish ≤ Q1 + Q2 + Q3 + Q4 + Q5 + Q6 by omega)
  have hP1Sz : P1.size ≤ 2 ^ 24 + 2 ^ 12 * 408 + 100 + Ksz * (Q1 + Q2 + Q3 + Q4 + Q5 + Q6) := by
    unfold TwoStageCostedReduction.size; omega
  have hSM : (compSamps P1.init + compSamps P1.handlePre + compSamps P1.chDone +
      compSamps P1.resume + compSamps P1.handlePost + compSamps P1.finish) * (47 * natFieldBits (wordCap w)) ≤
      (S1 + S2 + S3 + S4 + S5 + S6) * (47 * 386) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left 47 hnfbN)
  have hQM : (compQueries P1.init + compQueries P1.handlePre + compQueries P1.chDone +
      compQueries P1.resume + compQueries P1.handlePost + compQueries P1.finish) * (5 * natFieldBits (wordCap w)) ≤
      (Q1 + Q2 + Q3 + Q4 + Q5 + Q6) * (5 * 386) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left 5 hnfbN)
  simp only [Nat.add_mul] at hSM hQM
  exact rawStats2_of_compileRed2B 35 w (pqAuthEMF w) EC (reSampR2 f P1) rc ksPre ksPost
    (by dsimp only [EC, reSampR2]; omega) (by dsimp only [EC, reSampR2]; omega)
    (by dsimp only [EC, reSampR2]; omega) (by dsimp only [EC, reSampR2]; omega)
    (by dsimp only [EC, reSampR2]; omega) (by dsimp only [EC, reSampR2]; omega)
    (by dsimp only [EC, reSampR2]; omega) (by dsimp only [EC, reSampR2]; omega)
    (by dsimp only [EC, reSampR2]; omega) (by dsimp only [EC, reSampR2]; omega)
    (by dsimp only [EC, reSampR2]; omega) (by dsimp only [EC, reSampR2]; omega)

/-! ## §2. All 7 `Auth` Raw-Program Statistics -/

/-- **1. Exact `RawStats1` for `Auth.sig` (`authPqMFRedsTOf.sig`)** at `N₀ = 2 ^ 22`. -/
theorem auth_sig_rawStats {S : Setup} {b : QueryBudget} {w n : Nat}
    (hs : UnboundedAuthSide S b w n) (F : AuthNatFuels) :
    RawStats1 (2 ^ 22) 69501 2352551 51001 181000000 640 643 0
      (authPqMFRedsTOf S b hs.1.1 n F).sig := by
  obtain ⟨hFB, hHB⟩ := wordsFor_fb_hb2M_le_two_pow_192 hs.1 hs.2.2.2.2
  have hw0 : 0 < w := by have := hs.1.1; omega
  let P0 := clampIn1 (a1s2KindProgH S b)
  exact generic_auth_raw1 (I := pqAuthSigAndDdhIface) hs (pqBaseSampFn w hw0) rfl
    (auAuthSigDdhCapG authAnsCap) (auAuthSigDdhCapG_le (by decide))
    (pqAuthSigDdhQuerySer hw0) (noQHM_pqAuthSigDdhQuerySer hw0) P0 (canonAuTruncR tightWidths P0)
    (canonKiTruncC_auth_stats tightWidths P0.init) (canonKiTruncC_auth_stats tightWidths P0.handle)
    (canonKiTruncC_auth_stats tightWidths P0.finish) (canonAuTSigNatRCG S b hs.1.1 n F) F.sigKs
    (authPhaseB_clampPhase1 (a1s2H_init_pb S b)) (a1s2H_handle_pb S b) (a1s2H_finish_pb S b)
    (compNB_clampPhase1 (a1s2H_init_nb S b)) (a1s2H_handle_nb S b) (a1s2H_finish_nb S b)
    (by dsimp only [P0]; have h0 := size_clampIn1_le (a1s2KindProgH S b); have h1 := a1s2KindProgH_size_le S b; dsimp only [clampExprSize] at h0; omega)
    (fun l1 l2 l3 => ⟨
      natInitPC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ _ 3 hFB hHB l1 (by decide) (pbPqLay 32) (layW_pb (by have := hs.1.1; omega) 32) rfl (by decide) (by rw [pbPqLay_phaseDesLen]; decide) (unitSer w []) (by rw [unitSer_len]; decide) (sp_unitSer []),
      auth_handlePC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ 3 hFB l2 (by decide) (layW_authQ hs.1.1),
      natFinishPC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ 3 hFB l3 (by decide) boolLay (layW_bool w) rfl (by decide) (by rw [boolLay_phaseDesLen]; decide) (pbPairSer w 1569 64 []) (by rw [pbPairSer_root_len]; decide) (sp_pbPairSer 1569 64 [])⟩)
    (noQHM_natInitPC hw0 _ _ _ _ _ _ _ _ _ (noQHM_unitSer w []) 3)
    (noQHM_natHandlePC hw0 _ _ _ _ _ _ _ _ (noQHM_authRSer w []) 3)
    (noQHM_natFinishPC hw0 _ _ _ _ _ _ _ _ (noQHM_pbPairSer w 1569 64 []) 3)

/-- **2. Exact `RawStats1` for `Auth.gdh` (`authPqMFRedsTOf.gdh`)** at `N₀ = 2 ^ 22`. -/
theorem auth_gdh_rawStats {S : Setup} {b : QueryBudget} {w n : Nat}
    (hs : UnboundedAuthSide S b w n) (F : AuthNatFuels) :
    RawStats1 (2 ^ 22) 69501 2352551 397001 196400000 780 783 0
      (authPqMFRedsTOf S b hs.1.1 n F).gdh := by
  obtain ⟨hFB, hHB⟩ := wordsFor_fb_hb2M_le_two_pow_192 hs.1 hs.2.2.2.2
  have hw0 : 0 < w := by have := hs.1.1; omega
  let P0 := clampIn1 (a1g2KindProgH S b)
  exact generic_auth_raw1 (I := pqAuthSigAndDdhIface) hs (pqBaseSampFn w hw0) rfl
    (auAuthSigDdhCapG authAnsCap) (auAuthSigDdhCapG_le (by decide))
    (pqAuthSigDdhQuerySer hw0) (noQHM_pqAuthSigDdhQuerySer hw0) P0 (canonAuTruncR tightWidths P0)
    (canonKiTruncC_auth_stats tightWidths P0.init) (canonKiTruncC_auth_stats tightWidths P0.handle)
    (canonKiTruncC_auth_stats tightWidths P0.finish) (canonAuTGdhNatRCG S b hs.1.1 n F) F.gdhKs
    (authPhaseB_clampPhase1 (a1g2H_init_pb S b)) (a1g2H_handle_pb S b) (a1g2H_finish_pb S b)
    (compNB_clampPhase1 (a1g2H_init_nb S b)) (a1g2H_handle_nb S b) (a1g2H_finish_nb S b)
    (by dsimp only [P0]; have h0 := size_clampIn1_le (a1g2KindProgH S b); have h1 := a1g2KindProgH_size_le S b; dsimp only [clampExprSize] at h0; omega)
    (fun l1 l2 l3 => ⟨
      natInitPC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ _ 3 hFB hHB l1 (by decide) (pbPairLay 32 32) (layW_pbPair (by have := hs.1.1; omega) 32 32) rfl (by decide) (by rw [pbPairLay_phaseDesLen]; decide) (unitSer w []) (by rw [unitSer_len]; decide) (sp_unitSer []),
      auth_handlePC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ 3 hFB l2 (by decide) (layW_authQ hs.1.1),
      natFinishPC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ 3 hFB l3 (by decide) boolLay (layW_bool w) rfl (by decide) (by rw [boolLay_phaseDesLen]; decide) (pbSer w 32 []) (by rw [pbSer_len]; decide) (sp_pbSer 32 [])⟩)
    (noQHM_natInitPC hw0 _ _ _ _ _ _ _ _ _ (noQHM_unitSer w []) 3)
    (noQHM_natHandlePC hw0 _ _ _ _ _ _ _ _ (noQHM_authRSer w []) 3)
    (noQHM_natFinishPC hw0 _ _ _ _ _ _ _ _ (noQHM_pbSer w 32 []) 3)

/-- **3. Exact `RawStats1` for `Auth.ck` (`authPqMFRedsTOf.ck`)** at `N₀ = 2 ^ 22`. -/
theorem auth_ck_rawStats {S : Setup} {b : QueryBudget} {w n : Nat}
    (hs : UnboundedAuthSide S b w n) (F : AuthNatFuels) :
    RawStats1 (2 ^ 22) 42781 3512551 37026 230000000 1150 1153 0
      (authPqMFRedsTOf S b hs.1.1 n F).ck := by
  obtain ⟨hFB, hHB⟩ := wordsFor_fb_hb2M_le_two_pow_192 hs.1 hs.2.2.2.2
  have hw0 : 0 < w := by have := hs.1.1; omega
  let P0 := clampIn1 (prfCk1KeyKindProgH S b)
  exact generic_auth_raw1 (I := pqAuthPrimIface) hs (pqBaseSampFn w hw0) rfl
    (auAuthPrimCapG authAnsCap) (auPTagCapG_le (by decide))
    (pqAuthPrimQuerySer hw0) (noQHM_pqAuthPrimQuerySer hw0) P0 (canonAuthPrimR tightWidths P0)
    (canonAuthPrimC_stats tightWidths P0.init) (canonAuthPrimC_stats tightWidths P0.handle)
    (canonAuthPrimC_stats tightWidths P0.finish) (canonAuCkNatRC S b hs.1.1 n F) F.ckKs
    (authPhaseB_clampPhase1 (ckH_init_pb S b)) (ckH_handle_pb S b) (ckH_finish_pb S b)
    (compNB_clampPhase1 (ckH_init_nb S b)) (ckH_handle_nb S b) (ckH_finish_nb S b)
    (by dsimp only [P0]; have h0 := size_clampIn1_le (prfCk1KeyKindProgH S b); have h1 := prfCk1KeyKindProgH_size_le S b; dsimp only [clampExprSize] at h0; omega)
    (fun l1 l2 l3 => ⟨
      natInitPC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ _ 3 hFB hHB l1 (by decide) (pbPairLay 32 32) (layW_pbPair (by have := hs.1.1; omega) 32 32) rfl (by decide) (by rw [pbPairLay_phaseDesLen]; decide) (unitSer w []) (by rw [unitSer_len]; decide) (sp_unitSer []),
      auth_handlePC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ 3 hFB l2 (by decide) (layW_authQ hs.1.1),
      natFinishPC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ 3 hFB l3 (by decide) boolLay (layW_bool w) rfl (by decide) (by rw [boolLay_phaseDesLen]; decide) (boolSer w []) (by rw [boolSer_len]; decide) (sp_boolSer [])⟩)
    (noQHM_natInitPC hw0 _ _ _ _ _ _ _ _ _ (noQHM_unitSer w []) 3)
    (noQHM_natHandlePC hw0 _ _ _ _ _ _ _ _ (noQHM_authRSer w []) 3)
    (noQHM_natFinishPC hw0 _ _ _ _ _ _ _ _ (noQHM_boolSer w []) 3)

/-- **4. Exact `RawStats1` for `Auth.msgk` (`authPqMFRedsTOf.msgk`)** at `N₀ = 2 ^ 22`. -/
theorem auth_msgk_rawStats {S : Setup} {b : QueryBudget} {w n : Nat}
    (hs : UnboundedAuthSide S b w n) (F : AuthNatFuels) :
    RawStats1 (2 ^ 22) 37406 3964301 30401 246700000 1430 1433 0
      (authPqMFRedsTOf S b hs.1.1 n F).msgk := by
  obtain ⟨hFB, hHB⟩ := wordsFor_fb_hb2M_le_two_pow_192 hs.1 hs.2.2.2.2
  have hw6 : 6 ≤ w := by have := hs.1.1; omega
  have hw0 : 0 < w := by have := hs.1.1; omega
  let P0 := prfMsgKeys1KeyKindProgH S b
  exact generic_auth_raw1 (I := pqPrfMkIface) hs (pqBaseSampFn w hw0) rfl
    (auPrfMkCapG authAnsCap) (auPrfMkCapG_le (by decide))
    (pqPrfMkQuerySer hw6) (noQHM_pqPrfMkQuerySer hw6) P0 (canonPrfMkR tightWidths P0)
    (canonPrfMkC_stats tightWidths P0.init) (canonPrfMkC_stats tightWidths P0.handle)
    (canonPrfMkC_stats tightWidths P0.finish) (canonAuMkNatRC S b hs.1.1 n F) F.mkKs
    (mkH_init_pb S b) (mkH_handle_pb S b) (mkH_finish_pb S b)
    (mkH_init_nb S b) (mkH_handle_nb S b) (mkH_finish_nb S b)
    (le_trans (prfMsgKeys1KeyKindProgH_size_le S b) (Nat.le_add_right _ _))
    (fun l1 l2 l3 => ⟨
      natInitPC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ _ 3 hFB hHB l1 (by decide) unitLay (layW_unit w) rfl (by decide) (by rw [unitLay_phaseDesLen]; decide) (unitSer w []) (by rw [unitSer_len]; decide) (sp_unitSer []),
      auth_handlePC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ 3 hFB l2 (by decide) (layW_authQ hs.1.1),
      natFinishPC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ 3 hFB l3 (by decide) boolLay (layW_bool w) rfl (by decide) (by rw [boolLay_phaseDesLen]; decide) (boolSer w []) (by rw [boolSer_len]; decide) (sp_boolSer [])⟩)
    (noQHM_natInitPC hw0 _ _ _ _ _ _ _ _ _ (noQHM_unitSer w []) 3)
    (noQHM_natHandlePC hw0 _ _ _ _ _ _ _ _ (noQHM_authRSer w []) 3)
    (noQHM_natFinishPC hw0 _ _ _ _ _ _ _ _ (noQHM_boolSer w []) 3)

/-- **5. Exact `RawStats1` for `Auth.int` (`authPqMFRedsTOf.int`)** at `N₀ = 2 ^ 22`. -/
theorem auth_int_rawStats {S : Setup} {b : QueryBudget} {w n : Nat}
    (hs : UnboundedAuthSide S b w n) (F : AuthNatFuels) :
    RawStats1 (2 ^ 22) 42281 2642551 37026 191900000 570 573 0
      (authPqMFRedsTOf S b hs.1.1 n F).int := by
  obtain ⟨hFB, hHB⟩ := wordsFor_fb_hb2M_le_two_pow_192 hs.1 hs.2.2.2.2
  have hw0 : 0 < w := by have := hs.1.1; omega
  let P0 := prfHmac1KeyKindProgH S b
  exact generic_auth_raw1 (I := pqPrfHmacIface) hs (pqBaseSampFn w hw0) rfl
    (auPrfHmacCapG authAnsCap) (auPrfHmacCapG_le (by decide))
    (pqPrfHmacQuerySer hw0) (noQHM_pqPrfHmacQuerySer hw0) P0 (canonPrfHmacR tightWidths P0)
    (canonPrfHmacC_stats tightWidths P0.init) (canonPrfHmacC_stats tightWidths P0.handle)
    (canonPrfHmacC_stats tightWidths P0.finish) (canonAuHmNatRC S b hs.1.1 n F) F.intKs
    (hmH_init_pb S b) (hmH_handle_pb S b) (hmH_finish_pb S b)
    (hmH_init_nb S b) (hmH_handle_nb S b) (hmH_finish_nb S b)
    (le_trans (prfHmac1KeyKindProgH_size_le S b) (Nat.le_add_right _ _))
    (fun l1 l2 l3 => ⟨
      natInitPC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ _ 3 hFB hHB l1 (by decide) unitLay (layW_unit w) rfl (by decide) (by rw [unitLay_phaseDesLen]; decide) (unitSer w []) (by rw [unitSer_len]; decide) (sp_unitSer []),
      auth_handlePC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ 3 hFB l2 (by decide) (layW_authQ hs.1.1),
      natFinishPC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ 3 hFB l3 (by decide) boolLay (layW_bool w) rfl (by decide) (by rw [boolLay_phaseDesLen]; decide) (boolSer w []) (by rw [boolSer_len]; decide) (sp_boolSer [])⟩)
    (noQHM_natInitPC hw0 _ _ _ _ _ _ _ _ _ (noQHM_unitSer w []) 3)
    (noQHM_natHandlePC hw0 _ _ _ _ _ _ _ _ (noQHM_authRSer w []) 3)
    (noQHM_natFinishPC hw0 _ _ _ _ _ _ _ _ (noQHM_boolSer w []) 3)

private theorem canonAuthPrimR2_phase_stats {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}
    (P0 : TwoStageCostedReduction pqAtomicOps pqAuthPrimIface G Cd rIn aIn aOut ch rIn2 out) :
    let P1 := canonAuthPrimR2 tightWidths P0
    PhaseCanonStats 30 25 500 P0.init P1.init ∧ PhaseCanonStats 30 25 500 P0.handlePre P1.handlePre ∧
    PhaseCanonStats 30 25 500 P0.chDone P1.chDone ∧ PhaseCanonStats 30 25 500 P0.resume P1.resume ∧
    PhaseCanonStats 30 25 500 P0.handlePost P1.handlePost ∧ PhaseCanonStats 30 25 500 P0.finish P1.finish :=
  ⟨canonAuthPrimC_stats tightWidths P0.init, canonAuthPrimC_stats tightWidths P0.handlePre,
   canonAuthPrimC_stats tightWidths P0.chDone, canonAuthPrimC_stats tightWidths P0.resume,
   canonAuthPrimC_stats tightWidths P0.handlePost, canonAuthPrimC_stats tightWidths P0.finish⟩

/-- **6. Exact `RawStats2` for `Auth.shcr` (`authPqMFRedsTOf.shcr`, 2-stage)** at `N₀ = 2 ^ 22`. -/
theorem auth_shcr_rawStats {S : Setup} {b : QueryBudget} {w n : Nat}
    (hs : UnboundedAuthSide S b w n) (F : AuthNatFuels) :
    RawStats2 (2 ^ 22) 55007 2997551 24501 350317 2997551 25001 356000000 960 1030 963 1033 0
      (authPqMFRedsTOf S b hs.1.1 n F).shcr := by
  obtain ⟨hFB, hHB⟩ := wordsFor_fb_hb2M_le_two_pow_192 hs.1 hs.2.2.2.2
  have hw0 : 0 < w := by have := hs.1.1; omega
  let H := shcrAuth1KeyKindProgH S b
  let P0 := clampIn2 H
  let P1 := canonAuthPrimR2 tightWidths P0
  obtain ⟨st1, st2, st3, st4, st5, st6⟩ := canonAuthPrimR2_phase_stats P0
  have pb1 := authPhaseB_clampPhase1 (shcrAH_init_pb S b)
  have pb4 := authPhaseB_clampPhase3 (shcrAH_resume_pb S b)
  have pb6 := authPhaseB_clampPhase3 (shcrAH_finish_pb S b)
  have nb1 := compNB_clampPhase1 (shcrAH_init_nb S b)
  have nb4 := compNB_clampPhase3 (shcrAH_resume_nb S b)
  have nb6 := compNB_clampPhase3 (shcrAH_finish_nb S b)
  have hSz0 : P0.size ≤ reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) + 100 := by
    dsimp only [P0, H]; have h0 := size_clampIn2_le H
    have h1 := shcrAuth1KeyKindProgH_size_le S b; dsimp only [H, clampExprSize] at h0; omega
  have hres : RawStats2 (2 ^ 22) 55007 2997551 24501 350317 2997551 25001 356000000 960 1030 963 1033 0
      (withKindFuels2 (compileRed2B 35 w (pqAuthEMF w)
        (pqECNatReSampG w hw0 (pqBaseSampFn w hw0) rfl (pqAuthPrimQuerySer hw0) (auAuthPrimCapG authAnsCap))
        (reSampR2 (pqBaseSampFn w hw0) P1) (canonAuShcrNatRC2 S b hs.1.1 n F)) F.shcrKsPre F.shcrKsPost) :=
    generic_auth_raw2 (I := pqAuthPrimIface) hs (pqBaseSampFn w hw0) rfl
      (auAuthPrimCapG authAnsCap) (auPTagCapG_le (by decide))
      (pqAuthPrimQuerySer hw0) (noQHM_pqAuthPrimQuerySer hw0) P0 P1 st1 st2 st3 st4 st5 st6
      (canonAuShcrNatRC2 S b hs.1.1 n F) F.shcrKsPre F.shcrKsPost
      pb1 (shcrAH_handlePre_pb S b) (shcrAH_chDone_pb S b) pb4 (shcrAH_handlePost_pb S b) pb6
      nb1 (shcrAH_handlePre_nb S b) (shcrAH_chDone_nb S b) nb4 (shcrAH_handlePost_nb S b) nb6 hSz0
      (fun l1 l2 l3 l4 l5 l6 => ⟨
        natInitPC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ _ 3 hFB hHB l1 (by decide) (pbPairLay 1568 3168) (layW_pbPair (by have := hs.1.1; omega) 1568 3168) rfl (by decide) (by rw [pbPairLay_phaseDesLen]; decide) (unitSer w []) (by rw [unitSer_len]; decide) (sp_unitSer []),
        auth_shcr_prePC_small22 hs.1.1 hs.1.2 hw0 1568 _ _ _ _ _ _ 3 hFB l2 (by decide) (layW_authQ hs.1.1),
        natCdPC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ 3 hFB l3 (by decide) boolLay (layW_bool w) rfl (by decide) (by rw [boolLay_phaseDesLen]; decide) (pbSer w 1568 []) (by rw [pbSer_len]; decide) (sp_pbSer 1568 []),
        natResPC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ 3 hFB l4 (by decide) (pbPairLay 32 1568) (layW_pbPair (by have := hs.1.1; omega) 32 1568) rfl (by decide) (by rw [pbPairLay_phaseDesLen]; decide),
        auth_handlePC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ 3 hFB l5 (by decide) (layW_authQ hs.1.1),
        natFin2PC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ 3 hFB l6 (by decide) (fin2PairLay (pbPairLay 32 1568)) (layW_fin2Pair (layW_pbPair (by have := hs.1.1; omega) 32 1568)) rfl (by decide) (by rw [fin2Pair_pbPair_phaseDesLen]; decide) (pbSer w 1568 []) (by rw [pbSer_len]; decide) (sp_pbSer 1568 [])⟩)
      (noQHM_natInitPC hw0 _ _ _ _ _ _ _ _ _ (noQHM_unitSer w []) 3)
      (noQHM_natPrePC hw0 _ _ _ _ _ _ _ _ (noQHM_authRSer w [true]) (noQHM_pbSer w 1568 [true]) 3)
      (noQHM_natCdPC hw0 _ _ _ _ _ _ _ _ (noQHM_pbSer w 1568 []) 3)
      (noQHM_natResPC hw0 _ _ _ _ _ _ _ _ (noQHM_authRSer w []) 3)
      (noQHM_natHandlePC hw0 _ _ _ _ _ _ _ _ (noQHM_authRSer w []) 3)
      (noQHM_natFin2PC hw0 _ _ _ _ _ _ _ _ (noQHM_pbSer w 1568 []) 3)
  exact hres

/-- **7. Exact `RawStats2` for `Auth.cpa` (`authPqMFRedsTOf.cpa`, 2-stage)** at `N₀ = 2 ^ 22`. -/
theorem auth_cpa_rawStats {S : Setup} {b : QueryBudget} {w n : Nat}
    (hs : UnboundedAuthSide S b w n) (F : AuthNatFuels) :
    RawStats2 (2 ^ 22) 42281 2612551 24526 87001 2612551 34526 309500000 585 595 588 598 0
      (authPqMFRedsTOf S b hs.1.1 n F).cpa := by
  obtain ⟨hFB, hHB⟩ := wordsFor_fb_hb2M_le_two_pow_192 hs.1 hs.2.2.2.2
  have hw0 : 0 < w := by have := hs.1.1; omega
  let P0 := aeadCpa1KeyKindProgH S b
  exact generic_auth_raw2 (I := pqAuthPrimIface) hs (pqBaseSampFn w hw0) rfl
    (auAuthPrimCapG authAnsCap) (auPTagCapG_le (by decide))
    (pqAuthPrimQuerySer hw0) (noQHM_pqAuthPrimQuerySer hw0) P0 (canonAuthPrimR2 tightWidths P0)
    (canonAuthPrimC_stats tightWidths P0.init) (canonAuthPrimC_stats tightWidths P0.handlePre)
    (canonAuthPrimC_stats tightWidths P0.chDone) (canonAuthPrimC_stats tightWidths P0.resume)
    (canonAuthPrimC_stats tightWidths P0.handlePost) (canonAuthPrimC_stats tightWidths P0.finish)
    (canonAuCpaNatRC2 S b hs.1.1 n F) F.cpaKsPre F.cpaKsPost
    (cpaH_init_pb S b) (cpaH_handlePre_pb S b) (cpaH_chDone_pb S b)
    (cpaH_resume_pb S b) (cpaH_handlePost_pb S b) (cpaH_finish_pb S b)
    (cpaH_init_nb S b) (cpaH_handlePre_nb S b) (cpaH_chDone_nb S b)
    (cpaH_resume_nb S b) (cpaH_handlePost_nb S b) (cpaH_finish_nb S b)
    (le_trans (aeadCpa1KeyKindProgH_size_le S b) (Nat.le_add_right _ _))
    (fun l1 l2 l3 l4 l5 l6 => ⟨
      natInitPC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ _ 3 hFB hHB l1 (by decide) unitLay (layW_unit w) rfl (by decide) (by rw [unitLay_phaseDesLen]; decide) (unitSer w []) (by rw [unitSer_len]; decide) (sp_unitSer []),
      auth_cpa_prePC_small22 hs.1.1 hs.1.2 hw0 authMaxAdLen authMaxMsgLen authMaxMsgLen _ _ _ _ _ _ 3 hFB l2 (by decide) (layW_authQ hs.1.1),
      natCdPC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ 3 hFB l3 (by decide) boolLay (layW_bool w) rfl (by decide) (by rw [boolLay_phaseDesLen]; decide) (pbTripleSer w authMaxAdLen authMaxMsgLen authMaxMsgLen []) (by rw [pbTripleSer_root_len]; decide) (sp_pbTripleSer authMaxAdLen authMaxMsgLen authMaxMsgLen []),
      natResPC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ 3 hFB l4 (by decide) (optPbLay authMaxWireLen) (layW_optPb (by have := hs.1.1; omega) authMaxWireLen) rfl (by decide) (by rw [optPbLay_phaseDesLen]; decide),
      auth_handlePC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ 3 hFB l5 (by decide) (layW_authQ hs.1.1),
      natFin2PC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ 3 hFB l6 (by decide) (fin2PairLay (optPbLay authMaxWireLen)) (layW_fin2Pair (layW_optPb (by have := hs.1.1; omega) authMaxWireLen)) rfl (by decide) (by rw [fin2Pair_optPb_phaseDesLen]; decide) (boolSer w []) (by rw [boolSer_len]; decide) (sp_boolSer [])⟩)
    (noQHM_natInitPC hw0 _ _ _ _ _ _ _ _ _ (noQHM_unitSer w []) 3)
    (noQHM_natPrePC hw0 _ _ _ _ _ _ _ _ (noQHM_authRSer w [true]) (noQHM_pbTripleSer w authMaxAdLen authMaxMsgLen authMaxMsgLen [true]) 3)
    (noQHM_natCdPC hw0 _ _ _ _ _ _ _ _ (noQHM_pbTripleSer w authMaxAdLen authMaxMsgLen authMaxMsgLen []) 3)
    (noQHM_natResPC hw0 _ _ _ _ _ _ _ _ (noQHM_authRSer w []) 3)
    (noQHM_natHandlePC hw0 _ _ _ _ _ _ _ _ (noQHM_authRSer w []) 3)
    (noQHM_natFin2PC hw0 _ _ _ _ _ _ _ _ (noQHM_boolSer w []) 3)

end Computational.Proofs.WordRAM.Compile.PqMFTightRawAuth
