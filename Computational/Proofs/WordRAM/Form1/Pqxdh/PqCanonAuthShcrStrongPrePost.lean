/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrStrongDefs -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.CompileCodec2
import Computational.Proofs.WordRAM.Compile.PqAuthMFTable
import Computational.Proofs.WordRAM.Compile.PqMFSampR
import Computational.Proofs.WordRAM.Compile.PqSampR
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Touched.NativePhase
import Computational.Proofs.WordRAM.Form1.PhaseOKGHalts
import Computational.Proofs.WordRAM.Form1.PqPrimAnsBound
import Computational.Proofs.WordRAM.Form1.Pqxdh.Link
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArmHoles2
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrChPre
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrDs
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrDynX2
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrNonStep
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrRespLen
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrRoCost
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrStrongInitCdRes
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrXB
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG
import Computational.Proofs.WordRAM.Native.Des
import Computational.Proofs.WordRAM.Native.DesSlope
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqAnsBridge
import Computational.Proofs.WordRAM.Native.PqPhaseCodec
import Computational.Proofs.WordRAM.Native.PqPhaseCodecAt
import Computational.Proofs.WordRAM.Native.PqPhaseLaySer
import Computational.Proofs.WordRAM.Native.PqQuerySer
import Computational.Proofs.WordRAM.Native.SerI

/-!
# `Auth.shcr` Strong Phase Bundle: `handlePre` / `handlePost` Closers

Untrusted proof module (`std3` axioms only). Closes the `pre`, `reachPre`, `post`, `reachPost`
fields of `AuShcrStrongPhasesQ` and the `tPre`, `tPost` fields of `AuShcrTouchedQ` for `canonAuShcrR2`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrStrongPrePost

open _root_.MainSecurity (BitCodec RAMCfg RAMMacros RAMSnapshot ramRunPhase stepFuel)
open _root_.ReductionDsl (Comp Ty pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery Bytes QueryBudget Setup)
open _root_.SignalPqxdh.Costed (PB authCodec)
open _root_.SignalPqxdh.Security (authKindCounts authQueryKind)
open _root_.SignalPqxdh.Security.RAM (authGame shcrWire)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (desSerOKG_of_V)
open Computational.Proofs.WordRAM.Compile.CompileRed (compilePhase)
open Computational.Proofs.WordRAM.Compile.CompileSim (PhaseOKG)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.Interface (gsupp numRegs wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (regLen)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF pqAuthMFOpB)
open Computational.Proofs.WordRAM.Compile.PqMFSampR (redOps2_of_redOps2B)
open Computational.Proofs.WordRAM.Compile.Touched.NativePhase (authRSer_t pbSer_t)
open Computational.Proofs.WordRAM.Compile.TwoStage (PreRel)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (costAtS)
open Computational.Proofs.WordRAM.Form1.PhaseOKGHalts (phaseOKG_where_halts)
open Computational.Proofs.WordRAM.Form1.PqPrimAnsBound (bytes_encode_length)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuShcrR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (compQFit_true
  phaseOKG_q_where_halts_queries)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArm2Phase (phaseOKG_rel_mono preRel_mono)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArmHoles2 (PreOut)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrChPre (canonAuShcr_chPre_bits_le_encQ
  canonAuShcr_noDhSecrets_handlePost canonAuShcr_noDhSecrets_handlePre)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrDs (canonAuShcrNatRC2_eq_ec
  shcr_layoutOK_post shcr_layoutOK_pre)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrDynX (ShcrPauseKeyBounds ShcrStKeyBounds
  exactX_le_bitsDynX_ec)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrDynX2 (authQParamShort_of_encQ
  dynX_shcrKindHandlePostC_offline_le dynX_shcrKindHandlePreC_offline_le gsupp_shcrKindHandlePostC
  gsupp_shcrKindHandlePreC shcrOffArmCost)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrFits (canonAuShcr_fitsPost
  canonAuShcr_fitsPre canonAuShcr_stInv_post canonAuShcr_stInv_pre)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrHoles (shcrFB shcrHB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrNonStep (shcr_hw0)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrQBounds (auShcrAns auShcrArm2T)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrRespLen (auShcr_ch_tS_pre
  auShcr_resp_tS_post auShcr_resp_tS_pre_kind0)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrRoCost (auShcrKind0TB
  auShcrKind0TB_add_tD_le_delta0 auShcrKind1TB auShcrKind1TB_add_tD_le_delta1 auShcrKind1TS
  auShcr_stepFuel_kind0_ge auShcr_stepFuel_kind1_ge canonAuShcrR2_handlePost_kind1_dsResp_of_reach₂
  canonAuShcrR2_handlePre_kind1_dsResp_of_reach₁ canonAuShcrR2_handlePre_kind1_noPause
  canonAuShcrR2_kind0_exactX_tB_le canonAuShcrR2_kind1_tB_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrStrongDefs (AuShcrWidthHyps
  auShcrDelta auShcrHm auShcrHp₁ auShcrHp₁_le_hm auShcrHp₂ auShcrHp₂_le_hm auShcrInvP auShcrInv₁
  auShcrInv₂ auShcrReachP auShcrReach₁ auShcrReach₂ auShcr_hw0 authKindCounts_one_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrStrongInitCdRes (auShcr_compXB_phase
  auShcr_inOK_of_le auShcr_redGenOK2HT sentinelDecBytes sentinelDecBytes_decode_some
  sentinelDecBytes_encode snap_touched_lt_max)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrXB (canonAuShcrR2_pqAuthMFOpB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (authNIO_ge_n canonAuthNatFuels)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (canonAuthHeadlineFuels)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiPrJ kiPrWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec (canonSpace)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (natPre_phaseOKG_and_touched_at
  natStep_phaseOKG_and_touched_at phaseOKG_of_genOKCF pqCanonHm_add_ts_le
  pqCanonHm_natWidthAt_of_ramWidthOK pqCanonTSMax wireAnsPred)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthPrimCapG pqECNatAuthPrimG
  pqECNatReSampG_queryX_bits_le pqECNatReSampG_sampX)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (authNIO)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Native.Des (LayW)
open Computational.Proofs.WordRAM.Native.DesSlope (ndesSlopeTD)
open Computational.Proofs.WordRAM.Native.Layout (Lay)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthPrimAnsBridge)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (authQ_ndesSlopeTD_le layW_authQ natHandlePC
  natPrePC)
open Computational.Proofs.WordRAM.Native.PqPhaseCodecAt (natDesSerOK_preV_at)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsAuth authGame_decR_encode
  authQLay authQLay_noList authQ_layEnc authQ_layOK authQ_valFitsW_of_fits authRSer authRSer_bits
  nativeWire_bytes_decodeOut pbSer pbSer_bits)
open Computational.Proofs.WordRAM.Native.PqQuerySer (pqAuthPrimQuerySer)
open Computational.Proofs.WordRAM.Native.SerI (NSerI)
open _root_.SignalPqxdh.Costed (pqAuthPrimIface)
open Computational.Proofs.WordRAM.Compile.PqSampR (pqSampR)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrDynX2 (ShcrBitsEC)

variable {S : Setup} {b : QueryBudget} {w n : ℕ}

private theorem auShcr_bitsEC {w : ℕ} (hw : 64 ≤ w) :
    ShcrBitsEC hw (auAuthPrimCapG authAnsCap)
      (pqECNatAuthPrimG w (auShcr_hw0 hw) authAnsCap) where
  samp_le s x := (pqECNatReSampG_sampX (B := pqAuthPrimAnsBridge) w (auShcr_hw0 hw)
    (pqBaseSampFn w (auShcr_hw0 hw))
    (rfl : (reSampI pqAuthPrimIface (pqBaseSampFn w (auShcr_hw0 hw))).smp =
      pqSampR w (auShcr_hw0 hw))
    (pqAuthPrimQuerySer (auShcr_hw0 hw)) (auAuthPrimCapG authAnsCap) s x).le
  query_le g x := pqECNatReSampG_queryX_bits_le (B := pqAuthPrimAnsBridge) w (auShcr_hw0 hw)
    (pqBaseSampFn w (auShcr_hw0 hw))
    (rfl : (reSampI pqAuthPrimIface (pqBaseSampFn w (auShcr_hw0 hw))).smp =
      pqSampR w (auShcr_hw0 hw))
    (pqAuthPrimQuerySer (auShcr_hw0 hw)) (auAuthPrimCapG authAnsCap) g x

/-! ## 1. `rem` & Heap-Step Bookkeeping -/

private theorem fin2_cases (kk : Fin 2) : kk = 0 ∨ kk = 1 := by
  fin_cases kk <;> simp

private theorem rem_upd_split (b : QueryBudget) (rem : Fin 2 → ℕ) (kk : Fin 2) (hrem : 0 < rem kk)
    (hr0 : rem 0 ≤ authKindCounts b 0) (hr1 : rem 1 ≤ authKindCounts b 1) :
    Function.update rem kk (rem kk - 1) 0 ≤ authKindCounts b 0 ∧
    Function.update rem kk (rem kk - 1) 1 ≤ authKindCounts b 1 ∧
    (kk = 0 → Function.update rem kk (rem kk - 1) 0 < authKindCounts b 0 ∧
      authKindCounts b 0 - Function.update rem kk (rem kk - 1) 0 =
        authKindCounts b 0 - rem 0 + 1 ∧
      authKindCounts b 1 - Function.update rem kk (rem kk - 1) 1 =
        authKindCounts b 1 - rem 1) ∧
    (kk = 1 → authKindCounts b 0 - Function.update rem kk (rem kk - 1) 0 =
        authKindCounts b 0 - rem 0 ∧
      authKindCounts b 1 - Function.update rem kk (rem kk - 1) 1 =
        authKindCounts b 1 - rem 1 + 1 ∧
      authKindCounts b 1 - rem 1 < authKindCounts b 1) := by
  rcases fin2_cases kk with rfl | rfl
  · have e0 : Function.update rem 0 (rem 0 - 1) 0 = rem 0 - 1 := Function.update_self _ _ _
    have e1 : Function.update rem 0 (rem 0 - 1) 1 = rem 1 := Function.update_of_ne (by decide) _ _
    rw [e0, e1]; exact ⟨by omega, hr1, fun _ => ⟨by omega, by omega, rfl⟩, fun h => absurd h (by decide)⟩
  · have e0 : Function.update rem 1 (rem 1 - 1) 0 = rem 0 := Function.update_of_ne (by decide) _ _
    have e1 : Function.update rem 1 (rem 1 - 1) 1 = rem 1 - 1 := Function.update_self _ _ _
    rw [e0, e1]; exact ⟨hr0, by omega, fun h => absurd h (by decide), fun _ => ⟨rfl, by omega, by omega⟩⟩

private theorem auShcrHp₁_step (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) (n : ℕ)
    (rem : Fin 2 → ℕ) (kk : Fin 2) (hrem : 0 < rem kk)
    (hr0 : rem 0 ≤ authKindCounts b 0) (hr1 : rem 1 ≤ authKindCounts b 1)
    (d : ℕ) (hd : d ≤ auShcrDelta S b n kk) :
    auShcrHp₁ S b hw0 n (authKindCounts b 0 - rem 0) (authKindCounts b 1 - rem 1) + d ≤
      auShcrHp₁ S b hw0 n (authKindCounts b 0 - Function.update rem kk (rem kk - 1) 0)
        (authKindCounts b 1 - Function.update rem kk (rem kk - 1) 1) := by
  obtain ⟨-, -, hU0, hU1⟩ := rem_upd_split b rem kk hrem hr0 hr1
  rcases fin2_cases kk with rfl | rfl
  · obtain ⟨-, e0, e1⟩ := hU0 rfl
    rw [e0, e1]; dsimp only [auShcrHp₁]; rw [Nat.add_mul, Nat.one_mul]; omega
  · obtain ⟨e0, e1, -⟩ := hU1 rfl
    rw [e0, e1]; dsimp only [auShcrHp₁]; rw [Nat.add_mul, Nat.one_mul]; omega

private theorem auShcrHp₂_step (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) (n : ℕ)
    (rem : Fin 2 → ℕ) (kk : Fin 2) (hrem : 0 < rem kk)
    (hr0 : rem 0 ≤ authKindCounts b 0) (hr1 : rem 1 ≤ authKindCounts b 1)
    (d : ℕ) (hd : d ≤ auShcrDelta S b n kk) :
    auShcrHp₂ S b hw0 n (authKindCounts b 0 - rem 0) (authKindCounts b 1 - rem 1) + d ≤
      auShcrHp₂ S b hw0 n (authKindCounts b 0 - Function.update rem kk (rem kk - 1) 0)
        (authKindCounts b 1 - Function.update rem kk (rem kk - 1) 1) := by
  obtain ⟨-, -, hU0, hU1⟩ := rem_upd_split b rem kk hrem hr0 hr1
  rcases fin2_cases kk with rfl | rfl
  · obtain ⟨-, e0, e1⟩ := hU0 rfl
    rw [e0, e1]; dsimp only [auShcrHp₂]; rw [Nat.add_mul, Nat.one_mul]; omega
  · obtain ⟨e0, e1, -⟩ := hU1 rfl
    rw [e0, e1]; dsimp only [auShcrHp₂]; rw [Nat.add_mul, Nat.one_mul]; omega

/-! ## 2. Reachability Closers (`reachPre`, `reachPost`) -/

private theorem auShcr_hc1_off {rem : Fin 2 → ℕ} {t : AuthQuery S} {kk : Fin 2}
    (hkind : (authGame S).kind t = kk.val) (hrem : 0 < rem kk)
    (hr0 : rem 0 ≤ authKindCounts b 0) (hr1 : rem 1 ≤ authKindCounts b 1)
    (hne : (authGame S).kind t ≠ 0) :
    authKindCounts b 1 - rem 1 < b.q_total := by
  have hkk : kk = 1 := by rcases fin2_cases kk with rfl | rfl; exact absurd hkind hne; rfl
  exact ((rem_upd_split b rem kk hrem hr0 hr1).2.2.2 hkk).2.2.trans_le (authKindCounts_one_le b)

/-- **`reachPre` closer** of `AuShcrStrongPhasesQ` for `canonAuShcrR2`. -/
theorem auShcr_reachPre (h : AuShcrWidthHyps S b w n) {nQ : ℕ} (_hnQ : nQ ≤ 2 ^ 20)
    (hnQ_n : nQ ≤ n) :
    ∀ k rem s (t : AuthQuery S) (kk : Fin 2),
      (shcrWire (authGame S)).game.kind t = kk.val → 0 < rem kk →
      ((shcrWire (authGame S)).game.encQ t).length ≤ nQ →
      auShcrReach₁ S b (auShcr_hw0 h.hw64) n nQ (k + 1) rem s →
      ∀ v ∈ gsupp (kiPrJ w (auShcr_hw0 h.hw64)) (auShcrAns w (auShcr_hw0 h.hw64))
        (wireEval (canonAuShcrR2 S b w (auShcr_hw0 h.hw64)).handlePre
          (.cons s (.cons ((authCodec S).qenc t) .nil))),
        match v with
        | .inl (_, s') =>
          auShcrReach₁ S b (auShcr_hw0 h.hw64) n nQ k (Function.update rem kk (rem kk - 1)) s'
        | .inr (_, pv, s') =>
          auShcrReachP S b (auShcr_hw0 h.hw64) n nQ (Function.update rem kk (rem kk - 1)) t pv s' := by
  intro k rem s t kk hkind hrem hq ⟨hk1, hr0, hr1, hs, hkb⟩ v hv
  obtain ⟨hu0, hu1, hU0, hU1⟩ := rem_upd_split b rem kk hrem hr0 hr1
  have hst := canonAuShcr_stInv_pre h.hw64 h.hw192 h.hS h.hwOK
    ((Nat.sub_le _ _).trans (Nat.le_succ _)) ((Nat.sub_le _ _).trans (authKindCounts_one_le b))
    s t (auShcr_hc1_off hkind hrem hr0 hr1) hs (hq.trans hnQ_n) hv
  have hkb' := gsupp_shcrKindHandlePreC (auShcr_hw0 h.hw64) (auAuthPrimCapG authAnsCap) S
    (AuthKindFuels.ofBudget S b) s ((authCodec S).qenc t) hkb (authQParamShort_of_encQ h.hS t nQ hq)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
    ((Nat.le_of_ble_eq_true rfl).trans (Nat.le_max_right _ _))
    ((Nat.le_of_ble_eq_true rfl).trans (Nat.le_max_right _ _))
    ⟨(Nat.le_of_ble_eq_true rfl).trans (Nat.le_max_right _ _),
      (Nat.le_of_ble_eq_true rfl).trans (Nat.le_max_right _ _)⟩
    (Nat.le_max_left _ _) (Nat.le_max_left _ _) le_rfl hv
  rcases v with ⟨r, s'⟩ | ⟨c, pv, s'⟩
  · have h1 := hst.1 r s' rfl
    refine ⟨by omega, hu0, hu1, ?_, hkb'⟩
    rcases fin2_cases kk with rfl | rfl
    · simp only [show (authGame S).kind t = 0 from hkind, ↓reduceIte] at h1
      obtain ⟨-, e0, e1⟩ := hU0 rfl; rw [e0, e1]; exact h1
    · simp only [show (authGame S).kind t = 1 from hkind, Nat.one_ne_zero, ↓reduceIte] at h1
      obtain ⟨e0, e1, -⟩ := hU1 rfl; rw [e0, e1]; exact h1
  · obtain ⟨hk0, h2⟩ := hst.2 c pv s' rfl
    have hkk : kk = 0 := by
      rcases fin2_cases kk with rfl | rfl
      · rfl
      · have h1 : (authGame S).kind t = 1 := hkind; rw [hk0] at h1; exact absurd h1 (by decide)
    obtain ⟨hlt, e0, e1⟩ := hU0 hkk
    exact ⟨hlt, hu1, by rw [e0, e1]; exact h2, hkb'.2.1, hkb'.2.2⟩

/-- **`reachPost` closer** of `AuShcrStrongPhasesQ` for `canonAuShcrR2`. -/
theorem auShcr_reachPost (h : AuShcrWidthHyps S b w n) {nQ : ℕ} (_hnQ : nQ ≤ 2 ^ 20)
    (hnQ_n : nQ ≤ n) :
    ∀ x₂ k rem s (t : AuthQuery S) (kk : Fin 2),
      (shcrWire (authGame S)).game.kind t = kk.val → 0 < rem kk →
      ((shcrWire (authGame S)).game.encQ t).length ≤ nQ →
      auShcrReach₂ S b (auShcr_hw0 h.hw64) n nQ x₂ (k + 1) rem s →
      ∀ v ∈ gsupp (kiPrJ w (auShcr_hw0 h.hw64)) (auShcrAns w (auShcr_hw0 h.hw64))
        (wireEval (canonAuShcrR2 S b w (auShcr_hw0 h.hw64)).handlePost
          (.cons s (.cons ((authCodec S).qenc t) .nil))),
        auShcrReach₂ S b (auShcr_hw0 h.hw64) n nQ x₂ k (Function.update rem kk (rem kk - 1)) v.2 := by
  intro x₂ k rem s t kk hkind hrem hq ⟨hk1, hr0, hr1, hs, hkb⟩ v hv
  obtain ⟨hu0, hu1, hU0, hU1⟩ := rem_upd_split b rem kk hrem hr0 hr1
  have hst := canonAuShcr_stInv_post h.hw64 h.hw192 h.hS h.hwOK
    (Nat.succ_le_succ (Nat.sub_le _ _)) ((Nat.sub_le _ _).trans (authKindCounts_one_le b))
    s t (auShcr_hc1_off hkind hrem hr0 hr1) hs (hq.trans hnQ_n) hv
  have hkb' := gsupp_shcrKindHandlePostC (auShcr_hw0 h.hw64) (auAuthPrimCapG authAnsCap) S
    (AuthKindFuels.ofBudget S b) s ((authCodec S).qenc t) hkb (authQParamShort_of_encQ h.hS t nQ hq)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
    ((Nat.le_of_ble_eq_true rfl).trans (Nat.le_max_right _ _))
    ((Nat.le_of_ble_eq_true rfl).trans (Nat.le_max_right _ _))
    ⟨(Nat.le_of_ble_eq_true rfl).trans (Nat.le_max_right _ _),
      (Nat.le_of_ble_eq_true rfl).trans (Nat.le_max_right _ _)⟩
    (Nat.le_max_left _ _) (Nat.le_max_left _ _) le_rfl hv
  refine ⟨by omega, hu0, hu1, ?_, hkb'⟩
  rcases fin2_cases kk with rfl | rfl
  · simp only [show (authGame S).kind t = 0 from hkind, ↓reduceIte] at hst
    obtain ⟨-, e0, e1⟩ := hU0 rfl; rw [e0, e1]; exact hst
  · simp only [show (authGame S).kind t = 1 from hkind, Nat.one_ne_zero, ↓reduceIte] at hst
    obtain ⟨e0, e1, -⟩ := hU1 rfl; rw [e0, e1]; exact hst

/-! ## 3. `handlePre` Closers (`auShcr_pre_closed`, `auShcr_tPre`) -/

section PreCloser

private theorem natPrePC_compilePhase_eq {w : ℕ} (hw0 : 0 < w)
    (E : ExtCode pqAtomicOps) (EC : ExtCodeC pqAtomicOps (kiPrJ w hw0))
    (FB room xMax tD₁ tS₁ tD₂ tS₂ : ℕ)
    {Qt Rt Ct : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)} {u : Ty pqAtomicSig}
    (LQ : Lay Qt) (hLQ : LayW w LQ)
    (rSer : NSerI w sEnc regLen Rt [true]) (chSer : NSerI w sEnc regLen Ct [true])
    (cm : Comp pqAtomicOps (kiPrJ w hw0) Γ u) :
    compilePhase w E EC
        (natPrePC hw0 FB room xMax (compLen E EC cm) tD₁ tS₁ LQ hLQ rSer chSer 3) cm =
      compilePhase w E EC
        (natPrePC hw0 FB room xMax (compLen E EC cm) tD₂ tS₂ LQ hLQ rSer chSer 3) cm := rfl

attribute [local irreducible] canonAuShcrR2 in
private theorem auShcr_arm2T_pre (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ) :
    let hw0 := auShcr_hw0 hw
    let F := canonAuthHeadlineFuels S b n
    let Rd := canonAuShcrR2 S b w hw0
    let EC := pqECNatAuthPrimG w hw0 authAnsCap
    let pc := natPrePC hw0 (shcrFB w n) (compReq (pqAuthEMF w) EC Rd.handlePre) F.shcrXP
      (compLen (pqAuthEMF w) EC Rd.handlePre) F.shcrTDP F.shcrTSP
      authQLay (layW_authQ hw) (authRSer w [true]) (pbSer w 1568 [true]) 3
    (auShcrArm2T S b hw n).handlePreP = compilePhase w (pqAuthEMF w) EC pc Rd.handlePre := by
  dsimp only [auShcrArm2T]
  rw [canonAuShcrNatRC2_eq_ec S b hw n (canonAuthHeadlineFuels S b n)]
  rfl

private theorem auShcr_pre_fit (h : AuShcrWidthHyps S b w n) {nQ : ℕ} (hnQ : nQ ≤ 2 ^ 20)
    (hnQ_n : nQ ≤ n) {k : ℕ} {rem : Fin 2 → ℕ}
    {s : (canonAuShcrR2 S b w (auShcr_hw0 h.hw64)).σ.denote} {t : AuthQuery S} {kk : Fin 2}
    (hkind : (shcrWire (authGame S)).game.kind t = kk.val)
    (hq : ((shcrWire (authGame S)).game.encQ t).length ≤ nQ)
    (hRch : auShcrReach₁ S b (auShcr_hw0 h.hw64) n nQ (k + 1) rem s) :
    ∃ tD tS tB : ℕ,
      67 * n + w + 25020 ≤ tD ∧
      tS ≤ pqCanonTSMax (authNIO n) ∧
      (∀ r s', .inl (r, s') ∈ gsupp (kiPrJ w (auShcr_hw0 h.hw64)) (auShcrAns w (auShcr_hw0 h.hw64))
          (wireEval (canonAuShcrR2 S b w (auShcr_hw0 h.hw64)).handlePre
            (.cons s (.cons ((authCodec S).qenc t) .nil))) →
        30 + (authRSer w [true]).time r ≤ tS) ∧
      (∀ c pv s', .inr (c, pv, s') ∈ gsupp (kiPrJ w (auShcr_hw0 h.hw64))
          (auShcrAns w (auShcr_hw0 h.hw64))
          (wireEval (canonAuShcrR2 S b w (auShcr_hw0 h.hw64)).handlePre
            (.cons s (.cons ((authCodec S).qenc t) .nil))) →
        30 + (pbSer w 1568 [true]).time c ≤ tS) ∧
      35 * costAtS (canonAuShcrR2 S b w (auShcr_hw0 h.hw64)).handlePre
          (.cons s (.cons ((authCodec S).qenc t) .nil)) +
        exactX (I := kiPrJ w (auShcr_hw0 h.hw64)) (auShcrAns w (auShcr_hw0 h.hw64)) (pqAuthEMF w)
          (pqECNatAuthPrimG w (auShcr_hw0 h.hw64) authAnsCap)
          (canonAuShcrR2 S b w (auShcr_hw0 h.hw64)).handlePre
          (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤ tB ∧
      tD + tB + 2 ≤ auShcrDelta S b n kk ∧
      (tD + 5) + tB + (15 + (2 + 2 * tS)) + 1 ≤
        stepFuel w (auShcrArm2T S b h.hw64 n).tPre (auShcrArm2T S b h.hw64 n).tPreK
          (shcrWire (authGame S)).game t := by
  have hnQm : nQ ≤ min n (2 ^ 20) := le_min hnQ_n hnQ
  have htD_le : 67 * n + w + 25020 ≤ (canonAuthHeadlineFuels S b n).shcrTDP := by
    have := h.hw192; dsimp only [canonAuthHeadlineFuels, canonAuthNatFuels]; omega
  rcases fin2_cases kk with rfl | rfl
  · have hk : authQueryKind t = 0 := Fin.ext hkind
    refine ⟨(canonAuthHeadlineFuels S b n).shcrTDP, (canonAuthHeadlineFuels S b n).shcrTSP,
      auShcrKind0TB S b n (canonAuShcrR2 S b w (auShcr_hw0 h.hw64)).handlePre.cost, htD_le,
      by dsimp only [canonAuthHeadlineFuels, canonAuthNatFuels, pqCanonTSMax, authNIO]; omega,
      fun r s' hv => (auShcr_resp_tS_pre_kind0 S b (auShcr_hw0 h.hw64) hk hRch.2.2.2.2
        (by omega) (by omega) hv).2.2,
      fun c pv s' hv => (auShcr_ch_tS_pre S b (auShcr_hw0 h.hw64) hq hnQ hv).2.2.2,
      (canonAuShcrR2_kind0_exactX_tB_le S b h.hw64 h.hw192 h.hS hnQm s t hk hq hRch.2.2.2.2).1,
      (auShcrKind0TB_add_tD_le_delta0 S b n _).1,
      (auShcr_stepFuel_kind0_ge S b h.hw64 n t hkind).1⟩
  · have hk : authQueryKind t = 1 := Fin.ext hkind
    have htS : 2 * auShcrKind1TS ≤ 369977 := by unfold auShcrKind1TS; omega
    have hDS := canonAuShcrR2_handlePre_kind1_dsResp_of_reach₁ S b (auShcr_hw0 h.hw64) rem
      (auShcrAns w (auShcr_hw0 h.hw64)) s hRch t hk
    have hX1 := (exactX_le_bitsDynX_ec h.hw64 (auAuthPrimCapG authAnsCap) _
      (auShcr_bitsEC h.hw64).samp_le (auShcr_bitsEC h.hw64).query_le _
      (redOps2_of_redOps2B (O := pqAtomicOps) pqAuthMFOpB
        (canonAuShcrR2 S b w (shcr_hw0 h.hw64))
        (canonAuShcrR2_pqAuthMFOpB S b (shcr_hw0 h.hw64))).handlePre _).trans
      (dynX_shcrKindHandlePreC_offline_le (shcr_hw0 h.hw64) (auAuthPrimCapG authAnsCap) S _ s t hk
        (authQParamShort_of_encQ h.hS t nQ hq))
    refine ⟨(canonAuthHeadlineFuels S b n).shcrTDP, auShcrKind1TS,
      auShcrKind1TB S b n (canonAuShcrR2 S b w (auShcr_hw0 h.hw64)).handlePre.cost auShcrKind1TS,
      htD_le, by unfold auShcrKind1TS pqCanonTSMax; omega,
      fun r s' hv => (hDS.1 r s' hv).2,
      fun c pv s' hv =>
        (canonAuShcrR2_handlePre_kind1_noPause S b (auShcr_hw0 h.hw64) _ s t hk hv).elim,
      (Nat.add_le_add_left hX1 _).trans (canonAuShcrR2_kind1_tB_le S b h.hw64 hnQm htS s t hk).1,
      (auShcrKind1TB_add_tD_le_delta1 S b n _ _).1,
      (auShcr_stepFuel_kind1_ge S b h.hw64 n auShcrKind1TS htS t hkind).1⟩

private theorem auShcr_chPre_len_le {nQ : ℕ} (hnQ : nQ ≤ 2 ^ 20)
    (hw0 : 0 < w) (s : (canonAuShcrR2 S b w hw0).σ.denote) (t : AuthQuery S)
    (hq : ((shcrWire (authGame S)).game.encQ t).length ≤ nQ)
    {c : Bytes} {pv : (canonAuShcrR2 S b w hw0).π.denote}
    {s' : (canonAuShcrR2 S b w hw0).σ.denote}
    (hc : .inr (c, pv, s') ∈ gsupp (kiPrJ w hw0) (auShcrAns w hw0)
      (wireEval (canonAuShcrR2 S b w hw0).handlePre
        (.cons s (.cons ((authCodec S).qenc t) .nil)))) :
    c.length ≤ 116508 := by
  have h1 := canonAuShcr_chPre_bits_le_encQ S b hw0 (auShcrAns w hw0) s t hc
  have h2 := bytes_encode_length c
  have hq' : ((authGame S).encQ t).length ≤ nQ := hq
  change (@BitCodec.encode _ (MainSecurity.instBitCodecList (α := UInt8)) c).length ≤ _ at h1
  omega

set_option linter.style.haveILetI false in
private theorem auShcr_pre_all (h : AuShcrWidthHyps S b w n) {nQ B : ℕ}
    (hnQ : nQ ≤ 2 ^ 20) (hnQ_n : nQ ≤ n)
    (hB : canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n) ≤ B)
    (k : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs)
    (s : (canonAuShcrR2 S b w (auShcr_hw0 h.hw64)).σ.denote) (t : AuthQuery S) (kk : Fin 2)
    (hkind : (shcrWire (authGame S)).game.kind t = kk.val) (hrem : 0 < rem kk)
    (hq : ((shcrWire (authGame S)).game.encQ t).length ≤ nQ)
    (hInv : auShcrInv₁ S b (auShcr_hw0 h.hw64) n (k + 1) rem snap s)
    (hRch : auShcrReach₁ S b (auShcr_hw0 h.hw64) n nQ (k + 1) rem s)
    (htch0 : ∀ a ∈ snap.touched, a < B) :
    let hw0 := auShcr_hw0 h.hw64
    letI := (kiPrWS w hw0).domCodec
    letI := (kiPrWS w hw0).pairCodec
    let T := auShcrArm2T S b h.hw64 n
    PhaseOKG w RAMMacros.none sEnc (auShcrAns w hw0)
      T.handlePreP (stepFuel w T.tPre T.tPreK (shcrWire (authGame S)).game t) snap
      ((shcrWire (authGame S)).game.encQ t)
      (canonAuShcrR2 S b w hw0).handlePre
      (.cons s (.cons ((authCodec S).qenc t) .nil)) id
      (PreRel (canonAuShcrR2 S b w hw0) t (shcrWire (authGame S)).game
        (shcrWire (authGame S)).cCh
        (auShcrInv₁ S b hw0 n k (Function.update rem kk (rem kk - 1)))
        (auShcrInvP S b hw0 n (Function.update rem kk (rem kk - 1)) t)) ∧
    (∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred (auShcrAns w hw0))
        (ramRunPhase (spec := wireSpec (kiPrJ w hw0)) w RAMMacros.none T.handlePreP
          (stepFuel w T.tPre T.tPreK (shcrWire (authGame S)).game t) snap
          ((shcrWire (authGame S)).game.encQ t)) →
      (∀ a ∈ c_end.touched, a < B) ∧
        PreOut (S₀ := pqAtomicSig) (rIn := .prod (PB 1568) (PB 3168)) (ch := PB 1568)
          (rIn2 := .prod (PB 32) (PB 1568)) (out := PB 1568) (shcrWire (authGame S)) t out) := by
  let hw0 := auShcr_hw0 h.hw64
  letI := (kiPrWS w hw0).domCodec
  letI := (kiPrWS w hw0).pairCodec
  obtain ⟨tD, tS, tB, htD, htS_le, hRespT, hChT, htB, hΔ, hfuel⟩ :=
    auShcr_pre_fit h hnQ hnQ_n hkind hq hRch
  have hT := auShcr_arm2T_pre S b h.hw64 n
  dsimp only at hT ⊢
  rw [hT]
  obtain ⟨hr0, hr1, hNInv⟩ := hInv
  obtain ⟨_, _, _, hsFits, _⟩ := hRch
  obtain ⟨hr0', hr1', -, -⟩ := rem_upd_split b rem kk hrem hr0 hr1
  have hg := (auShcr_redGenOK2HT S b h.hw64 h.hw192).handlePreAt
    (auShcr_compXB_phase hw0 (canonAuShcrR2 S b w hw0).handlePre)
  have hqn : ((authGame S).encQ t).length ≤ n := hq.trans hnQ_n
  have hfits := canonAuShcr_fitsPre h.hw64 h.hw192 h.hS h.hwOK
    ((Nat.sub_le _ _).trans (Nat.le_succ _)) ((Nat.sub_le _ _).trans (authKindCounts_one_le b))
    s t hsFits hqn
  have hin := auShcr_inOK_of_le h ((authGame S).encQ t)
    ((hqn.trans (authNIO_ge_n n)).trans (Nat.le_succ _))
  have htD' : ndesSlopeTD authQLay w ((authGame S).encQ t).length ≤ tD :=
    (authQ_ndesSlopeTD_le (w := w) t hqn).trans htD
  have hΔ' := auShcrHp₁_step S b hw0 n rem kk hrem hr0 hr1 _ hΔ
  have hHm' := auShcrHp₁_le_hm S b (n := n) hw0 h.q192
    (Nat.sub_le (authKindCounts b 0) (Function.update rem kk (rem kk - 1) 0))
    (Nat.sub_le (authKindCounts b 1) (Function.update rem kk (rem kk - 1) 1))
  have hprog := natPrePC_compilePhase_eq (Qt := (authCodec S).Q) (Rt := (authCodec S).R)
    (Ct := PB 1568) hw0 (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap) (shcrFB w n)
    (compReq (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
      (canonAuShcrR2 S b w hw0).handlePre)
    (canonAuthHeadlineFuels S b n).shcrXP tD tS
    (canonAuthHeadlineFuels S b n).shcrTDP (canonAuthHeadlineFuels S b n).shcrTSP
    authQLay (layW_authQ h.hw64) (authRSer w [true]) (pbSer w 1568 [true])
    (canonAuShcrR2 S b w hw0).handlePre
  let Pser : (Ty.sum (authCodec S).R (PB 1568)).denote → Prop :=
    Sum.elim (fun r => NoDhSecretsAuth r ∧ 30 + (authRSer w [true]).time r ≤ tS)
      (fun c => 30 + (pbSer w 1568 [true]).time c ≤ tS ∧ c.length ≤ 116508)
  have hboth := natPre_phaseOKG_and_touched_at (I := kiPrJ w hw0) (B := B)
    hw0 RAMMacros.none sEnc (auShcrAns w hw0) (pqAuthEMF w)
    (pqECNatAuthPrimG w hw0 authAnsCap)
    (canonAuShcrR2 S b w hw0) (shcrWire (authGame S)).game (shcrWire (authGame S)).cCh
    (shcrFB w n) (shcrHB w n) 3
    (compReq (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
      (canonAuShcrR2 S b w hw0).handlePre)
    (auShcrHp₁ S b hw0 n (authKindCounts b 0 - rem 0) (authKindCounts b 1 - rem 1))
    (auShcrHp₁ S b hw0 n (authKindCounts b 0 - Function.update rem kk (rem kk - 1) 0)
      (authKindCounts b 1 - Function.update rem kk (rem kk - 1) 1))
    (auShcrHp₁ S b hw0 n (authKindCounts b 0 - Function.update rem kk (rem kk - 1) 0)
      (authKindCounts b 1 - Function.update rem kk (rem kk - 1) 1))
    (auShcrHm S b n) (canonAuthHeadlineFuels S b n).shcrXP tB tD tS _
    ((pqCanonHm_add_ts_le S b htS_le).trans hB)
    authQLay (layW_authQ h.hw64) authQLay_noList
    (authRSer w [true]) (authRSer_t w [true]) (pbSer w 1568 [true]) (pbSer_t w 1568 [true])
    hg le_rfl Pser
    (fun r s' hv => ⟨canonAuShcr_noDhSecrets_handlePre S b hw0 _ s _ r s' hv, hRespT r s' hv⟩)
    (fun c pv s' hv => ⟨hChT c pv s' hv, auShcr_chPre_len_le hnQ hw0 s t hq hv⟩)
    (pqCanonHm_natWidthAt_of_ramWidthOK hw0 htS_le h.hwOK)
    (shcr_layoutOK_pre S b h.hw64 n) hΔ' hHm' hΔ' hHm'
    (fun r hr => hr.2) (fun c hc => hc.1)
    (fun r hr => by rw [authRSer_bits w [true] t hr.1]; exact authGame_decR_encode ..)
    (fun c _ => by rw [pbSer_bits]; exact nativeWire_bytes_decodeOut _ c)
    snap htch0 hNInv hin (authQ_layEnc S t) (authQ_layOK S t)
    (authQ_valFitsW_of_fits h.hS h.hw64 t hin.1) htD' htB hfuel hfits
  dsimp only at hboth; rw [hprog] at hboth
  refine ⟨phaseOKG_rel_mono
    (preRel_mono (canonAuShcrR2 S b w hw0) t (shcrWire (authGame S)).game
      (shcrWire (authGame S)).cCh
      (fun _ _ hN => ⟨hr0', hr1', hN⟩) (fun _ _ _ hN => ⟨hr0', hr1', hN⟩)) hboth.1,
    fun {out c_end} ho => ⟨hboth.2 ho, ?_⟩⟩
  set pc := natPrePC hw0 (shcrFB w n)
    (compReq (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
      (canonAuShcrR2 S b w hw0).handlePre)
    (canonAuthHeadlineFuels S b n).shcrXP
    (compLen (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
      (canonAuShcrR2 S b w hw0).handlePre)
    tD tS authQLay (layW_authQ h.hw64) (authRSer w [true]) (pbSer w 1568 [true]) 3
  have hlB : (compileComp w (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
      (canonAuShcrR2 S b w hw0).handlePre pc.offs pc.dst pc.pre.length).length =
      compLen (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
        (canonAuShcrR2 S b w hw0).handlePre := hg.toGenOKCF.1 _ _ _
  have hdsV := natDesSerOK_preV_at (I := kiPrJ w hw0) hw0 RAMMacros.none sEnc
    (shcrFB w n) (shcrHB w n) 3
    (compReq (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
      (canonAuShcrR2 S b w hw0).handlePre)
    (auShcrHp₁ S b hw0 n (authKindCounts b 0 - rem 0) (authKindCounts b 1 - rem 1))
    (auShcrHp₁ S b hw0 n (authKindCounts b 0 - Function.update rem kk (rem kk - 1) 0)
      (authKindCounts b 1 - Function.update rem kk (rem kk - 1) 1))
    (auShcrHp₁ S b hw0 n (authKindCounts b 0 - Function.update rem kk (rem kk - 1) 0)
      (authKindCounts b 1 - Function.update rem kk (rem kk - 1) 1))
    (auShcrHm S b n) (canonAuthHeadlineFuels S b n).shcrXP
    (compLen (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
      (canonAuShcrR2 S b w hw0).handlePre)
    tB tD tS authQLay (layW_authQ h.hw64) authQLay_noList
    (authRSer w [true]) (pbSer w 1568 [true]) _ hlB
    (fun r => BitCodec.encode ((authCodec S).rdec t r)) id (sentinelDecBytes 116508) Pser
    (fun v => v ∈ gsupp (kiPrJ w hw0) (auShcrAns w hw0)
      (wireEval (canonAuShcrR2 S b w hw0).handlePre
        (.cons s (.cons ((authCodec S).qenc t) .nil))))
    (fun r s' hv => ⟨canonAuShcr_noDhSecrets_handlePre S b hw0 _ s _ r s' hv, hRespT r s' hv⟩)
    (fun c pv s' hv => ⟨hChT c pv s' hv, auShcr_chPre_len_le hnQ hw0 s t hq hv⟩)
    (pqCanonHm_natWidthAt_of_ramWidthOK hw0 htS_le h.hwOK)
    (shcr_layoutOK_pre S b h.hw64 n) hΔ' hHm' hΔ' hHm'
    (fun r hr => hr.2) (fun c hc => hc.1)
    (fun r hr => authRSer_bits w [true] t hr.1)
    (fun c _ => by rw [pbSer_bits]; exact sentinelDecBytes_encode 116508 c)
    snap s hNInv ((authGame S).encQ t) hin (authQ_layEnc S t) (authQ_layOK S t)
    (authQ_valFitsW_of_fits h.hS h.hw64 t hin.1) htD'
  have hOK := phaseOKG_of_genOKCF hg.toGenOKCF pc le_rfl snap ((authGame S).encQ t)
    (.cons s (.cons ((authCodec S).qenc t) .nil)) htB hfuel id _
    (desSerOKG_of_V (I := kiPrJ w hw0) (O := pqAtomicOps) (A := auShcrAns w hw0)
      (cm := (canonAuShcrR2 S b w hw0).handlePre) hdsV) hfits
  obtain ⟨out', c', hsome, -, -, v, -, hv, hrel⟩ :=
    phaseOKG_q_where_halts_queries (I := kiPrJ w hw0) w RAMMacros.none sEnc
      (auShcrAns w hw0) (fun _ _ => True) _ _ snap _ (canonAuShcrR2 S b w hw0).handlePre
      (.cons s (.cons ((authCodec S).qenc t) .nil)) id _ hOK
      (compQFit_true _ _ _) _ (fun _ _ _ _ hy => hy) _ ho
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsome)
  rcases v with ⟨r, s'⟩ | ⟨c, pv, s'⟩
  · obtain ⟨resp, rfl, hresp_eq, -⟩ := hrel
    have hresp_eq' : resp = BitCodec.encode ((authCodec S).rdec t r) := hresp_eq
    dsimp only [PreOut]; rw [hresp_eq']
    exact (congrArg BitCodec.encode (authGame_decR_encode S t _)).symm
  · obtain ⟨chBits, rfl, hch, -⟩ := hrel
    exact sentinelDecBytes_decode_some hch (auShcr_chPre_len_le hnQ hw0 s t hq hv)

set_option linter.style.haveILetI false in
/-- **Closed `pre` closer** of `AuShcrStrongPhasesQ` for `canonAuShcrR2`. -/
theorem auShcr_pre_closed (h : AuShcrWidthHyps S b w n) {nQ : ℕ} (hnQ : nQ ≤ 2 ^ 20)
    (hnQ_n : nQ ≤ n) :
    letI := (kiPrWS w (auShcr_hw0 h.hw64)).domCodec
    letI := (kiPrWS w (auShcr_hw0 h.hw64)).pairCodec
    let T := auShcrArm2T S b h.hw64 n
    ∀ k rem snap s (t : AuthQuery S) (kk : Fin 2),
      (shcrWire (authGame S)).game.kind t = kk.val → 0 < rem kk →
      ((shcrWire (authGame S)).game.encQ t).length ≤ nQ →
      auShcrInv₁ S b (auShcr_hw0 h.hw64) n (k + 1) rem snap s →
      auShcrReach₁ S b (auShcr_hw0 h.hw64) n nQ (k + 1) rem s →
      PhaseOKG w RAMMacros.none sEnc (auShcrAns w (auShcr_hw0 h.hw64))
        T.handlePreP (stepFuel w T.tPre T.tPreK (shcrWire (authGame S)).game t) snap
        ((shcrWire (authGame S)).game.encQ t)
        (canonAuShcrR2 S b w (auShcr_hw0 h.hw64)).handlePre
        (.cons s (.cons ((authCodec S).qenc t) .nil)) id
        (PreRel (canonAuShcrR2 S b w (auShcr_hw0 h.hw64)) t (shcrWire (authGame S)).game
          (shcrWire (authGame S)).cCh
          (auShcrInv₁ S b (auShcr_hw0 h.hw64) n k (Function.update rem kk (rem kk - 1)))
          (auShcrInvP S b (auShcr_hw0 h.hw64) n (Function.update rem kk (rem kk - 1)) t)) :=
  fun k rem snap s t kk hkind hrem hq hInv hRch =>
    (auShcr_pre_all h hnQ hnQ_n (Nat.le_max_left _ _) k rem snap s t kk hkind hrem hq hInv hRch
      (snap_touched_lt_max _ snap)).1

set_option linter.style.haveILetI false in
/-- **Closed `tPre` closer** of `AuShcrTouchedQ` for `canonAuShcrR2`. -/
theorem auShcr_tPre (h : AuShcrWidthHyps S b w n) {nQ : ℕ} (hnQ : nQ ≤ 2 ^ 20)
    (hnQ_n : nQ ≤ n) :
    let hw0 := auShcr_hw0 h.hw64
    letI := (kiPrWS w hw0).domCodec
    letI := (kiPrWS w hw0).pairCodec
    let T2 := auShcrArm2T S b h.hw64 n
    ∀ k rem snap s (t : AuthQuery S) (kk : Fin 2),
      (shcrWire (authGame S)).game.kind t = kk.val →
      0 < rem kk → ((shcrWire (authGame S)).game.encQ t).length ≤ nQ →
      auShcrInv₁ S b (auShcr_hw0 h.hw64) n (k + 1) rem snap s →
      auShcrReach₁ S b (auShcr_hw0 h.hw64) n nQ (k + 1) rem s →
      (∀ a ∈ snap.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)) →
      ∀ {out : List Bool} {c : RAMCfg numRegs},
        some (out, c) ∈ supportWhere (wireAnsPred (auShcrAns w hw0))
          (ramRunPhase (spec := wireSpec (kiPrJ w hw0)) w RAMMacros.none T2.handlePreP
            (stepFuel w T2.tPre T2.tPreK (shcrWire (authGame S)).game t)
            snap ((shcrWire (authGame S)).game.encQ t)) →
        (∀ a ∈ c.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)) ∧
          PreOut (S₀ := pqAtomicSig) (rIn := .prod (PB 1568) (PB 3168)) (ch := PB 1568)
            (rIn2 := .prod (PB 32) (PB 1568)) (out := PB 1568) (shcrWire (authGame S)) t out :=
  fun k rem snap s t kk hkind hrem hq hInv hRch htch0 =>
    (auShcr_pre_all h hnQ hnQ_n le_rfl k rem snap s t kk hkind hrem hq hInv hRch htch0).2

end PreCloser

/-! ## 4. Stage-2 `handlePost` Closers (`auShcr_post`, `auShcr_tPost`) -/

section PostCloser

attribute [local irreducible] canonAuShcrR2 in
private theorem auShcr_arm2T_post_at (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w)
    (n tD tS : ℕ) :
    let hw0 := auShcr_hw0 hw
    let F := canonAuthHeadlineFuels S b n
    let Rd := canonAuShcrR2 S b w hw0
    let EC := pqECNatAuthPrimG w hw0 authAnsCap
    let pc := natHandlePC hw0 (shcrFB w n) (compReq (pqAuthEMF w) EC Rd.handlePost) F.shcrXO
      (compLen (pqAuthEMF w) EC Rd.handlePost) tD tS
      authQLay (layW_authQ hw) (authRSer w []) 3
    (auShcrArm2T S b hw n).handlePostP = compilePhase w (pqAuthEMF w) EC pc Rd.handlePost := by
  dsimp only [auShcrArm2T]
  rw [canonAuShcrNatRC2_eq_ec S b hw n (canonAuthHeadlineFuels S b n)]
  rfl

private theorem auShcr_post_fit (h : AuShcrWidthHyps S b w n) {nQ : ℕ} (hnQ : nQ ≤ 2 ^ 20)
    (hnQ_n : nQ ≤ n) {x₂ : Bytes × Bytes} {k : ℕ} {rem : Fin 2 → ℕ}
    {s : (canonAuShcrR2 S b w (auShcr_hw0 h.hw64)).σ.denote} {t : AuthQuery S} {kk : Fin 2}
    (hkind : (shcrWire (authGame S)).game.kind t = kk.val)
    (hq : ((shcrWire (authGame S)).game.encQ t).length ≤ nQ)
    (hRch : auShcrReach₂ S b (auShcr_hw0 h.hw64) n nQ x₂ (k + 1) rem s) :
    ∃ tD tS tB : ℕ,
      67 * n + w + 25020 ≤ tD ∧
      tS ≤ pqCanonTSMax (authNIO n) ∧
      (∀ v ∈ gsupp (kiPrJ w (auShcr_hw0 h.hw64)) (auShcrAns w (auShcr_hw0 h.hw64))
          (wireEval (canonAuShcrR2 S b w (auShcr_hw0 h.hw64)).handlePost
            (.cons s (.cons ((authCodec S).qenc t) .nil))),
        5 + (authRSer w []).time v.1 + 5 ≤ tS) ∧
      35 * costAtS (canonAuShcrR2 S b w (auShcr_hw0 h.hw64)).handlePost
          (.cons s (.cons ((authCodec S).qenc t) .nil)) +
        exactX (I := kiPrJ w (auShcr_hw0 h.hw64)) (auShcrAns w (auShcr_hw0 h.hw64)) (pqAuthEMF w)
          (pqECNatAuthPrimG w (auShcr_hw0 h.hw64) authAnsCap)
          (canonAuShcrR2 S b w (auShcr_hw0 h.hw64)).handlePost
          (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤ tB ∧
      tD + tB ≤ auShcrDelta S b n kk ∧
      (tD + 5) + tB + (7 + (2 + 2 * tS)) + 1 ≤
        stepFuel w (auShcrArm2T S b h.hw64 n).tPost (auShcrArm2T S b h.hw64 n).tPostK
          (shcrWire (authGame S)).game t := by
  have hnQm : nQ ≤ min n (2 ^ 20) := le_min hnQ_n hnQ
  have htD_le : 67 * n + w + 25020 ≤ (canonAuthHeadlineFuels S b n).shcrTDO := by
    have := h.hw192; dsimp only [canonAuthHeadlineFuels, canonAuthNatFuels]; omega
  rcases fin2_cases kk with rfl | rfl
  · have hk : authQueryKind t = 0 := Fin.ext hkind
    refine ⟨(canonAuthHeadlineFuels S b n).shcrTDO, (canonAuthHeadlineFuels S b n).shcrTSO,
      auShcrKind0TB S b n (canonAuShcrR2 S b w (auShcr_hw0 h.hw64)).handlePost.cost, htD_le,
      by have := authNIO_ge_n n; dsimp only [canonAuthHeadlineFuels, canonAuthNatFuels, pqCanonTSMax]; omega,
      fun _ hv => (auShcr_resp_tS_post S b (auShcr_hw0 h.hw64) hRch.2.2.2.1 hRch.2.2.2.2 hv).2.2,
      (canonAuShcrR2_kind0_exactX_tB_le S b h.hw64 h.hw192 h.hS hnQm s t hk hq hRch.2.2.2.2).2,
      (auShcrKind0TB_add_tD_le_delta0 S b n _).2,
      (auShcr_stepFuel_kind0_ge S b h.hw64 n t hkind).2⟩
  · have hk : authQueryKind t = 1 := Fin.ext hkind
    have htS : 2 * auShcrKind1TS ≤ 369977 := by unfold auShcrKind1TS; omega
    have hDS := canonAuShcrR2_handlePost_kind1_dsResp_of_reach₂ S b (auShcr_hw0 h.hw64) x₂ rem
      (auShcrAns w (auShcr_hw0 h.hw64)) s hRch t hk
    have hX1 := (exactX_le_bitsDynX_ec h.hw64 (auAuthPrimCapG authAnsCap) _
      (auShcr_bitsEC h.hw64).samp_le (auShcr_bitsEC h.hw64).query_le _
      (redOps2_of_redOps2B (O := pqAtomicOps) pqAuthMFOpB
        (canonAuShcrR2 S b w (shcr_hw0 h.hw64))
        (canonAuShcrR2_pqAuthMFOpB S b (shcr_hw0 h.hw64))).handlePost _).trans
      (dynX_shcrKindHandlePostC_offline_le (shcr_hw0 h.hw64) (auAuthPrimCapG authAnsCap) S _ s t hk
        (authQParamShort_of_encQ h.hS t nQ hq))
    refine ⟨(canonAuthHeadlineFuels S b n).shcrTDO, auShcrKind1TS,
      auShcrKind1TB S b n (canonAuShcrR2 S b w (auShcr_hw0 h.hw64)).handlePost.cost auShcrKind1TS,
      htD_le, by unfold auShcrKind1TS pqCanonTSMax; omega,
      fun v hv => (hDS v hv).2,
      (Nat.add_le_add_left hX1 _).trans (canonAuShcrR2_kind1_tB_le S b h.hw64 hnQm htS s t hk).2,
      (auShcrKind1TB_add_tD_le_delta1 S b n _ _).2,
      (auShcr_stepFuel_kind1_ge S b h.hw64 n auShcrKind1TS htS t hkind).2⟩

set_option linter.style.haveILetI false in
private theorem auShcr_post_gen (h : AuShcrWidthHyps S b w n) {nQ B : ℕ}
    (hnQ : nQ ≤ 2 ^ 20) (hnQ_n : nQ ≤ n)
    (hB : canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n) ≤ B)
    {β : Type} (x₂ : Bytes × Bytes) (k : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs)
    (s : (canonAuShcrR2 S b w (auShcr_hw0 h.hw64)).σ.denote) (t : AuthQuery S) (kk : Fin 2)
    (rd : (authCodec S).R.denote → β) (dec : List Bool → β)
    (hOut : ∀ r, NoDhSecretsAuth r → dec ((authRSer w []).bits r) = rd r)
    (hkind : (shcrWire (authGame S)).game.kind t = kk.val) (hrem : 0 < rem kk)
    (hq : ((shcrWire (authGame S)).game.encQ t).length ≤ nQ)
    (hInv : auShcrInv₂ S b (auShcr_hw0 h.hw64) n x₂ (k + 1) rem snap s)
    (hRch : auShcrReach₂ S b (auShcr_hw0 h.hw64) n nQ x₂ (k + 1) rem s)
    (htch0 : ∀ a ∈ snap.touched, a < B) :
    let hw0 := auShcr_hw0 h.hw64
    letI := (kiPrWS w hw0).domCodec
    letI := (kiPrWS w hw0).pairCodec
    let T := auShcrArm2T S b h.hw64 n
    PhaseOKG w RAMMacros.none sEnc (auShcrAns w hw0)
      T.handlePostP (stepFuel w T.tPost T.tPostK (shcrWire (authGame S)).game t) snap
      ((shcrWire (authGame S)).game.encQ t)
      (canonAuShcrR2 S b w hw0).handlePost
      (.cons s (.cons ((authCodec S).qenc t) .nil)) id
      (fun (p : List Bool × RAMSnapshot numRegs)
          (q : (authCodec S).R.denote × (canonAuShcrR2 S b w hw0).σ.denote) =>
        dec p.1 = rd q.1 ∧
          auShcrInv₂ S b hw0 n x₂ k (Function.update rem kk (rem kk - 1)) p.2 q.2) ∧
    (∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred (auShcrAns w hw0))
        (ramRunPhase (spec := wireSpec (kiPrJ w hw0)) w RAMMacros.none T.handlePostP
          (stepFuel w T.tPost T.tPostK (shcrWire (authGame S)).game t) snap
          ((shcrWire (authGame S)).game.encQ t)) →
      ∀ a ∈ c_end.touched, a < B) := by
  let hw0 := auShcr_hw0 h.hw64
  letI := (kiPrWS w hw0).domCodec
  letI := (kiPrWS w hw0).pairCodec
  obtain ⟨tD, tS, tB, htD, htS_le, hRespT, htB, hΔ, hfuel⟩ :=
    auShcr_post_fit h hnQ hnQ_n hkind hq hRch
  have hT := auShcr_arm2T_post_at S b h.hw64 n tD tS
  dsimp only at hT ⊢; rw [hT]
  obtain ⟨hx₂, hr0, hr1, hNInv⟩ := hInv
  obtain ⟨_, _, _, hsFits, _⟩ := hRch
  obtain ⟨hr0', hr1', -, -⟩ := rem_upd_split b rem kk hrem hr0 hr1
  have hg := (auShcr_redGenOK2HT S b h.hw64 h.hw192).handlePostAt
    (auShcr_compXB_phase hw0 (canonAuShcrR2 S b w hw0).handlePost)
  have hqn : ((authGame S).encQ t).length ≤ n := hq.trans hnQ_n
  have hfits := canonAuShcr_fitsPost h.hw64 h.hw192 h.hS h.hwOK
    (Nat.succ_le_succ (Nat.sub_le _ _)) ((Nat.sub_le _ _).trans (authKindCounts_one_le b))
    s t hsFits hqn
  have hin := auShcr_inOK_of_le h ((authGame S).encQ t)
    ((hqn.trans (authNIO_ge_n n)).trans (Nat.le_succ _))
  let Pser : (authCodec S).R.denote → Prop :=
    fun r => NoDhSecretsAuth r ∧ 5 + (authRSer w []).time r + 5 ≤ tS
  have hboth := natStep_phaseOKG_and_touched_at (I := kiPrJ w hw0) (B := B)
    hw0 RAMMacros.none sEnc (auShcrAns w hw0) (pqAuthEMF w)
    (pqECNatAuthPrimG w hw0 authAnsCap) (shcrFB w n) (shcrHB w n) 3
    (compReq (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
      (canonAuShcrR2 S b w hw0).handlePost)
    (auShcrHp₂ S b hw0 n (authKindCounts b 0 - rem 0) (authKindCounts b 1 - rem 1))
    (auShcrHp₂ S b hw0 n (authKindCounts b 0 - Function.update rem kk (rem kk - 1) 0)
      (authKindCounts b 1 - Function.update rem kk (rem kk - 1) 1))
    (auShcrHm S b n) (canonAuthHeadlineFuels S b n).shcrXO tB tD tS _
    ((pqCanonHm_add_ts_le S b htS_le).trans hB)
    authQLay (layW_authQ h.hw64) authQLay_noList (authRSer w []) (authRSer_t w [])
    (canonAuShcrR2 S b w hw0).handlePost hg le_rfl rd dec Pser
    (fun v hv => ⟨canonAuShcr_noDhSecrets_handlePost S b hw0 _ s _ v hv, hRespT v hv⟩)
    (pqCanonHm_natWidthAt_of_ramWidthOK hw0 htS_le h.hwOK)
    (shcr_layoutOK_post S b h.hw64 n) (auShcrHp₂_step S b hw0 n rem kk hrem hr0 hr1 _ hΔ)
    (auShcrHp₂_le_hm S b (n := n) hw0 h.q192 (Nat.sub_le _ _) (Nat.sub_le _ _))
    (fun _ hr => hr.2) (fun r hr => hOut r hr.1)
    snap htch0 hNInv ((authGame S).encQ t) hin (authQ_layEnc S t) (authQ_layOK S t)
    (authQ_valFitsW_of_fits h.hS h.hw64 t hin.1)
    ((authQ_ndesSlopeTD_le (w := w) t hqn).trans htD) htB hfuel hfits
  exact ⟨phaseOKG_rel_mono (fun _ _ hrel => ⟨hrel.1, hx₂, hr0', hr1', hrel.2⟩) hboth.1,
    hboth.2⟩

set_option linter.style.haveILetI false in
/-- **Unconditional `AuShcrStrongPhasesQ.post` closer** for `Auth.shcr`. -/
theorem auShcr_post (h : AuShcrWidthHyps S b w n) {nQ : ℕ} (hnQ : nQ ≤ 2 ^ 20)
    (hnQ_n : nQ ≤ n) :
    letI := (kiPrWS w (auShcr_hw0 h.hw64)).domCodec
    letI := (kiPrWS w (auShcr_hw0 h.hw64)).pairCodec
    let T := auShcrArm2T S b h.hw64 n
    ∀ x₂ k rem snap s (t : AuthQuery S) (kk : Fin 2),
      (shcrWire (authGame S)).game.kind t = kk.val → 0 < rem kk →
      ((shcrWire (authGame S)).game.encQ t).length ≤ nQ →
      auShcrInv₂ S b (auShcr_hw0 h.hw64) n x₂ (k + 1) rem snap s →
      auShcrReach₂ S b (auShcr_hw0 h.hw64) n nQ x₂ (k + 1) rem s →
      PhaseOKG w RAMMacros.none sEnc (auShcrAns w (auShcr_hw0 h.hw64))
        T.handlePostP (stepFuel w T.tPost T.tPostK (shcrWire (authGame S)).game t) snap
        ((shcrWire (authGame S)).game.encQ t)
        (canonAuShcrR2 S b w (auShcr_hw0 h.hw64)).handlePost
        (.cons s (.cons ((authCodec S).qenc t) .nil)) id
        (fun (p : List Bool × RAMSnapshot numRegs)
            (q : (authCodec S).R.denote × (canonAuShcrR2 S b w (auShcr_hw0 h.hw64)).σ.denote) =>
          (shcrWire (authGame S)).game.decR t p.1 = (authCodec S).rdec t q.1 ∧
            auShcrInv₂ S b (auShcr_hw0 h.hw64) n x₂ k
              (Function.update rem kk (rem kk - 1)) p.2 q.2) :=
  fun x₂ k rem snap s t kk hkind hrem hq hInv hRch =>
    (auShcr_post_gen h hnQ hnQ_n (Nat.le_max_left _ _) x₂ k rem snap s t kk
      ((authCodec S).rdec t) ((shcrWire (authGame S)).game.decR t)
      (fun r hr => by rw [authRSer_bits w [] t hr]; exact authGame_decR_encode S t _)
      hkind hrem hq hInv hRch (snap_touched_lt_max _ snap)).1

set_option linter.style.haveILetI false in
/-- **Unconditional `AuShcrTouchedQ.tPost` closer** for `Auth.shcr`. -/
theorem auShcr_tPost (h : AuShcrWidthHyps S b w n) {nQ : ℕ} (hnQ : nQ ≤ 2 ^ 20)
    (hnQ_n : nQ ≤ n) :
    let hw0 := auShcr_hw0 h.hw64
    letI := (kiPrWS w hw0).domCodec
    letI := (kiPrWS w hw0).pairCodec
    let T2 := auShcrArm2T S b h.hw64 n
    ∀ x₂ k rem snap s (t : AuthQuery S) (kk : Fin 2),
      (shcrWire (authGame S)).game.kind t = kk.val →
      0 < rem kk → ((shcrWire (authGame S)).game.encQ t).length ≤ nQ →
      auShcrInv₂ S b hw0 n x₂ (k + 1) rem snap s →
      auShcrReach₂ S b hw0 n nQ x₂ (k + 1) rem s →
      (∀ a ∈ snap.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)) →
      ((shcrWire (authGame S)).cIn₂.encode x₂).length ≤ authNIO n →
      ∀ {out : List Bool} {c : RAMCfg numRegs},
        some (out, c) ∈ supportWhere (wireAnsPred (auShcrAns w hw0))
          (ramRunPhase (spec := wireSpec (kiPrJ w hw0)) w RAMMacros.none T2.handlePostP
            (stepFuel w T2.tPost T2.tPostK (shcrWire (authGame S)).game t)
            snap ((shcrWire (authGame S)).game.encQ t)) →
        (∀ a ∈ c.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)) ∧
          out = BitCodec.encode ((shcrWire (authGame S)).game.decR t out) := by
  let hw0 := auShcr_hw0 h.hw64
  letI := (kiPrWS w hw0).domCodec
  letI := (kiPrWS w hw0).pairCodec
  dsimp only
  intro x₂ k rem snap s t kk hkind hrem hq hInv hRch htch0 _hx₂ out c ho
  have hBoth := auShcr_post_gen h hnQ hnQ_n le_rfl x₂ k rem snap s t kk
    (fun r => BitCodec.encode ((authCodec S).rdec t r)) id
    (fun r hr => authRSer_bits w [] t hr) hkind hrem hq hInv hRch htch0
  dsimp only at hBoth ho
  refine ⟨hBoth.2 ho, ?_⟩
  obtain ⟨out', c', hsome, -, val, -, -, hrel⟩ :=
    phaseOKG_where_halts w RAMMacros.none sEnc (auShcrAns w hw0)
      (auShcrArm2T S b h.hw64 n).handlePostP
      (stepFuel w (auShcrArm2T S b h.hw64 n).tPost (auShcrArm2T S b h.hw64 n).tPostK
        (shcrWire (authGame S)).game t)
      snap ((shcrWire (authGame S)).game.encQ t)
      (canonAuShcrR2 S b w hw0).handlePost (.cons s (.cons ((authCodec S).qenc t) .nil)) id _
      hBoth.1 (wireAnsPred (auShcrAns w hw0)) (fun _ _ _ hy => hy) _ ho
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsome)
  have hout : out = BitCodec.encode ((authCodec S).rdec t val.1) := hrel.1
  rw [hout]
  exact congrArg BitCodec.encode (authGame_decR_encode S t ((authCodec S).rdec t val.1)).symm

end PostCloser

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrStrongPrePost
