/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.LibsignalCli.CliBudgets
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueChain1 -- proof-setup: allow-public-import relocTransducer1BitsCoinTight appears in public SessMixDriver signatures
public import Computational.Proofs.WordRAM.Session.BankedSessionSpecs -- proof-setup: allow-public-import SessionRedsPhaseSpecs, SessAdv1Spec, SessAdv2Spec, SessCoin1Spec, SessCoin2Spec, sessQueryMax*, sessPhaseTime* appear in public signatures
public import Computational.Proofs.WordRAM.Session.DynSessionSlices -- proof-setup: allow-public-import dynSessionMapsAt, SessMixMapsPurePreds, FsSlotAuthMixInPreds, FsPrivMixInPreds appear in public signatures
public import Computational.Proofs.WordRAM.Session.PrependIdsSlotCompile -- proof-setup: allow-public-import prependIdsSlotParams, prependIdsSlotTransducer appear in public SessMixDriver signatures
public import Computational.Proofs.WordRAM.Session.TightAdviceBudget -- proof-setup: allow-public-import red1Bits appears in public SessMixDriver signatures
public import Computational.Proofs.WordRAM.Session.TightAdviceChainPolicy -- proof-setup: allow-public-import StageRelocPolicy, SessRelocBudget, SessRedsRelocCapsAt, Red1CoinCap, Red1RelocCap, Red2RelocCap, Red2CoinCap appear in public signatures
public import Computational.Proofs.WordRAM.Session.TightAdviceCoinTight -- proof-setup: allow-public-import withZeroHop2Prg appears in public SessMixDriver signatures
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful

/-!
# Shared Banked Session Chain Arithmetic, Time Bounds & `35`-Leaf Closer (`AutoSessBankedChain`)

**Not trusted.** Shard-internal reusable engine shared by `BankedSessionChain` (L2 / `#61` +
general `#67` `SessionChainEnv`) and `PrefixChainEnvGuard` (L3 / `#67` fixed-`HybS0` hybrid chain):

1. **Pure Arithmetic, Budget & Combinator Time Bounds (`§1`)**:
   * `sessionCostSum_ge_quad_and_lin`, `sessionTimeH_ge_parts`, `sessionLayerBudgets_le`,
     `sessionGameCaps_gen`, `stage_timeBank_and_wTime_gen`, `refuseStep_time_le_gen`,
     `chainTime_add_step`.
   * Unified pure-arithmetic combinator time-bound theorems: `chainStep1_timeStep_le`,
     `chainStep2_timeStep_le`, `chainCloseAdv_time_le`, `chainCloseCoin1_time_le`,
     `chainCloseCoin2_time_le`.
   * `ShortAnsNonemptyAt` and sigma-append helpers for `CkaG`, `PrngG`, `SaltPrfG`, `WireG`,
     `PtPrfG`.
2. **Parametric `SessMixDriver` & Unified `35`-Leaf `sessMixMapsPurePreds_gen` (`§2`)**:
   * Single implementation of all specialized hop/closer wrappers (`step1IdsUnit_gen`,
     `step2IdsUnit_gen`, `step1IdsSeed_gen`, `closeCoin1IdsRc_gen`, `closeCoin1IdsSeedRc_gen`,
     `closeCoin2IdsRc_gen`, `close{Cka,Prng,SaltPrf,Wire,PtPrf}Node_gen`), the shared depth-`4..8`
     FS-AEAD ladder (`fsSlotLadder_gen`, `chainFsSlotAuth_gen`, `chainFsPriv_gen`), and the full
     `35`-leaf `sessMixMapsPurePreds_gen` assembler.
-/

public section

set_option autoImplicit false

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open PRGScheme (PRGAdversary)
open CryptoGames.FSAEAD.Thm5 (isLookaheadHop slotToHybridHopIndex)
open CryptoGames.LibsignalSession (IdentityKey maxForwardJumps)
open CryptoGames.Ratchet.LibsignalInst (prependIdsSlot)
open CryptoVerification.E2E (SessAdv fsRatchetCostBudgetN
  prefixAdvAvg prefixPrfAvg prefixPrgAvg ratchetCostBudgetN ratchetFsAdapterBudgetN
  spkHopBudgetN spkLeakRedUBudgetN spkSwapHybridCount)
open CryptoVerification.E2E.Abstract (MultiSlotWireGA ckaAnsBudget fsQA fsRatchetCostBudgetA
  multiSlotWireAnsBudget prngAnsBudget ptPrfAnsBudget ratchetCostBudgetA ratchetFsAdapterBudgetA
  saltPrfAnsBudget sessionCostSum sessionIOBound sessionPrimCap sessionStepTimeMax sessionTimeH
  spkHopBudgetA spkLeakRedUBudgetA wireAnsBudget)
open CryptoVerification.E2E.RAM (CkaG Fig8DFG Fig8G FsG FsPubG PrefixCtx PrngG PtPrfG SaltPrfG
  SessG SessPrimArgs SessionRAMReds SlotG WireG fsQ gameOf runAdv runAdv2 runCoin runCoin2)
open CryptoVerification.E2E.RefuseB0 (refuseCorrB0)
open CryptoVerification.LibsignalSession (FsAdv)
open MainSecurity (BitCodec Fits LawfulBitCodec OracleRAMTransducer OracleRangeCodec RAMWidthOK
  RAMWordWindow TwoStageRAMTransducer eqOnAnsAt linkOverhead unpackWords wordsFor)
open MainSecurity.RAMBound (ramQueryIOK ramTime ramTime0 ramTimeK)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_unit_length)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (cka_shortAnsAt_all prng_shortAnsAt_all
  ptPrf_shortAnsAt_all saltPrf_shortAnsAt_all)
open Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink (SessMixMapsPurePreds)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_ckaG_domain
  lawful_fig8DFG_domain lawful_fig8G_domain lawful_fsG_domain lawful_fsPubG_domain
  lawful_prngG_domain lawful_ptPrfG_domain lawful_saltPrfG_domain lawful_slotG_domain)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom bankSz ctxSlotAddr immCapC)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (CoinPhaseQSpec coinPhaseCost
  sigma_singleOracle_append sigma_sum_append topChalStepCost topSlot28)
open Computational.Proofs.WordRAM.Link.BankedChainStages (PhaseQSpec StageInSmall stageGameQueryGlue
  stageInCodeLen stagePhaseCost stagePrimQueryGlue)
open Computational.Proofs.WordRAM.Link.BankedChainStep (PassAInMode StageInFits StageInMode
  passAInStepBound stageInBits stageInStepBound upGQSlot)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt packBits_nil)
open Computational.Proofs.WordRAM.Session.AbstractBoundCollapse (FsPrivMixInPreds
  FsSlotAuthMixInPreds SessLeafPreds)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecs (FalseAnsGame SessAdv1Spec SessAdv2Spec
  SessCoin1Spec SessCoin2Spec SessionRedsPhaseSpecs encode_prefixCtx_eq encode_prefixCtx_length
  sessFig8AnsCap sessFig8AnsCap_le_max sessFig8AnsCap_pos sessFig8AnsMax sessFig8DFAnsCap
  sessFig8DFAnsCap_le_max sessFig8DFAnsCap_pos sessFig8DFQPred sessFig8QPred sessFsAnsCap
  sessFsAnsCap_le_max sessFsAnsCap_pos sessFsAnsMax sessFsQPred sessPhaseTimeK
  sessPhaseTimeMulti sessPhaseTimePrg2 sessPhaseTimePub sessPhaseTimeSlot sessPhaseTimeStd
  sessPubAnsCap sessPubAnsCap_le_max sessPubAnsCap_pos sessPubAnsMax sessPubQPred sessQueryMaxCka
  sessQueryMaxF8 sessQueryMaxFs sessQueryMaxPrng sessQueryMaxPtPrf sessQueryMaxPub
  sessQueryMaxSaltPrf sessQueryMaxSlot sessQueryMaxWire sessRefuseCtCap sessSlotAnsCap
  sessSlotAnsCap_le_max sessSlotAnsCap_pos sessSlotAnsMax sessSlotQPred sessionDynIn_len_bv256
  sessionDynIn_len_rc sessionDynIn_len_s_rc sessionDynIn_len_unit sessionStageIn_fits_and_small
  slotToHybridHopIndex_lt_fsHopBound unpackWords_ctx512_of_ctx768)
open Computational.Proofs.WordRAM.Session.DynIdBase (defaultIdKey)
open Computational.Proofs.WordRAM.Session.DynSessionBounded (dynSessionMapsAt)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.PrependIdsSlotCompile (lawful_multiSlotWireGA_domain
  multiSlotWireAnsBudget_le_maxWire prependIdsSlotParams prependIdsSlotTransducer
  prependIdsSlotTransducerOf_bits_lt prependIdsSlotTransducer_len_eq
  shortAnsNonemptyAt_multiSlotWireGA sigmaAppend_multiSlotWireGA)
open Computational.Proofs.WordRAM.Session.RefuseCorrB0Compile (RefuseParams SessHonestAns)
open Computational.Proofs.WordRAM.Session.TightAdviceBudget (red1Bits red1Len)
open Computational.Proofs.WordRAM.Session.TightAdviceChainPolicy (Red1CoinCap Red1RelocCap
  Red2CoinCap Red2RelocCap SessRelocBudget SessRedsRelocCapsAt StageRelocPolicy)
open Computational.Proofs.WordRAM.Session.TightAdviceCoinTight (withZeroHop2Prg)

namespace Computational.Proofs.WordRAM.Session.AutoSessBankedChain

/-! ## §1. Pure Arithmetic, Budget & Combinator Time Bounds -/

section SharedArithAndHelpers

theorem shortAnsNonemptyAt_of_falseAnsGame {ι : Type} (G : OracleSpec ι)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)] [OracleRangeCodec G]
    [FalseAnsGame G] {ansG : G.Domain → ℕ} (hPos : ∀ gq, 1 ≤ ansG gq) :
    ShortAnsNonemptyAt G ansG := fun gq =>
  ⟨(gameOf G).decR gq [false], by
    change (BitCodec.encode (⟨gq, (gameOf G).decR gq [false]⟩ : Σ q : G.Domain, G.Range q)).length ≤
      (BitCodec.encode gq).length + ansG gq
    rw [FalseAnsGame.sigma_false (G := G) gq, List.length_append]
    have := hPos gq
    simp only [List.length_singleton]
    omega⟩

theorem shortAnsNonemptyAt_ckaG {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) :
    ShortAnsNonemptyAt (CkaG Pt) ckaAnsBudget := fun q =>
  ⟨default, cka_shortAnsAt_all hPt q default⟩

theorem shortAnsNonemptyAt_prngG {Pt : Type} [BitCodec Pt] [Inhabited Pt] :
    ShortAnsNonemptyAt (PrngG Pt) prngAnsBudget := fun q =>
  ⟨default, prng_shortAnsAt_all q default⟩

theorem shortAnsNonemptyAt_saltPrfG :
    ShortAnsNonemptyAt SaltPrfG saltPrfAnsBudget := fun q =>
  ⟨default, saltPrf_shortAnsAt_all q default⟩

theorem shortAnsNonemptyAt_ptPrfG {Pt : Type} [BitCodec Pt] :
    ShortAnsNonemptyAt (PtPrfG Pt) ptPrfAnsBudget := fun q =>
  ⟨default, ptPrf_shortAnsAt_all q default⟩

theorem sigmaAppend_ckaG {Pt : Type} [BitCodec Pt] :
    ∀ (wq : (CkaG Pt).Domain) (a : (CkaG Pt).Range wq),
      ∃ bs, BitCodec.encode (⟨wq, a⟩ : Σ q', (CkaG Pt).Range q') = BitCodec.encode wq ++ bs :=
  sigma_sum_append
    (sigma_sum_append
      (sigma_sum_append
        (sigma_sum_append sigma_singleOracle_append sigma_singleOracle_append)
        sigma_singleOracle_append)
      sigma_singleOracle_append)
    sigma_singleOracle_append

theorem sigmaAppend_prngG {Pt : Type} [BitCodec Pt] :
    ∀ (wq : (PrngG Pt).Domain) (a : (PrngG Pt).Range wq),
      ∃ bs, BitCodec.encode (⟨wq, a⟩ : Σ q', (PrngG Pt).Range q') = BitCodec.encode wq ++ bs :=
  sigma_sum_append
    (sigma_sum_append
      (sigma_sum_append sigma_singleOracle_append sigma_singleOracle_append)
      sigma_singleOracle_append)
    sigma_singleOracle_append

theorem sigmaAppend_saltPrfG :
    ∀ (wq : SaltPrfG.Domain) (a : SaltPrfG.Range wq),
      ∃ bs, BitCodec.encode (⟨wq, a⟩ : Σ q', SaltPrfG.Range q') = BitCodec.encode wq ++ bs :=
  sigma_singleOracle_append

theorem sigmaAppend_wireG (ℓ : ℕ) :
    ∀ (wq : (WireG ℓ).Domain) (a : (WireG ℓ).Range wq),
      ∃ bs, BitCodec.encode (⟨wq, a⟩ : Σ q', (WireG ℓ).Range q') = BitCodec.encode wq ++ bs :=
  sigma_sum_append sigma_singleOracle_append sigma_singleOracle_append

theorem sigmaAppend_ptPrfG {Pt : Type} [BitCodec Pt] :
    ∀ (wq : (PtPrfG Pt).Domain) (a : (PtPrfG Pt).Range wq),
      ∃ bs, BitCodec.encode (⟨wq, a⟩ : Σ q', (PtPrfG Pt).Range q') = BitCodec.encode wq ++ bs :=
  sigma_singleOracle_append

theorem twelve_mul_wordsFor_le {w L : ℕ} (hw : 64 ≤ w) :
    12 * wordsFor w L ≤ L + 12 := by
  unfold wordsFor
  simp only [show ¬ w = 0 by omega, ↓reduceIte]
  generalize hk : (L + w - 1) / w = k
  have h1 : k * w ≤ L + w - 1 := hk ▸ Nat.div_mul_le_self (L + w - 1) w
  rcases k with _ | _ | k'
  · omega
  · omega
  · rw [Nat.succ_mul (k' + 1) w] at h1
    have h2 : (k' + 1) * 64 ≤ (k' + 1) * w := Nat.mul_le_mul_left (k' + 1) hw
    omega

theorem sessionCostSum_ge_quad_and_lin (ℓ qep q : ℕ) :
    102405120 * (q + 3) ^ 2 + 323989504 * (q + 3) ≤ sessionCostSum ℓ qep q := by
  have hMFJ : 25001 ≤ maxForwardJumps + (Nat.log 2 (qep + 1) + 1) := by
    unfold maxForwardJumps; omega
  have hRat : 102404096 * (q + 3) ^ 2 ≤ ratchetCostBudgetA (q + 2) (qep + 1) := by
    unfold ratchetCostBudgetA
    calc 102404096 * (q + 3) ^ 2
        = 2 ^ 12 * (q + 2 + 1) ^ 2 * 25001 := by ring
      _ ≤ 2 ^ 12 * (q + 2 + 1) ^ 2 * (maxForwardJumps + (Nat.log 2 (qep + 1) + 1)) :=
          Nat.mul_le_mul_left _ hMFJ
  have hAdp : 1024 * (q + 3) ^ 2 + 16777216 * (q + 3) ≤
      ratchetFsAdapterBudgetA (q + 2) (qep + 1) := by
    unfold ratchetFsAdapterBudgetA
    calc 1024 * (q + 3) ^ 2 + 16777216 * (q + 3)
        = 2 ^ 24 * (q + 2 + 1) + 2 ^ 10 * (q + 2 + 1) ^ 2 := by ring
      _ ≤ 2 ^ 24 * (q + 2 + 1) + 2 ^ 10 * (q + 2 + 1) ^ 2 +
            2 ^ 12 * (q + 2 + 1) * (Nat.log 2 (qep + 1) + 1) :=
          Nat.le_add_right _ _
  have hFs : 307212288 * (q + 3) ≤ fsRatchetCostBudgetA (q + 2) (qep + 1) := by
    unfold fsRatchetCostBudgetA
    refine le_min ?_ ?_
    · have h3 : 3 * (q + 3) ≤ (q + 3) ^ 2 := by
        calc 3 * (q + 3) ≤ (q + 3) * (q + 3) := Nat.mul_le_mul_right _ (by omega)
          _ = (q + 3) ^ 2 := (sq (q + 3)).symm
      calc 307212288 * (q + 3)
          = 102404096 * (3 * (q + 3)) := by ring
        _ ≤ 102404096 * (q + 3) ^ 2 := Nat.mul_le_mul_left _ h3
        _ ≤ ratchetCostBudgetA (q + 2) (qep + 1) := hRat
    · have hEq : q + 2 + 1 = q + 3 := by omega
      rw [hEq]
      calc 307212288 * (q + 3)
          ≤ 819232768 * (q + 3) := Nat.mul_le_mul_right _ (by norm_num)
        _ = 2 ^ 15 * (q + 3) * 25001 := by ring
        _ ≤ 2 ^ 15 * (q + 3) * (maxForwardJumps + (Nat.log 2 (qep + 1) + 1)) :=
            Nat.mul_le_mul_left _ hMFJ
        _ ≤ 2 ^ 14 * (q + 3) ^ 2 +
              2 ^ 15 * (q + 3) * (maxForwardJumps + (Nat.log 2 (qep + 1) + 1)) :=
            Nat.le_add_left _ _
  unfold sessionCostSum
  calc 102405120 * (q + 3) ^ 2 + 323989504 * (q + 3)
      = 102404096 * (q + 3) ^ 2 + (1024 * (q + 3) ^ 2 + 16777216 * (q + 3)) +
          307212288 * (q + 3) := by ring
    _ ≤ ratchetCostBudgetA (q + 2) (qep + 1) + ratchetFsAdapterBudgetA (q + 2) (qep + 1) +
          fsRatchetCostBudgetA (q + 2) (qep + 1) :=
        Nat.add_le_add (Nat.add_le_add hRat hAdp) hFs
    _ ≤ ratchetCostBudgetA (q + 2) (qep + 1) + ratchetFsAdapterBudgetA (q + 2) (qep + 1) +
          fsRatchetCostBudgetA (q + 2) (qep + 1) + spkHopBudgetA q qep ℓ +
          spkLeakRedUBudgetA q :=
        le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)

theorem sessionCostSum_ge_quad (ℓ qep q : ℕ) :
    102404096 * (q + 3) ^ 2 ≤ sessionCostSum ℓ qep q :=
  le_trans (Nat.mul_le_mul_right _ (by decide : 102404096 ≤ 102405120))
    (le_trans (Nat.le_add_right _ _) (sessionCostSum_ge_quad_and_lin ℓ qep q))

theorem sessionTimeH_ge_parts (ℓ qep qInst T_base n : ℕ) :
    T_base + 1572864 * sessionCostSum ℓ qep qInst +
      16384 * ((qInst + 3) * (sessionIOBound ℓ qep n + 1)) + 8192 ≤
      sessionTimeH ℓ qep qInst T_base n := by
  unfold sessionTimeH sessionStepTimeMax sessionPrimCap ramTime linkOverhead
    ramTimeK ramQueryIOK ramTime0
  dsimp only
  have h16 : (2 ^ 16 : ℕ) = 65536 := by norm_num
  have h17 : (2 ^ 17 : ℕ) = 131072 := by norm_num
  rw [h16, h17]
  have hEq : qInst + 2 + 1 = qInst + 3 := by omega
  rw [hEq]
  omega

theorem sessionLayerBudgets_le {ℓ qep q qInst : ℕ} (hq : q ≤ qInst) :
    let C_S := sessionCostSum ℓ qep qInst
    let c_rat := ratchetCostBudgetN q (qep + 1)
    let c_adp := ratchetFsAdapterBudgetN (fsQ q) (qep + 1)
    let c_fs  := fsRatchetCostBudgetN (fsQ q) (qep + 1)
    let c_spk := spkHopBudgetN q qep ℓ
    let c_spU := spkLeakRedUBudgetN q
    c_rat ≤ C_S ∧
    c_adp ≤ C_S ∧
    c_fs ≤ C_S ∧
    c_spk ≤ C_S ∧
    c_spU ≤ C_S ∧
    c_spk + c_spU ≤ 3 * C_S ∧
    3 * c_rat + c_adp + c_fs ≤ 3 * C_S ∧
    3 * c_rat + 3 * c_adp + c_fs ≤ 3 * C_S := by
  intro C_S c_rat c_adp c_fs c_spk c_spU
  have hq2 : q + 1 ≤ qInst + 2 + 1 := by omega
  have hfsQ : fsQ q + 1 ≤ qInst + 2 + 1 := by unfold fsQ; omega
  have hLogQ : Nat.log 2 (q + 1) ≤ Nat.log 2 (qInst + 1) := Nat.log_mono_right (by omega)
  have hRat : c_rat ≤ ratchetCostBudgetA (qInst + 2) (qep + 1) := by
    dsimp only [c_rat]; unfold ratchetCostBudgetN ratchetCostBudgetA
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq2 2))
  have hAdp : c_adp ≤ ratchetFsAdapterBudgetA (qInst + 2) (qep + 1) := by
    dsimp only [c_adp]; unfold ratchetFsAdapterBudgetN ratchetFsAdapterBudgetA
    exact Nat.add_le_add
      (Nat.add_le_add (Nat.mul_le_mul_left _ hfsQ)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hfsQ 2)))
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hfsQ))
  have hFs1 : ratchetCostBudgetN (fsQ q) (qep + 1) ≤ ratchetCostBudgetA (qInst + 2) (qep + 1) := by
    unfold ratchetCostBudgetN ratchetCostBudgetA
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hfsQ 2))
  have hFs2 : 2 ^ 14 * (fsQ q + 1) ^ 2 +
        2 ^ 15 * (fsQ q + 1) * (maxForwardJumps + (Nat.log 2 (qep + 1) + 1)) ≤
      2 ^ 14 * (qInst + 2 + 1) ^ 2 +
        2 ^ 15 * (qInst + 2 + 1) * (maxForwardJumps + (Nat.log 2 (qep + 1) + 1)) :=
    Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hfsQ 2))
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hfsQ))
  have hFs : c_fs ≤ fsRatchetCostBudgetA (qInst + 2) (qep + 1) := by
    dsimp only [c_fs]; unfold fsRatchetCostBudgetN fsRatchetCostBudgetA
    exact min_le_min hFs1 hFs2
  have hSpk : c_spk ≤ spkHopBudgetA qInst qep ℓ := by
    dsimp only [c_spk]; unfold spkHopBudgetN spkHopBudgetA
    have hq1 : q + 1 ≤ qInst + 1 := by omega
    exact min_le_min
      (Nat.add_le_add
        (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq1 2))
          (Nat.mul_le_mul_left _ hq1))
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hq1)))
      (Nat.mul_le_mul hq1
        (Nat.add_le_add
          (Nat.add_le_add
            (Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ (Nat.add_le_add_right hLogQ 1)))
            le_rfl)
          le_rfl))
  have hSpU : c_spU ≤ spkLeakRedUBudgetA qInst := by
    dsimp only [c_spU]; unfold spkLeakRedUBudgetN spkLeakRedUBudgetA; omega
  dsimp only [C_S]; unfold sessionCostSum; omega

theorem q_lt_pow64_and_immCapC {q qF : ℕ}
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hqF : qF ≤ 2 * (q + 3)) :
    qF < 2 ^ 64 ∧ qF < immCapC := by
  unfold immCapC; norm_num at hq32 ⊢; omega

theorem le_bufBound_of_le_768 {a ℓ q nIO : ℕ} (ha : a ≤ 768) :
    a ≤ 8 * nIO + 256 * ℓ + 2 ^ 29 * (q + 3) :=
  le_trans ha
    (le_trans (by decide : 768 ≤ 2 ^ 29 * 3)
      (le_trans (Nat.mul_le_mul_left (2 ^ 29) (Nat.le_add_left 3 q)) (Nat.le_add_left _ _)))

theorem wordsFor_512_le_8 {w : ℕ} (hw : 64 ≤ w) : wordsFor w 512 ≤ 8 := by
  unfold wordsFor
  simp only [show ¬ w = 0 by omega, ↓reduceIte]
  exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul (by omega)).2 (by omega))

theorem wireAnsBudget_le_maxWire {ℓ n_red : ℕ} (wq : (WireG ℓ).Domain)
    (hwq : (BitCodec.encode wq).length ≤ sessQueryMaxWire ℓ n_red) :
    wireAnsBudget ℓ wq ≤ sessQueryMaxWire ℓ n_red + 9 * ℓ + 2 ^ 18 := by
  unfold wireAnsBudget; omega

theorem sessionGameCaps_gen {ℓ n qep q n_red : ℕ}
    (hℓ : ℓ < 10 ^ 6) (hnRed : n_red ≤ sessionIOBound ℓ qep n) :
    let nIO := sessionIOBound ℓ qep n
    let B_buf := 8 * nIO + 256 * ℓ + 2 ^ 29 * (q + 3)
    (n_red ≤ B_buf ∧ n_red ≤ 1 * nIO + 2 ^ 28 * (q + 3)) ∧
    (sessQueryMaxF8 ℓ n_red ≤ B_buf ∧
      sessQueryMaxF8 ℓ n_red ≤ 2 * nIO + 2 ^ 28 * (q + 3) ∧
      sessFig8AnsMax ℓ q n_red ≤ 2 * nIO + 2 ^ 28 * (q + 3) ∧
      sessQueryMaxF8 ℓ n_red + sessFig8AnsMax ℓ q n_red ≤ B_buf) ∧
    (sessQueryMaxFs ℓ n_red ≤ B_buf ∧
      sessQueryMaxFs ℓ n_red ≤ 2 * nIO + 2 ^ 28 * (q + 3) ∧
      sessFsAnsMax ℓ q n_red ≤ 2 * nIO + 2 ^ 28 * (q + 3) ∧
      sessQueryMaxFs ℓ n_red + sessFsAnsMax ℓ q n_red ≤ B_buf) ∧
    (sessQueryMaxPub ℓ n_red ≤ B_buf ∧
      sessQueryMaxPub ℓ n_red ≤ 4 * nIO + 2 ^ 28 * (q + 3) ∧
      sessPubAnsMax ℓ q ≤ 0 * nIO + 2 ^ 28 * (q + 3) ∧
      sessQueryMaxPub ℓ n_red + sessPubAnsMax ℓ q ≤ B_buf) ∧
    (sessQueryMaxSlot ℓ n_red ≤ B_buf ∧
      sessQueryMaxSlot ℓ n_red ≤ 4 * nIO + 2 ^ 28 * (q + 3) ∧
      sessSlotAnsMax ℓ ≤ 0 * nIO + 2 ^ 28 * (q + 3) ∧
      sessQueryMaxSlot ℓ n_red + sessSlotAnsMax ℓ ≤ B_buf) ∧
    (sessQueryMaxWire ℓ n_red ≤ 4 * nIO + 2 ^ 28 * (q + 3) ∧
      sessQueryMaxWire ℓ n_red + 9 * ℓ + 2 ^ 18 ≤ 4 * nIO + 2 ^ 28 * (q + 3) ∧
      sessQueryMaxWire ℓ n_red + (sessQueryMaxWire ℓ n_red + 9 * ℓ + 2 ^ 18) ≤ B_buf) ∧
    (4096 ≤ B_buf ∧ 4096 ≤ 0 * nIO + 2 ^ 28 * (q + 3) ∧
      2 ^ 17 ≤ 0 * nIO + 2 ^ 28 * (q + 3) ∧ 4096 + 2 ^ 17 ≤ B_buf) := by
  intro nIO B_buf
  have hℓ1 : ℓ < 1000000 := hℓ
  dsimp only [B_buf, nIO] at hnRed ⊢
  generalize hnIO_eq : sessionIOBound ℓ qep n = nIO0 at hnRed ⊢
  clear hnIO_eq
  have h29 : (2 : ℕ) ^ 29 = 536870912 := by norm_num
  have h28 : (2 : ℕ) ^ 28 = 268435456 := by norm_num
  have h18 : (2 : ℕ) ^ 18 = 262144 := by norm_num
  have h17 : (2 : ℕ) ^ 17 = 131072 := by norm_num
  unfold sessQueryMaxF8 sessFig8AnsMax sessQueryMaxFs sessFsAnsMax
    sessQueryMaxPub sessPubAnsMax sessQueryMaxSlot sessSlotAnsMax sessQueryMaxWire
  have h26 : (2 : ℕ) ^ 26 = 67108864 := by norm_num
  have h25 : (2 : ℕ) ^ 25 = 33554432 := by norm_num
  have h24 : (2 : ℕ) ^ 24 = 16777216 := by norm_num
  have h22 : (2 : ℕ) ^ 22 = 4194304 := by norm_num
  have h16 : (2 : ℕ) ^ 16 = 65536 := by norm_num
  rw [h29, h28, h18, h17]
  simp only [h26, h25, h24, h22, h16, Nat.zero_mul, Nat.zero_add, Nat.one_mul]
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega, by omega, by omega⟩,
    ⟨by omega, by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega, by omega⟩,
    ⟨by omega, by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩,
    ⟨by omega, by omega, by omega, by omega⟩⟩

theorem stage_timeBank_and_wTime_gen {w ℓ qep q qInst n n_red T_base qF c_map tBudget : ℕ}
    (hℓ : ℓ < 10 ^ 6) (hqInst : q ≤ qInst) (hnRed : n_red ≤ sessionIOBound ℓ qep n)
    (hTH_bank : sessionTimeH ℓ qep qInst T_base n < bankSz w)
    (hwTH : w * sessionTimeH ℓ qep qInst T_base n < 2 ^ w)
    (hqF : qF ≤ q + 2) (hcMap : c_map ≤ sessionCostSum ℓ qep qInst)
    (htB : tBudget ≤ 65536 * c_map + 8 * 2 ^ 40 * (q + 3) ^ 2 + 2 ^ 24 * (q + 2) * (ℓ + 1) +
      2048 * (qF + 1) * (n_red + 1) + 2048) :
    tBudget ≤ bankSz w ∧ w * tBudget < 2 ^ w := by
  have hParts := sessionTimeH_ge_parts ℓ qep qInst T_base n
  have hCSLB := sessionCostSum_ge_quad_and_lin ℓ qep qInst
  have hℓ1 : ℓ < 1000000 := hℓ
  generalize hnIO_eq : sessionIOBound ℓ qep n = nIO0 at hnRed hParts
  generalize hTH_eq : sessionTimeH ℓ qep qInst T_base n = T_H0 at hTH_bank hwTH hParts
  generalize hCS_eq : sessionCostSum ℓ qep qInst = C_S at hcMap hParts hCSLB
  clear hnIO_eq hTH_eq hCS_eq
  have hQF_nIO : (qF + 1) * (n_red + 1) ≤ (qInst + 3) * (nIO0 + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hQ2Le : (q + 3) ^ 2 ≤ (qInst + 3) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hEllLe : 2 ^ 24 * (q + 2) * (ℓ + 1) ≤ 16777216000000 * (qInst + 3) := by
    have hE1 : 2 ^ 24 * (ℓ + 1) ≤ 16777216000000 := by
      calc 2 ^ 24 * (ℓ + 1)
          ≤ 2 ^ 24 * 1000000 := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hℓ1)
        _ = 16777216000000 := by norm_num
    calc 2 ^ 24 * (q + 2) * (ℓ + 1)
        = (2 ^ 24 * (ℓ + 1)) * (q + 2) := by ring
      _ ≤ 16777216000000 * (qInst + 3) := Nat.mul_le_mul hE1 (by omega)
  have hQuadEll : 8 * 2 ^ 40 * (q + 3) ^ 2 + 2 ^ 24 * (q + 2) * (ℓ + 1) ≤ 100000 * C_S := by
    have h1 : 8 * 2 ^ 40 * (q + 3) ^ 2 ≤ 100000 * (102405120 * (qInst + 3) ^ 2) := by
      calc 8 * 2 ^ 40 * (q + 3) ^ 2
          ≤ (8 * 2 ^ 40) * (qInst + 3) ^ 2 := Nat.mul_le_mul_left _ hQ2Le
        _ ≤ (100000 * 102405120) * (qInst + 3) ^ 2 := Nat.mul_le_mul_right _ (by norm_num)
        _ = 100000 * (102405120 * (qInst + 3) ^ 2) := by ring
    have h2 : 2 ^ 24 * (q + 2) * (ℓ + 1) ≤ 100000 * (323989504 * (qInst + 3)) :=
      le_trans hEllLe (by
        calc 16777216000000 * (qInst + 3)
            ≤ (100000 * 323989504) * (qInst + 3) := Nat.mul_le_mul_right _ (by norm_num)
          _ = 100000 * (323989504 * (qInst + 3)) := by ring)
    exact le_trans (Nat.add_le_add h1 h2)
      (le_trans (by exact (by ring : _ = _).le) (Nat.mul_le_mul_left 100000 hCSLB))
  have hLeTH : tBudget ≤ T_H0 := by
    have hIO : 2048 * ((qF + 1) * (n_red + 1)) ≤ 16384 * ((qInst + 3) * (nIO0 + 1)) :=
      le_trans (Nat.mul_le_mul_left 2048 hQF_nIO) (Nat.mul_le_mul_right _ (by decide))
    have htB' : tBudget ≤ 65536 * c_map +
        (8 * 2 ^ 40 * (q + 3) ^ 2 + 2 ^ 24 * (q + 2) * (ℓ + 1)) +
        2048 * ((qF + 1) * (n_red + 1)) + 2048 := by
      calc tBudget
          ≤ 65536 * c_map + 8 * 2 ^ 40 * (q + 3) ^ 2 + 2 ^ 24 * (q + 2) * (ℓ + 1) +
              2048 * (qF + 1) * (n_red + 1) + 2048 := htB
        _ = 65536 * c_map + (8 * 2 ^ 40 * (q + 3) ^ 2 + 2 ^ 24 * (q + 2) * (ℓ + 1)) +
              2048 * ((qF + 1) * (n_red + 1)) + 2048 := by ring
    omega
  exact ⟨le_trans hLeTH (Nat.le_of_lt hTH_bank),
    lt_of_le_of_lt (Nat.mul_le_mul_left w hLeTH) hwTH⟩

private theorem refuseStep_perQ_le {w subC nIO0 n_red nAns_sess q ctCap wfCt : ℕ}
    (hw192 : w ≤ 192) (hSubC : subC ≤ 1)
    (hnR : n_red ≤ nIO0) (hnA : nAns_sess ≤ nIO0)
    (hCtCap : ctCap < 268435456) (hWFCt : wfCt ≤ 4194304) :
    n_red + 21 * w +
      (2 * (64 * (n_red + nAns_sess) + 32 * ctCap + q * (64 + 8 * wfCt) + 512) +
        (4 * n_red + 22 * nAns_sess + 46 * w + 2 * (subC + 6) + 200) + 20) + 25 ≤
      283 * (nIO0 + 1) + 68719476736 * (q + 3) := by
  have hqW : q * (64 + 8 * wfCt) ≤ 33554500 * q := by
    calc q * (64 + 8 * wfCt)
        ≤ q * 33554500 := Nat.mul_le_mul_left q (by omega)
      _ = 33554500 * q := Nat.mul_comm _ _
  omega

private theorem refuseStep_outer_le {q nIO0 subT X : ℕ}
    (hPerQ : X ≤ 283 * (nIO0 + 1) + 68719476736 * (q + 3)) :
    2 + 4 + 52 + 0 + 1 + subT + q * X + (52 + 20) + 20 ≤
    subT + 283 * ((q + 3) * (nIO0 + 1)) + 1 * (2 ^ 40 * (q + 3) ^ 2) := by
  have hMul := Nat.mul_le_mul_left q hPerQ
  have hDist : q * (283 * (nIO0 + 1) + 68719476736 * (q + 3)) =
      283 * (q * (nIO0 + 1)) + 68719476736 * (q * (q + 3)) := by ring
  rw [hDist] at hMul
  have hQ1 : 283 * (q * (nIO0 + 1)) ≤ 283 * ((q + 3) * (nIO0 + 1)) :=
    Nat.mul_le_mul_left 283 (Nat.mul_le_mul_right _ (by omega))
  have hq2 : q * (q + 3) ≤ (q + 3) ^ 2 := by
    calc q * (q + 3) ≤ (q + 3) * (q + 3) := Nat.mul_le_mul_right _ (by omega)
      _ = (q + 3) ^ 2 := (sq (q + 3)).symm
  have h9 : 9 ≤ (q + 3) ^ 2 := by
    calc 9 = 3 ^ 2 := by norm_num
      _ ≤ (q + 3) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hQ2 : 68719476736 * (q * (q + 3)) + 151 ≤ 1 * (2 ^ 40 * (q + 3) ^ 2) := by
    calc 68719476736 * (q * (q + 3)) + 151
        ≤ 68719476736 * (q + 3) ^ 2 + 21 * (q + 3) ^ 2 :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hq2) (by omega)
      _ = (68719476736 + 21) * (q + 3) ^ 2 := by ring
      _ ≤ (1 * 2 ^ 40) * (q + 3) ^ 2 := Nat.mul_le_mul_right _ (by norm_num)
      _ = 1 * (2 ^ 40 * (q + 3) ^ 2) := by ring
  omega

theorem refuseStep_time_le_gen {w ℓ qep q n n_red nAns_sess subC subT : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6)
    (hnR : n_red ≤ sessionIOBound ℓ qep n)
    (hnA : nAns_sess ≤ sessionIOBound ℓ qep n)
    (hSubC : subC ≤ 1) :
    2 + stageInStepBound w (.constBits []) +
      stagePhaseCost w subC n_red nAns_sess 16 ⟨0, 0, 512, 0⟩ +
      passAInStepBound .unitAIn + 1 + subT +
      q * (n_red + 21 * w +
        stagePhaseCost w subC n_red nAns_sess
          (RefuseParams.mk (sessRefuseCtCap ℓ) w n_red nAns_sess q).stepBudget
          ⟨0, 1, 512, 0⟩ + 25) +
      (stagePhaseCost w subC n_red nAns_sess 16 ⟨0, 0, 512, 0⟩ + 20) + 20 ≤
    subT + 283 * ((q + 3) * (sessionIOBound ℓ qep n + 1)) + 1 * (2 ^ 40 * (q + 3) ^ 2) := by
  have hCtCap : sessRefuseCtCap ℓ < 268435456 := by
    unfold sessRefuseCtCap
    have : ℓ < 1000000 := by norm_num at hℓ; exact hℓ
    have h27 : (2 : ℕ) ^ 27 = 134217728 := by norm_num
    rw [h27]; omega
  have hWFCt : wordsFor w (sessRefuseCtCap ℓ) ≤ 4194304 := by
    unfold wordsFor; simp only [show ¬ w = 0 by omega, ↓reduceIte]
    exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul (by omega)).2 (by omega))
  have hPhS_gen : ∀ T₀ : ℕ, stagePhaseCost w subC n_red nAns_sess T₀ ⟨0, 1, 512, 0⟩ =
      2 * T₀ + (4 * n_red + 22 * nAns_sess + 46 * w + 2 * (subC + 6) + 200) + 20 := by
    intro T₀; unfold stagePhaseCost stageGameQueryGlue
    simp only [Nat.zero_mul, Nat.mul_zero, Nat.one_mul, Nat.add_zero]
  have hPh16 : stagePhaseCost w subC n_red nAns_sess 16 ⟨0, 0, 512, 0⟩ = 52 := by
    unfold stagePhaseCost; simp only [Nat.zero_mul, Nat.mul_zero, Nat.add_zero]
  have hIn : stageInStepBound w (.constBits []) = 4 := by
    dsimp only [stageInStepBound]; rw [packBits_nil]; rfl
  have hPa : passAInStepBound .unitAIn = 0 := rfl
  have hPerQ := refuseStep_perQ_le (q := q) hw192 hSubC hnR hnA hCtCap hWFCt
  have hStepEq : (RefuseParams.mk (sessRefuseCtCap ℓ) w n_red nAns_sess q).stepBudget =
      64 * (n_red + nAns_sess) + 32 * sessRefuseCtCap ℓ +
        q * (64 + 8 * wordsFor w (sessRefuseCtCap ℓ)) + 512 := rfl
  have hOuter := refuseStep_outer_le (q := q) (nIO0 := sessionIOBound ℓ qep n) (subT := subT)
    (X := n_red + 21 * w + stagePhaseCost w subC n_red nAns_sess
      (RefuseParams.mk (sessRefuseCtCap ℓ) w n_red nAns_sess q).stepBudget ⟨0, 1, 512, 0⟩ + 25)
    (by rw [hPhS_gen, hStepEq]; exact hPerQ)
  refine le_trans ?_ hOuter
  refine Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right ?_ _) (by rw [hPh16])) _
  rw [hIn, hPa, hPh16]

theorem chainTime_add_step {subT baseT c_acc c_map nIOCoeff dNIO quadCoeff dQuad j nIO q ℓ : ℕ}
    (hT0 : subT ≤ baseT + 154000 * c_acc + nIOCoeff * ((q + 3) * (nIO + 1)) +
      quadCoeff * (2 ^ 40 * (q + 3) ^ 2) + j * (2 * 2 ^ 24 * (q + 2) * (ℓ + 1))) :
    subT + 154000 * c_map + dNIO * ((q + 3) * (nIO + 1)) +
      dQuad * (2 ^ 40 * (q + 3) ^ 2) + 2 * 2 ^ 24 * (q + 2) * (ℓ + 1) ≤
    baseT + 154000 * (c_acc + c_map) + (nIOCoeff + dNIO) * ((q + 3) * (nIO + 1)) +
      (quadCoeff + dQuad) * (2 ^ 40 * (q + 3) ^ 2) + (j + 1) * (2 * 2 ^ 24 * (q + 2) * (ℓ + 1)) := by
  calc subT + 154000 * c_map + dNIO * ((q + 3) * (nIO + 1)) +
        dQuad * (2 ^ 40 * (q + 3) ^ 2) + 2 * 2 ^ 24 * (q + 2) * (ℓ + 1)
      ≤ (baseT + 154000 * c_acc + nIOCoeff * ((q + 3) * (nIO + 1)) +
          quadCoeff * (2 ^ 40 * (q + 3) ^ 2) + j * (2 * 2 ^ 24 * (q + 2) * (ℓ + 1))) +
        154000 * c_map + dNIO * ((q + 3) * (nIO + 1)) +
        dQuad * (2 ^ 40 * (q + 3) ^ 2) + 2 * 2 ^ 24 * (q + 2) * (ℓ + 1) :=
        Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
          (Nat.add_le_add_right hT0 _) _) _) _
    _ = baseT + 154000 * (c_acc + c_map) + (nIOCoeff + dNIO) * ((q + 3) * (nIO + 1)) +
        (quadCoeff + dQuad) * (2 ^ 40 * (q + 3) ^ 2) +
        (j + 1) * (2 * 2 ^ 24 * (q + 2) * (ℓ + 1)) := by ring

theorem chainStep1_timeStep_le
    {w ℓ qep q n n_red n_in n_out nAns_out qF c_map tBudget
      k_io quad_in m_in m_out m_ans tInit tStep tFin subC subT : ℕ}
    {j : Fin 8} {inMode : StageInMode} {paMode : PassAInMode}
    {Q_init Q_step Q_fin : PhaseQSpec}
    (hw192 : w ≤ 192) (hnRed : n_red ≤ sessionIOBound ℓ qep n) (hSubC : subC ≤ 1 + 6 * j.val)
    (hqFLe : qF ≤ q + 2) (hInStepLe : stageInStepBound w inMode ≤ 30000)
    (hPassALe : paMode.bitLen ≤ 256)
    (hbI : Q_init.bPrimWords ≤ 512) (hbS : Q_step.bPrimWords ≤ 512) (hbF : Q_fin.bPrimWords ≤ 512)
    (hQGI : Q_init.qGame ≤ 4) (hQGS : Q_step.qGame ≤ 2) (hQGF : Q_fin.qGame ≤ 4)
    (hQP : Q_init.qPrim + qF * Q_step.qPrim + Q_fin.qPrim ≤ c_map)
    (hwEx : Q_init.wPrimExtra + qF * Q_step.wPrimExtra + Q_fin.wPrimExtra ≤
      64 * c_map + 4 * (qF + 1) * (n_red + 1))
    (hTBnd : tInit + qF * tStep + tFin ≤ tBudget)
    (htBLe : tBudget ≤ 65536 * c_map + quad_in * 2 ^ 40 * (q + 3) ^ 2 +
      2 ^ 24 * (q + 2) * (ℓ + 1) + k_io * (qF + 1) * (n_red + 1) + 1024)
    (hnInSplit : n_in ≤ m_in * sessionIOBound ℓ qep n + 2 ^ 28 * (q + 3))
    (hnOutSplit : n_out ≤ m_out * sessionIOBound ℓ qep n + 2 ^ 28 * (q + 3))
    (hnAnsOutSplit : nAns_out ≤ m_ans * sessionIOBound ℓ qep n + 2 ^ 28 * (q + 3)) :
    let nIO := sessionIOBound ℓ qep n
    let dNIO := 2 * k_io + 144 + m_in + 4 * (4 * m_out + 22 * m_ans)
    let dQuad := 2 * quad_in + 1
    2 + stageInStepBound w inMode +
      stagePhaseCost w subC n_out nAns_out tInit Q_init +
      passAInStepBound paMode + 1 + subT +
      qF * (n_in + 21 * w + stagePhaseCost w subC n_out nAns_out tStep Q_step + 25) +
      (stagePhaseCost w subC n_out nAns_out tFin Q_fin + 20) + 20 ≤
    subT + 154000 * c_map + dNIO * ((q + 3) * (nIO + 1)) +
      dQuad * (2 ^ 40 * (q + 3) ^ 2) + 2 * 2 ^ 24 * (q + 2) * (ℓ + 1) := by
  intro nIO dNIO dQuad
  have hjLt := j.isLt
  have hPaStep : passAInStepBound paMode ≤ 5400 := by
    cases paMode with
    | unitAIn => dsimp [passAInStepBound]; decide
    | slotAIn aLen =>
        dsimp [PassAInMode.bitLen] at hPassALe
        dsimp [passAInStepBound]; omega
  let gGlue := stageGameQueryGlue w subC n_out nAns_out
  have hPGlue : ∀ qs : PhaseQSpec, qs.bPrimWords ≤ 512 → ∀ T₀,
      stagePhaseCost w subC n_out nAns_out T₀ qs ≤
        2 * T₀ + 20000 * qs.qPrim + 36 * qs.wPrimExtra + qs.qGame * gGlue + 20 := by
    intro qs hb T₀; dsimp only [gGlue]; unfold stagePhaseCost
    have hPG : stagePrimQueryGlue w subC qs.bPrimWords ≤ 20000 := by
      unfold stagePrimQueryGlue; omega
    have := Nat.mul_le_mul_left qs.qPrim hPG; omega
  have hCI := hPGlue Q_init hbI tInit
  have hCS := hPGlue Q_step hbS tStep
  have hCF := hPGlue Q_fin hbF tFin
  have hMulS := Nat.mul_le_mul_left qF
    (Nat.add_le_add_right (Nat.add_le_add_left hCS (n_in + 21 * w)) 25)
  have hGGlueSum :
      Q_init.qGame * gGlue + qF * (Q_step.qGame * gGlue) + Q_fin.qGame * gGlue ≤
      (4 * (q + 3)) * gGlue := by
    have hCnt : Q_init.qGame + qF * Q_step.qGame + Q_fin.qGame ≤ 4 * (q + 3) := by
      have := Nat.mul_le_mul hqFLe hQGS; omega
    calc Q_init.qGame * gGlue + qF * (Q_step.qGame * gGlue) + Q_fin.qGame * gGlue
        = (Q_init.qGame + qF * Q_step.qGame + Q_fin.qGame) * gGlue := by ring
      _ ≤ (4 * (q + 3)) * gGlue := Nat.mul_le_mul_right _ hCnt
  have hPGlueSum :
      20000 * Q_init.qPrim + qF * (20000 * Q_step.qPrim) + 20000 * Q_fin.qPrim ≤ 20000 * c_map := by
    calc 20000 * Q_init.qPrim + qF * (20000 * Q_step.qPrim) + 20000 * Q_fin.qPrim
        = 20000 * (Q_init.qPrim + qF * Q_step.qPrim + Q_fin.qPrim) := by ring
      _ ≤ 20000 * c_map := Nat.mul_le_mul_left _ hQP
  have hQF_nIO : (qF + 1) * (n_red + 1) ≤ (q + 3) * (nIO + 1) :=
    Nat.mul_le_mul (by omega) (by dsimp [nIO] at hnRed ⊢; omega)
  have hTSum2 : 2 * tInit + qF * (2 * tStep) + 2 * tFin ≤
      131072 * c_map + (2 * quad_in) * (2 ^ 40 * (q + 3) ^ 2) +
        2 * 2 ^ 24 * (q + 2) * (ℓ + 1) + (2 * k_io) * ((q + 3) * (nIO + 1)) + 2048 := by
    have ht2 := le_trans hTBnd htBLe
    calc 2 * tInit + qF * (2 * tStep) + 2 * tFin = 2 * (tInit + qF * tStep + tFin) := by ring
      _ ≤ 2 * (65536 * c_map + quad_in * 2 ^ 40 * (q + 3) ^ 2 +
            2 ^ 24 * (q + 2) * (ℓ + 1) + k_io * ((qF + 1) * (n_red + 1)) + 1024) := by
          rw [← Nat.mul_assoc k_io]; exact Nat.mul_le_mul_left 2 ht2
      _ ≤ 2 * (65536 * c_map + quad_in * 2 ^ 40 * (q + 3) ^ 2 +
            2 ^ 24 * (q + 2) * (ℓ + 1) + k_io * ((q + 3) * (nIO + 1)) + 1024) := by gcongr
      _ = 131072 * c_map + (2 * quad_in) * (2 ^ 40 * (q + 3) ^ 2) +
            2 * 2 ^ 24 * (q + 2) * (ℓ + 1) + (2 * k_io) * ((q + 3) * (nIO + 1)) + 2048 := by ring
  have hWEx36 : 36 * Q_init.wPrimExtra + qF * (36 * Q_step.wPrimExtra) + 36 * Q_fin.wPrimExtra ≤
      2304 * c_map + 144 * ((q + 3) * (nIO + 1)) := by
    calc 36 * Q_init.wPrimExtra + qF * (36 * Q_step.wPrimExtra) + 36 * Q_fin.wPrimExtra
        = 36 * (Q_init.wPrimExtra + qF * Q_step.wPrimExtra + Q_fin.wPrimExtra) := by ring
      _ ≤ 36 * (64 * c_map + 4 * ((qF + 1) * (n_red + 1))) := by
          rw [← Nat.mul_assoc 4]; exact Nat.mul_le_mul_left 36 hwEx
      _ ≤ 36 * (64 * c_map + 4 * ((q + 3) * (nIO + 1))) := by gcongr
      _ = 2304 * c_map + 144 * ((q + 3) * (nIO + 1)) := by ring
  have hChildQ : qF * (n_in + 21 * w + 45) ≤
      m_in * ((q + 3) * (nIO + 1)) + 2 * 2 ^ 28 * (q + 3) ^ 2 := by
    have hmIn : m_in * nIO ≤ m_in * (nIO + 1) := Nat.mul_le_mul_left m_in (Nat.le_succ nIO)
    have h1 : n_in + 21 * w + 45 ≤ m_in * (nIO + 1) + 2 * 2 ^ 28 * (q + 3) := by
      dsimp [nIO] at hnInSplit hmIn ⊢; omega
    calc qF * (n_in + 21 * w + 45)
        ≤ (q + 3) * (m_in * (nIO + 1) + 2 * 2 ^ 28 * (q + 3)) := Nat.mul_le_mul (by omega) h1
      _ = m_in * ((q + 3) * (nIO + 1)) + 2 * 2 ^ 28 * (q + 3) ^ 2 := by ring
  have hOutQ : (4 * (q + 3)) * gGlue ≤
      (4 * (4 * m_out + 22 * m_ans)) * ((q + 3) * (nIO + 1)) + 108 * 2 ^ 28 * (q + 3) ^ 2 := by
    dsimp only [gGlue]; unfold stageGameQueryGlue
    have hO1 : 4 * n_out ≤ (4 * m_out) * (nIO + 1) + 4 * 2 ^ 28 * (q + 3) := by
      have hM := Nat.mul_le_mul_left 4 hnOutSplit; dsimp [nIO] at hM ⊢
      calc 4 * n_out ≤ 4 * (m_out * nIO + 2 ^ 28 * (q + 3)) := hM
        _ ≤ 4 * (m_out * (nIO + 1) + 2 ^ 28 * (q + 3)) :=
            Nat.mul_le_mul_left 4 (Nat.add_le_add_right (Nat.mul_le_mul_left m_out (Nat.le_succ nIO)) _)
        _ = (4 * m_out) * (nIO + 1) + 4 * 2 ^ 28 * (q + 3) := by ring
    have hA1 : 22 * nAns_out ≤ (22 * m_ans) * (nIO + 1) + 22 * 2 ^ 28 * (q + 3) := by
      have hM := Nat.mul_le_mul_left 22 hnAnsOutSplit; dsimp [nIO] at hM ⊢
      calc 22 * nAns_out ≤ 22 * (m_ans * nIO + 2 ^ 28 * (q + 3)) := hM
        _ ≤ 22 * (m_ans * (nIO + 1) + 2 ^ 28 * (q + 3)) :=
            Nat.mul_le_mul_left 22 (Nat.add_le_add_right (Nat.mul_le_mul_left m_ans (Nat.le_succ nIO)) _)
        _ = (22 * m_ans) * (nIO + 1) + 22 * 2 ^ 28 * (q + 3) := by ring
    have h1 : 4 * n_out + 22 * nAns_out + 46 * w + 2 * (subC + 6) + 200 ≤
        (4 * m_out + 22 * m_ans) * (nIO + 1) + 27 * 2 ^ 28 * (q + 3) := by
      have hAdd : (4 * m_out) * (nIO + 1) + (22 * m_ans) * (nIO + 1) =
          (4 * m_out + 22 * m_ans) * (nIO + 1) := by ring
      omega
    calc (4 * (q + 3)) * (4 * n_out + 22 * nAns_out + 46 * w + 2 * (subC + 6) + 200)
        ≤ (4 * (q + 3)) * ((4 * m_out + 22 * m_ans) * (nIO + 1) + 27 * 2 ^ 28 * (q + 3)) :=
          Nat.mul_le_mul_left _ h1
      _ = (4 * (4 * m_out + 22 * m_ans)) * ((q + 3) * (nIO + 1)) +
            108 * 2 ^ 28 * (q + 3) ^ 2 := by ring
  have h9 : 9 ≤ (q + 3) ^ 2 := by
    calc 9 = 3 ^ 2 := by norm_num
      _ ≤ (q + 3) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hSplitMul : qF * (n_in + 21 * w +
      (2 * tStep + 20000 * Q_step.qPrim + 36 * Q_step.wPrimExtra + Q_step.qGame * gGlue + 20) + 25) =
      qF * (n_in + 21 * w + 45) + qF * (2 * tStep) + qF * (20000 * Q_step.qPrim) +
        qF * (36 * Q_step.wPrimExtra) + qF * (Q_step.qGame * gGlue) := by ring
  rw [hSplitMul] at hMulS
  have hNIOCombine :
      (2 * k_io) * ((q + 3) * (nIO + 1)) + 144 * ((q + 3) * (nIO + 1)) +
        m_in * ((q + 3) * (nIO + 1)) + (4 * (4 * m_out + 22 * m_ans)) * ((q + 3) * (nIO + 1)) =
      dNIO * ((q + 3) * (nIO + 1)) := by dsimp only [dNIO]; ring
  have hQuadCombine :
      (2 * quad_in) * (2 ^ 40 * (q + 3) ^ 2) + 2 ^ 40 * (q + 3) ^ 2 =
      dQuad * (2 ^ 40 * (q + 3) ^ 2) := by dsimp only [dQuad]; ring
  omega

theorem chainStep2_timeStep_le
    {w ℓ qep q n n_red n_in nAns_in n_out nAns_out qF c_map
      tInit tPre tRes tPost tCD tFin subC subT : ℕ}
    {j : Fin 8} {inMode : StageInMode}
    {Q_init Q_pre Q_res Q_post Q_cd Q_fin : PhaseQSpec}
    (hw192 : w ≤ 192) (hnRed : n_red ≤ sessionIOBound ℓ qep n) (hSubC : subC ≤ 1 + 6 * j.val)
    (hqFLe : qF ≤ q + 2) (hInStepLe : stageInStepBound w inMode ≤ 30000)
    (hbI : Q_init.bPrimWords ≤ 512) (hbPr : Q_pre.bPrimWords ≤ 512)
    (hbR : Q_res.bPrimWords ≤ 512) (hbPo : Q_post.bPrimWords ≤ 512)
    (hbC : Q_cd.bPrimWords ≤ 512) (hbF : Q_fin.bPrimWords ≤ 512)
    (hQGI : Q_init.qGame ≤ 4) (hQGPr : Q_pre.qGame ≤ 2) (hQGR : Q_res.qGame ≤ 2)
    (hQGPo : Q_post.qGame ≤ 2) (hQGC : Q_cd.qGame ≤ 4) (hQGF : Q_fin.qGame ≤ 4)
    (hQP : Q_init.qPrim + qF * Q_pre.qPrim + Q_res.qPrim +
      qF * Q_post.qPrim + Q_cd.qPrim + Q_fin.qPrim ≤ c_map)
    (hwEx : Q_init.wPrimExtra + qF * Q_pre.wPrimExtra + Q_res.wPrimExtra +
      qF * Q_post.wPrimExtra + Q_cd.wPrimExtra + Q_fin.wPrimExtra ≤
      64 * c_map + 4 * (qF + 1) * (n_red + 1))
    (hTBnd : tInit + qF * max tPre tPost + tRes + tCD + tFin ≤
      sessPhaseTimeMulti ℓ q qF c_map n_red)
    (hnInSplit : n_in ≤ 4 * sessionIOBound ℓ qep n + 2 ^ 28 * (q + 3))
    (hnAnsInSplit : nAns_in ≤ 2 ^ 28 * (q + 3))
    (hnOutSplit : n_out ≤ 4 * sessionIOBound ℓ qep n + 2 ^ 28 * (q + 3))
    (hnAnsOutSplit : nAns_out ≤ 2 ^ 28 * (q + 3)) :
    let nIO := sessionIOBound ℓ qep n
    4 + stageInStepBound w inMode +
      stagePhaseCost w subC n_out nAns_out tInit Q_init +
      passAInStepBound .unitAIn + 1 + subT +
      qF * (n_in + 21 * w +
        max (stagePhaseCost w subC n_out nAns_out tPre Q_pre)
            (stagePhaseCost w subC n_out nAns_out tPost Q_post) +
        nAns_in + 45) +
      (stagePhaseCost w subC n_out nAns_out tRes Q_res +
        stagePhaseCost w subC n_out nAns_out tCD Q_cd + 30) +
      (stagePhaseCost w subC n_out nAns_out tFin Q_fin + 20) + 20 ≤
    subT + 154000 * c_map + 2444 * ((q + 3) * (nIO + 1)) +
      5 * (2 ^ 40 * (q + 3) ^ 2) + 2 * 2 ^ 24 * (q + 2) * (ℓ + 1) := by
  intro nIO
  have hjLt := j.isLt
  let gGlue := stageGameQueryGlue w subC n_out nAns_out
  have hBoundP : ∀ qs : PhaseQSpec, qs.bPrimWords ≤ 512 → ∀ T₀,
      stagePhaseCost w subC n_out nAns_out T₀ qs ≤
        2 * T₀ + 20000 * qs.qPrim + 36 * qs.wPrimExtra + qs.qGame * gGlue + 20 := by
    intro qs hb T₀; dsimp only [gGlue]; unfold stagePhaseCost
    have hPG : stagePrimQueryGlue w subC qs.bPrimWords ≤ 20000 := by
      unfold stagePrimQueryGlue; omega
    have := Nat.mul_le_mul_left qs.qPrim hPG; omega
  have hCI  := hBoundP Q_init hbI tInit
  have hCPr := hBoundP Q_pre hbPr tPre
  have hCR  := hBoundP Q_res hbR tRes
  have hCPo := hBoundP Q_post hbPo tPost
  have hCCD := hBoundP Q_cd hbC tCD
  have hCF  := hBoundP Q_fin hbF tFin
  have hMaxPP :
      max (stagePhaseCost w subC n_out nAns_out tPre Q_pre)
          (stagePhaseCost w subC n_out nAns_out tPost Q_post) ≤
      2 * max tPre tPost + 20000 * (Q_pre.qPrim + Q_post.qPrim) +
        36 * (Q_pre.wPrimExtra + Q_post.wPrimExtra) + 2 * gGlue + 20 := by
    refine max_le ?_ ?_
    · have hG := Nat.mul_le_mul_right gGlue hQGPr
      have hM : tPre ≤ max tPre tPost := Nat.le_max_left _ _; omega
    · have hG := Nat.mul_le_mul_right gGlue hQGPo
      have hM : tPost ≤ max tPre tPost := Nat.le_max_right _ _; omega
  have hMPP := Nat.mul_le_mul_left qF
    (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.add_le_add_left hMaxPP (n_in + 21 * w)) nAns_in) 45)
  have hSplitPP : qF * (n_in + 21 * w +
      (2 * max tPre tPost + 20000 * (Q_pre.qPrim + Q_post.qPrim) +
        36 * (Q_pre.wPrimExtra + Q_post.wPrimExtra) + 2 * gGlue + 20) + nAns_in + 45) =
      qF * (n_in + 21 * w + nAns_in + 65) + qF * (2 * max tPre tPost) +
        qF * (20000 * (Q_pre.qPrim + Q_post.qPrim)) +
        qF * (36 * (Q_pre.wPrimExtra + Q_post.wPrimExtra)) + qF * (2 * gGlue) := by ring
  rw [hSplitPP] at hMPP
  have hGGlueSum :
      Q_init.qGame * gGlue + qF * (2 * gGlue) + Q_res.qGame * gGlue +
        Q_cd.qGame * gGlue + Q_fin.qGame * gGlue ≤ (6 * (q + 3)) * gGlue := by
    have hCnt : Q_init.qGame + qF * 2 + Q_res.qGame + Q_cd.qGame + Q_fin.qGame ≤ 6 * (q + 3) := by
      omega
    calc Q_init.qGame * gGlue + qF * (2 * gGlue) + Q_res.qGame * gGlue +
          Q_cd.qGame * gGlue + Q_fin.qGame * gGlue
        = (Q_init.qGame + qF * 2 + Q_res.qGame + Q_cd.qGame + Q_fin.qGame) * gGlue := by ring
      _ ≤ (6 * (q + 3)) * gGlue := Nat.mul_le_mul_right _ hCnt
  have hPGlueSum :
      20000 * Q_init.qPrim + qF * (20000 * (Q_pre.qPrim + Q_post.qPrim)) +
        20000 * Q_res.qPrim + 20000 * Q_cd.qPrim + 20000 * Q_fin.qPrim ≤ 20000 * c_map := by
    calc 20000 * Q_init.qPrim + qF * (20000 * (Q_pre.qPrim + Q_post.qPrim)) +
          20000 * Q_res.qPrim + 20000 * Q_cd.qPrim + 20000 * Q_fin.qPrim
        = 20000 * (Q_init.qPrim + qF * Q_pre.qPrim + Q_res.qPrim +
            qF * Q_post.qPrim + Q_cd.qPrim + Q_fin.qPrim) := by ring
      _ ≤ 20000 * c_map := Nat.mul_le_mul_left _ hQP
  have hQF_nIO : (qF + 1) * (n_red + 1) ≤ (q + 3) * (nIO + 1) :=
    Nat.mul_le_mul (by omega) (by dsimp [nIO] at hnRed ⊢; omega)
  have hTSum2 : 2 * tInit + qF * (2 * max tPre tPost) + 2 * tRes + 2 * tCD + 2 * tFin ≤
      131072 * c_map + 4 * (2 ^ 40 * (q + 3) ^ 2) +
        2 * 2 ^ 24 * (q + 2) * (ℓ + 1) + 2200 * ((q + 3) * (nIO + 1)) + 2048 := by
    unfold sessPhaseTimeMulti at hTBnd
    calc 2 * tInit + qF * (2 * max tPre tPost) + 2 * tRes + 2 * tCD + 2 * tFin
        = 2 * (tInit + qF * max tPre tPost + tRes + tCD + tFin) := by ring
      _ ≤ 2 * (65536 * c_map + 2 * 2 ^ 40 * (q + 3) ^ 2 +
            2 ^ 24 * (q + 2) * (ℓ + 1) + 1100 * ((qF + 1) * (n_red + 1)) + 1024) := by
          rw [← Nat.mul_assoc 1100]; exact Nat.mul_le_mul_left 2 hTBnd
      _ ≤ 2 * (65536 * c_map + 2 * 2 ^ 40 * (q + 3) ^ 2 +
            2 ^ 24 * (q + 2) * (ℓ + 1) + 1100 * ((q + 3) * (nIO + 1)) + 1024) := by gcongr
      _ = 131072 * c_map + 4 * (2 ^ 40 * (q + 3) ^ 2) +
            2 * 2 ^ 24 * (q + 2) * (ℓ + 1) + 2200 * ((q + 3) * (nIO + 1)) + 2048 := by ring
  have hWEx36 : 36 * Q_init.wPrimExtra + qF * (36 * (Q_pre.wPrimExtra + Q_post.wPrimExtra)) +
        36 * Q_res.wPrimExtra + 36 * Q_cd.wPrimExtra + 36 * Q_fin.wPrimExtra ≤
      2304 * c_map + 144 * ((q + 3) * (nIO + 1)) := by
    calc 36 * Q_init.wPrimExtra + qF * (36 * (Q_pre.wPrimExtra + Q_post.wPrimExtra)) +
          36 * Q_res.wPrimExtra + 36 * Q_cd.wPrimExtra + 36 * Q_fin.wPrimExtra
        = 36 * (Q_init.wPrimExtra + qF * Q_pre.wPrimExtra + Q_res.wPrimExtra +
            qF * Q_post.wPrimExtra + Q_cd.wPrimExtra + Q_fin.wPrimExtra) := by ring
      _ ≤ 36 * (64 * c_map + 4 * ((qF + 1) * (n_red + 1))) := by
          rw [← Nat.mul_assoc 4]; exact Nat.mul_le_mul_left 36 hwEx
      _ ≤ 36 * (64 * c_map + 4 * ((q + 3) * (nIO + 1))) := by gcongr
      _ = 2304 * c_map + 144 * ((q + 3) * (nIO + 1)) := by ring
  have hChildQ : qF * (n_in + 21 * w + nAns_in + 65) ≤
      4 * ((q + 3) * (nIO + 1)) + 3 * 2 ^ 28 * (q + 3) ^ 2 := by
    have h1 : n_in + 21 * w + nAns_in + 65 ≤ 4 * (nIO + 1) + 3 * 2 ^ 28 * (q + 3) := by
      dsimp [nIO] at hnInSplit ⊢; omega
    calc qF * (n_in + 21 * w + nAns_in + 65)
        ≤ (q + 3) * (4 * (nIO + 1) + 3 * 2 ^ 28 * (q + 3)) := Nat.mul_le_mul (by omega) h1
      _ = 4 * ((q + 3) * (nIO + 1)) + 3 * 2 ^ 28 * (q + 3) ^ 2 := by ring
  have hOutQ : (6 * (q + 3)) * gGlue ≤
      96 * ((q + 3) * (nIO + 1)) + 162 * 2 ^ 28 * (q + 3) ^ 2 := by
    dsimp only [gGlue]; unfold stageGameQueryGlue
    have h1 : 4 * n_out + 22 * nAns_out + 46 * w + 2 * (subC + 6) + 200 ≤
        16 * (nIO + 1) + 27 * 2 ^ 28 * (q + 3) := by
      dsimp [nIO] at hnOutSplit ⊢; omega
    calc (6 * (q + 3)) * (4 * n_out + 22 * nAns_out + 46 * w + 2 * (subC + 6) + 200)
        ≤ (6 * (q + 3)) * (16 * (nIO + 1) + 27 * 2 ^ 28 * (q + 3)) := Nat.mul_le_mul_left _ h1
      _ = 96 * ((q + 3) * (nIO + 1)) + 162 * 2 ^ 28 * (q + 3) ^ 2 := by ring
  have h9 : 9 ≤ (q + 3) ^ 2 := by
    calc 9 = 3 ^ 2 := by norm_num
      _ ≤ (q + 3) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  dsimp only [passAInStepBound]; omega

theorem chainCloseAdv_time_le
    {w ℓ qep q qInst n T0 totB sc pnc d q_chal n_W nAns_W c_acc nIOCoeff quadCoeff : ℕ}
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hqInst : q ≤ qInst)
    (hd8 : d ≤ 8) (hSC : sc ≤ 1 + 6 * d) (hPNC : pnc ≤ 1)
    (hcAccLe : c_acc ≤ 3 * sessionCostSum ℓ qep qInst)
    (hnIOLe : nIOCoeff ≤ 16050) (hqdLe : quadCoeff ≤ 72)
    (hWCase :
      (q_chal ≤ q + 3 ∧ n_W ≤ 4 * sessionIOBound ℓ qep n + 2 ^ 28 * (q + 3) ∧
        nAns_W ≤ 4 * sessionIOBound ℓ qep n + 2 ^ 28 * (q + 3)) ∨
      (q_chal ≤ 2 * (q + 3) ∧ n_W ≤ 4096 ∧ nAns_W ≤ 2 ^ 17))
    (hPTB : totB ≤ T0 + q * (84 * (sessionIOBound ℓ qep n + 1) + 1600) +
      (154000 * c_acc + nIOCoeff * ((q + 3) * (sessionIOBound ℓ qep n + 1)) +
        quadCoeff * (2 ^ 40 * (q + 3) ^ 2) + d * (2 * 2 ^ 24 * (q + 2) * (ℓ + 1))) + 1000) :
    (8 + totB + (q_chal * topChalStepCost w (sc + pnc) n_W nAns_W + 10)) +
      (16384 * sessionCostSum ℓ qep qInst +
        150 * ((qInst + 3) * (sessionIOBound ℓ qep n + 1)) + 2 ^ 21) ≤
      sessionTimeH ℓ qep qInst T0 n := by
  let nIO := sessionIOBound ℓ qep n
  have hParts := sessionTimeH_ge_parts ℓ qep qInst T0 n
  have hCSLB := sessionCostSum_ge_quad_and_lin ℓ qep qInst
  have hℓ1 : ℓ < 1000000 := hℓ
  have hQLe : q + 3 ≤ qInst + 3 := by omega
  have hQ2Le : (q + 3) ^ 2 ≤ (qInst + 3) ^ 2 := Nat.pow_le_pow_left hQLe 2
  have hQM_nIO : (q + 3) * (nIO + 1) ≤ (qInst + 3) * (nIO + 1) :=
    Nat.mul_le_mul_right _ hQLe
  have hTopChal :
      q_chal * topChalStepCost w (sc + pnc) n_W nAns_W ≤
      96 * ((q + 3) * (nIO + 1)) + 2 ^ 40 * (q + 3) ^ 2 := by
    unfold topChalStepCost
    have hwNW := twelve_mul_wordsFor_le (L := n_W) hw64
    have hwQA := twelve_mul_wordsFor_le (L := n_W + nAns_W) hw64
    rcases hWCase with ⟨hqC, hnW, hnAW⟩ | ⟨hqC, hnW, hnAW⟩
    · have hStep :
          90 + 2 * (sc + pnc + 1) + 12 * wordsFor w n_W +
            12 * wordsFor w (n_W + nAns_W) + 21 * nAns_W ≤
          96 * (nIO + 1) + 25 * 2 ^ 28 * (q + 3) := by
        change n_W ≤ 4 * nIO + 2 ^ 28 * (q + 3) at hnW
        change nAns_W ≤ 4 * nIO + 2 ^ 28 * (q + 3) at hnAW; omega
      calc q_chal * (90 + 2 * (sc + pnc + 1) + 12 * wordsFor w n_W +
              12 * wordsFor w (n_W + nAns_W) + 21 * nAns_W)
          ≤ (q + 3) * (96 * (nIO + 1) + 25 * 2 ^ 28 * (q + 3)) := Nat.mul_le_mul hqC hStep
        _ = 96 * ((q + 3) * (nIO + 1)) + 25 * 2 ^ 28 * (q + 3) ^ 2 := by ring
        _ ≤ 96 * ((q + 3) * (nIO + 1)) + 2 ^ 40 * (q + 3) ^ 2 :=
            Nat.add_le_add_left (Nat.mul_le_mul_right _ (by norm_num)) _
    · have hStep :
          90 + 2 * (sc + pnc + 1) + 12 * wordsFor w n_W +
            12 * wordsFor w (n_W + nAns_W) + 21 * nAns_W ≤
          2 ^ 23 * (q + 3) := by omega
      calc q_chal * (90 + 2 * (sc + pnc + 1) + 12 * wordsFor w n_W +
              12 * wordsFor w (n_W + nAns_W) + 21 * nAns_W)
          ≤ (2 * (q + 3)) * (2 ^ 23 * (q + 3)) := Nat.mul_le_mul hqC hStep
        _ = 2 ^ 24 * (q + 3) ^ 2 := by ring
        _ ≤ 96 * ((q + 3) * (nIO + 1)) + 2 ^ 40 * (q + 3) ^ 2 :=
            le_trans (Nat.mul_le_mul_right _ (by norm_num : 2 ^ 24 ≤ 2 ^ 40)) (Nat.le_add_left _ _)
  have hProlQ : q * (84 * (nIO + 1) + 1600) ≤
      84 * ((q + 3) * (nIO + 1)) + 1600 * (q + 3) ^ 2 := by
    calc q * (84 * (nIO + 1) + 1600)
        ≤ (q + 3) * (84 * (nIO + 1) + 1600 * (q + 3)) :=
          Nat.mul_le_mul (Nat.le_add_right q 3)
            (Nat.add_le_add_left (Nat.le_mul_of_pos_right 1600 (by positivity)) _)
      _ = 84 * ((q + 3) * (nIO + 1)) + 1600 * (q + 3) ^ 2 := by ring
  have hQd72 : quadCoeff * (2 ^ 40 * (q + 3) ^ 2) ≤ 72 * (2 ^ 40 * (q + 3) ^ 2) :=
    Nat.mul_le_mul_right _ hqdLe
  have hEll8 : d * (2 * 2 ^ 24 * (q + 2) * (ℓ + 1)) ≤ 268435456000000 * (qInst + 3) := by
    have hE1 : d * (2 * 2 ^ 24 * (ℓ + 1)) ≤ 268435456000000 := by
      calc d * (2 * 2 ^ 24 * (ℓ + 1))
          ≤ 8 * (2 * 2 ^ 24 * 1000000) :=
            Nat.mul_le_mul hd8 (Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hℓ1))
        _ = 268435456000000 := by norm_num
    calc d * (2 * 2 ^ 24 * (q + 2) * (ℓ + 1))
        = (d * (2 * 2 ^ 24 * (ℓ + 1))) * (q + 2) := by ring
      _ ≤ 268435456000000 * (qInst + 3) := Nat.mul_le_mul hE1 (by omega)
  have h9 : 9 ≤ (qInst + 3) ^ 2 := by
    calc 9 = 3 ^ 2 := by norm_num
      _ ≤ (qInst + 3) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hSlackCS :
      72 * (2 ^ 40 * (q + 3) ^ 2) + 2 ^ 40 * (q + 3) ^ 2 + 1600 * (q + 3) ^ 2 +
        d * (2 * 2 ^ 24 * (q + 2) * (ℓ + 1)) + 2 ^ 21 ≤
      1094480 * sessionCostSum ℓ qep qInst := by
    have hQPart :
        72 * (2 ^ 40 * (q + 3) ^ 2) + 2 ^ 40 * (q + 3) ^ 2 + 1600 * (q + 3) ^ 2 + 2 ^ 21 ≤
        1094480 * (102405120 * (qInst + 3) ^ 2) := by
      have h21 : (2 ^ 21 : ℕ) ≤ 300000 * (qInst + 3) ^ 2 :=
        le_trans (by decide : 2 ^ 21 ≤ 300000 * 9) (Nat.mul_le_mul_left 300000 h9)
      have hQTerm :
          72 * (2 ^ 40 * (q + 3) ^ 2) + 2 ^ 40 * (q + 3) ^ 2 + 1600 * (q + 3) ^ 2 ≤
          (73 * 2 ^ 40 + 1600) * (qInst + 3) ^ 2 := by
        calc 72 * (2 ^ 40 * (q + 3) ^ 2) + 2 ^ 40 * (q + 3) ^ 2 + 1600 * (q + 3) ^ 2
            = (73 * 2 ^ 40 + 1600) * (q + 3) ^ 2 := by ring
          _ ≤ (73 * 2 ^ 40 + 1600) * (qInst + 3) ^ 2 := Nat.mul_le_mul_left _ hQ2Le
      calc 72 * (2 ^ 40 * (q + 3) ^ 2) + 2 ^ 40 * (q + 3) ^ 2 + 1600 * (q + 3) ^ 2 + 2 ^ 21
          ≤ (73 * 2 ^ 40 + 1600) * (qInst + 3) ^ 2 + 300000 * (qInst + 3) ^ 2 :=
            Nat.add_le_add hQTerm h21
        _ = (73 * 2 ^ 40 + 301600) * (qInst + 3) ^ 2 := by ring
        _ ≤ (1094480 * 102405120) * (qInst + 3) ^ 2 := Nat.mul_le_mul_right _ (by norm_num)
        _ = 1094480 * (102405120 * (qInst + 3) ^ 2) := by ring
    have hLPart :
        d * (2 * 2 ^ 24 * (q + 2) * (ℓ + 1)) ≤ 1094480 * (323989504 * (qInst + 3)) :=
      le_trans hEll8 (by
        calc 268435456000000 * (qInst + 3)
            ≤ (1094480 * 323989504) * (qInst + 3) := Nat.mul_le_mul_right _ (by norm_num)
          _ = 1094480 * (323989504 * (qInst + 3)) := by ring)
    calc 72 * (2 ^ 40 * (q + 3) ^ 2) + 2 ^ 40 * (q + 3) ^ 2 + 1600 * (q + 3) ^ 2 +
          d * (2 * 2 ^ 24 * (q + 2) * (ℓ + 1)) + 2 ^ 21
        = (72 * (2 ^ 40 * (q + 3) ^ 2) + 2 ^ 40 * (q + 3) ^ 2 + 1600 * (q + 3) ^ 2 + 2 ^ 21) +
            d * (2 * 2 ^ 24 * (q + 2) * (ℓ + 1)) := by ring
      _ ≤ 1094480 * (102405120 * (qInst + 3) ^ 2) + 1094480 * (323989504 * (qInst + 3)) :=
          Nat.add_le_add hQPart hLPart
      _ = 1094480 * (102405120 * (qInst + 3) ^ 2 + 323989504 * (qInst + 3)) := by ring
      _ ≤ 1094480 * sessionCostSum ℓ qep qInst := Nat.mul_le_mul_left _ hCSLB
  have hnIOMul : nIOCoeff * ((q + 3) * (nIO + 1)) ≤ 16050 * ((q + 3) * (nIO + 1)) :=
    Nat.mul_le_mul_right _ hnIOLe
  have hC154 : 154000 * c_acc ≤ 462000 * sessionCostSum ℓ qep qInst :=
    calc 154000 * c_acc
        ≤ 154000 * (3 * sessionCostSum ℓ qep qInst) := Nat.mul_le_mul_left 154000 hcAccLe
      _ = 462000 * sessionCostSum ℓ qep qInst := by ring
  have hTotalNIO :
      16230 * ((q + 3) * (nIO + 1)) + 150 * ((qInst + 3) * (nIO + 1)) ≤
      16384 * ((qInst + 3) * (nIO + 1)) :=
    calc 16230 * ((q + 3) * (nIO + 1)) + 150 * ((qInst + 3) * (nIO + 1))
        ≤ 16230 * ((qInst + 3) * (nIO + 1)) + 150 * ((qInst + 3) * (nIO + 1)) :=
          Nat.add_le_add_right (Nat.mul_le_mul_left 16230 hQM_nIO) _
      _ = 16380 * ((qInst + 3) * (nIO + 1)) := by ring
      _ ≤ 16384 * ((qInst + 3) * (nIO + 1)) := Nat.mul_le_mul_right _ (by decide)
  have hPTB' : totB ≤
      T0 + (84 * ((q + 3) * (nIO + 1)) + 1600 * (q + 3) ^ 2) +
        (462000 * sessionCostSum ℓ qep qInst + 16050 * ((q + 3) * (nIO + 1)) +
          72 * (2 ^ 40 * (q + 3) ^ 2) + d * (2 * 2 ^ 24 * (q + 2) * (ℓ + 1))) + 1000 :=
    le_trans hPTB
      (Nat.add_le_add_right
        (Nat.add_le_add (Nat.add_le_add_left hProlQ _)
          (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hC154 hnIOMul) hQd72) _)) _)
  dsimp only [nIO] at hPTB' hTopChal hTotalNIO hParts ⊢
  refine le_trans ?_ hParts
  calc (8 + totB + (q_chal * topChalStepCost w (sc + pnc) n_W nAns_W + 10)) +
        (16384 * sessionCostSum ℓ qep qInst +
          150 * ((qInst + 3) * (sessionIOBound ℓ qep n + 1)) + 2 ^ 21)
      ≤ (8 + (T0 + (84 * ((q + 3) * (sessionIOBound ℓ qep n + 1)) + 1600 * (q + 3) ^ 2) +
            (462000 * sessionCostSum ℓ qep qInst +
              16050 * ((q + 3) * (sessionIOBound ℓ qep n + 1)) +
              72 * (2 ^ 40 * (q + 3) ^ 2) + d * (2 * 2 ^ 24 * (q + 2) * (ℓ + 1))) + 1000) +
          ((96 * ((q + 3) * (sessionIOBound ℓ qep n + 1)) + 2 ^ 40 * (q + 3) ^ 2) + 10)) +
        (16384 * sessionCostSum ℓ qep qInst +
          150 * ((qInst + 3) * (sessionIOBound ℓ qep n + 1)) + 2 ^ 21) :=
        Nat.add_le_add_right
          (Nat.add_le_add (Nat.add_le_add_left hPTB' 8) (Nat.add_le_add_right hTopChal 10)) _
    _ = T0 + 478384 * sessionCostSum ℓ qep qInst +
          (72 * (2 ^ 40 * (q + 3) ^ 2) + 2 ^ 40 * (q + 3) ^ 2 + 1600 * (q + 3) ^ 2 +
            d * (2 * 2 ^ 24 * (q + 2) * (ℓ + 1)) + 2 ^ 21) +
          (16230 * ((q + 3) * (sessionIOBound ℓ qep n + 1)) +
            150 * ((qInst + 3) * (sessionIOBound ℓ qep n + 1))) + 1018 := by ring
    _ ≤ T0 + 478384 * sessionCostSum ℓ qep qInst + 1094480 * sessionCostSum ℓ qep qInst +
          16384 * ((qInst + 3) * (sessionIOBound ℓ qep n + 1)) + 8192 :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl hSlackCS) hTotalNIO) (by decide)
    _ = T0 + 1572864 * sessionCostSum ℓ qep qInst +
          16384 * ((qInst + 3) * (sessionIOBound ℓ qep n + 1)) + 8192 := by ring

private theorem coinClose_finish_le
    {ℓ qep q qInst n T0 totB stageT c_acc c_map nIOCoeff quadCoeff qStage n28 kStage cStage : ℕ}
    {j : Fin 8}
    (hℓ : ℓ < 10 ^ 6) (hqInst : q ≤ qInst)
    (hcAccLe : c_acc + c_map ≤ 3 * sessionCostSum ℓ qep qInst)
    (hnIOLe : nIOCoeff + kStage + 84 ≤ 15540) (hqdLe : quadCoeff + qStage ≤ 66)
    (hn28Le : n28 ≤ 54) (hcStageLe : cStage ≤ 40000)
    (hPTB : totB ≤ T0 + q * (84 * (sessionIOBound ℓ qep n + 1) + 1600) +
      (154000 * c_acc + nIOCoeff * ((q + 3) * (sessionIOBound ℓ qep n + 1)) +
        quadCoeff * (2 ^ 40 * (q + 3) ^ 2) + j.val * (2 * 2 ^ 24 * (q + 2) * (ℓ + 1))) + 1000)
    (hStage : stageT ≤ 218912 * c_map + qStage * (2 ^ 40 * (q + 3) ^ 2) + n28 * 2 ^ 28 * (q + 3) ^ 2 +
      3 * 2 ^ 24 * (q + 2) * (ℓ + 1) + kStage * ((q + 3) * (sessionIOBound ℓ qep n + 1)) + cStage) :
    (8 + totB + stageT) +
      (16384 * sessionCostSum ℓ qep qInst +
        150 * ((qInst + 3) * (sessionIOBound ℓ qep n + 1)) + 2 ^ 21) ≤
      sessionTimeH ℓ qep qInst T0 n := by
  let nIO := sessionIOBound ℓ qep n
  have hj8 := j.isLt
  have hℓ1 : ℓ < 1000000 := hℓ
  have hParts := sessionTimeH_ge_parts ℓ qep qInst T0 n
  have hCSLB := sessionCostSum_ge_quad_and_lin ℓ qep qInst
  have hQ2Le : (q + 3) ^ 2 ≤ (qInst + 3) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h9 : 9 ≤ (qInst + 3) ^ 2 :=
    le_trans (by norm_num : 9 = 3 ^ 2).le (Nat.pow_le_pow_left (by omega) 2)
  have hQM_nIO : (q + 3) * (nIO + 1) ≤ (qInst + 3) * (nIO + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have hProlQ : q * (84 * (nIO + 1) + 1600) ≤ 84 * ((q + 3) * (nIO + 1)) + 1600 * (q + 3) ^ 2 :=
    calc q * (84 * (nIO + 1) + 1600)
        ≤ (q + 3) * (84 * (nIO + 1) + 1600 * (q + 3)) :=
          Nat.mul_le_mul (Nat.le_add_right q 3)
            (Nat.add_le_add_left (Nat.le_mul_of_pos_right 1600 (by positivity)) _)
      _ = 84 * ((q + 3) * (nIO + 1)) + 1600 * (q + 3) ^ 2 := by ring
  have hCMul : 154000 * c_acc + 218912 * c_map ≤ 660000 * sessionCostSum ℓ qep qInst :=
    calc 154000 * c_acc + 218912 * c_map
        ≤ 220000 * c_acc + 220000 * c_map :=
          Nat.add_le_add (Nat.mul_le_mul_right _ (by decide)) (Nat.mul_le_mul_right _ (by decide))
      _ = 220000 * (c_acc + c_map) := by ring
      _ ≤ 220000 * (3 * sessionCostSum ℓ qep qInst) := Nat.mul_le_mul_left _ hcAccLe
      _ = 660000 * sessionCostSum ℓ qep qInst := by ring
  have hLPart : j.val * (2 * 2 ^ 24 * (q + 2) * (ℓ + 1)) + 3 * 2 ^ 24 * (q + 2) * (ℓ + 1) ≤
      896480 * (323989504 * (qInst + 3)) := by
    have hE1 : (2 * j.val + 3) * 2 ^ 24 * (ℓ + 1) ≤ 285212672000000 :=
      calc (2 * j.val + 3) * 2 ^ 24 * (ℓ + 1)
          ≤ (17 * 2 ^ 24) * 1000000 :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (Nat.succ_le_of_lt hℓ1)
        _ = 285212672000000 := by norm_num
    calc j.val * (2 * 2 ^ 24 * (q + 2) * (ℓ + 1)) + 3 * 2 ^ 24 * (q + 2) * (ℓ + 1)
        = ((2 * j.val + 3) * 2 ^ 24 * (ℓ + 1)) * (q + 2) := by ring
      _ ≤ 285212672000000 * (qInst + 3) := Nat.mul_le_mul hE1 (by omega)
      _ ≤ (896480 * 323989504) * (qInst + 3) := Nat.mul_le_mul_right _ (by norm_num)
      _ = 896480 * (323989504 * (qInst + 3)) := by ring
  have hSlackCS :
      (quadCoeff + qStage) * (2 ^ 40 * (q + 3) ^ 2) + n28 * 2 ^ 28 * (q + 3) ^ 2 + 1600 * (q + 3) ^ 2 +
        (j.val * (2 * 2 ^ 24 * (q + 2) * (ℓ + 1)) + 3 * 2 ^ 24 * (q + 2) * (ℓ + 1)) +
        (8 + 1000 + cStage + 2 ^ 21) ≤
      896480 * sessionCostSum ℓ qep qInst := by
    have hQPart :
        (quadCoeff + qStage) * (2 ^ 40 * (q + 3) ^ 2) + n28 * 2 ^ 28 * (q + 3) ^ 2 +
          1600 * (q + 3) ^ 2 + (8 + 1000 + cStage + 2 ^ 21) ≤
        896480 * (102405120 * (qInst + 3) ^ 2) := by
      have hConst : 8 + 1000 + cStage + 2 ^ 21 ≤ 300000 * (qInst + 3) ^ 2 :=
        le_trans (by clear * - hcStageLe; omega : 8 + 1000 + cStage + 2 ^ 21 ≤ 300000 * 9)
          (Nat.mul_le_mul_left 300000 h9)
      have hQTerm :
          (quadCoeff + qStage) * (2 ^ 40 * (q + 3) ^ 2) + n28 * 2 ^ 28 * (q + 3) ^ 2 +
            1600 * (q + 3) ^ 2 ≤ (66 * 2 ^ 40 + 54 * 2 ^ 28 + 1600) * (qInst + 3) ^ 2 :=
        calc (quadCoeff + qStage) * (2 ^ 40 * (q + 3) ^ 2) + n28 * 2 ^ 28 * (q + 3) ^ 2 +
              1600 * (q + 3) ^ 2
            ≤ 66 * (2 ^ 40 * (q + 3) ^ 2) + 54 * 2 ^ 28 * (q + 3) ^ 2 + 1600 * (q + 3) ^ 2 :=
              Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_right _ hqdLe)
                (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hn28Le))) _
          _ = (66 * 2 ^ 40 + 54 * 2 ^ 28 + 1600) * (q + 3) ^ 2 := by ring
          _ ≤ (66 * 2 ^ 40 + 54 * 2 ^ 28 + 1600) * (qInst + 3) ^ 2 := Nat.mul_le_mul_left _ hQ2Le
      calc (quadCoeff + qStage) * (2 ^ 40 * (q + 3) ^ 2) + n28 * 2 ^ 28 * (q + 3) ^ 2 +
            1600 * (q + 3) ^ 2 + (8 + 1000 + cStage + 2 ^ 21)
          ≤ (66 * 2 ^ 40 + 54 * 2 ^ 28 + 1600) * (qInst + 3) ^ 2 + 300000 * (qInst + 3) ^ 2 :=
            Nat.add_le_add hQTerm hConst
        _ = (66 * 2 ^ 40 + 54 * 2 ^ 28 + 301600) * (qInst + 3) ^ 2 := by ring
        _ ≤ (896480 * 102405120) * (qInst + 3) ^ 2 := Nat.mul_le_mul_right _ (by norm_num)
        _ = 896480 * (102405120 * (qInst + 3) ^ 2) := by ring
    calc _ = ((quadCoeff + qStage) * (2 ^ 40 * (q + 3) ^ 2) + n28 * 2 ^ 28 * (q + 3) ^ 2 +
                1600 * (q + 3) ^ 2 + (8 + 1000 + cStage + 2 ^ 21)) +
              (j.val * (2 * 2 ^ 24 * (q + 2) * (ℓ + 1)) + 3 * 2 ^ 24 * (q + 2) * (ℓ + 1)) := by ring
      _ ≤ 896480 * (102405120 * (qInst + 3) ^ 2) + 896480 * (323989504 * (qInst + 3)) :=
          Nat.add_le_add hQPart hLPart
      _ = 896480 * (102405120 * (qInst + 3) ^ 2 + 323989504 * (qInst + 3)) := by ring
      _ ≤ 896480 * sessionCostSum ℓ qep qInst := Nat.mul_le_mul_left _ hCSLB
  have hTotalNIO :
      (nIOCoeff + kStage + 84) * ((q + 3) * (nIO + 1)) + 150 * ((qInst + 3) * (nIO + 1)) ≤
      16384 * ((qInst + 3) * (nIO + 1)) :=
    calc _ ≤ 15540 * ((qInst + 3) * (nIO + 1)) + 150 * ((qInst + 3) * (nIO + 1)) :=
          Nat.add_le_add_right (Nat.mul_le_mul hnIOLe hQM_nIO) _
      _ = 15690 * ((qInst + 3) * (nIO + 1)) := by ring
      _ ≤ 16384 * ((qInst + 3) * (nIO + 1)) := Nat.mul_le_mul_right _ (by decide)
  have hPTB' := le_trans hPTB (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left hProlQ _) _) _)
  dsimp only [nIO] at hPTB' hTotalNIO hParts ⊢
  refine le_trans ?_ hParts
  calc (8 + totB + stageT) +
        (16384 * sessionCostSum ℓ qep qInst +
          150 * ((qInst + 3) * (sessionIOBound ℓ qep n + 1)) + 2 ^ 21)
      ≤ (8 + (T0 + (84 * ((q + 3) * (sessionIOBound ℓ qep n + 1)) + 1600 * (q + 3) ^ 2) +
            (154000 * c_acc + nIOCoeff * ((q + 3) * (sessionIOBound ℓ qep n + 1)) +
              quadCoeff * (2 ^ 40 * (q + 3) ^ 2) + j.val * (2 * 2 ^ 24 * (q + 2) * (ℓ + 1))) + 1000) +
          (218912 * c_map + qStage * (2 ^ 40 * (q + 3) ^ 2) + n28 * 2 ^ 28 * (q + 3) ^ 2 +
            3 * 2 ^ 24 * (q + 2) * (ℓ + 1) +
            kStage * ((q + 3) * (sessionIOBound ℓ qep n + 1)) + cStage)) +
        (16384 * sessionCostSum ℓ qep qInst +
          150 * ((qInst + 3) * (sessionIOBound ℓ qep n + 1)) + 2 ^ 21) :=
        Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left hPTB' 8) hStage) _
    _ = T0 + (154000 * c_acc + 218912 * c_map) + 16384 * sessionCostSum ℓ qep qInst +
          ((quadCoeff + qStage) * (2 ^ 40 * (q + 3) ^ 2) + n28 * 2 ^ 28 * (q + 3) ^ 2 +
            1600 * (q + 3) ^ 2 +
            (j.val * (2 * 2 ^ 24 * (q + 2) * (ℓ + 1)) + 3 * 2 ^ 24 * (q + 2) * (ℓ + 1)) +
            (8 + 1000 + cStage + 2 ^ 21)) +
          ((nIOCoeff + kStage + 84) * ((q + 3) * (sessionIOBound ℓ qep n + 1)) +
            150 * ((qInst + 3) * (sessionIOBound ℓ qep n + 1))) + 0 := by ring
    _ ≤ T0 + 660000 * sessionCostSum ℓ qep qInst + 16384 * sessionCostSum ℓ qep qInst +
          896480 * sessionCostSum ℓ qep qInst +
          16384 * ((qInst + 3) * (sessionIOBound ℓ qep n + 1)) + 8192 :=
        Nat.add_le_add
          (Nat.add_le_add
            (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left hCMul T0) _) hSlackCS)
            hTotalNIO)
          (by decide)
    _ = T0 + 1572864 * sessionCostSum ℓ qep qInst +
          16384 * ((qInst + 3) * (sessionIOBound ℓ qep n + 1)) + 8192 := by ring

private theorem coinPhaseCost_bound {w cOff T₁ : ℕ} {qs : CoinPhaseQSpec}
    (hw192 : w ≤ 192) (hcOff : cOff ≤ 55) (hb : qs.bPrimWords ≤ 512) :
    coinPhaseCost w cOff T₁ qs ≤ 3 * T₁ + 20000 * qs.qPrim + 36 * qs.wPrimExtra + 20 := by
  unfold coinPhaseCost
  have hG : 36 * qs.bPrimWords + 2 * w + 2 * (cOff + 1) + 200 ≤ 20000 := by omega
  have := Nat.mul_le_mul_left qs.qPrim hG; omega

theorem chainCloseCoin1_time_le
    {w ℓ qep q qInst n n_red T0 totB cBase n_in qF c_acc c_map nIOCoeff quadCoeff
      tInit tStep tFin : ℕ}
    {j : Fin 8} {inMode : StageInMode}
    {Q_init Q_step Q_fin : CoinPhaseQSpec}
    (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6) (hqInst : q ≤ qInst)
    (hnRed : n_red ≤ sessionIOBound ℓ qep n) (hCBLe : cBase ≤ 50)
    (hqFLe : qF ≤ q + 2) (hInStepLe : stageInStepBound w inMode ≤ 30000)
    (hbI : Q_init.bPrimWords ≤ 512) (hbS : Q_step.bPrimWords ≤ 512) (hbF : Q_fin.bPrimWords ≤ 512)
    (hQP : Q_init.qPrim + qF * Q_step.qPrim + Q_fin.qPrim ≤ c_map)
    (hwEx : Q_init.wPrimExtra + qF * Q_step.wPrimExtra + Q_fin.wPrimExtra ≤
      64 * c_map + 4 * (qF + 1) * (n_red + 1))
    (hTBnd : tInit + qF * tStep + tFin ≤ sessPhaseTimeStd ℓ q qF c_map n_red)
    (hnInSplit : n_in ≤ 4 * sessionIOBound ℓ qep n + 2 ^ 28 * (q + 3))
    (hcAccLe : c_acc + c_map ≤ 3 * sessionCostSum ℓ qep qInst)
    (hnIOLe : nIOCoeff ≤ 9000) (hqdLe : quadCoeff ≤ 36)
    (hPTB : totB ≤ T0 + q * (84 * (sessionIOBound ℓ qep n + 1) + 1600) +
      (154000 * c_acc + nIOCoeff * ((q + 3) * (sessionIOBound ℓ qep n + 1)) +
        quadCoeff * (2 ^ 40 * (q + 3) ^ 2) + j.val * (2 * 2 ^ 24 * (q + 2) * (ℓ + 1))) + 1000) :
    (8 + totB +
      (1 + stageInStepBound w inMode + coinPhaseCost w (cBase + 2) tInit Q_init +
        qF * (21 * n_in + coinPhaseCost w (cBase + 2) tStep Q_step + 20) +
        coinPhaseCost w (cBase + 2) tFin Q_fin + 35)) +
      (16384 * sessionCostSum ℓ qep qInst +
        150 * ((qInst + 3) * (sessionIOBound ℓ qep n + 1)) + 2 ^ 21) ≤
      sessionTimeH ℓ qep qInst T0 n := by
  let nIO := sessionIOBound ℓ qep n
  have hCI := coinPhaseCost_bound (T₁ := tInit) hw192 (by omega : cBase + 2 ≤ 55) hbI
  have hCS := coinPhaseCost_bound (T₁ := tStep) hw192 (by omega : cBase + 2 ≤ 55) hbS
  have hCF := coinPhaseCost_bound (T₁ := tFin) hw192 (by omega : cBase + 2 ≤ 55) hbF
  have hMS := Nat.mul_le_mul_left qF (Nat.add_le_add_right (Nat.add_le_add_left hCS (21 * n_in)) 20)
  have hSplitS : qF * (21 * n_in + (3 * tStep + 20000 * Q_step.qPrim + 36 * Q_step.wPrimExtra + 20) + 20) =
      qF * (21 * n_in + 40) + qF * (3 * tStep) + qF * (20000 * Q_step.qPrim) +
        qF * (36 * Q_step.wPrimExtra) := by ring
  rw [hSplitS] at hMS
  have hQF_nIO : (qF + 1) * (n_red + 1) ≤ (q + 3) * (nIO + 1) :=
    Nat.mul_le_mul (by omega) (by dsimp [nIO] at hnRed ⊢; omega)
  have hPSum : 20000 * Q_init.qPrim + qF * (20000 * Q_step.qPrim) + 20000 * Q_fin.qPrim ≤ 20000 * c_map :=
    (by ring : _ = 20000 * (Q_init.qPrim + qF * Q_step.qPrim + Q_fin.qPrim)).le.trans
      (Nat.mul_le_mul_left _ hQP)
  have hTSum : 3 * tInit + qF * (3 * tStep) + 3 * tFin ≤
      196608 * c_map + 24 * (2 ^ 40 * (q + 3) ^ 2) +
        3 * 2 ^ 24 * (q + 2) * (ℓ + 1) + 3072 * ((q + 3) * (nIO + 1)) + 3072 := by
    unfold sessPhaseTimeStd at hTBnd
    calc _ = 3 * (tInit + qF * tStep + tFin) := by ring
      _ ≤ 3 * (65536 * c_map + 8 * 2 ^ 40 * (q + 3) ^ 2 +
            2 ^ 24 * (q + 2) * (ℓ + 1) + 1024 * ((qF + 1) * (n_red + 1)) + 1024) := by
          rw [← Nat.mul_assoc 1024]; exact Nat.mul_le_mul_left 3 hTBnd
      _ ≤ 3 * (65536 * c_map + 8 * 2 ^ 40 * (q + 3) ^ 2 +
            2 ^ 24 * (q + 2) * (ℓ + 1) + 1024 * ((q + 3) * (nIO + 1)) + 1024) := by gcongr
      _ = _ := by ring
  have hWSum : 36 * Q_init.wPrimExtra + qF * (36 * Q_step.wPrimExtra) + 36 * Q_fin.wPrimExtra ≤
      2304 * c_map + 144 * ((q + 3) * (nIO + 1)) := by
    calc _ = 36 * (Q_init.wPrimExtra + qF * Q_step.wPrimExtra + Q_fin.wPrimExtra) := by ring
      _ ≤ 36 * (64 * c_map + 4 * ((qF + 1) * (n_red + 1))) := by
          rw [← Nat.mul_assoc 4]; exact Nat.mul_le_mul_left 36 hwEx
      _ ≤ 36 * (64 * c_map + 4 * ((q + 3) * (nIO + 1))) := by gcongr
      _ = _ := by ring
  have hChildQ : qF * (21 * n_in + 40) ≤ 84 * ((q + 3) * (nIO + 1)) + 22 * 2 ^ 28 * (q + 3) ^ 2 := by
    have h1 : 21 * n_in + 40 ≤ 84 * (nIO + 1) + 22 * 2 ^ 28 * (q + 3) := by
      dsimp [nIO] at hnInSplit ⊢; omega
    calc _ ≤ (q + 3) * (84 * (nIO + 1) + 22 * 2 ^ 28 * (q + 3)) := Nat.mul_le_mul (by omega) h1
      _ = _ := by ring
  refine coinClose_finish_le (j := j) (qStage := 24) (n28 := 22) (kStage := 3300) (cStage := 33148)
    hℓ hqInst hcAccLe (by omega) (by omega) (by decide) (by decide) hPTB ?_
  calc _ ≤ 1 + 30000 + (3 * tInit + 20000 * Q_init.qPrim + 36 * Q_init.wPrimExtra + 20) +
          (qF * (21 * n_in + 40) + qF * (3 * tStep) + qF * (20000 * Q_step.qPrim) +
            qF * (36 * Q_step.wPrimExtra)) +
          (3 * tFin + 20000 * Q_fin.qPrim + 36 * Q_fin.wPrimExtra + 20) + 35 :=
        Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
          (Nat.add_le_add (Nat.add_le_add_left hInStepLe 1) hCI) hMS) hCF) 35
    _ = (3 * tInit + qF * (3 * tStep) + 3 * tFin) +
          (20000 * Q_init.qPrim + qF * (20000 * Q_step.qPrim) + 20000 * Q_fin.qPrim) +
          (36 * Q_init.wPrimExtra + qF * (36 * Q_step.wPrimExtra) + 36 * Q_fin.wPrimExtra) +
          qF * (21 * n_in + 40) + 30076 := by ring
    _ ≤ (196608 * c_map + 24 * (2 ^ 40 * (q + 3) ^ 2) +
            3 * 2 ^ 24 * (q + 2) * (ℓ + 1) + 3072 * ((q + 3) * (nIO + 1)) + 3072) +
          20000 * c_map + (2304 * c_map + 144 * ((q + 3) * (nIO + 1))) +
          (84 * ((q + 3) * (nIO + 1)) + 22 * 2 ^ 28 * (q + 3) ^ 2) + 30076 :=
        Nat.add_le_add_right
          (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hTSum hPSum) hWSum) hChildQ) 30076
    _ = _ := by dsimp only [nIO]; ring

theorem chainCloseCoin2_time_le
    {w ℓ qep q qInst n n_red T0 totB cBase n_in nAns_in qF c_acc c_map nIOCoeff quadCoeff
      tInit tPre tRes tPost tCD tFin : ℕ}
    {j : Fin 8} {inMode : StageInMode}
    {Q_init Q_pre Q_res Q_post Q_cd Q_fin : CoinPhaseQSpec}
    (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6) (hqInst : q ≤ qInst)
    (hnRed : n_red ≤ sessionIOBound ℓ qep n) (hCBLe : cBase ≤ 50)
    (hqFLe : qF ≤ q + 2) (hInStepLe : stageInStepBound w inMode ≤ 30000)
    (hbI : Q_init.bPrimWords ≤ 512) (hbPr : Q_pre.bPrimWords ≤ 512)
    (hbR : Q_res.bPrimWords ≤ 512) (hbPo : Q_post.bPrimWords ≤ 512)
    (hbC : Q_cd.bPrimWords ≤ 512) (hbF : Q_fin.bPrimWords ≤ 512)
    (hQP : Q_init.qPrim + qF * Q_pre.qPrim + Q_res.qPrim +
      qF * Q_post.qPrim + Q_cd.qPrim + Q_fin.qPrim ≤ c_map)
    (hwEx : Q_init.wPrimExtra + qF * Q_pre.wPrimExtra + Q_res.wPrimExtra +
      qF * Q_post.wPrimExtra + Q_cd.wPrimExtra + Q_fin.wPrimExtra ≤
      64 * c_map + 4 * (qF + 1) * (n_red + 1))
    (hTBnd : tInit + qF * tPre + tRes + qF * tPost + tCD + tFin ≤
      sessPhaseTimePrg2 ℓ q qF c_map n_red)
    (hnInSplit : n_in ≤ 4 * sessionIOBound ℓ qep n + 2 ^ 28 * (q + 3))
    (hnAnsInSplit : nAns_in ≤ 2 ^ 28 * (q + 3))
    (hcAccLe : c_acc + c_map ≤ 3 * sessionCostSum ℓ qep qInst)
    (hnIOLe : nIOCoeff ≤ 9000) (hqdLe : quadCoeff ≤ 60)
    (hPTB : totB ≤ T0 + q * (84 * (sessionIOBound ℓ qep n + 1) + 1600) +
      (154000 * c_acc + nIOCoeff * ((q + 3) * (sessionIOBound ℓ qep n + 1)) +
        quadCoeff * (2 ^ 40 * (q + 3) ^ 2) + j.val * (2 * 2 ^ 24 * (q + 2) * (ℓ + 1))) + 1000) :
    (8 + totB +
      (3 + stageInStepBound w inMode + coinPhaseCost w (cBase + 5) tInit Q_init +
        qF * (21 * n_in + coinPhaseCost w (cBase + 5) tPre Q_pre + 11 * nAns_in + 45) +
        (10 + coinPhaseCost w (cBase + 5) tRes Q_res) +
        qF * (21 * n_in + coinPhaseCost w (cBase + 5) tPost Q_post + 20) +
        25 + coinPhaseCost w (cBase + 5) tCD Q_cd +
        coinPhaseCost w (cBase + 5) tFin Q_fin + 20)) +
      (16384 * sessionCostSum ℓ qep qInst +
        150 * ((qInst + 3) * (sessionIOBound ℓ qep n + 1)) + 2 ^ 21) ≤
      sessionTimeH ℓ qep qInst T0 n := by
  let nIO := sessionIOBound ℓ qep n
  have hCI  := coinPhaseCost_bound (T₁ := tInit) hw192 (by omega : cBase + 5 ≤ 55) hbI
  have hCPr := coinPhaseCost_bound (T₁ := tPre) hw192 (by omega : cBase + 5 ≤ 55) hbPr
  have hCR  := coinPhaseCost_bound (T₁ := tRes) hw192 (by omega : cBase + 5 ≤ 55) hbR
  have hCPo := coinPhaseCost_bound (T₁ := tPost) hw192 (by omega : cBase + 5 ≤ 55) hbPo
  have hCCD := coinPhaseCost_bound (T₁ := tCD) hw192 (by omega : cBase + 5 ≤ 55) hbC
  have hCF  := coinPhaseCost_bound (T₁ := tFin) hw192 (by omega : cBase + 5 ≤ 55) hbF
  have hMPr := Nat.mul_le_mul_left qF
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left hCPr (21 * n_in)) (11 * nAns_in)) 45)
  have hMPo := Nat.mul_le_mul_left qF (Nat.add_le_add_right (Nat.add_le_add_left hCPo (21 * n_in)) 20)
  have hSplitPr : qF * (21 * n_in + (3 * tPre + 20000 * Q_pre.qPrim + 36 * Q_pre.wPrimExtra + 20) + 11 * nAns_in + 45) =
      qF * (21 * n_in + 11 * nAns_in + 65) + qF * (3 * tPre) +
        qF * (20000 * Q_pre.qPrim) + qF * (36 * Q_pre.wPrimExtra) := by ring
  have hSplitPo : qF * (21 * n_in + (3 * tPost + 20000 * Q_post.qPrim + 36 * Q_post.wPrimExtra + 20) + 20) =
      qF * (21 * n_in + 40) + qF * (3 * tPost) + qF * (20000 * Q_post.qPrim) +
        qF * (36 * Q_post.wPrimExtra) := by ring
  rw [hSplitPr] at hMPr; rw [hSplitPo] at hMPo
  have hQF_nIO : (qF + 1) * (n_red + 1) ≤ (q + 3) * (nIO + 1) :=
    Nat.mul_le_mul (by omega) (by dsimp [nIO] at hnRed ⊢; omega)
  have hPSum : 20000 * Q_init.qPrim + qF * (20000 * Q_pre.qPrim) + 20000 * Q_res.qPrim +
      qF * (20000 * Q_post.qPrim) + 20000 * Q_cd.qPrim + 20000 * Q_fin.qPrim ≤ 20000 * c_map :=
    (by ring : _ = 20000 * (Q_init.qPrim + qF * Q_pre.qPrim + Q_res.qPrim +
      qF * Q_post.qPrim + Q_cd.qPrim + Q_fin.qPrim)).le.trans (Nat.mul_le_mul_left _ hQP)
  have hTSum : 3 * tInit + qF * (3 * tPre) + 3 * tRes + qF * (3 * tPost) + 3 * tCD + 3 * tFin ≤
      196608 * c_map + 6 * (2 ^ 40 * (q + 3) ^ 2) +
        3 * 2 ^ 24 * (q + 2) * (ℓ + 1) + 6144 * ((q + 3) * (nIO + 1)) + 6144 := by
    unfold sessPhaseTimePrg2 at hTBnd
    calc _ = 3 * (tInit + qF * tPre + tRes + qF * tPost + tCD + tFin) := by ring
      _ ≤ 3 * (65536 * c_map + 2 * 2 ^ 40 * (q + 3) ^ 2 +
            2 ^ 24 * (q + 2) * (ℓ + 1) + 2048 * ((qF + 1) * (n_red + 1)) + 2048) := by
          rw [← Nat.mul_assoc 2048]; exact Nat.mul_le_mul_left 3 hTBnd
      _ ≤ 3 * (65536 * c_map + 2 * 2 ^ 40 * (q + 3) ^ 2 +
            2 ^ 24 * (q + 2) * (ℓ + 1) + 2048 * ((q + 3) * (nIO + 1)) + 2048) := by gcongr
      _ = _ := by ring
  have hWSum : 36 * Q_init.wPrimExtra + qF * (36 * Q_pre.wPrimExtra) +
        36 * Q_res.wPrimExtra + qF * (36 * Q_post.wPrimExtra) +
        36 * Q_cd.wPrimExtra + 36 * Q_fin.wPrimExtra ≤
      2304 * c_map + 144 * ((q + 3) * (nIO + 1)) := by
    calc _ = 36 * (Q_init.wPrimExtra + qF * Q_pre.wPrimExtra + Q_res.wPrimExtra +
            qF * Q_post.wPrimExtra + Q_cd.wPrimExtra + Q_fin.wPrimExtra) := by ring
      _ ≤ 36 * (64 * c_map + 4 * ((qF + 1) * (n_red + 1))) := by
          rw [← Nat.mul_assoc 4]; exact Nat.mul_le_mul_left 36 hwEx
      _ ≤ 36 * (64 * c_map + 4 * ((q + 3) * (nIO + 1))) := by gcongr
      _ = _ := by ring
  have hChildQ : qF * (42 * n_in + 11 * nAns_in + 105) ≤
      168 * ((q + 3) * (nIO + 1)) + 54 * 2 ^ 28 * (q + 3) ^ 2 := by
    have h1 : 42 * n_in + 11 * nAns_in + 105 ≤ 168 * (nIO + 1) + 54 * 2 ^ 28 * (q + 3) := by
      dsimp [nIO] at hnInSplit ⊢; omega
    calc _ ≤ (q + 3) * (168 * (nIO + 1) + 54 * 2 ^ 28 * (q + 3)) := Nat.mul_le_mul (by omega) h1
      _ = _ := by ring
  refine coinClose_finish_le (j := j) (qStage := 6) (n28 := 54) (kStage := 6456) (cStage := 36282)
    hℓ hqInst hcAccLe (by omega) (by omega) (by decide) (by decide) hPTB ?_
  calc _ ≤ 3 + 30000 + (3 * tInit + 20000 * Q_init.qPrim + 36 * Q_init.wPrimExtra + 20) +
          (qF * (21 * n_in + 11 * nAns_in + 65) + qF * (3 * tPre) +
            qF * (20000 * Q_pre.qPrim) + qF * (36 * Q_pre.wPrimExtra)) +
          (10 + (3 * tRes + 20000 * Q_res.qPrim + 36 * Q_res.wPrimExtra + 20)) +
          (qF * (21 * n_in + 40) + qF * (3 * tPost) + qF * (20000 * Q_post.qPrim) +
            qF * (36 * Q_post.wPrimExtra)) +
          25 + (3 * tCD + 20000 * Q_cd.qPrim + 36 * Q_cd.wPrimExtra + 20) +
          (3 * tFin + 20000 * Q_fin.qPrim + 36 * Q_fin.wPrimExtra + 20) + 20 :=
        Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right
          (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
            (Nat.add_le_add (Nat.add_le_add_left hInStepLe 3) hCI) hMPr)
            (Nat.add_le_add_left hCR 10)) hMPo) 25) hCCD) hCF) 20
    _ = (3 * tInit + qF * (3 * tPre) + 3 * tRes + qF * (3 * tPost) + 3 * tCD + 3 * tFin) +
          (20000 * Q_init.qPrim + qF * (20000 * Q_pre.qPrim) + 20000 * Q_res.qPrim +
            qF * (20000 * Q_post.qPrim) + 20000 * Q_cd.qPrim + 20000 * Q_fin.qPrim) +
          (36 * Q_init.wPrimExtra + qF * (36 * Q_pre.wPrimExtra) + 36 * Q_res.wPrimExtra +
            qF * (36 * Q_post.wPrimExtra) + 36 * Q_cd.wPrimExtra + 36 * Q_fin.wPrimExtra) +
          qF * (42 * n_in + 11 * nAns_in + 105) + 30138 := by ring
    _ ≤ (196608 * c_map + 6 * (2 ^ 40 * (q + 3) ^ 2) +
            3 * 2 ^ 24 * (q + 2) * (ℓ + 1) + 6144 * ((q + 3) * (nIO + 1)) + 6144) +
          20000 * c_map + (2304 * c_map + 144 * ((q + 3) * (nIO + 1))) +
          (168 * ((q + 3) * (nIO + 1)) + 54 * 2 ^ 28 * (q + 3) ^ 2) + 30138 :=
        Nat.add_le_add_right
          (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hTSum hPSum) hWSum) hChildQ) 30138
    _ = _ := by dsimp only [nIO]; ring

end SharedArithAndHelpers

/-! ## §2. Parametric `SessMixDriver` & Unified `35`-Leaf `sessMixMapsPurePreds_gen` -/

section MixDriver

/-- Abstract `8`-hop Session chain driver unifying `BankedSessionChain` (`ChainNode` / `ChainCloser`)
and `PrefixChainEnvGuard` (`HybChainNode` / `hybGuardClose*`) so all `35` leaves of
`SessMixMapsPurePreds` are assembled once. -/
structure SessMixDriver
    {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (Ctx Y : Type) (P_args : SessPrimArgs ℓ Pt)
    (w n qep q qInst n_red nAns_sess slotWords : ℕ)
    (oa_ext : ProbComp Y)
    (idA_ext idB_ext : Y → IdentityKey) (s_ext : Y → BitVec 256) (A_ext : Y → SessAdv ℓ)
    (P_out : SessLeafPreds Pt ℓ) (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ)
    {P : StageRelocPolicy} (B : SessRelocBudget P) where
  hLawPt : LawfulBitCodec Pt
  hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512
  hWin : RAMWordWindow w
  hℓ : ℓ < 10 ^ 6
  hqInst : q ≤ qInst
  hnRed : n_red ≤ sessionIOBound ℓ qep n
  G_geom : BankGeom w slotWords
  hSlot768 : wordsFor w 768 ≤ slotWords
  ctxOf : Ctx → PrefixCtx
  f_ctx : Y → Ctx
  hCtxEq : ∀ y ∈ support oa_ext, ctxOf (f_ctx y) = (idA_ext y, idB_ext y, s_ext y)
  Node : ∀ {ιG : Type} (G : OracleSpec.{0, 0} ιG) [BitCodec G.Domain]
    [BitCodec (Σ q : G.Domain, G.Range q)] [OracleRangeCodec G],
    (G.Domain → ℕ) → ℕ → (G.Domain → Prop) →
    ∀ (aIn : Type) [BitCodec aIn], ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ →
    (Y → aIn → OracleComp (unifSpec + G) Bool) → Prop
  NodeHonest : ∀ {ιG : Type} (G : OracleSpec.{0, 0} ιG) [BitCodec G.Domain]
    [BitCodec (Σ q : G.Domain, G.Range q)] [OracleRangeCodec G],
    (G.Domain → ℕ) → ℕ → (G.Domain → Prop) →
    ∀ (aIn : Type) [BitCodec aIn], ℕ → ((gq : G.Domain) → G.Range gq → Prop) →
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (Y → aIn → OracleComp (unifSpec + G) Bool) → Prop
  toHonest : ∀ {ιG : Type} {G : OracleSpec.{0, 0} ιG} [BitCodec G.Domain]
    [BitCodec (Σ q : G.Domain, G.Range q)] [OracleRangeCodec G]
    {ansG : G.Domain → ℕ} {n_G : ℕ} {qPred : G.Domain → Prop}
    {aIn : Type} [BitCodec aIn] {outInLen d q_game c_acc nIOCoeff quadCoeff instrAcc : ℕ}
    {A_sem : Y → aIn → OracleComp (unifSpec + G) Bool}
    (ansPred : (gq : G.Domain) → G.Range gq → Prop),
    Node G ansG n_G qPred aIn outInLen d q_game c_acc nIOCoeff quadCoeff instrAcc A_sem →
    NodeHonest G ansG n_G qPred aIn outInLen ansPred d q_game c_acc nIOCoeff quadCoeff instrAcc A_sem
  mono : ∀ {ιG : Type} {G : OracleSpec.{0, 0} ιG} [BitCodec G.Domain]
    [BitCodec (Σ q : G.Domain, G.Range q)] [OracleRangeCodec G]
    {ansG : G.Domain → ℕ} {n_G : ℕ} {qPred : G.Domain → Prop}
    {aIn : Type} [BitCodec aIn]
    {outInLen d q_game c_acc nIOCoeff nIOCoeff' quadCoeff quadCoeff' instrAcc instrAcc' : ℕ}
    {A_sem : Y → aIn → OracleComp (unifSpec + G) Bool},
    Node G ansG n_G qPred aIn outInLen d q_game c_acc nIOCoeff quadCoeff instrAcc A_sem →
    nIOCoeff ≤ nIOCoeff' → quadCoeff ≤ quadCoeff' → instrAcc ≤ instrAcc' →
    Node G ansG n_G qPred aIn outInLen d q_game c_acc nIOCoeff' quadCoeff' instrAcc' A_sem
  ansSess : (SessG ℓ).Domain → ℕ := fun _ => nAns_sess
  base : Node (SessG ℓ) ansSess n_red (fun _ => True) Unit 0 0 q 0 0 0 0
    (fun y () => A_ext y)
  refuse :
    Node (SessG ℓ) ansSess n_red (fun _ => True) Unit 0 0 q 0 0 0 0
      (fun y () => A_ext y) →
    NodeHonest (SessG ℓ) ansSess n_red (fun _ => True) Unit 0
      (SessHonestAns (sessRefuseCtCap ℓ) w)
      1 q 0 283 1 B.refuseInstr (fun y () => refuseCorrB0 (A_ext y))
  step1 : ∀ {ιG ιW : Type} {G_in : OracleSpec.{0, 0} ιG} {G_out : OracleSpec.{0, 0} ιW}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)] [OracleRangeCodec G_out]
    [∀ t, Inhabited (G_out t)]
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansG_out : G_out.Domain → ℕ} {n_out nAns_out : ℕ} {qPredOut : G_out.Domain → Prop}
    {In aIn outIn : Type} [BitCodec In] [BitCodec aIn] [BitCodec outIn]
    {ansPredIn : (gq : G_in.Domain) → G_in.Range gq → Prop}
    {c_acc nIOCoeff quadCoeff instrAcc qF qOut c_map tBudget outInLen capB capI : ℕ}
    {R : OracleRAMTransducer} {A_sem : Y → aIn → OracleComp (unifSpec + G_in) Bool}
    (_hLawOut : LawfulBitCodec G_out.Domain) (_hNEOut : ShortAnsNonemptyAt G_out ansG_out)
    (dIn : In) (dA : aIn) (j : Fin 8) (k_io quad_in m_in m_out m_ans : ℕ)
    (toIn : Ctx → outIn → In) (inMode : StageInMode) (paMode : PassAInMode),
    NodeHonest G_in ansG_in n_in qPredIn aIn paMode.bitLen ansPredIn j.val qF c_acc nIOCoeff
      quadCoeff instrAcc A_sem →
    n_in ≤ 8 * sessionIOBound ℓ qep n + 256 * ℓ + 2 ^ 29 * (q + 3) →
    n_in ≤ m_in * sessionIOBound ℓ qep n + 2 ^ 28 * (q + 3) →
    (∀ gq : G_out.Domain, qPredOut gq → (BitCodec.encode gq).length ≤ n_out → ansG_out gq ≤ nAns_out) →
    n_out + nAns_out ≤ 8 * sessionIOBound ℓ qep n + 256 * ℓ + 2 ^ 29 * (q + 3) →
    n_out ≤ m_out * sessionIOBound ℓ qep n + 2 ^ 28 * (q + 3) →
    nAns_out ≤ m_ans * sessionIOBound ℓ qep n + 2 ^ 28 * (q + 3) →
    qF ≤ q + 2 → k_io ≤ 2048 → quad_in ≤ 8 → c_map ≤ sessionCostSum ℓ qep qInst →
    tBudget ≤ 65536 * c_map + quad_in * 2 ^ 40 * (q + 3) ^ 2 +
      2 ^ 24 * (q + 2) * (ℓ + 1) + k_io * (qF + 1) * (n_red + 1) + 1024 →
    StageInFits w slotWords j.val inMode → StageInSmall w slotWords inMode →
    stageInCodeLen w inMode ≤ 60 → stageInStepBound w inMode ≤ 30000 →
    (∀ (o : Ctx) (x_out : outIn) (mem : ℕ → ℕ),
      unpackWords w mem (ctxSlotAddr w slotWords) (BitCodec.encode (ctxOf o)).length =
        BitCodec.encode (ctxOf o) →
      unpackWords w mem (upGQSlot w slotWords (j.val + 1)) outInLen = BitCodec.encode x_out →
      stageInBits w slotWords mem inMode = BitCodec.encode (toIn o x_out)) →
    (∀ (o : Ctx) (x_out : outIn), (BitCodec.encode (toIn o x_out)).length ≤ 4096) →
    paMode.bitLen ≤ 256 →
    SessAdv1Spec ℓ Pt G_in G_out ansG_in n_in ansG_out n_out In aIn dA paMode
      w n_red qF qOut c_map tBudget P_args.impl R qPredIn qPredOut ansPredIn bPrim →
    capB ≤ B.tierL_B → Red1RelocCap P capB capI R →
    Node G_out ansG_out n_out qPredOut outIn outInLen (j.val + 1) qOut (c_acc + c_map)
      (nIOCoeff + (2 * k_io + 144 + m_in + 4 * (4 * m_out + 22 * m_ans)))
      (quadCoeff + (2 * quad_in + 1)) (instrAcc + capI)
      (fun y x_out =>
        runAdv P_args G_out (gameOf G_in) dIn dA w qF qOut c_map R (A_sem y) (toIn (f_ctx y) x_out))
  step2 : ∀ {ιG ιW : Type} {G_in : OracleSpec.{0, 0} ιG} {G_out : OracleSpec.{0, 0} ιW}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)] [OracleRangeCodec G_out]
    [∀ t, Inhabited (G_out t)]
    {ansG_in : G_in.Domain → ℕ} {n_in nAns_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansG_out : G_out.Domain → ℕ} {n_out nAns_out : ℕ} {qPredOut : G_out.Domain → Prop}
    {In : Type} [BitCodec In]
    {c_acc nIOCoeff quadCoeff instrAcc qF qOut c_map capB capI : ℕ}
    {R : TwoStageRAMTransducer} {A_sem : Y → Unit → OracleComp (unifSpec + G_in) Bool}
    (_hLawOut : LawfulBitCodec G_out.Domain) (_hNEOut : ShortAnsNonemptyAt G_out ansG_out)
    (dIn : In) (j : Fin 8) (toIn : Ctx → Unit → In) (inMode : StageInMode),
    Node G_in ansG_in n_in qPredIn Unit 0 j.val qF c_acc nIOCoeff quadCoeff instrAcc A_sem →
    n_in ≤ 8 * sessionIOBound ℓ qep n + 256 * ℓ + 2 ^ 29 * (q + 3) →
    n_in ≤ 4 * sessionIOBound ℓ qep n + 2 ^ 28 * (q + 3) →
    (∀ gq : G_in.Domain, (BitCodec.encode gq).length ≤ n_in → ansG_in gq ≤ nAns_in) →
    nAns_in ≤ 2 ^ 28 * (q + 3) →
    (∀ gq : G_out.Domain, qPredOut gq → (BitCodec.encode gq).length ≤ n_out → ansG_out gq ≤ nAns_out) →
    n_out + nAns_out ≤ 8 * sessionIOBound ℓ qep n + 256 * ℓ + 2 ^ 29 * (q + 3) →
    n_out ≤ 4 * sessionIOBound ℓ qep n + 2 ^ 28 * (q + 3) →
    nAns_out ≤ 2 ^ 28 * (q + 3) →
    qF ≤ q + 2 → c_map ≤ sessionCostSum ℓ qep qInst →
    StageInFits w slotWords j.val inMode → StageInSmall w slotWords inMode →
    stageInCodeLen w inMode ≤ 60 → stageInStepBound w inMode ≤ 30000 →
    (∀ (o : Ctx) (x_out : Unit) (mem : ℕ → ℕ),
      unpackWords w mem (ctxSlotAddr w slotWords) (BitCodec.encode (ctxOf o)).length =
        BitCodec.encode (ctxOf o) →
      unpackWords w mem (upGQSlot w slotWords (j.val + 1)) 0 = BitCodec.encode x_out →
      stageInBits w slotWords mem inMode = BitCodec.encode (toIn o x_out)) →
    (∀ (o : Ctx) (x_out : Unit), (BitCodec.encode (toIn o x_out)).length ≤ 4096) →
    SessAdv2Spec ℓ Pt G_in G_out ansG_in n_in ansG_out n_out In w n_red qF qOut c_map
      (sessPhaseTimeMulti ℓ q qF c_map n_red) P_args.impl R qPredIn qPredOut bPrim →
    capB ≤ B.tierL_B → Red2RelocCap P capB capI R →
    Node G_out ansG_out n_out qPredOut Unit 0 (j.val + 1) qOut (c_acc + c_map)
      (nIOCoeff + 2444) (quadCoeff + 5) (instrAcc + capI)
      (fun y () => runAdv2 P_args G_out (gameOf G_in) dIn () w qF qOut c_map R (A_sem y) (toIn (f_ctx y) ()))
  OracleCert : ∀ {ιW : Type} (W : OracleSpec.{0, 0} ιW) [BitCodec W.Domain]
    [BitCodec (Σ q : W.Domain, W.Range q)], (W.Domain → ℕ) → ℕ →
    (Y → OracleComp (unifSpec + W) Bool) → Prop
  oracleCert_congr : ∀ {ιW : Type} {W : OracleSpec.{0, 0} ιW} [BitCodec W.Domain]
    [BitCodec (Σ q : W.Domain, W.Range q)] {bW : W.Domain → ℕ} {qMax : ℕ}
    {D₁ D₂ : Y → OracleComp (unifSpec + W) Bool},
    OracleCert W bW qMax D₁ → (∀ y ∈ support oa_ext, D₁ y = D₂ y) → OracleCert W bW qMax D₂
  closeAdv : ∀ {ιW : Type} {W_leaf : OracleSpec.{0, 0} ιW} [BitCodec W_leaf.Domain]
    [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)] [OracleRangeCodec W_leaf]
    {bChal : W_leaf.Domain → ℕ} {n_W nAns_W d q_chal q_chal_max c_acc nIOCoeff quadCoeff instrAcc : ℕ}
    {A_sem : Y → Unit → OracleComp (unifSpec + W_leaf) Bool},
    Node W_leaf bChal n_W (fun _ => True) Unit 0 d q_chal c_acc nIOCoeff quadCoeff instrAcc A_sem →
    LawfulBitCodec W_leaf.Domain → ShortAnsNonemptyAt W_leaf bChal →
    (∀ (wq : W_leaf.Domain) (a : W_leaf.Range wq),
      ∃ bs, BitCodec.encode (⟨wq, a⟩ : Σ q', W_leaf.Range q') = BitCodec.encode wq ++ bs) →
    (∀ wq : W_leaf.Domain, (BitCodec.encode wq).length ≤ n_W → bChal wq ≤ nAns_W) →
    n_W + nAns_W ≤ 8 * sessionIOBound ℓ qep n + 256 * ℓ + 2 ^ 29 * (q + 3) →
    ((q_chal ≤ q + 3 ∧ n_W ≤ 4 * sessionIOBound ℓ qep n + 2 ^ 28 * (q + 3) ∧
      nAns_W ≤ 4 * sessionIOBound ℓ qep n + 2 ^ 28 * (q + 3)) ∨
     (q_chal ≤ 2 * (q + 3) ∧ n_W ≤ 4096 ∧ nAns_W ≤ 2 ^ 17)) →
    q_chal ≤ q_chal_max → c_acc ≤ 3 * sessionCostSum ℓ qep qInst →
    nIOCoeff ≤ 16050 → quadCoeff ≤ 72 → instrAcc ≤ B.maxInstr →
    OracleCert W_leaf bChal q_chal_max (fun y => A_sem y ())
  close_cka : ∀ D : Y → OracleComp (unifSpec + CkaG Pt) Bool,
    OracleCert (CkaG Pt) ckaAnsBudget (2 + 2 * q) D → P_out.cka (prefixAdvAvg oa_ext D)
  close_prng : ∀ D : Y → OracleComp (unifSpec + PrngG Pt) Bool,
    OracleCert (PrngG Pt) prngAnsBudget (min (2 + 2 * q) (q + 3)) D →
    P_out.prng (prefixAdvAvg oa_ext D)
  close_saltPrf : ∀ D : Y → OracleComp (unifSpec + SaltPrfG) Bool,
    OracleCert SaltPrfG saltPrfAnsBudget (fsQA q) D → P_out.saltPrf (prefixPrfAvg oa_ext D)
  close_multiWireOtcca :
    ∀ (D_ram D_sem : Y → OracleComp (unifSpec + MultiSlotWireGA Pt ℓ) Bool),
      OracleCert (MultiSlotWireGA Pt ℓ) (multiSlotWireAnsBudget ℓ) (fsQA q) D_ram →
      (∀ y ∈ support oa_ext,
        eqOnAnsAt (spec := MultiSlotWireGA Pt ℓ) (multiSlotWireAnsBudget ℓ) (D_ram y) (D_sem y)) →
      P_out.multiWireOtcca (prefixAdvAvg oa_ext D_sem)
  hPrepBounds : (prependIdsSlotParams ℓ w n_red).BoundsOK
  hPrepSpec : ∀ {qF : ℕ}, qF ≤ q + 2 →
    SessAdv1Spec ℓ Pt (SlotG Pt ℓ) (MultiSlotWireGA Pt ℓ) (sessSlotAnsCap ℓ)
      (sessQueryMaxSlot ℓ n_red) (multiSlotWireAnsBudget ℓ) (sessQueryMaxWire ℓ n_red)
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn w n_red qF qF 0
      (sessPhaseTimeSlot ℓ q qF 0 n_red) P_args.impl (prependIdsSlotTransducer ℓ w n_red)
      (sessSlotQPred ℓ n_red) (fun _ => True) (fun _ _ => True) bPrim
  hPrepRun : ∀ {c_acc nIOCoeff quadCoeff instrAcc : ℕ}
    {A_slot : Y → Unit → OracleComp (unifSpec + SlotG Pt ℓ) Bool},
    Node (SlotG Pt ℓ) (sessSlotAnsCap ℓ) (sessQueryMaxSlot ℓ n_red)
      (sessSlotQPred ℓ n_red) Unit 0 6 (fsQ q) c_acc nIOCoeff quadCoeff instrAcc A_slot →
    ∀ y ∈ support oa_ext,
      eqOnAnsAt (spec := MultiSlotWireGA Pt ℓ) (multiSlotWireAnsBudget ℓ)
        (runAdv P_args (MultiSlotWireGA Pt ℓ) (gameOf (SlotG Pt ℓ))
          ((defaultIdKey, defaultIdKey), ()) () w (fsQ q) (fsQ q) 0
          (prependIdsSlotTransducer ℓ w n_red) (A_slot y)
          (((ctxOf (f_ctx y)).1, (ctxOf (f_ctx y)).2.1), ()))
        (prependIdsSlot ((ctxOf (f_ctx y)).1, (ctxOf (f_ctx y)).2.1) (A_slot y ()))
  close_extractPrf : ∀ D : Y → OracleComp (unifSpec + PtPrfG Pt) Bool,
    OracleCert (PtPrfG Pt) ptPrfAnsBudget (q + 1) D → P_out.extractPrf (prefixPrfAvg oa_ext D)
  CoinCert : (Y → PRGAdversary (BitVec 256 × BitVec 256)) → Prop
  coinCert_congr : ∀ {D₁ D₂ : Y → PRGAdversary (BitVec 256 × BitVec 256)},
    CoinCert D₁ → (∀ y ∈ support oa_ext, D₁ y = D₂ y) → CoinCert D₂
  Coin1Cap : ℕ → ℕ → OracleRAMTransducer → Prop
  Coin1CloseD : ℕ → ℕ → Prop
  hCoin1Cap_of_red1 : ∀ {capB capCoinI R}, Red1CoinCap capB capCoinI R → Coin1Cap capB capCoinI R
  hCloseD_M1 : Coin1CloseD B.refuseInstr B.coin1_M1_I
  hCloseD_M2 : Coin1CloseD 0 B.coin1_M2_I
  closeCoin1 : ∀ {ιG : Type} {G_in : OracleSpec.{0, 0} ιG}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {In : Type} [BitCodec In] {ansPredIn : (gq : G_in.Domain) → G_in.Range gq → Prop}
    {c_acc nIOCoeff quadCoeff instrAcc qF c_map capB capCoinI : ℕ}
    {R : OracleRAMTransducer} {A_sem : Y → Unit → OracleComp (unifSpec + G_in) Bool}
    (dIn : BitVec 256 × BitVec 256 → In) (j : Fin 8)
    (toIn : Ctx → BitVec 256 × BitVec 256 → In) (inMode : StageInMode),
    NodeHonest G_in ansG_in n_in qPredIn Unit 0 ansPredIn j.val qF c_acc nIOCoeff quadCoeff instrAcc A_sem →
    n_in ≤ 8 * sessionIOBound ℓ qep n + 256 * ℓ + 2 ^ 29 * (q + 3) →
    n_in ≤ 4 * sessionIOBound ℓ qep n + 2 ^ 28 * (q + 3) →
    qF ≤ q + 2 → c_map ≤ sessionCostSum ℓ qep qInst →
    c_acc + c_map ≤ 3 * sessionCostSum ℓ qep qInst →
    nIOCoeff ≤ 9000 → quadCoeff ≤ 36 →
    StageInFits w slotWords j.val inMode → StageInSmall w slotWords inMode →
    stageInCodeLen w inMode ≤ 60 → stageInStepBound w inMode ≤ 30000 →
    (∀ (o : Ctx) (rc : BitVec 256 × BitVec 256) (mem : ℕ → ℕ),
      unpackWords w mem (ctxSlotAddr w slotWords) (BitCodec.encode (ctxOf o)).length =
        BitCodec.encode (ctxOf o) →
      unpackWords w mem (topSlot28 w slotWords) 512 = BitCodec.encode rc →
      stageInBits w slotWords mem inMode = BitCodec.encode (toIn o rc)) →
    (∀ (o : Ctx) (rc : BitVec 256 × BitVec 256), (BitCodec.encode (toIn o rc)).length ≤ 4096) →
    SessCoin1Spec ℓ Pt G_in ansG_in n_in In w n_red qF c_map
      (sessPhaseTimeStd ℓ q qF c_map n_red) R qPredIn ansPredIn bPrim →
    capB ≤ B.tierL_B → Coin1Cap capB capCoinI R → Coin1CloseD instrAcc capCoinI →
    CoinCert (fun y rc =>
      runCoin P_args (gameOf G_in) (dIn rc) () w qF c_map R (A_sem y) (toIn (f_ctx y) rc))
  closeCoin2 : ∀ {ιG : Type} {G_in : OracleSpec.{0, 0} ιG}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    {ansG_in : G_in.Domain → ℕ} {n_in nAns_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {In : Type} [BitCodec In]
    {c_acc nIOCoeff quadCoeff instrAcc qF c_map capB capCoinI : ℕ}
    {R : TwoStageRAMTransducer} {A_sem : Y → Unit → OracleComp (unifSpec + G_in) Bool}
    (dIn : BitVec 256 × BitVec 256 → In) (j : Fin 8)
    (toIn : Ctx → BitVec 256 × BitVec 256 → In) (inMode : StageInMode),
    Node G_in ansG_in n_in qPredIn Unit 0 j.val qF c_acc nIOCoeff quadCoeff instrAcc A_sem →
    n_in ≤ 8 * sessionIOBound ℓ qep n + 256 * ℓ + 2 ^ 29 * (q + 3) →
    n_in ≤ 4 * sessionIOBound ℓ qep n + 2 ^ 28 * (q + 3) →
    (∀ gq : G_in.Domain, (BitCodec.encode gq).length ≤ n_in → ansG_in gq ≤ nAns_in) →
    nAns_in ≤ 2 ^ 28 * (q + 3) →
    qF ≤ q + 2 → c_map ≤ sessionCostSum ℓ qep qInst →
    c_acc + c_map ≤ 3 * sessionCostSum ℓ qep qInst →
    nIOCoeff ≤ 9000 → quadCoeff ≤ 60 →
    StageInFits w slotWords j.val inMode → StageInSmall w slotWords inMode →
    stageInCodeLen w inMode ≤ 60 → stageInStepBound w inMode ≤ 30000 →
    (∀ (o : Ctx) (rc : BitVec 256 × BitVec 256) (mem : ℕ → ℕ),
      unpackWords w mem (ctxSlotAddr w slotWords) (BitCodec.encode (ctxOf o)).length =
        BitCodec.encode (ctxOf o) →
      unpackWords w mem (topSlot28 w slotWords) 512 = BitCodec.encode rc →
      stageInBits w slotWords mem inMode = BitCodec.encode (toIn o rc)) →
    (∀ (o : Ctx) (rc : BitVec 256 × BitVec 256), (BitCodec.encode (toIn o rc)).length ≤ 4096) →
    SessCoin2Spec ℓ Pt G_in ansG_in n_in In w n_red qF c_map
      (sessPhaseTimePrg2 ℓ q qF c_map n_red) R qPredIn bPrim →
    capB ≤ B.tierL_B → Red2CoinCap capB capCoinI R →
    instrAcc ≤ B.fsDepth4Max + B.tierXS_I → capCoinI ≤ B.coin2_S_I →
    CoinCert (fun y rc =>
      runCoin2 P_args (gameOf G_in) (dIn rc) () w qF c_map R (A_sem y) (toIn (f_ctx y) rc))
  close_chainPrg : ∀ D : Y → PRGAdversary (BitVec 256 × BitVec 256),
    CoinCert D → P_out.chainPrg (prefixPrgAvg oa_ext D)
  close_rootPrg : ∀ D : Y → PRGAdversary (BitVec 256 × BitVec 256),
    CoinCert D → P_out.rootPrg (prefixPrgAvg oa_ext D)
  close_expandPrg : ∀ D : Y → PRGAdversary (BitVec 256 × BitVec 256),
    CoinCert D → P_out.expandPrg (prefixPrgAvg oa_ext D)

section DriverHelpers

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {Ctx Y : Type} {P_args : SessPrimArgs ℓ Pt}
  {w n qep q qInst n_red nAns_sess slotWords : ℕ}
  {oa_ext : ProbComp Y} {idA_ext idB_ext : Y → IdentityKey} {s_ext : Y → BitVec 256}
  {A_ext : Y → SessAdv ℓ} {P_out : SessLeafPreds Pt ℓ}
  {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ} {P : StageRelocPolicy} {B : SessRelocBudget P}
  (D : SessMixDriver Ctx Y P_args w n qep q qInst n_red nAns_sess slotWords
    oa_ext idA_ext idB_ext s_ext A_ext P_out bPrim B)

private theorem step1IdsUnit_gen
    {ιG ιW : Type} {G_in : OracleSpec.{0, 0} ιG} {G_out : OracleSpec.{0, 0} ιW}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)] [OracleRangeCodec G_out]
    [∀ t, Inhabited (G_out t)]
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansG_out : G_out.Domain → ℕ} {n_out nAns_out : ℕ} {qPredOut : G_out.Domain → Prop}
    (hLawOut : LawfulBitCodec G_out.Domain) (hNEOut : ShortAnsNonemptyAt G_out ansG_out)
    {ansPredIn : (gq : G_in.Domain) → G_in.Range gq → Prop}
    (j : Fin 8) (k_io quad_in m_in m_out m_ans : ℕ)
    {c_acc nIOCoeff quadCoeff instrAcc qF qOut c_map tBudget capB capI : ℕ}
    {R : OracleRAMTransducer} {A_sem : Y → Unit → OracleComp (unifSpec + G_in) Bool}
    (N : D.NodeHonest G_in ansG_in n_in qPredIn Unit 0 ansPredIn j.val qF c_acc nIOCoeff
      quadCoeff instrAcc A_sem)
    (hnInBuf : n_in ≤ 8 * sessionIOBound ℓ qep n + 256 * ℓ + 2 ^ 29 * (q + 3))
    (hnInSplit : n_in ≤ m_in * sessionIOBound ℓ qep n + 2 ^ 28 * (q + 3))
    (hAnsOutLe : ∀ gq : G_out.Domain, qPredOut gq → (BitCodec.encode gq).length ≤ n_out →
      ansG_out gq ≤ nAns_out)
    (hTotOutBuf : n_out + nAns_out ≤ 8 * sessionIOBound ℓ qep n + 256 * ℓ + 2 ^ 29 * (q + 3))
    (hnOutSplit : n_out ≤ m_out * sessionIOBound ℓ qep n + 2 ^ 28 * (q + 3))
    (hnAnsOutSplit : nAns_out ≤ m_ans * sessionIOBound ℓ qep n + 2 ^ 28 * (q + 3))
    (hqFLe : qF ≤ q + 2) (hkIOLe : k_io ≤ 2048) (hqInLe : quad_in ≤ 8)
    (hcMapLe : c_map ≤ sessionCostSum ℓ qep qInst)
    (htBLe : tBudget ≤ 65536 * c_map + quad_in * 2 ^ 40 * (q + 3) ^ 2 +
      2 ^ 24 * (q + 2) * (ℓ + 1) + k_io * (qF + 1) * (n_red + 1) + 1024)
    (hSpec : SessAdv1Spec ℓ Pt G_in G_out ansG_in n_in ansG_out n_out
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn w n_red qF qOut c_map tBudget
      P_args.impl R qPredIn qPredOut ansPredIn bPrim)
    (hCapBLe : capB ≤ B.tierL_B) (hRedCap : Red1RelocCap P capB capI R) :
    D.Node G_out ansG_out n_out qPredOut Unit 0 (j.val + 1) qOut (c_acc + c_map)
      (nIOCoeff + (2 * k_io + 144 + m_in + 4 * (4 * m_out + 22 * m_ans)))
      (quadCoeff + (2 * quad_in + 1)) (instrAcc + capI)
      (fun y () =>
        runAdv P_args G_out (gameOf G_in) ((defaultIdKey, defaultIdKey), ()) () w qF qOut c_map R
          (A_sem y) (((D.ctxOf (D.f_ctx y)).1, (D.ctxOf (D.f_ctx y)).2.1), ())) := by
  have hw0 : 0 < w := pos_of_ramWordWindow D.hWin
  obtain ⟨hFits512, hSmall512⟩ :=
    (sessionStageIn_fits_and_small D.G_geom D.hSlot768).2.1 j.val (le_of_lt j.isLt)
  exact D.step1 hLawOut hNEOut (outIn := Unit) (outInLen := 0)
    ((defaultIdKey, defaultIdKey), ()) () j k_io quad_in m_in m_out m_ans
    (fun o () => (((D.ctxOf o).1, (D.ctxOf o).2.1), ())) (.ctxPlusConst 512 []) .unitAIn
    N hnInBuf hnInSplit hAnsOutLe hTotOutBuf hnOutSplit hnAnsOutSplit hqFLe hkIOLe hqInLe hcMapLe
    htBLe hFits512 hSmall512
    (by rw [stageInCodeLen, packBits_nil]; decide)
    (by rw [stageInStepBound, packBits_nil]; decide)
    (fun o () _ hInit _ => by
      dsimp only [stageInBits]; rw [unpackWords_ctx512_of_ctx768 hw0 hInit]; rfl)
    (fun o () => sessionDynIn_len_unit ((D.ctxOf o).1, (D.ctxOf o).2.1))
    (by decide) hSpec hCapBLe hRedCap

private theorem step2IdsUnit_gen
    {ιG ιW : Type} {G_in : OracleSpec.{0, 0} ιG} {G_out : OracleSpec.{0, 0} ιW}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)] [OracleRangeCodec G_out]
    [∀ t, Inhabited (G_out t)]
    {ansG_in : G_in.Domain → ℕ} {n_in nAns_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansG_out : G_out.Domain → ℕ} {n_out nAns_out : ℕ} {qPredOut : G_out.Domain → Prop}
    (hLawOut : LawfulBitCodec G_out.Domain) (hNEOut : ShortAnsNonemptyAt G_out ansG_out)
    (j : Fin 8) {c_acc nIOCoeff quadCoeff instrAcc qF qOut c_map capB capI : ℕ}
    {R : TwoStageRAMTransducer} {A_sem : Y → Unit → OracleComp (unifSpec + G_in) Bool}
    (N : D.Node G_in ansG_in n_in qPredIn Unit 0 j.val qF c_acc nIOCoeff quadCoeff instrAcc A_sem)
    (hnInBuf : n_in ≤ 8 * sessionIOBound ℓ qep n + 256 * ℓ + 2 ^ 29 * (q + 3))
    (hnInSplit : n_in ≤ 4 * sessionIOBound ℓ qep n + 2 ^ 28 * (q + 3))
    (hAnsInLe : ∀ gq : G_in.Domain, (BitCodec.encode gq).length ≤ n_in → ansG_in gq ≤ nAns_in)
    (hnAnsInSplit : nAns_in ≤ 2 ^ 28 * (q + 3))
    (hAnsOutLe : ∀ gq : G_out.Domain, qPredOut gq → (BitCodec.encode gq).length ≤ n_out →
      ansG_out gq ≤ nAns_out)
    (hTotOutBuf : n_out + nAns_out ≤ 8 * sessionIOBound ℓ qep n + 256 * ℓ + 2 ^ 29 * (q + 3))
    (hnOutSplit : n_out ≤ 4 * sessionIOBound ℓ qep n + 2 ^ 28 * (q + 3))
    (hnAnsOutSplit : nAns_out ≤ 2 ^ 28 * (q + 3))
    (hqFLe : qF ≤ q + 2) (hcMapLe : c_map ≤ sessionCostSum ℓ qep qInst)
    (hSpec : SessAdv2Spec ℓ Pt G_in G_out ansG_in n_in ansG_out n_out
      ((IdentityKey × IdentityKey) × Unit) w n_red qF qOut c_map
      (sessPhaseTimeMulti ℓ q qF c_map n_red) P_args.impl R qPredIn qPredOut bPrim)
    (hCapBLe : capB ≤ B.tierL_B) (hRedCap : Red2RelocCap P capB capI R) :
    D.Node G_out ansG_out n_out qPredOut Unit 0 (j.val + 1) qOut (c_acc + c_map)
      (nIOCoeff + 2444) (quadCoeff + 5) (instrAcc + capI)
      (fun y () =>
        runAdv2 P_args G_out (gameOf G_in) ((defaultIdKey, defaultIdKey), ()) () w qF qOut c_map R
          (A_sem y) (((D.ctxOf (D.f_ctx y)).1, (D.ctxOf (D.f_ctx y)).2.1), ())) := by
  have hw0 : 0 < w := pos_of_ramWordWindow D.hWin
  obtain ⟨hFits512, hSmall512⟩ :=
    (sessionStageIn_fits_and_small D.G_geom D.hSlot768).2.1 j.val (le_of_lt j.isLt)
  exact D.step2 hLawOut hNEOut ((defaultIdKey, defaultIdKey), ()) j
    (fun o () => (((D.ctxOf o).1, (D.ctxOf o).2.1), ())) (.ctxPlusConst 512 [])
    N hnInBuf hnInSplit hAnsInLe hnAnsInSplit hAnsOutLe hTotOutBuf hnOutSplit hnAnsOutSplit
    hqFLe hcMapLe hFits512 hSmall512
    (by rw [stageInCodeLen, packBits_nil]; decide)
    (by rw [stageInStepBound, packBits_nil]; decide)
    (fun o () _ hInit _ => by
      dsimp only [stageInBits]; rw [unpackWords_ctx512_of_ctx768 hw0 hInit]; rfl)
    (fun o () => sessionDynIn_len_unit ((D.ctxOf o).1, (D.ctxOf o).2.1))
    hSpec hCapBLe hRedCap

private theorem step1IdsSeed_gen
    {ιG ιW : Type} {G_in : OracleSpec.{0, 0} ιG} {G_out : OracleSpec.{0, 0} ιW}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)] [OracleRangeCodec G_out]
    [∀ t, Inhabited (G_out t)]
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansG_out : G_out.Domain → ℕ} {n_out nAns_out : ℕ} {qPredOut : G_out.Domain → Prop}
    (hLawOut : LawfulBitCodec G_out.Domain) (hNEOut : ShortAnsNonemptyAt G_out ansG_out)
    {ansPredIn : (gq : G_in.Domain) → G_in.Range gq → Prop}
    (j : Fin 8) {c_acc nIOCoeff quadCoeff instrAcc qF qOut c_map capB capI : ℕ}
    {R : OracleRAMTransducer} {A_sem : Y → Unit → OracleComp (unifSpec + G_in) Bool}
    (N : D.NodeHonest G_in ansG_in n_in qPredIn Unit 0 ansPredIn j.val qF c_acc nIOCoeff
      quadCoeff instrAcc A_sem)
    (hnInBuf : n_in ≤ 8 * sessionIOBound ℓ qep n + 256 * ℓ + 2 ^ 29 * (q + 3))
    (hnInSplit : n_in ≤ 1 * sessionIOBound ℓ qep n + 2 ^ 28 * (q + 3))
    (hAnsOutLe : ∀ gq : G_out.Domain, qPredOut gq → (BitCodec.encode gq).length ≤ n_out →
      ansG_out gq ≤ nAns_out)
    (hTotOutBuf : n_out + nAns_out ≤ 8 * sessionIOBound ℓ qep n + 256 * ℓ + 2 ^ 29 * (q + 3))
    (hnOutSplit : n_out ≤ 0 * sessionIOBound ℓ qep n + 2 ^ 28 * (q + 3))
    (hnAnsOutSplit : nAns_out ≤ 0 * sessionIOBound ℓ qep n + 2 ^ 28 * (q + 3))
    (hqFLe : qF ≤ q + 2) (hcMapLe : c_map ≤ sessionCostSum ℓ qep qInst)
    (hSpec : SessAdv1Spec ℓ Pt G_in G_out ansG_in n_in ansG_out n_out
      ((IdentityKey × IdentityKey) × BitVec 256) Unit () .unitAIn w n_red qF qOut c_map
      (sessPhaseTimeStd ℓ q qF c_map n_red) P_args.impl R qPredIn qPredOut ansPredIn bPrim)
    (hCapBLe : capB ≤ B.tierL_B) (hRedCap : Red1RelocCap P capB capI R) :
    D.Node G_out ansG_out n_out qPredOut Unit 0 (j.val + 1) qOut (c_acc + c_map)
      (nIOCoeff + 2193) (quadCoeff + 17) (instrAcc + capI)
      (fun y () =>
        runAdv P_args G_out (gameOf G_in) ((defaultIdKey, defaultIdKey), (0 : BitVec 256)) ()
          w qF qOut c_map R (A_sem y)
          (((D.ctxOf (D.f_ctx y)).1, (D.ctxOf (D.f_ctx y)).2.1), (D.ctxOf (D.f_ctx y)).2.2)) := by
  obtain ⟨hFits768, hSmall768⟩ :=
    (sessionStageIn_fits_and_small D.G_geom D.hSlot768).2.2.1 j.val (le_of_lt j.isLt)
  exact D.step1 hLawOut hNEOut (outIn := Unit) (outInLen := 0)
    ((defaultIdKey, defaultIdKey), (0 : BitVec 256)) () j 1024 8 1 0 0
    (fun o () => (((D.ctxOf o).1, (D.ctxOf o).2.1), (D.ctxOf o).2.2)) (.ctxPlusConst 768 [])
    .unitAIn N hnInBuf hnInSplit hAnsOutLe hTotOutBuf hnOutSplit hnAnsOutSplit hqFLe
    (by decide) le_rfl hcMapLe (by unfold sessPhaseTimeStd; exact le_rfl) hFits768 hSmall768
    (by rw [stageInCodeLen, packBits_nil]; decide)
    (by rw [stageInStepBound, packBits_nil]; decide)
    (fun o () _ hInit _ => by
      rw [encode_prefixCtx_length] at hInit
      dsimp only [stageInBits]; rw [hInit, List.append_nil, encode_prefixCtx_eq]; rfl)
    (fun o () => sessionDynIn_len_bv256 ((D.ctxOf o).1, (D.ctxOf o).2.1) (D.ctxOf o).2.2)
    (by decide) hSpec hCapBLe hRedCap

private theorem closeCoin1IdsRc_gen
    {ιG : Type} {G_in : OracleSpec.{0, 0} ιG}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansPredIn : (gq : G_in.Domain) → G_in.Range gq → Prop}
    (j : Fin 8) {c_acc nIOCoeff quadCoeff instrAcc qF c_map capB capCoinI : ℕ}
    {R : OracleRAMTransducer} {A_sem : Y → Unit → OracleComp (unifSpec + G_in) Bool}
    (N : D.NodeHonest G_in ansG_in n_in qPredIn Unit 0 ansPredIn j.val qF c_acc nIOCoeff
      quadCoeff instrAcc A_sem)
    (hnInBuf : n_in ≤ 8 * sessionIOBound ℓ qep n + 256 * ℓ + 2 ^ 29 * (q + 3))
    (hnInSplit : n_in ≤ 4 * sessionIOBound ℓ qep n + 2 ^ 28 * (q + 3))
    (hqFLe : qF ≤ q + 2) (hcMapLe : c_map ≤ sessionCostSum ℓ qep qInst)
    (hcAccLe : c_acc + c_map ≤ 3 * sessionCostSum ℓ qep qInst)
    (hnIOLe : nIOCoeff ≤ 9000) (hqdLe : quadCoeff ≤ 36)
    (hSpec : SessCoin1Spec ℓ Pt G_in ansG_in n_in
      ((IdentityKey × IdentityKey) × (BitVec 256 × BitVec 256)) w n_red qF c_map
      (sessPhaseTimeStd ℓ q qF c_map n_red) R qPredIn ansPredIn bPrim)
    (hCapBLe : capB ≤ B.tierL_B) (hCap : D.Coin1Cap capB capCoinI R)
    (hCloseD : D.Coin1CloseD instrAcc capCoinI) :
    D.CoinCert (fun y rc =>
      runCoin P_args (gameOf G_in) ((defaultIdKey, defaultIdKey), rc) () w qF c_map R
        (A_sem y) (((D.ctxOf (D.f_ctx y)).1, (D.ctxOf (D.f_ctx y)).2.1), rc)) := by
  have hw0 : 0 < w := pos_of_ramWordWindow D.hWin
  obtain ⟨hFitsRc, hSmallRc⟩ :=
    (sessionStageIn_fits_and_small D.G_geom D.hSlot768).2.2.2.2.1 j.val (le_of_lt j.isLt)
  exact D.closeCoin1 (fun rc => ((defaultIdKey, defaultIdKey), rc)) j
    (fun o rc => (((D.ctxOf o).1, (D.ctxOf o).2.1), rc))
    (.ctxPlusSlot 512 (topSlot28 w slotWords) 512)
    N hnInBuf hnInSplit hqFLe hcMapLe hcAccLe hnIOLe hqdLe hFitsRc hSmallRc
    (by dsimp [stageInCodeLen]; decide) (by dsimp [stageInStepBound]; decide)
    (fun o rc _ hInit hTop => by
      dsimp only [stageInBits]; rw [unpackWords_ctx512_of_ctx768 hw0 hInit, hTop]; rfl)
    (fun o rc => sessionDynIn_len_rc ((D.ctxOf o).1, (D.ctxOf o).2.1) rc)
    hSpec hCapBLe hCap hCloseD

private theorem closeCoin1IdsSeedRc_gen
    {ιG : Type} {G_in : OracleSpec.{0, 0} ιG}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansPredIn : (gq : G_in.Domain) → G_in.Range gq → Prop}
    (j : Fin 8) {c_acc nIOCoeff quadCoeff instrAcc qF c_map capB capCoinI : ℕ}
    {R : OracleRAMTransducer} {A_sem : Y → Unit → OracleComp (unifSpec + G_in) Bool}
    (N : D.NodeHonest G_in ansG_in n_in qPredIn Unit 0 ansPredIn j.val qF c_acc nIOCoeff
      quadCoeff instrAcc A_sem)
    (hnInBuf : n_in ≤ 8 * sessionIOBound ℓ qep n + 256 * ℓ + 2 ^ 29 * (q + 3))
    (hnInSplit : n_in ≤ 4 * sessionIOBound ℓ qep n + 2 ^ 28 * (q + 3))
    (hqFLe : qF ≤ q + 2) (hcMapLe : c_map ≤ sessionCostSum ℓ qep qInst)
    (hcAccLe : c_acc + c_map ≤ 3 * sessionCostSum ℓ qep qInst)
    (hnIOLe : nIOCoeff ≤ 9000) (hqdLe : quadCoeff ≤ 36)
    (hSpec : SessCoin1Spec ℓ Pt G_in ansG_in n_in
      ((IdentityKey × IdentityKey) × (BitVec 256 × (BitVec 256 × BitVec 256)))
      w n_red qF c_map (sessPhaseTimeStd ℓ q qF c_map n_red) R qPredIn ansPredIn bPrim)
    (hCapBLe : capB ≤ B.tierL_B) (hCap : D.Coin1Cap capB capCoinI R)
    (hCloseD : D.Coin1CloseD instrAcc capCoinI) :
    D.CoinCert (fun y rc =>
      runCoin P_args (gameOf G_in) ((defaultIdKey, defaultIdKey), ((0 : BitVec 256), rc)) ()
        w qF c_map R (A_sem y)
        (((D.ctxOf (D.f_ctx y)).1, (D.ctxOf (D.f_ctx y)).2.1), ((D.ctxOf (D.f_ctx y)).2.2, rc))) := by
  obtain ⟨hFitsSRc, hSmallSRc⟩ :=
    (sessionStageIn_fits_and_small D.G_geom D.hSlot768).2.2.2.2.2 j.val (le_of_lt j.isLt)
  exact D.closeCoin1 (fun rc => ((defaultIdKey, defaultIdKey), ((0 : BitVec 256), rc))) j
    (fun o rc => (((D.ctxOf o).1, (D.ctxOf o).2.1), ((D.ctxOf o).2.2, rc)))
    (.ctxPlusSlot 768 (topSlot28 w slotWords) 512)
    N hnInBuf hnInSplit hqFLe hcMapLe hcAccLe hnIOLe hqdLe hFitsSRc hSmallSRc
    (by dsimp [stageInCodeLen]; decide) (by dsimp [stageInStepBound]; decide)
    (fun o rc _ hInit hTop => by
      rw [encode_prefixCtx_length] at hInit
      dsimp only [stageInBits]; rw [hInit, hTop, encode_prefixCtx_eq, List.append_assoc]; rfl)
    (fun o rc => sessionDynIn_len_s_rc ((D.ctxOf o).1, (D.ctxOf o).2.1) (D.ctxOf o).2.2 rc)
    hSpec hCapBLe hCap hCloseD

private theorem closeCoin2IdsRc_gen
    {ιG : Type} {G_in : OracleSpec.{0, 0} ιG}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    {ansG_in : G_in.Domain → ℕ} {n_in nAns_in : ℕ} {qPredIn : G_in.Domain → Prop}
    (j : Fin 8) {c_acc nIOCoeff quadCoeff instrAcc qF c_map capB capCoinI : ℕ}
    {R : TwoStageRAMTransducer} {A_sem : Y → Unit → OracleComp (unifSpec + G_in) Bool}
    (N : D.Node G_in ansG_in n_in qPredIn Unit 0 j.val qF c_acc nIOCoeff quadCoeff instrAcc A_sem)
    (hnInBuf : n_in ≤ 8 * sessionIOBound ℓ qep n + 256 * ℓ + 2 ^ 29 * (q + 3))
    (hnInSplit : n_in ≤ 4 * sessionIOBound ℓ qep n + 2 ^ 28 * (q + 3))
    (hAnsInLe : ∀ gq : G_in.Domain, (BitCodec.encode gq).length ≤ n_in → ansG_in gq ≤ nAns_in)
    (hnAnsInSplit : nAns_in ≤ 2 ^ 28 * (q + 3))
    (hqFLe : qF ≤ q + 2) (hcMapLe : c_map ≤ sessionCostSum ℓ qep qInst)
    (hcAccLe : c_acc + c_map ≤ 3 * sessionCostSum ℓ qep qInst)
    (hnIOLe : nIOCoeff ≤ 9000) (hqdLe : quadCoeff ≤ 60)
    (hSpec : SessCoin2Spec ℓ Pt G_in ansG_in n_in
      ((IdentityKey × IdentityKey) × (BitVec 256 × BitVec 256)) w n_red qF c_map
      (sessPhaseTimePrg2 ℓ q qF c_map n_red) R qPredIn bPrim)
    (hCapBLe : capB ≤ B.tierL_B) (hRedCap : Red2CoinCap capB capCoinI R)
    (hInstrLe : instrAcc ≤ B.fsDepth4Max + B.tierXS_I) (hCapC : capCoinI ≤ B.coin2_S_I) :
    D.CoinCert (fun y rc =>
      runCoin2 P_args (gameOf G_in) ((defaultIdKey, defaultIdKey), rc) () w qF c_map R
        (A_sem y) (((D.ctxOf (D.f_ctx y)).1, (D.ctxOf (D.f_ctx y)).2.1), rc)) := by
  have hw0 : 0 < w := pos_of_ramWordWindow D.hWin
  obtain ⟨hFitsRc, hSmallRc⟩ :=
    (sessionStageIn_fits_and_small D.G_geom D.hSlot768).2.2.2.2.1 j.val (le_of_lt j.isLt)
  exact D.closeCoin2 (fun rc => ((defaultIdKey, defaultIdKey), rc)) j
    (fun o rc => (((D.ctxOf o).1, (D.ctxOf o).2.1), rc))
    (.ctxPlusSlot 512 (topSlot28 w slotWords) 512)
    N hnInBuf hnInSplit hAnsInLe hnAnsInSplit hqFLe hcMapLe hcAccLe hnIOLe hqdLe hFitsRc hSmallRc
    (by dsimp [stageInCodeLen]; decide) (by dsimp [stageInStepBound]; decide)
    (fun o rc _ hInit hTop => by
      dsimp only [stageInBits]; rw [unpackWords_ctx512_of_ctx768 hw0 hInit, hTop]; rfl)
    (fun o rc => sessionDynIn_len_rc ((D.ctxOf o).1, (D.ctxOf o).2.1) rc)
    hSpec hCapBLe hRedCap hInstrLe hCapC

private theorem closeSmallNode_gen
    {ιW : Type} {W_leaf : OracleSpec.{0, 0} ιW}
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)] [OracleRangeCodec W_leaf]
    {bChal : W_leaf.Domain → ℕ} {n_W d q_chal q_chal_max c_acc nIOCoeff quadCoeff instrAcc : ℕ}
    {D₁ D₂ : Y → OracleComp (unifSpec + W_leaf) Bool}
    (N : D.Node W_leaf bChal n_W (fun _ => True) Unit 0 d q_chal c_acc
      nIOCoeff quadCoeff instrAcc (fun y () => D₁ y))
    (hLaw : LawfulBitCodec W_leaf.Domain) (hNE : ShortAnsNonemptyAt W_leaf bChal)
    (hSig : ∀ (wq : W_leaf.Domain) (a : W_leaf.Range wq),
      ∃ bs, BitCodec.encode (⟨wq, a⟩ : Σ q', W_leaf.Range q') = BitCodec.encode wq ++ bs)
    (hnW : n_W ≤ 4096) (hbLe : ∀ wq : W_leaf.Domain, bChal wq ≤ 2 ^ 17)
    (hq2 : q_chal ≤ 2 * (q + 3)) (hqChal : q_chal ≤ q_chal_max)
    (hcAcc : c_acc ≤ 3 * sessionCostSum ℓ qep qInst)
    (hnIO : nIOCoeff ≤ 16050) (hqd : quadCoeff ≤ 72) (hInstr : instrAcc ≤ B.maxInstr)
    (hEq : ∀ y ∈ support oa_ext, D₁ y = D₂ y) :
    D.OracleCert W_leaf bChal q_chal_max D₂ := by
  have hCaps := (sessionGameCaps_gen (q := q) D.hℓ D.hnRed).2.2.2.2.2.2
  have hTot : n_W + 2 ^ 17 ≤ 8 * sessionIOBound ℓ qep n + 256 * ℓ + 2 ^ 29 * (q + 3) :=
    le_trans (Nat.add_le_add_right hnW _) hCaps.2.2.2
  exact D.oracleCert_congr
    (D.closeAdv (nAns_W := 2 ^ 17) N hLaw hNE hSig (fun wq _ => hbLe wq) hTot
      (Or.inr ⟨hq2, hnW, le_rfl⟩) hqChal hcAcc hnIO hqd hInstr) hEq

private theorem closeMultiWireNode_gen
    {d q_chal c_acc nIOCoeff quadCoeff instrAcc : ℕ}
    {D₁ D₂ : Y → OracleComp (unifSpec + MultiSlotWireGA Pt ℓ) Bool}
    (N : D.Node (MultiSlotWireGA Pt ℓ) (multiSlotWireAnsBudget ℓ) (sessQueryMaxWire ℓ n_red)
      (fun _ => True) Unit 0 d q_chal c_acc nIOCoeff quadCoeff instrAcc (fun y () => D₁ y))
    (hqChal : q_chal ≤ fsQA q) (hcAcc : c_acc ≤ 3 * sessionCostSum ℓ qep qInst)
    (hnIO : nIOCoeff ≤ 16050) (hqd : quadCoeff ≤ 72) (hInstr : instrAcc ≤ B.maxInstr)
    (hEq : ∀ y ∈ support oa_ext,
      eqOnAnsAt (spec := MultiSlotWireGA Pt ℓ) (multiSlotWireAnsBudget ℓ) (D₁ y) (D₂ y)) :
    P_out.multiWireOtcca (prefixAdvAvg oa_ext D₂) := by
  obtain ⟨hnW, hnAnsW, hTotW⟩ := (sessionGameCaps_gen (q := q) D.hℓ D.hnRed).2.2.2.2.2.1
  have hq3 : q_chal ≤ q + 3 := by unfold fsQA at hqChal; omega
  refine D.close_multiWireOtcca D₁ D₂ ?_ hEq
  exact D.closeAdv (nAns_W := sessQueryMaxWire ℓ n_red + 9 * ℓ + 2 ^ 18) N
    (lawful_multiSlotWireGA_domain Pt ℓ D.hLawPt) (shortAnsNonemptyAt_multiSlotWireGA Pt ℓ)
    (sigmaAppend_multiSlotWireGA Pt ℓ)
    (fun gq hwq => multiSlotWireAnsBudget_le_maxWire gq hwq) hTotW (Or.inl ⟨hq3, hnW, hnAnsW⟩)
    hqChal hcAcc hnIO hqd hInstr

/-- Unified depth-`4..8` FS-AEAD PRG + salt-PRF per-slot closer handling BOTH auth and priv modes. -/
private theorem fsSlotPrgSalt_gen
    {R : SessionRAMReds}
    (hSpecs : SessionRedsPhaseSpecs ℓ Pt w n_red qep q P_args.impl R nAns_sess bPrim)
    (hCaps : SessRedsRelocCapsAt P B qep q (withZeroHop2Prg R))
    (m : ℕ) (hmLt : m < 2 * (fsQ q + maxForwardJumps + 2)) (la : Bool)
    {A_f_ctx A_f_ext : Y → FsAdv Pt ℓ}
    (N4F : D.Node (FsG Pt ℓ) (sessFsAnsCap ℓ q n_red) (sessQueryMaxFs ℓ n_red)
      (sessFsQPred ℓ n_red) Unit 0 4 (fsQ q) (3 * ratchetCostBudgetN q (qep + 1)) 6840 52
      B.fsDepth4Max (fun y () => A_f_ctx y))
    (hEqF : ∀ y ∈ support oa_ext, A_f_ctx y = A_f_ext y)
    (isAuth : Bool) :
    let M := fun y => dynSessionMapsAt P_args w q qep (idA_ext y) (idB_ext y) R
    (if isAuth then
        P_out.chainPrg (prefixPrgAvg oa_ext fun y => (M y).fs.prgRedAuth m ((M y).fs.pubRed (A_f_ext y))) ∧
        P_out.saltPrf (prefixPrfAvg oa_ext fun y =>
          (M y).fs.lSaltRed ((M y).fs.slotSaltRed m ((M y).fs.multiRedAuth la ((M y).fs.pubRed (A_f_ext y)))))
      else
        P_out.chainPrg (prefixPrgAvg oa_ext fun y => (M y).fs.prgRedZero m ((M y).fs.pubRed (A_f_ext y))) ∧
        P_out.saltPrf (prefixPrfAvg oa_ext fun y =>
          (M y).fs.lSaltRed ((M y).fs.slotSaltRed m ((M y).fs.multiRed la ((M y).fs.pubRed (A_f_ext y)))))) := by
  intro M
  let M_ctx := fun y =>
    dynSessionMapsAt P_args w q qep (D.ctxOf (D.f_ctx y)).1 (D.ctxOf (D.f_ctx y)).2.1 R
  have hMCtx : ∀ y ∈ support oa_ext, M_ctx y = M y := fun y hy => by
    dsimp only [M_ctx, M]; rw [D.hCtxEq y hy]
  obtain ⟨_, hcAdp, hcFs, _, _, _, hc311, hc331⟩ :=
    sessionLayerBudgets_le (ℓ := ℓ) (qep := qep) D.hqInst
  have hc331' :
      3 * ratchetCostBudgetN q (qep + 1) + ratchetFsAdapterBudgetN (fsQ q) (qep + 1) +
        fsRatchetCostBudgetN (fsQ q) (qep + 1) + ratchetFsAdapterBudgetN (fsQ q) (qep + 1) +
        ratchetFsAdapterBudgetN (fsQ q) (qep + 1) ≤
      3 * sessionCostSum ℓ qep qInst :=
    le_trans (by exact (by ring : _ = _).le) hc331
  have hMonoB := B.hMono_B
  have hXS_B : B.tierXS_B ≤ B.tierL_B := by omega
  have hS_B : B.tierS_B ≤ B.tierL_B := by omega
  have hMaxInstr : B.fsDepth4Max + B.tierXS_I + B.tierS_I + B.tierXS_I + B.tierXS_I ≤ B.maxInstr := by
    unfold SessRelocBudget.maxInstr SessRelocBudget.fsDepth4Max; omega
  have hGCaps := sessionGameCaps_gen (q := q) D.hℓ D.hnRed
  obtain ⟨hnFsB, hnFsH, _, _⟩ := hGCaps.2.2.1
  obtain ⟨hnPubB, hnPubH, hnAnsPub0, hTotPub⟩ := hGCaps.2.2.2.1
  obtain ⟨hnSlotB, hnSlotH, hnAnsSlot0, hTotSlot⟩ := hGCaps.2.2.2.2.1
  have hSaltOut0 : sessQueryMaxSaltPrf ≤ 0 * sessionIOBound ℓ qep n + 2 ^ 28 * (q + 3) :=
    le_trans (by unfold sessQueryMaxSaltPrf; decide) hGCaps.2.2.2.2.2.2.2.1
  have hAns217 : (2 ^ 17 : ℕ) ≤ 0 * sessionIOBound ℓ qep n + 2 ^ 28 * (q + 3) :=
    hGCaps.2.2.2.2.2.2.2.2.1
  have hCap5 : 4096 + 2 ^ 17 ≤ 8 * sessionIOBound ℓ qep n + 256 * ℓ + 2 ^ 29 * (q + 3) :=
    hGCaps.2.2.2.2.2.2.2.2.2
  have hnAnsPub : sessPubAnsMax ℓ q ≤ 2 ^ 28 * (q + 3) := by simpa using hnAnsPub0
  have hnAnsSlot : sessSlotAnsMax ℓ ≤ 2 ^ 28 * (q + 3) := by simpa using hnAnsSlot0
  have hFsQ_le : fsQ q ≤ q + 2 := by unfold fsQ; omega
  have hNEPub : ShortAnsNonemptyAt (FsPubG Pt ℓ) (sessPubAnsCap ℓ q) :=
    shortAnsNonemptyAt_of_falseAnsGame (FsPubG Pt ℓ) (sessPubAnsCap_pos ℓ q)
  have hNESlot : ShortAnsNonemptyAt (SlotG Pt ℓ) (sessSlotAnsCap ℓ) :=
    shortAnsNonemptyAt_of_falseAnsGame (SlotG Pt ℓ) (sessSlotAnsCap_pos ℓ)
  have N5F :=
    step1IdsUnit_gen D (lawful_fsPubG_domain Pt ℓ D.hLawPt) hNEPub
      (nAns_out := sessPubAnsMax ℓ q) ⟨4, by decide⟩ 830 2 2 4 0
      (D.toHonest _ N4F) hnFsB hnFsH (fun gq _ _ => sessPubAnsCap_le_max ℓ q gq) hTotPub
      hnPubH hnAnsPub0 hFsQ_le (by decide) (by decide) hcAdp
      (by unfold sessPhaseTimePub; exact le_rfl) hSpecs.pubRed hXS_B hCaps.pubRed
  have mkSalt := fun {A_s : Y → Unit → OracleComp (unifSpec + SlotG Pt ℓ) Bool}
      {A_s_ext : Y → OracleComp (unifSpec + SaltPrfG) Bool}
      (N6 : D.Node (SlotG Pt ℓ) (sessSlotAnsCap ℓ) (sessQueryMaxSlot ℓ n_red)
        (sessSlotQPred ℓ n_red) Unit 0 6 (fsQ q)
        (3 * ratchetCostBudgetN q (qep + 1) + ratchetFsAdapterBudgetN (fsQ q) (qep + 1) +
          fsRatchetCostBudgetN (fsQ q) (qep + 1))
        (6840 + (2 * 830 + 144 + 2 + 4 * (4 * 4 + 22 * 0)) + 2444)
        (52 + (2 * 2 + 1) + 5) (B.fsDepth4Max + B.tierXS_I + B.tierS_I) A_s)
      (hEq : ∀ y ∈ support oa_ext,
        (M_ctx y).fs.lSaltRed ((M_ctx y).fs.slotSaltRed m (A_s y ())) = A_s_ext y) =>
    let N7 := step1IdsUnit_gen D (lawful_slotG_domain Pt ℓ D.hLawPt) hNESlot
      (nAns_out := sessSlotAnsMax ℓ) ⟨6, by decide⟩ 1030 2 4 4 0
      (D.toHonest _ N6) hnSlotB hnSlotH (fun gq _ _ => sessSlotAnsCap_le_max ℓ gq) hTotSlot
      hnSlotH hnAnsSlot0 hFsQ_le (by decide) (by decide) hcAdp
      (by unfold sessPhaseTimeSlot; exact le_rfl) (hSpecs.slotSaltRed m hmLt)
      hXS_B (hCaps.slotSaltRed m hmLt)
    let N8 := step1IdsUnit_gen D lawful_saltPrfG_domain shortAnsNonemptyAt_saltPrfG
      (nAns_out := 2 ^ 17) ⟨7, by decide⟩ 1030 2 4 0 0
      (D.toHonest _ N7) hnSlotB hnSlotH (fun _ _ _ => le_rfl)
      (le_trans (by unfold sessQueryMaxSaltPrf; decide) hCap5)
      hSaltOut0 hAns217 hFsQ_le (by decide) (by decide) hcAdp
      (by unfold sessPhaseTimeSlot; exact le_rfl) hSpecs.lSaltRed hXS_B hCaps.lSaltRed
    D.close_saltPrf _ (closeSmallNode_gen D N8 lawful_saltPrfG_domain shortAnsNonemptyAt_saltPrfG
      sigmaAppend_saltPrfG (by unfold sessQueryMaxSaltPrf; decide) (fun _ => le_rfl)
      (by omega) le_rfl hc331' (by decide) (by decide) hMaxInstr hEq)
  have mkN6 := fun {R_m : TwoStageRAMTransducer}
      (hSpM : SessAdv2Spec ℓ Pt (FsPubG Pt ℓ) (SlotG Pt ℓ) (sessPubAnsCap ℓ q)
        (sessQueryMaxPub ℓ n_red) (sessSlotAnsCap ℓ) (sessQueryMaxSlot ℓ n_red)
        ((IdentityKey × IdentityKey) × Unit) w n_red (fsQ q) (fsQ q)
        (fsRatchetCostBudgetN (fsQ q) (qep + 1))
        (sessPhaseTimeMulti ℓ q (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1)) n_red)
        P_args.impl R_m (sessPubQPred ℓ n_red) (sessSlotQPred ℓ n_red) bPrim)
      (hCapM : Red2RelocCap P B.tierS_B B.tierS_I R_m) =>
    step2IdsUnit_gen D (lawful_slotG_domain Pt ℓ D.hLawPt) hNESlot
      (nAns_in := sessPubAnsMax ℓ q) (nAns_out := sessSlotAnsMax ℓ) ⟨5, by decide⟩
      N5F hnPubB hnPubH (fun gq _ => sessPubAnsCap_le_max ℓ q gq) hnAnsPub
      (fun gq _ _ => sessSlotAnsCap_le_max ℓ gq) hTotSlot
      hnSlotH hnAnsSlot hFsQ_le hcFs hSpM hS_B hCapM
  have mkPrg := fun {R_p : TwoStageRAMTransducer} {A_p_ext : Y → PRGAdversary (BitVec 256 × BitVec 256)}
      (hSpP : SessCoin2Spec ℓ Pt (FsPubG Pt ℓ) (sessPubAnsCap ℓ q) (sessQueryMaxPub ℓ n_red)
        ((IdentityKey × IdentityKey) × (BitVec 256 × BitVec 256)) w n_red (fsQ q)
        (fsRatchetCostBudgetN (fsQ q) (qep + 1))
        (sessPhaseTimePrg2 ℓ q (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1)) n_red)
        R_p (sessPubQPred ℓ n_red) bPrim)
      (hCapP : Red2CoinCap B.tierS_B B.coin2_S_I R_p)
      (hEq : ∀ y ∈ support oa_ext,
        (fun rc => runCoin2 P_args (gameOf (FsPubG Pt ℓ)) ((defaultIdKey, defaultIdKey), rc) () w
          (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1)) R_p
          (fun () => (M_ctx y).fs.pubRed (A_f_ctx y))
          (((D.ctxOf (D.f_ctx y)).1, (D.ctxOf (D.f_ctx y)).2.1), rc)) = A_p_ext y) =>
    D.close_chainPrg _ (D.coinCert_congr
      (closeCoin2IdsRc_gen D (nAns_in := sessPubAnsMax ℓ q) ⟨5, by decide⟩ N5F
        hnPubB hnPubH (fun gq _ => sessPubAnsCap_le_max ℓ q gq) hnAnsPub
        hFsQ_le hcFs hc311 (by decide) (by decide) hSpP hS_B hCapP le_rfl le_rfl) hEq)
  cases isAuth with
  | true =>
      simp only [↓reduceIte]
      exact ⟨mkPrg (hSpecs.prgRedAuth m hmLt) (hCaps.prgRedAuth m hmLt) fun y hy => by
          change (M_ctx y).fs.prgRedAuth m ((M_ctx y).fs.pubRed (A_f_ctx y)) = _
          rw [hMCtx y hy, hEqF y hy],
        mkSalt (mkN6 (hSpecs.multiRedAuth la) (hCaps.multiRedAuth la)) fun y hy => by
          change (M_ctx y).fs.lSaltRed ((M_ctx y).fs.slotSaltRed m
            ((M_ctx y).fs.multiRedAuth la ((M_ctx y).fs.pubRed (A_f_ctx y)))) = _
          rw [hMCtx y hy, hEqF y hy]⟩
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨mkPrg (hSpecs.prgRedZero m hmLt) (hCaps.prgRedZero m hmLt) fun y hy => by
          change (M_ctx y).fs.prgRedZero m ((M_ctx y).fs.pubRed (A_f_ctx y)) = _
          rw [hMCtx y hy, hEqF y hy],
        mkSalt (mkN6 (hSpecs.multiRed la) (hCaps.multiRed la)) fun y hy => by
          change (M_ctx y).fs.lSaltRed ((M_ctx y).fs.slotSaltRed m
            ((M_ctx y).fs.multiRed la ((M_ctx y).fs.pubRed (A_f_ctx y)))) = _
          rw [hMCtx y hy, hEqF y hy]⟩

/-- Unified depth-`4..7` hoisted multi-slot wire OT-CCA closer (`prependIdsSlotTransducer` on top
of depth-`6` `SlotG`) handling BOTH auth (`multiRedAuth`) and priv (`multiRed`) modes. -/
private theorem fsMultiWire_gen
    {R : SessionRAMReds}
    (hSpecs : SessionRedsPhaseSpecs ℓ Pt w n_red qep q P_args.impl R nAns_sess bPrim)
    (hCaps : SessRedsRelocCapsAt P B qep q (withZeroHop2Prg R))
    (hPrep : B.refuseInstr + 115000 ≤ 2 * B.tierXS_I ∧ 1048576 ≤ B.tierL_B)
    (la : Bool)
    {A_t_ctx A_t_ext : Y → FsAdv Pt ℓ}
    (N4T : D.Node (FsG Pt ℓ) (sessFsAnsCap ℓ q n_red) (sessQueryMaxFs ℓ n_red)
      (sessFsQPred ℓ n_red) Unit 0 4 (fsQ q) (3 * ratchetCostBudgetN q (qep + 1)) 6840 52
      B.fsDepth4Max (fun y () => A_t_ctx y))
    (hEqT : ∀ y ∈ support oa_ext, A_t_ctx y = A_t_ext y)
    (isAuth : Bool) :
    let M := fun y => dynSessionMapsAt P_args w q qep (idA_ext y) (idB_ext y) R
    (if isAuth then
        P_out.multiWireOtcca (prefixAdvAvg oa_ext fun y =>
          prependIdsSlot (idA_ext y, idB_ext y)
            ((M y).fs.multiRedAuth la ((M y).fs.pubRed (A_t_ext y))))
      else
        P_out.multiWireOtcca (prefixAdvAvg oa_ext fun y =>
          prependIdsSlot (idA_ext y, idB_ext y)
            ((M y).fs.multiRed la ((M y).fs.pubRed (A_t_ext y))))) := by
  intro M
  let M_ctx := fun y =>
    dynSessionMapsAt P_args w q qep (D.ctxOf (D.f_ctx y)).1 (D.ctxOf (D.f_ctx y)).2.1 R
  have hMCtx : ∀ y ∈ support oa_ext, M_ctx y = M y := fun y hy => by
    dsimp only [M_ctx, M]; rw [D.hCtxEq y hy]
  obtain ⟨_, hcAdp, hcFs, _, _, _, _, hc331⟩ :=
    sessionLayerBudgets_le (ℓ := ℓ) (qep := qep) D.hqInst
  have hcMW :
      3 * ratchetCostBudgetN q (qep + 1) + ratchetFsAdapterBudgetN (fsQ q) (qep + 1) +
        fsRatchetCostBudgetN (fsQ q) (qep + 1) + 0 ≤
      3 * sessionCostSum ℓ qep qInst := by
    omega
  have hMonoB := B.hMono_B
  have hXS_B : B.tierXS_B ≤ B.tierL_B := by omega
  have hS_B : B.tierS_B ≤ B.tierL_B := by omega
  have hMaxInstrPrep :
      B.fsDepth4Max + B.tierXS_I + B.tierS_I + (B.refuseInstr + 115000) ≤ B.maxInstr := by
    have h1 : B.fsDepth4Max + B.tierXS_I + B.tierS_I + (B.refuseInstr + 115000) ≤
        B.fsDepth4Max + B.tierXS_I + B.tierS_I + 2 * B.tierXS_I :=
      Nat.add_le_add_left hPrep.1 _
    have h2 : B.fsDepth4Max + B.tierXS_I + B.tierS_I + 2 * B.tierXS_I ≤ B.maxInstr := by
      unfold SessRelocBudget.maxInstr SessRelocBudget.fsDepth4Max; omega
    exact le_trans h1 h2
  have hGCaps := sessionGameCaps_gen (q := q) D.hℓ D.hnRed
  obtain ⟨hnFsB, hnFsH, _, _⟩ := hGCaps.2.2.1
  obtain ⟨hnPubB, hnPubH, hnAnsPub0, hTotPub⟩ := hGCaps.2.2.2.1
  obtain ⟨hnSlotB, hnSlotH, hnAnsSlot0, hTotSlot⟩ := hGCaps.2.2.2.2.1
  obtain ⟨hnWireH, hnAnsWireH, hTotWire⟩ := hGCaps.2.2.2.2.2.1
  have hnAnsPub : sessPubAnsMax ℓ q ≤ 2 ^ 28 * (q + 3) := by simpa using hnAnsPub0
  have hnAnsSlot : sessSlotAnsMax ℓ ≤ 2 ^ 28 * (q + 3) := by simpa using hnAnsSlot0
  have hFsQ_le : fsQ q ≤ q + 2 := by unfold fsQ; omega
  have hNEPub : ShortAnsNonemptyAt (FsPubG Pt ℓ) (sessPubAnsCap ℓ q) :=
    shortAnsNonemptyAt_of_falseAnsGame (FsPubG Pt ℓ) (sessPubAnsCap_pos ℓ q)
  have hNESlot : ShortAnsNonemptyAt (SlotG Pt ℓ) (sessSlotAnsCap ℓ) :=
    shortAnsNonemptyAt_of_falseAnsGame (SlotG Pt ℓ) (sessSlotAnsCap_pos ℓ)
  have N5T :=
    step1IdsUnit_gen D (lawful_fsPubG_domain Pt ℓ D.hLawPt) hNEPub
      (nAns_out := sessPubAnsMax ℓ q) ⟨4, by decide⟩ 830 2 2 4 0
      (D.toHonest _ N4T) hnFsB hnFsH (fun gq _ _ => sessPubAnsCap_le_max ℓ q gq) hTotPub
      hnPubH hnAnsPub0 hFsQ_le (by decide) (by decide) hcAdp
      (by unfold sessPhaseTimePub; exact le_rfl) hSpecs.pubRed hXS_B hCaps.pubRed
  have hBitsPrep : red1Bits (prependIdsSlotTransducer ℓ w n_red) < 1048576 :=
    prependIdsSlotTransducerOf_bits_lt D.hPrepBounds
  have hLenPrep : red1Len (prependIdsSlotTransducer ℓ w n_red) ≤ 405 := by
    rw [prependIdsSlotTransducer_len_eq]; decide
  have hCostPrep : P.cost1 (prependIdsSlotTransducer ℓ w n_red) + 127000 ≤ B.refuseInstr :=
    B.hRefuseInstr _ hBitsPrep hLenPrep
  have hPrepCap :
      Red1RelocCap P 1048576 (B.refuseInstr + 115000) (prependIdsSlotTransducer ℓ w n_red) :=
    ⟨le_of_lt hBitsPrep, by
      calc P.cost1 (prependIdsSlotTransducer ℓ w n_red) + 500 * 60 + 500 * 24 + 200000
          = (P.cost1 (prependIdsSlotTransducer ℓ w n_red) + 127000) + 115000 := by ring
        _ ≤ B.refuseInstr + 115000 := Nat.add_le_add_right hCostPrep 115000⟩
  have closeFromN6 := fun {A_slot : Y → Unit → OracleComp (unifSpec + SlotG Pt ℓ) Bool}
      {A_ext_slot : Y → OracleComp (unifSpec + SlotG Pt ℓ) Bool}
      (N6 : D.Node (SlotG Pt ℓ) (sessSlotAnsCap ℓ) (sessQueryMaxSlot ℓ n_red)
        (sessSlotQPred ℓ n_red) Unit 0 6 (fsQ q)
        (3 * ratchetCostBudgetN q (qep + 1) + ratchetFsAdapterBudgetN (fsQ q) (qep + 1) +
          fsRatchetCostBudgetN (fsQ q) (qep + 1))
        (6840 + (2 * 830 + 144 + 2 + 4 * (4 * 4 + 22 * 0)) + 2444)
        (52 + (2 * 2 + 1) + 5) (B.fsDepth4Max + B.tierXS_I + B.tierS_I) A_slot)
      (hEqSlot : ∀ y ∈ support oa_ext, A_slot y () = A_ext_slot y) =>
    let N7MW := step1IdsUnit_gen D (lawful_multiSlotWireGA_domain Pt ℓ D.hLawPt)
      (shortAnsNonemptyAt_multiSlotWireGA Pt ℓ)
      (nAns_out := sessQueryMaxWire ℓ n_red + 9 * ℓ + 2 ^ 18) ⟨6, by decide⟩ 1030 2 4 4 4
      (D.toHonest _ N6) hnSlotB hnSlotH
      (fun gq _ hwq => multiSlotWireAnsBudget_le_maxWire gq hwq)
      hTotWire hnWireH hnAnsWireH hFsQ_le (by decide) (by decide) (Nat.zero_le _)
      (by unfold sessPhaseTimeSlot; exact le_rfl) (D.hPrepSpec hFsQ_le) hPrep.2 hPrepCap
    closeMultiWireNode_gen D N7MW le_rfl hcMW (by decide) (by decide) hMaxInstrPrep
      fun y hy => by
        have hRun := D.hPrepRun N6 y hy
        have hRHS :
            prependIdsSlot ((D.ctxOf (D.f_ctx y)).1, (D.ctxOf (D.f_ctx y)).2.1) (A_slot y ()) =
            prependIdsSlot (idA_ext y, idB_ext y) (A_ext_slot y) := by
          rw [D.hCtxEq y hy, hEqSlot y hy]
        exact hRHS ▸ hRun
  cases isAuth with
  | true =>
      simp only [↓reduceIte]
      have N6T := step2IdsUnit_gen D (lawful_slotG_domain Pt ℓ D.hLawPt) hNESlot
        (nAns_in := sessPubAnsMax ℓ q) (nAns_out := sessSlotAnsMax ℓ) ⟨5, by decide⟩
        N5T hnPubB hnPubH (fun gq _ => sessPubAnsCap_le_max ℓ q gq) hnAnsPub
        (fun gq _ _ => sessSlotAnsCap_le_max ℓ gq) hTotSlot
        hnSlotH hnAnsSlot hFsQ_le hcFs (hSpecs.multiRedAuth la) hS_B (hCaps.multiRedAuth la)
      exact closeFromN6 N6T fun y hy => by
        change (M_ctx y).fs.multiRedAuth la ((M_ctx y).fs.pubRed (A_t_ctx y)) = _
        rw [hMCtx y hy, hEqT y hy]
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have N6T := step2IdsUnit_gen D (lawful_slotG_domain Pt ℓ D.hLawPt) hNESlot
        (nAns_in := sessPubAnsMax ℓ q) (nAns_out := sessSlotAnsMax ℓ) ⟨5, by decide⟩
        N5T hnPubB hnPubH (fun gq _ => sessPubAnsCap_le_max ℓ q gq) hnAnsPub
        (fun gq _ _ => sessSlotAnsCap_le_max ℓ gq) hTotSlot
        hnSlotH hnAnsSlot hFsQ_le hcFs (hSpecs.multiRed la) hS_B (hCaps.multiRed la)
      exact closeFromN6 N6T fun y hy => by
        change (M_ctx y).fs.multiRed la ((M_ctx y).fs.pubRed (A_t_ctx y)) = _
        rw [hMCtx y hy, hEqT y hy]

/-- Full `35`-leaf `SessMixMapsPurePreds` assembler parameterized by any `SessMixDriver` and
per-query `D.ansSess` specs on the `7` entry transducers. -/
theorem sessMixMapsPurePreds_gen_at
    {R : SessionRAMReds}
    (hSpecs : SessionRedsPhaseSpecs ℓ Pt w n_red qep q P_args.impl R nAns_sess bPrim)
    (hSimFig8 :
      SessAdv1Spec ℓ Pt (SessG ℓ) (Fig8G Pt ℓ) D.ansSess n_red
        (sessFig8AnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
        ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
        w n_red q q (ratchetCostBudgetN q (qep + 1))
        (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
        P_args.impl R.simFig8
        (fun _ => True) (sessFig8QPred ℓ n_red) (SessHonestAns (sessRefuseCtCap ℓ) w) bPrim)
    (hSimDeliverForge :
      SessAdv1Spec ℓ Pt (SessG ℓ) (Fig8DFG Pt ℓ) D.ansSess n_red
        (sessFig8DFAnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
        ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
        w n_red q q (ratchetCostBudgetN q (qep + 1))
        (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
        P_args.impl R.simDeliverForge
        (fun _ => True) (sessFig8DFQPred ℓ n_red) (SessHonestAns (sessRefuseCtCap ℓ) w) bPrim)
    (hEpoch0Red :
      SessCoin1Spec ℓ Pt (SessG ℓ) D.ansSess n_red
        ((IdentityKey × IdentityKey) × (BitVec 256 × BitVec 256))
        w n_red q (ratchetCostBudgetN q (qep + 1))
        (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
        R.epoch0Red (fun _ => True) (SessHonestAns (sessRefuseCtCap ℓ) w) bPrim)
    (hUniformStartRed :
      SessCoin1Spec ℓ Pt (SessG ℓ) D.ansSess n_red
        ((IdentityKey × IdentityKey) × (BitVec 256 × BitVec 256))
        w n_red q (ratchetCostBudgetN q (qep + 1))
        (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
        R.uniformStartRed (fun _ => True) (SessHonestAns (sessRefuseCtCap ℓ) w) bPrim)
    (hSpkLeakRed :
      SessAdv1Spec ℓ Pt (SessG ℓ) (PtPrfG Pt) D.ansSess n_red
        ptPrfAnsBudget sessQueryMaxPtPrf
        ((IdentityKey × IdentityKey) × BitVec 256) Unit () .unitAIn
        w n_red q (q + 1) (spkHopBudgetN q qep ℓ)
        (sessPhaseTimeStd ℓ q q (spkHopBudgetN q qep ℓ) n_red)
        P_args.impl R.spk.spkLeakRed (fun _ => True) (fun _ => True) (fun _ _ => True) bPrim)
    (hHop2PrgRedK : ∀ j < spkSwapHybridCount,
      SessCoin1Spec ℓ Pt (SessG ℓ) D.ansSess n_red
        ((IdentityKey × IdentityKey) × (BitVec 256 × (BitVec 256 × BitVec 256)))
        w n_red q (spkHopBudgetN q qep ℓ)
        (sessPhaseTimeStd ℓ q q (spkHopBudgetN q qep ℓ) n_red)
        (R.spk.hop2PrgRedK j) (fun _ => True) (fun _ _ => True) bPrim)
    (hHop2PrfRedK : ∀ j < spkSwapHybridCount,
      SessAdv1Spec ℓ Pt (SessG ℓ) (PtPrfG Pt) D.ansSess n_red
        ptPrfAnsBudget sessQueryMaxPtPrf
        ((IdentityKey × IdentityKey) × BitVec 256) Unit () .unitAIn
        w n_red q q (spkHopBudgetN q qep ℓ)
        (sessPhaseTimeStd ℓ q q (spkHopBudgetN q qep ℓ) n_red)
        P_args.impl (R.spk.hop2PrfRedK j) (fun _ => True) (fun _ => True) (fun _ _ => True) bPrim)
    (hCaps : SessRedsRelocCapsAt P B qep q (withZeroHop2Prg R))
    (hHop2Cap : ∀ j < spkSwapHybridCount, D.Coin1Cap B.tierM2_B B.coin1_M2_I (R.spk.hop2PrgRedK j))
    (hPrep : B.refuseInstr + 115000 ≤ 2 * B.tierXS_I ∧ 1048576 ≤ B.tierL_B := by decide) :
    SessMixMapsPurePreds oa_ext idA_ext idB_ext qep q s_ext P_out
      (fun y => dynSessionMapsAt P_args w q qep (idA_ext y) (idB_ext y) R)
      A_ext := by
  let M := fun y => dynSessionMapsAt P_args w q qep (idA_ext y) (idB_ext y) R
  let M_ctx := fun y =>
    dynSessionMapsAt P_args w q qep (D.ctxOf (D.f_ctx y)).1 (D.ctxOf (D.f_ctx y)).2.1 R
  have hMCtx : ∀ y ∈ support oa_ext, M_ctx y = M y := fun y hy => by
    dsimp only [M_ctx, M]; rw [D.hCtxEq y hy]
  have hSCtx : ∀ y ∈ support oa_ext, (D.ctxOf (D.f_ctx y)).2.2 = s_ext y := fun y hy => by
    rw [D.hCtxEq y hy]
  obtain ⟨hcRat, _, _, hcSpk, hcSpU, hcSpkSum, _, _⟩ :=
    sessionLayerBudgets_le (ℓ := ℓ) (qep := qep) D.hqInst
  have h3Rat : 3 * ratchetCostBudgetN q (qep + 1) ≤ 3 * sessionCostSum ℓ qep qInst :=
    Nat.mul_le_mul_left 3 hcRat
  have h0Rat3 : 0 + ratchetCostBudgetN q (qep + 1) + ratchetCostBudgetN q (qep + 1) +
      ratchetCostBudgetN q (qep + 1) = 3 * ratchetCostBudgetN q (qep + 1) := by ring
  have hMonoB := B.hMono_B
  have hMonoI := B.hMono_I
  have hXS_B : B.tierXS_B ≤ B.tierL_B := by omega
  have hM1_B : B.tierM1_B ≤ B.tierL_B := by omega
  have hM2_B : B.tierM2_B ≤ B.tierL_B := by omega
  have hI_d4_M1 : B.refuseInstr + B.tierM1_I + B.tierXS_I + B.tierM1_I ≤ B.fsDepth4Max := by
    unfold SessRelocBudget.fsDepth4Max; omega
  have hI_d4_M2 : B.refuseInstr + B.tierM1_I + B.tierXS_I + B.tierM2_I ≤ B.fsDepth4Max := by
    unfold SessRelocBudget.fsDepth4Max; omega
  have hI_d4_max : B.refuseInstr + B.tierM1_I + B.tierXS_I + B.tierM1_I ≤ B.maxInstr := by
    unfold SessRelocBudget.maxInstr; omega
  have hI_spk1 : 0 + B.tierM1_I ≤ B.maxInstr := by unfold SessRelocBudget.maxInstr; omega
  have hI_spk2 : 0 + B.tierM1_I + B.tierXS_I ≤ B.maxInstr := by unfold SessRelocBudget.maxInstr; omega
  have hI_hop2 : 0 + B.tierM2_I ≤ B.maxInstr := by unfold SessRelocBudget.maxInstr; omega
  have hGCaps := sessionGameCaps_gen (q := q) D.hℓ D.hnRed
  obtain ⟨hnRedB, hnRed1⟩ := hGCaps.1
  have hnRed4 : n_red ≤ 4 * sessionIOBound ℓ qep n + 2 ^ 28 * (q + 3) :=
    le_trans hnRed1 (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by decide)) _)
  obtain ⟨hnF8B, hnF8H, hnAnsF8H, hTotF8⟩ := hGCaps.2.1
  obtain ⟨_, hnFsH, hnAnsFsH, hTotFs⟩ := hGCaps.2.2.1
  have h4096_0 : 4096 ≤ 0 * sessionIOBound ℓ qep n + 2 ^ 28 * (q + 3) := hGCaps.2.2.2.2.2.2.2.1
  have hAns217 : (2 ^ 17 : ℕ) ≤ 0 * sessionIOBound ℓ qep n + 2 ^ 28 * (q + 3) :=
    hGCaps.2.2.2.2.2.2.2.2.1
  have hCap5 : 4096 + 2 ^ 17 ≤ 8 * sessionIOBound ℓ qep n + 256 * ℓ + 2 ^ 29 * (q + 3) :=
    hGCaps.2.2.2.2.2.2.2.2.2
  have hCka0 : sessQueryMaxCka ≤ 0 * sessionIOBound ℓ qep n + 2 ^ 28 * (q + 3) :=
    le_trans (by unfold sessQueryMaxCka; decide) h4096_0
  have hPrng0 : sessQueryMaxPrng ≤ 0 * sessionIOBound ℓ qep n + 2 ^ 28 * (q + 3) :=
    le_trans (by unfold sessQueryMaxPrng; decide) h4096_0
  have hPtPrf0 : sessQueryMaxPtPrf ≤ 0 * sessionIOBound ℓ qep n + 2 ^ 28 * (q + 3) :=
    le_trans (by unfold sessQueryMaxPtPrf; decide) h4096_0
  have hNEF8 : ShortAnsNonemptyAt (Fig8G Pt ℓ) (sessFig8AnsCap ℓ q n_red) :=
    shortAnsNonemptyAt_of_falseAnsGame (Fig8G Pt ℓ) (sessFig8AnsCap_pos ℓ q n_red)
  have hNEDF : ShortAnsNonemptyAt (Fig8DFG Pt ℓ) (sessFig8DFAnsCap ℓ q n_red) :=
    shortAnsNonemptyAt_of_falseAnsGame (Fig8DFG Pt ℓ) (sessFig8DFAnsCap_pos ℓ q n_red)
  have hNEFs : ShortAnsNonemptyAt (FsG Pt ℓ) (sessFsAnsCap ℓ q n_red) :=
    shortAnsNonemptyAt_of_falseAnsGame (FsG Pt ℓ) (sessFsAnsCap_pos ℓ q n_red)
  have hqLe : q ≤ q + 2 := by omega
  have N₀ := D.base
  have N_ref := D.refuse N₀
  have N_simF8 := step1IdsUnit_gen D (lawful_fig8G_domain Pt ℓ D.hLawPt) hNEF8
    (nAns_out := sessFig8AnsMax ℓ q n_red) ⟨1, by decide⟩ 1024 8 1 2 2
    N_ref hnRedB hnRed1 (fun gq _ _ => sessFig8AnsCap_le_max ℓ q n_red gq) hTotF8
    hnF8H hnAnsF8H hqLe (by decide) le_rfl hcRat
    (by unfold sessPhaseTimeStd; exact le_rfl) hSimFig8 hM1_B hCaps.simFig8
  have N_challF8 := step1IdsUnit_gen D (lawful_fig8G_domain Pt ℓ D.hLawPt) hNEF8
    (nAns_out := sessFig8AnsMax ℓ q n_red) ⟨2, by decide⟩ 700 8 2 2 2
    (D.toHonest _ N_simF8) hnF8B hnF8H (fun gq _ _ => sessFig8AnsCap_le_max ℓ q n_red gq) hTotF8
    hnF8H hnAnsF8H hqLe (by decide) le_rfl hcRat
    (by unfold sessPhaseTimeK; exact le_rfl) hSpecs.challSim hXS_B hCaps.challSim
  have N_simDF := step1IdsUnit_gen D (lawful_fig8DFG_domain Pt ℓ D.hLawPt) hNEDF
    (nAns_out := sessFig8AnsMax ℓ q n_red) ⟨1, by decide⟩ 1024 8 1 2 2
    N_ref hnRedB hnRed1 (fun gq _ _ => sessFig8DFAnsCap_le_max ℓ q n_red gq) hTotF8
    hnF8H hnAnsF8H hqLe (by decide) le_rfl hcRat
    (by unfold sessPhaseTimeStd; exact le_rfl) hSimDeliverForge hM1_B hCaps.simDeliverForge
  have N_challDF := step1IdsUnit_gen D (lawful_fig8DFG_domain Pt ℓ D.hLawPt) hNEDF
    (nAns_out := sessFig8AnsMax ℓ q n_red) ⟨2, by decide⟩ 700 8 2 2 2
    (D.toHonest _ N_simDF) hnF8B hnF8H (fun gq _ _ => sessFig8DFAnsCap_le_max ℓ q n_red gq) hTotF8
    hnF8H hnAnsF8H hqLe (by decide) le_rfl hcRat
    (by unfold sessPhaseTimeK; exact le_rfl) hSpecs.challSimDF hXS_B hCaps.challSimDF
  have closeFsAuth := fun {A_fs_ctx A_fs_ext : Bool → Bool → Y → FsAdv Pt ℓ}
      (hNFs : ∀ stage la : Bool,
        D.Node (FsG Pt ℓ) (sessFsAnsCap ℓ q n_red) (sessQueryMaxFs ℓ n_red)
          (sessFsQPred ℓ n_red) Unit 0 4 (fsQ q) (3 * ratchetCostBudgetN q (qep + 1)) 6840 52
          B.fsDepth4Max (fun y () => A_fs_ctx stage la y))
      (hEqFs : ∀ (stage la : Bool) (y : Y), y ∈ support oa_ext →
        A_fs_ctx stage la y = A_fs_ext stage la y) =>
    show FsSlotAuthMixInPreds oa_ext idA_ext idB_ext (min (2 * q) (q + 2)) P_out
        (fun y => (M y).fs) A_fs_ext from
      ⟨fun k hk =>
          fsSlotPrgSalt_gen D hSpecs hCaps (slotToHybridHopIndex (min (2 * q) (q + 2)) k)
            (slotToHybridHopIndex_lt_fsHopBound (Finset.mem_range.mp hk))
            (isLookaheadHop (slotToHybridHopIndex (min (2 * q) (q + 2)) k))
            (hNFs false _) (hEqFs false _) true,
        fun la =>
          fsMultiWire_gen D hSpecs hCaps hPrep la (hNFs true la) (hEqFs true la) true⟩
  have closeFsPriv := fun {A_fs_ctx A_fs_ext : Y → FsAdv Pt ℓ}
      (N4 : D.Node (FsG Pt ℓ) (sessFsAnsCap ℓ q n_red) (sessQueryMaxFs ℓ n_red)
        (sessFsQPred ℓ n_red) Unit 0 4 (fsQ q) (3 * ratchetCostBudgetN q (qep + 1)) 6840 52
        B.fsDepth4Max (fun y () => A_fs_ctx y))
      (hEqFs : ∀ y ∈ support oa_ext, A_fs_ctx y = A_fs_ext y) =>
    show FsPrivMixInPreds oa_ext idA_ext idB_ext (min (2 * q) (q + 2)) P_out
        (fun y => (M y).fs) A_fs_ext from
      ⟨fun k hk =>
          fsSlotPrgSalt_gen D hSpecs hCaps (slotToHybridHopIndex (min (2 * q) (q + 2)) k)
            (slotToHybridHopIndex_lt_fsHopBound (Finset.mem_range.mp hk))
            (isLookaheadHop (slotToHybridHopIndex (min (2 * q) (q + 2)) k))
            N4 hEqFs false,
        fun la =>
          fsMultiWire_gen D hSpecs hCaps hPrep la N4 hEqFs false⟩
  -- Shared depth-3 step+close helpers for CkaG and PrngG from any depth-2 Fig8/Fig8DF node.
  have stepCloseCka := fun {ιG : Type} {G2 : OracleSpec.{0, 0} ιG}
      [BitCodec G2.Domain] [BitCodec (Σ q : G2.Domain, G2.Range q)] [OracleRangeCodec G2]
      {ans2 : G2.Domain → ℕ} {qPred2 : G2.Domain → Prop}
      {A2 : Y → Unit → OracleComp (unifSpec + G2) Bool}
      {R_cka : OracleRAMTransducer} {qOut : ℕ} {D2 : Y → OracleComp (unifSpec + CkaG Pt) Bool}
      (N2 : D.Node G2 ans2 (sessQueryMaxF8 ℓ n_red) qPred2 Unit 0 3 q
        (0 + ratchetCostBudgetN q (qep + 1) + ratchetCostBudgetN q (qep + 1))
        (283 + (2 * 1024 + 144 + 1 + 4 * (4 * 2 + 22 * 2)) +
          (2 * 700 + 144 + 2 + 4 * (4 * 2 + 22 * 2)))
        (1 + (2 * 8 + 1) + (2 * 8 + 1)) (B.refuseInstr + B.tierM1_I + B.tierXS_I) A2)
      (hqOut : qOut ≤ 2 + 2 * q)
      (hSp : SessAdv1Spec ℓ Pt G2 (CkaG Pt) ans2 (sessQueryMaxF8 ℓ n_red) ckaAnsBudget
        sessQueryMaxCka ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn w n_red q qOut
        (ratchetCostBudgetN q (qep + 1))
        (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
        P_args.impl R_cka qPred2 (fun _ => True) (fun _ _ => True) bPrim)
      (hCap : Red1RelocCap P B.tierM1_B B.tierM1_I R_cka)
      (hEq : ∀ y ∈ support oa_ext,
        runAdv P_args (CkaG Pt) (gameOf G2) ((defaultIdKey, defaultIdKey), ()) () w q qOut
          (ratchetCostBudgetN q (qep + 1)) R_cka (A2 y)
          (((D.ctxOf (D.f_ctx y)).1, (D.ctxOf (D.f_ctx y)).2.1), ()) = D2 y) =>
    let N_cka := step1IdsUnit_gen D (lawful_ckaG_domain Pt D.hLawPt)
      (shortAnsNonemptyAt_ckaG D.hPtLe) (nAns_out := 2 ^ 17) ⟨3, by decide⟩ 1024 8 2 0 0
      (D.toHonest _ N2) hnF8B hnF8H (fun _ _ _ => le_rfl)
      (le_trans (by unfold sessQueryMaxCka; decide) hCap5) hCka0 hAns217 hqLe (by decide) le_rfl
      hcRat (by unfold sessPhaseTimeStd; exact le_rfl) hSp hM1_B hCap
    D.close_cka _ (closeSmallNode_gen D N_cka (lawful_ckaG_domain Pt D.hLawPt)
      (shortAnsNonemptyAt_ckaG D.hPtLe) sigmaAppend_ckaG (by unfold sessQueryMaxCka; decide)
      (fun _ => le_rfl) (by omega) hqOut (by rw [h0Rat3]; exact h3Rat) (by decide) (by decide)
      hI_d4_max hEq)
  have stepClosePrng := fun {ιG : Type} {G2 : OracleSpec.{0, 0} ιG}
      [BitCodec G2.Domain] [BitCodec (Σ q : G2.Domain, G2.Range q)] [OracleRangeCodec G2]
      {ans2 : G2.Domain → ℕ} {qPred2 : G2.Domain → Prop}
      {A2 : Y → Unit → OracleComp (unifSpec + G2) Bool}
      {R_prng : OracleRAMTransducer} {qOut : ℕ} {D2 : Y → OracleComp (unifSpec + PrngG Pt) Bool}
      (N2 : D.Node G2 ans2 (sessQueryMaxF8 ℓ n_red) qPred2 Unit 0 3 q
        (0 + ratchetCostBudgetN q (qep + 1) + ratchetCostBudgetN q (qep + 1))
        (283 + (2 * 1024 + 144 + 1 + 4 * (4 * 2 + 22 * 2)) +
          (2 * 700 + 144 + 2 + 4 * (4 * 2 + 22 * 2)))
        (1 + (2 * 8 + 1) + (2 * 8 + 1)) (B.refuseInstr + B.tierM1_I + B.tierXS_I) A2)
      (hqOut : qOut ≤ min (2 + 2 * q) (q + 3))
      (hSp : SessAdv1Spec ℓ Pt G2 (PrngG Pt) ans2 (sessQueryMaxF8 ℓ n_red) prngAnsBudget
        sessQueryMaxPrng ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn w n_red q qOut
        (ratchetCostBudgetN q (qep + 1))
        (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
        P_args.impl R_prng qPred2 (fun _ => True) (fun _ _ => True) bPrim)
      (hCap : Red1RelocCap P B.tierM1_B B.tierM1_I R_prng)
      (hEq : ∀ y ∈ support oa_ext,
        runAdv P_args (PrngG Pt) (gameOf G2) ((defaultIdKey, defaultIdKey), ()) () w q qOut
          (ratchetCostBudgetN q (qep + 1)) R_prng (A2 y)
          (((D.ctxOf (D.f_ctx y)).1, (D.ctxOf (D.f_ctx y)).2.1), ()) = D2 y) =>
    let N_prng := step1IdsUnit_gen D (lawful_prngG_domain Pt D.hLawPt)
      shortAnsNonemptyAt_prngG (nAns_out := 2 ^ 17) ⟨3, by decide⟩ 1024 8 2 0 0
      (D.toHonest _ N2) hnF8B hnF8H (fun _ _ _ => le_rfl)
      (le_trans (by unfold sessQueryMaxPrng; decide) hCap5) hPrng0 hAns217 hqLe (by decide) le_rfl
      hcRat (by unfold sessPhaseTimeStd; exact le_rfl) hSp hM1_B hCap
    D.close_prng _ (closeSmallNode_gen D N_prng (lawful_prngG_domain Pt D.hLawPt)
      shortAnsNonemptyAt_prngG sigmaAppend_prngG (by unfold sessQueryMaxPrng; decide)
      (fun _ => le_rfl) (by omega) hqOut (by rw [h0Rat3]; exact h3Rat) (by decide) (by decide)
      hI_d4_max hEq)
  have closeHiddenSalt := fun (t : ℕ) (htLt : t < qep + 3) (tL : Option ℕ)
      (hAdm : (2 ≤ t ∧ tL = some (t - 2)) ∨ (3 ≤ t ∧ tL = some (t - 3))) =>
    And.intro
      (stepCloseCka N_challDF le_rfl (hSpecs.B_cka tL t htLt hAdm) (hCaps.B_cka tL t htLt hAdm)
        fun y hy => by
          change (M_ctx y).B_cka tL t
            ((M_ctx y).challSimDF ((M_ctx y).simDeliverForge (refuseCorrB0 (A_ext y)))) = _
          rw [hMCtx y hy])
      (And.intro
        (stepClosePrng N_challDF le_rfl (hSpecs.B_prng tL t htLt hAdm) (hCaps.B_prng tL t htLt hAdm)
          fun y hy => by
            change (M_ctx y).B_prng tL t
              ((M_ctx y).challSimDF ((M_ctx y).simDeliverForge (refuseCorrB0 (A_ext y)))) = _
            rw [hMCtx y hy])
        (fun (j : ℕ) (hj : j ∈ Finset.range q) => by
          have hjLt : j < q := Finset.mem_range.mp hj
          refine closeFsAuth
            (A_fs_ctx := fun stage la y =>
              (M_ctx y).B_fs stage la j tL t
                ((M_ctx y).challSimDF ((M_ctx y).simDeliverForge (refuseCorrB0 (A_ext y)))))
            (fun stage la => ?_) (fun _ _ y hy => by rw [hMCtx y hy])
          have N_fs := step1IdsUnit_gen D (lawful_fsG_domain Pt ℓ D.hLawPt) hNEFs
            (nAns_out := sessFsAnsMax ℓ q n_red) ⟨3, by decide⟩ 1024 8 2 2 2
            (D.toHonest _ N_challDF) hnF8B hnF8H (fun gq _ _ => sessFsAnsCap_le_max ℓ q n_red gq) hTotFs
            hnFsH hnAnsFsH hqLe (by decide) le_rfl hcRat
            (by unfold sessPhaseTimeStd; exact le_rfl)
            (hSpecs.B_fs stage la j tL t hjLt htLt hAdm) hM2_B (hCaps.B_fs stage la j tL t hjLt htLt hAdm)
          rw [h0Rat3] at N_fs
          exact D.mono N_fs le_rfl le_rfl hI_d4_M2))
  refine
    { fig8Auth := fun tL htL => ?_
      fig8Priv := fun i hi => ?_
      hiddenSalt2 := fun t ht =>
        closeHiddenSalt t (by have := Finset.mem_Ico.mp ht; omega) (some (t - 2))
          (Or.inl ⟨(Finset.mem_Ico.mp ht).1, rfl⟩)
      hiddenSalt3 := fun t ht =>
        closeHiddenSalt t (by have := Finset.mem_Ico.mp ht; omega) (some (t - 3))
          (Or.inr ⟨(Finset.mem_Ico.mp ht).1, rfl⟩)
      hiddenSaltU := fun tL htL par _ => ?_
      epoch0 := ?_
      uniformStart := ?_
      spkLeak := ?_
      spkLeakU := ?_
      hop2Prg := fun j hj => ?_
      hop2Prf := fun j hj => ?_ }
  · refine ⟨?_, fun t ht => ⟨?_, fun j hj => ?_⟩⟩
    · exact stepCloseCka N_challF8 (by omega) (hSpecs.redCKAAuth tL htL) (hCaps.redCKAAuth tL htL)
        fun y hy => by
          change (M_ctx y).fig8.redCKAAuth tL
            ((M_ctx y).fig8.challSim ((M_ctx y).simFig8 (refuseCorrB0 (A_ext y)))) = _
          rw [hMCtx y hy]
    · exact stepClosePrng N_challF8 le_rfl (hSpecs.redPRNGAuth tL t htL ht)
        (hCaps.redPRNGAuth tL t htL ht) fun y hy => by
          change (M_ctx y).fig8.redPRNGAuth tL t
            ((M_ctx y).fig8.challSim ((M_ctx y).simFig8 (refuseCorrB0 (A_ext y)))) = _
          rw [hMCtx y hy]
    · have hjLe : j ≤ q := by have := Finset.mem_range.mp hj; omega
      refine closeFsAuth
        (A_fs_ctx := fun stage la y =>
          (M_ctx y).fig8.redFSAuth stage la j tL t
            ((M_ctx y).fig8.challSim ((M_ctx y).simFig8 (refuseCorrB0 (A_ext y)))))
        (fun stage la => ?_) (fun _ _ y hy => by rw [hMCtx y hy])
      have N_fs := step1IdsUnit_gen D (lawful_fsG_domain Pt ℓ D.hLawPt) hNEFs
        (nAns_out := sessFsAnsMax ℓ q n_red) ⟨3, by decide⟩ 930 8 2 2 2
        (D.toHonest _ N_challF8) hnF8B hnF8H (fun gq _ _ => sessFsAnsCap_le_max ℓ q n_red gq) hTotFs
        hnFsH hnAnsFsH hqLe (by decide) le_rfl hcRat
        (by unfold sessPhaseTimeK; exact le_rfl)
        (hSpecs.redFSAuth stage la j tL t htL ht hjLe)
        hM1_B (hCaps.redFSAuth stage la j tL t htL ht hjLe)
      rw [h0Rat3] at N_fs
      exact D.mono N_fs (by decide) le_rfl hI_d4_M1
  · have hiLt : i < qep + 2 := by have := Finset.mem_range.mp hi; omega
    have N_priv := step1IdsUnit_gen D (lawful_fig8G_domain Pt ℓ D.hLawPt) hNEF8
      (nAns_out := sessFig8AnsMax ℓ q n_red) ⟨2, by decide⟩ 700 8 2 2 2
      (D.toHonest _ N_simF8) hnF8B hnF8H (fun gq _ _ => sessFig8AnsCap_le_max ℓ q n_red gq) hTotF8
      hnF8H hnAnsF8H hqLe (by decide) le_rfl hcRat
      (by unfold sessPhaseTimeK; exact le_rfl) (hSpecs.privRedB i hiLt)
      hXS_B (hCaps.privRedB i hiLt)
    refine ⟨fun tL htL => ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · exact stepCloseCka N_priv (by omega) (hSpecs.redCKAPriv tL i hiLt htL)
        (hCaps.redCKAPriv tL i hiLt htL) fun y hy => by
          change (M_ctx y).fig8.redCKAPriv tL i
            ((M_ctx y).fig8.privRedB i ((M_ctx y).simFig8 (refuseCorrB0 (A_ext y)))) = _
          rw [hMCtx y hy]
    · exact stepCloseCka N_priv (by omega) (hSpecs.redCKAPrivU tL i hiLt htL)
        (hCaps.redCKAPrivU tL i hiLt htL) fun y hy => by
          change (M_ctx y).fig8.redCKAPrivU tL i
            ((M_ctx y).fig8.privRedB i ((M_ctx y).simFig8 (refuseCorrB0 (A_ext y)))) = _
          rw [hMCtx y hy]
    · exact stepClosePrng N_priv (by omega) (hSpecs.redPRNGPriv tL i hiLt htL)
        (hCaps.redPRNGPriv tL i hiLt htL) fun y hy => by
          change (M_ctx y).fig8.redPRNGPriv tL i
            ((M_ctx y).fig8.privRedB i ((M_ctx y).simFig8 (refuseCorrB0 (A_ext y)))) = _
          rw [hMCtx y hy]
    · have N_fs := step1IdsUnit_gen D (lawful_fsG_domain Pt ℓ D.hLawPt) hNEFs
        (nAns_out := sessFsAnsMax ℓ q n_red) ⟨3, by decide⟩ 930 8 2 2 2
        (D.toHonest _ N_priv) hnF8B hnF8H (fun gq _ _ => sessFsAnsCap_le_max ℓ q n_red gq) hTotFs
        hnFsH hnAnsFsH hqLe (by decide) le_rfl hcRat
        (by unfold sessPhaseTimeK; exact le_rfl) (hSpecs.redFSPriv i hiLt)
        hM1_B (hCaps.redFSPriv i hiLt)
      rw [h0Rat3] at N_fs
      exact closeFsPriv (D.mono N_fs (by decide) le_rfl hI_d4_M1) fun y hy => by
        change (M_ctx y).fig8.redFSPriv i
          ((M_ctx y).fig8.privRedB i ((M_ctx y).simFig8 (refuseCorrB0 (A_ext y)))) = _
        rw [hMCtx y hy]
    · have N_fsC := step1IdsUnit_gen D (lawful_fsG_domain Pt ℓ D.hLawPt) hNEFs
        (nAns_out := sessFsAnsMax ℓ q n_red) ⟨3, by decide⟩ 930 8 2 2 2
        (D.toHonest _ N_priv) hnF8B hnF8H (fun gq _ _ => sessFsAnsCap_le_max ℓ q n_red gq) hTotFs
        hnFsH hnAnsFsH hqLe (by decide) le_rfl hcRat
        (by unfold sessPhaseTimeK; exact le_rfl) (hSpecs.redFSPrivCoin i hiLt)
        hM1_B (hCaps.redFSPrivCoin i hiLt)
      rw [h0Rat3] at N_fsC
      exact closeFsPriv (D.mono N_fsC (by decide) le_rfl hI_d4_M1) fun y hy => by
        change (M_ctx y).fig8.redFSPrivCoin i
          ((M_ctx y).fig8.privRedB i ((M_ctx y).simFig8 (refuseCorrB0 (A_ext y)))) = _
        rw [hMCtx y hy]
  · refine ⟨?_, fun t ht => ⟨?_, fun j hj => ?_⟩⟩
    · exact stepCloseCka N_challDF le_rfl (hSpecs.B_cka_u tL par htL)
        (hCaps.B_cka_u tL par htL) fun y hy => by
          change (M_ctx y).B_cka_u tL par
            ((M_ctx y).challSimDF ((M_ctx y).simDeliverForge (refuseCorrB0 (A_ext y)))) = _
          rw [hMCtx y hy]
    · exact stepClosePrng N_challDF le_rfl (hSpecs.B_prng_u tL par t htL ht)
        (hCaps.B_prng_u tL par t htL ht) fun y hy => by
          change (M_ctx y).B_prng_u tL par t
            ((M_ctx y).challSimDF ((M_ctx y).simDeliverForge (refuseCorrB0 (A_ext y)))) = _
          rw [hMCtx y hy]
    · have hjLt : j < q := Finset.mem_range.mp hj
      refine closeFsAuth
        (A_fs_ctx := fun stage la y =>
          (M_ctx y).B_fs_u stage la j tL par t
            ((M_ctx y).challSimDF ((M_ctx y).simDeliverForge (refuseCorrB0 (A_ext y)))))
        (fun stage la => ?_) (fun _ _ y hy => by rw [hMCtx y hy])
      have N_fs := step1IdsUnit_gen D (lawful_fsG_domain Pt ℓ D.hLawPt) hNEFs
        (nAns_out := sessFsAnsMax ℓ q n_red) ⟨3, by decide⟩ 1024 8 2 2 2
        (D.toHonest _ N_challDF) hnF8B hnF8H (fun gq _ _ => sessFsAnsCap_le_max ℓ q n_red gq) hTotFs
        hnFsH hnAnsFsH hqLe (by decide) le_rfl hcRat
        (by unfold sessPhaseTimeStd; exact le_rfl)
        (hSpecs.B_fs_u stage la j tL par t htL ht hjLt)
        le_rfl (hCaps.B_fs_u stage la j tL par t htL ht hjLt)
      rw [h0Rat3] at N_fs
      exact N_fs
  · have hWit := closeCoin1IdsRc_gen D ⟨1, by decide⟩ N_ref hnRedB hnRed4 hqLe hcRat
      (by omega) (by decide) (by decide) hEpoch0Red hM1_B
      (D.hCoin1Cap_of_red1 hCaps.epoch0Red) D.hCloseD_M1
    exact D.close_rootPrg _ (D.coinCert_congr hWit fun y hy => by
      change (M_ctx y).epoch0Red (refuseCorrB0 (A_ext y)) = _; rw [hMCtx y hy])
  · have hWit := closeCoin1IdsRc_gen D ⟨1, by decide⟩ N_ref hnRedB hnRed4 hqLe hcRat
      (by omega) (by decide) (by decide) hUniformStartRed hM1_B
      (D.hCoin1Cap_of_red1 hCaps.uniformStartRed) D.hCloseD_M1
    exact D.close_rootPrg _ (D.coinCert_congr hWit fun y hy => by
      change (M_ctx y).uniformStartRed (refuseCorrB0 (A_ext y)) = _; rw [hMCtx y hy])
  · have N_spk := step1IdsSeed_gen D (lawful_ptPrfG_domain Pt D.hLawPt)
      shortAnsNonemptyAt_ptPrfG (nAns_out := 2 ^ 17) ⟨0, by decide⟩
      (D.toHonest _ N₀) hnRedB hnRed1 (fun _ _ _ => le_rfl)
      (le_trans (by unfold sessQueryMaxPtPrf; decide) hCap5)
      hPtPrf0 hAns217 hqLe hcSpk hSpkLeakRed hM1_B hCaps.spkLeakRed
    exact D.close_extractPrf _ (closeSmallNode_gen D N_spk (lawful_ptPrfG_domain Pt D.hLawPt)
      shortAnsNonemptyAt_ptPrfG sigmaAppend_ptPrfG (by unfold sessQueryMaxPtPrf; decide)
      (fun _ => le_rfl) (by omega) le_rfl (by omega) (by decide) (by decide) hI_spk1
      fun y hy => by
        change (M_ctx y).spk.spkLeakRed (D.ctxOf (D.f_ctx y)).2.2 (A_ext y) = _
        rw [hMCtx y hy, hSCtx y hy])
  · have hw0 : 0 < w := pos_of_ramWordWindow D.hWin
    have hSM := sessionStageIn_fits_and_small D.G_geom D.hSlot768
    obtain ⟨hFitsSlot, hSmallSlot⟩ := hSM.2.2.2.1 ⟨0, by decide⟩
    obtain ⟨hFitsConst, hSmallConst⟩ := hSM.1 1 (by decide)
    have N_spk1 := D.step1 (lawful_ptPrfG_domain Pt D.hLawPt)
      shortAnsNonemptyAt_ptPrfG (nAns_out := 2 ^ 17) (outIn := BitVec 256) (outInLen := 256)
      ((defaultIdKey, defaultIdKey), (0 : BitVec 256)) () ⟨0, by decide⟩ 1024 8 1 0 0
      (fun o x => (((D.ctxOf o).1, (D.ctxOf o).2.1), x))
      (.ctxPlusSlot 512 (upGQSlot w slotWords 1) 256) .unitAIn
      (D.toHonest _ N₀) hnRedB hnRed1 (fun _ _ _ => le_rfl)
      (le_trans (by unfold sessQueryMaxPtPrf; decide) hCap5)
      hPtPrf0 hAns217 hqLe (by decide) le_rfl hcSpk
      (by unfold sessPhaseTimeStd; exact le_rfl) hFitsSlot hSmallSlot
      (by dsimp [stageInCodeLen]; decide) (by dsimp [stageInStepBound]; decide)
      (fun o x _ hInit hx => by
        dsimp only [stageInBits]; rw [unpackWords_ctx512_of_ctx768 hw0 hInit, hx]; rfl)
      (fun o x => sessionDynIn_len_bv256 ((D.ctxOf o).1, (D.ctxOf o).2.1) x)
      (by decide) hSpkLeakRed hM1_B hCaps.spkLeakRed
    have N_spk2 := D.step1 (lawful_ptPrfG_domain Pt D.hLawPt)
      shortAnsNonemptyAt_ptPrfG (nAns_out := 2 ^ 17) (outIn := Unit) (outInLen := 0)
      () (0 : BitVec 256) ⟨1, by decide⟩ 1024 8 0 0 0
      (fun _ () => ()) (.constBits []) (.slotAIn 256)
      (D.toHonest _ N_spk1)
      (le_trans (by unfold sessQueryMaxPtPrf; decide) hGCaps.2.2.2.2.2.2.1)
      hPtPrf0 (fun _ _ _ => le_rfl)
      (le_trans (by unfold sessQueryMaxPtPrf; decide) hCap5)
      hPtPrf0 hAns217 (by omega) (by decide) le_rfl hcSpU
      (by unfold sessPhaseTimeStd; exact le_rfl) hFitsConst hSmallConst
      (by rw [stageInCodeLen, packBits_nil]; decide)
      (by rw [stageInStepBound, packBits_nil]; decide)
      (fun _ () _ _ _ => rfl)
      (fun _ () => by rw [encode_unit_length]; decide)
      (by decide) hSpecs.spkLeakRedU hXS_B hCaps.spkLeakRedU
    exact D.close_extractPrf _ (closeSmallNode_gen D N_spk2 (lawful_ptPrfG_domain Pt D.hLawPt)
      shortAnsNonemptyAt_ptPrfG sigmaAppend_ptPrfG (by unfold sessQueryMaxPtPrf; decide)
      (fun _ => le_rfl) (by omega) le_rfl (by omega) (by decide) (by decide) hI_spk2
      fun y hy => by
        change (M_ctx y).spk.spkLeakRedU (fun x => (M_ctx y).spk.spkLeakRed x (A_ext y)) = _
        rw [hMCtx y hy])
  · have hjLt : j < spkSwapHybridCount := Finset.mem_range.mp hj
    have hWit := closeCoin1IdsSeedRc_gen D ⟨0, by decide⟩ (D.toHonest _ N₀) hnRedB hnRed4 hqLe hcSpk
      (by omega) (by decide) (by decide) (hHop2PrgRedK j hjLt)
      hM2_B (hHop2Cap j hjLt) D.hCloseD_M2
    exact D.close_expandPrg _ (D.coinCert_congr hWit fun y hy => by
      change (M_ctx y).spk.hop2PrgRedK j (D.ctxOf (D.f_ctx y)).2.2 (A_ext y) = _
      rw [hMCtx y hy, hSCtx y hy])
  · have hjLt : j < spkSwapHybridCount := Finset.mem_range.mp hj
    have N_prf := step1IdsSeed_gen D (lawful_ptPrfG_domain Pt D.hLawPt)
      shortAnsNonemptyAt_ptPrfG (nAns_out := 2 ^ 17) ⟨0, by decide⟩
      (D.toHonest _ N₀) hnRedB hnRed1 (fun _ _ _ => le_rfl)
      (le_trans (by unfold sessQueryMaxPtPrf; decide) hCap5)
      hPtPrf0 hAns217 hqLe hcSpk (hHop2PrfRedK j hjLt)
      hM2_B (hCaps.hop2PrfRedK j hjLt)
    exact D.close_extractPrf _ (closeSmallNode_gen D N_prf (lawful_ptPrfG_domain Pt D.hLawPt)
      shortAnsNonemptyAt_ptPrfG sigmaAppend_ptPrfG (by unfold sessQueryMaxPtPrf; decide)
      (fun _ => le_rfl) (by omega) (by omega) (by omega) (by decide) (by decide) hI_hop2
      fun y hy => by
        change (M_ctx y).spk.hop2PrfRedK j (D.ctxOf (D.f_ctx y)).2.2 (A_ext y) = _
        rw [hMCtx y hy, hSCtx y hy])

/-- Uniform-answer-budget specialization of `sessMixMapsPurePreds_gen_at`. -/
theorem sessMixMapsPurePreds_gen
    {R : SessionRAMReds}
    (hSpecs : SessionRedsPhaseSpecs ℓ Pt w n_red qep q P_args.impl R nAns_sess bPrim)
    (hCaps : SessRedsRelocCapsAt P B qep q (withZeroHop2Prg R))
    (hHop2Cap : ∀ j < spkSwapHybridCount, D.Coin1Cap B.tierM2_B B.coin1_M2_I (R.spk.hop2PrgRedK j))
    (hPrep : B.refuseInstr + 115000 ≤ 2 * B.tierXS_I ∧ 1048576 ≤ B.tierL_B := by decide)
    (hAnsEq : D.ansSess = fun _ => nAns_sess := by rfl) :
    SessMixMapsPurePreds oa_ext idA_ext idB_ext qep q s_ext P_out
      (fun y => dynSessionMapsAt P_args w q qep (idA_ext y) (idB_ext y) R)
      A_ext :=
  sessMixMapsPurePreds_gen_at D hSpecs
    (hAnsEq.symm ▸ hSpecs.simFig8)
    (hAnsEq.symm ▸ hSpecs.simDeliverForge)
    (hAnsEq.symm ▸ hSpecs.epoch0Red)
    (hAnsEq.symm ▸ hSpecs.uniformStartRed)
    (hAnsEq.symm ▸ hSpecs.spkLeakRed)
    (fun j hj => hAnsEq.symm ▸ hSpecs.hop2PrgRedK j hj)
    (fun j hj => hAnsEq.symm ▸ hSpecs.hop2PrfRedK j hj)
    hCaps hHop2Cap hPrep

end DriverHelpers

end MixDriver

end Computational.Proofs.WordRAM.Session.AutoSessBankedChain
