/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.LegacyHeadlines.Pqxdh
public import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly  -- proof-setup: allow-public-import
import Computational.Proofs.SpecLemmas.Pqxdh.Security.HeadlineDelta

/-!
# Bridge from Form-1 PQXDH Security to Abstract Word-RAM Lemma 1 (`AbstractBridge`)

Untrusted, proofs only (`Computational/Proofs/`). Connects the per-kind Form-1 milestones
(`Form1KeyIndForAbstract` and `Form1Auth1KeyForAbstract` from `Pqxdh/UnboundedAssembly`) to the
trusted abstract textbook word-RAM statements (`PqxdhKeyIndAbstractδAt`, `PqxdhKeyIndAbstractδ`,
`PqxdhAuth1KeyAbstractδAt`, `PqxdhAuth1KeyAbstractδ`, `PqxdhAbstractδ`, and
`PqxdhCorrectAndSecureAbstractδ` in `Specifications/Pqxdh/Security/HeadlineAbstract.lean`):

1. **Monotonicity & `InSec*` insertion (§1):**
   * `le_inSecGapSig`, `le_inSecGapDh`, `le_inSecKemShCr`, `le_inSecPrfCk`, `le_inSecPrfMsgKeys`,
     `le_inSecAeadCpa`, `le_inSecPrfHmac` insert any bounded native word-RAM adversary into the
     corresponding `⨆` supremum on `ℝ≥0∞` (`CompleteLattice`, no `BddAbove` obligation).
   * `pqxdhKeyIndBound_mono`, `pqxdhKeyIndAdvantageBoundActiveδ_mono`, and
     `pqxdhAuthAdvantageBoundδ_mono` propagate arm-wise advantage inequalities through the closed-form
     PQXDH bounds via `gcongr`.
2. **Parameter & wire-fit extraction (`ExtGameAdvRAM`, `twoStageTimeH`, §2):**
   * `unboundedSide_of_abstract` and `unboundedAuthSide_of_abstract` extract `UnboundedSide S b w n`
     and `UnboundedAuthSide S b w n` from `RAMWordWindow w`, `ramWireMin ≤ n ≤ ramWireMax` /
     `authWireMin ≤ n ≤ ramWireMax`, `SetupFits32 S`, and
     `RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO` (`nIO = n + 2 ^ 18` for `KeyInd` and
     `max (n + 2 ^ 18) (2 ^ 20)` for `Auth`).
   * `ExtGameAdvRAM`, `allGameQueriesFit_of_extGameAdvRAM`, and `twoStageTimeH` (`2 * T_H` for the
     static `T₁ + T₂ ≤ 2 * T_H` split of `TargetRAMWithin2`) isolate external game-adversary and
     2-stage time-budget conventions behind single helpers.
3. **Named SC1/SC7p native transducer-linker contracts (`KeyIndTransducerLinks` &
   `AuthTransducerLinks`, §3):**
   * Package the 1-stage (`TransducerLink1`) and 2-stage (`TransducerLink2`) native RAM linking steps
     producing existential native `GapSigEufCmaAdv` / `GapDhWithSignAdv` / `KemShCrAdv` /
     `PrfCkAdv` / `PrfMsgKeysAdv` / `AeadIndCpaAdv` / `PrfHmacAdv` witnesses (`State := RAMSnapshot r`),
     carrying `SpqrOutBounded P`, `cpaChOK n` (`9 * |m_i| ≤ n` on `Auth.cpa` matching
     `AeadCpaNativeRAMWithin`), honest-challenger `HonestResp` (`respBits.length ≤ n` under
     `PrimAnsHonest`), and `D_red < 2 ^ 80` (discharged by `decide` at `keyIndAdviceBudget = 2 ^ 35`
     and `authAdviceBudget = 2 ^ 38`).
4. **Top-level `*Abstract*_of_form1` & `*_of_kindHyps` bridges (§4):**
   * `pqxdhKeyIndAbstractδAt_of_form1`, `pqxdhKeyIndAbstractδ_of_form1`,
     `pqxdhAuth1KeyAbstractδAt_of_form1`, `pqxdhAuth1KeyAbstractδ_of_form1`,
     `pqxdhAbstractδAt_of_form1`, `pqxdhAbstractδ_of_form1`,
     `pqxdhCorrectAndSecureAbstractδAt_of_form1`, `pqxdhCorrectAndSecureAbstractδ_of_form1`, and
     their kind-split corollaries `*_of_kindHyps`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AbstractBridge

open scoped ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit AllQueriesFit BitCodec Fits GameAdvRAMWithin
  OracleRAMTransducer RAMWidthOK RAMWordWindow TwoStageRAMTransducer ramWireMax)
open _root_.SignalPqxdh (AeadIndCpa AeadIndCpaAdv Auth1KeyAdvantage AuthAdversary BoundedAdv
  CryptoWellFormedPrimitivesδ GapDhWithSign GapDhWithSignAdv GapSigEufCma GapSigEufCmaAdv
  KemDeltaCorrect KemShCr KemShCrAdv KeyInd1KeyRoAdvantage KeyIndAdversary PqxdhCorrect
  PrfChainKey PrfCkAdv PrfHmac PrfHmacAdv PrfMsgKeys PrfMsgKeysAdv Primitives QueryBudget Setup
  WellFormedPrimitivesδ authSpec gdhPrimQueryBudget gdhQueryBudget keyIndSpec pqxdhAuthBound
  pqxdhKeyIndBound pqxdhKeyIndBoundActive primQueryBudget)
open _root_.SignalPqxdh.Security (authGdhQueryBudget authKindCounts keyIndKindCounts
  pqxdhAuthAdvantageBoundδ pqxdhKeyIndAdvantageBoundActiveδ stepCostBudgetRAM
  wellFormedδ_pqxdhCorrect)
open _root_.SignalPqxdh.Security.RAM (authGame ckAdvOf ckWire cpaAdvOf cpaWire gdhAdvOf gdhWire
  intAdvOf intWire keyIndGame mkAdvOf mkWire pqxdhRAMTime shcrAdvOf shcrWire sigAdvOf sigWire)
open _root_.SignalPqxdh.Security.Abstract (AeadCpaNativeRAMWithin GapDhNativeRAMWithin
  GapSigNativeRAMWithin InSecAeadCpa InSecGapDh InSecGapSig InSecKemShCr InSecPrfCk InSecPrfHmac
  InSecPrfMsgKeys KemShCrNativeRAMWithin PqxdhAbstractδ PqxdhAbstractδAt PqxdhAuth1KeyAbstractδ
  PqxdhAuth1KeyAbstractδAt PqxdhCorrectAndSecureAbstractδ PqxdhCorrectAndSecureAbstractδAt
  PqxdhKeyIndAbstractδ PqxdhKeyIndAbstractδAt PrfCkNativeRAMWithin PrfHmacNativeRAMWithin
  PrfMsgKeysNativeRAMWithin SetupFits32 SpqrOutBounded authAdviceBudget authWireMin
  keyIndAdviceBudget pqxdhAddrBudget pqxdhDescH pqxdhKeyIndInSecBoundδ pqxdhTimeH ramWireMin)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs
  (pqxdhKeyInd1KeyKindCostedSims)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindBundle (auth1KeyKindDslFamily)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (Auth1KeyUnboundedRAMHyps
  AuthAdvOK CkInHonest CpaIn₂Honest Form1Auth1KeyForAbstract Form1KeyIndForAbstract GdhInHonest
  IntAnsHonest KeyIndAdvOK KeyIndUnboundedRAMHyps MkAnsHonest PrimAnsHonest RAMRed2ForAbstract
  RAMRedForAbstract Res1ForAbstract Res2ForAbstract ShcrIn₁Honest ShcrIn₂Honest SigDdhAnsHonest
  SigInHonest SpqrOutBoundedLinear UnboundedAuthSide UnboundedSide UnitInHonest authNIO cpaChOK
  gdhChalPreds intChalPreds keyIndNIO mkChalPreds pqChalAnsBudget pqPrimAnsBudget
  pqxdhAuth1KeyForAbstract_of_kindHyps pqxdhKeyIndForAbstract_of_kindHyps pqxdhRAMTimeMin
  primChalPreds ramWidthOK_mono_time sigChalPreds)

/-! ## 1. `InSec*` insertion and closed-form PQXDH bound monotonicity -/

theorem le_inSecGapSig {P : Primitives} {w T D q_sig q_ddh q_prim : ℕ} {A : GapSigEufCmaAdv}
    (hB : A.Bounded ∧ A.q_sig ≤ q_sig ∧ A.q_ddh ≤ q_ddh ∧ A.q_prim ≤ q_prim)
    (hR : GapSigNativeRAMWithin w T D A) :
    GapSigEufCma P P.isValidDhTriple A ≤ InSecGapSig P w T D q_sig q_ddh q_prim := by
  unfold InSecGapSig
  exact le_iSup_of_le A (le_iSup_of_le hB (le_iSup_of_le hR le_rfl))

theorem le_inSecGapDh {P : Primitives} {w T D q_ddh q_sig q_prim : ℕ} {A : GapDhWithSignAdv}
    (hB : A.Bounded ∧ A.q_ddh ≤ q_ddh ∧ A.q_sig ≤ q_sig ∧ A.q_prim ≤ q_prim)
    (hR : GapDhNativeRAMWithin w T D A) :
    GapDhWithSign P P.isValidDhTriple P.pow8 A ≤ InSecGapDh P w T D q_ddh q_sig q_prim := by
  unfold InSecGapDh
  exact le_iSup_of_le A (le_iSup_of_le hB (le_iSup_of_le hR le_rfl))

theorem le_inSecKemShCr {P : Primitives} {w T D q_prim : ℕ} {A : KemShCrAdv}
    (hB : A.Bounded ∧ A.q_prim ≤ q_prim) (hR : KemShCrNativeRAMWithin w T D A) :
    KemShCr P A ≤ InSecKemShCr P w T D q_prim := by
  unfold InSecKemShCr
  exact le_iSup_of_le A (le_iSup_of_le hB (le_iSup_of_le hR le_rfl))

theorem le_inSecPrfCk {P : Primitives} {w T D q_prim : ℕ} {A : PrfCkAdv}
    (hB : A.Bounded ∧ A.q_prim ≤ q_prim) (hR : PrfCkNativeRAMWithin w T D A) :
    PrfChainKey P A ≤ InSecPrfCk P w T D q_prim := by
  unfold InSecPrfCk
  exact le_iSup_of_le A (le_iSup_of_le hB (le_iSup_of_le hR le_rfl))

theorem le_inSecPrfMsgKeys {P : Primitives} {w T D q_prf q_prim : ℕ} {A : PrfMsgKeysAdv}
    (hB : A.Bounded ∧ A.q_prf ≤ q_prf ∧ A.q_prim ≤ q_prim)
    (hR : PrfMsgKeysNativeRAMWithin w T D A) :
    PrfMsgKeys P A ≤ InSecPrfMsgKeys P w T D q_prf q_prim := by
  unfold InSecPrfMsgKeys
  exact le_iSup_of_le A (le_iSup_of_le hB (le_iSup_of_le hR le_rfl))

theorem le_inSecAeadCpa {P : Primitives} {w n T D q_prim : ℕ} {A : AeadIndCpaAdv}
    (hB : A.Bounded ∧ A.q_prim ≤ q_prim) (hR : AeadCpaNativeRAMWithin w n T D A) :
    AeadIndCpa P A ≤ InSecAeadCpa P w n T D q_prim := by
  unfold InSecAeadCpa
  exact le_iSup_of_le A (le_iSup_of_le hB (le_iSup_of_le hR le_rfl))

theorem le_inSecPrfHmac {P : Primitives} {w T D q_prf q_prim : ℕ} {A : PrfHmacAdv}
    (hB : A.Bounded ∧ A.q_prf ≤ q_prf ∧ A.q_prim ≤ q_prim)
    (hR : PrfHmacNativeRAMWithin w T D A) :
    PrfHmac P A ≤ InSecPrfHmac P w T D q_prf q_prim := by
  unfold InSecPrfHmac
  exact le_iSup_of_le A (le_iSup_of_le hB (le_iSup_of_le hR le_rfl))

theorem pqxdhKeyIndBound_mono {S : Setup} {s₁ s₂ k₁ k₂ g₁ g₂ : ℝ≥0∞}
    (hs : s₁ ≤ s₂) (hk : k₁ ≤ k₂) (hg : g₁ ≤ g₂) :
    pqxdhKeyIndBound S s₁ k₁ g₁ ≤ pqxdhKeyIndBound S s₂ k₂ g₂ := by
  unfold pqxdhKeyIndBound
  gcongr

theorem pqxdhKeyIndAdvantageBoundActiveδ_mono {S : Setup} {q_on : ℕ} {δ s₁ s₂ k₁ k₂ g₁ g₂ : ℝ≥0∞}
    (hs : s₁ ≤ s₂) (hk : k₁ ≤ k₂) (hg : g₁ ≤ g₂) :
    pqxdhKeyIndAdvantageBoundActiveδ S q_on δ s₁ k₁ g₁ ≤
      pqxdhKeyIndAdvantageBoundActiveδ S q_on δ s₂ k₂ g₂ := by
  unfold pqxdhKeyIndAdvantageBoundActiveδ pqxdhKeyIndBoundActive
  dsimp only
  gcongr

theorem pqxdhAuthAdvantageBoundδ_mono {S : Setup} {q_roRoot : ℕ}
    {δ s₁ s₂ k₁ k₂ g₁ g₂ ck₁ ck₂ mk₁ mk₂ cpa₁ cpa₂ hm₁ hm₂ : ℝ≥0∞}
    (hs : s₁ ≤ s₂) (hk : k₁ ≤ k₂) (hg : g₁ ≤ g₂)
    (hck : ck₁ ≤ ck₂) (hmk : mk₁ ≤ mk₂) (hcpa : cpa₁ ≤ cpa₂) (hhm : hm₁ ≤ hm₂) :
    pqxdhAuthAdvantageBoundδ S q_roRoot δ s₁ k₁ g₁ ck₁ mk₁ cpa₁ hm₁ ≤
      pqxdhAuthAdvantageBoundδ S q_roRoot δ s₂ k₂ g₂ ck₂ mk₂ cpa₂ hm₂ := by
  unfold pqxdhAuthAdvantageBoundδ pqxdhAuthBound
  have hki := pqxdhKeyIndBound_mono (S := S) hs hk hg
  gcongr

/-! ## 2. `UnboundedSide` / `UnboundedAuthSide`, `SpqrOutBounded`, and isolated `ExtGameAdvRAM` -/

theorem spqrOutBoundedLinear_of_abstract {P : Primitives} (h : SpqrOutBounded P) :
    SpqrOutBoundedLinear P :=
  h

theorem stepCostBudgetSplitRAM_mono_q_off (S : Setup) (b : QueryBudget) {q₁ q₂ : ℕ}
    (hq : q₁ ≤ q₂) :
    SignalPqxdh.Security.stepCostBudgetSplitRAM S b q₁ ≤
      SignalPqxdh.Security.stepCostBudgetSplitRAM S b q₂ := by
  unfold SignalPqxdh.Security.stepCostBudgetSplitRAM
  dsimp only
  have hM : min q₁ b.q_total ≤ min q₂ b.q_total := by omega
  have hLog : Nat.log 2 (min q₁ b.q_total + 2 * min b.q_on b.q_total + 1) ≤
      Nat.log 2 (min q₂ b.q_total + 2 * min b.q_on b.q_total + 1) :=
    Nat.log_mono_right (by omega)
  have hT3 : 2 ^ 10 * (min b.q_on b.q_total + min q₁ b.q_total + 1) *
        (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) ≤
      2 ^ 10 * (min b.q_on b.q_total + min q₂ b.q_total + 1) *
        (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  have hT4 : 2 ^ 13 * (min q₁ b.q_total + min b.q_on b.q_total) *
        ((Nat.log 2 (min q₁ b.q_total + 2 * min b.q_on b.q_total + 1) + 1) + 4) ≤
      2 ^ 13 * (min q₂ b.q_total + min b.q_on b.q_total) *
        ((Nat.log 2 (min q₂ b.q_total + 2 * min b.q_on b.q_total + 1) + 1) + 4) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
  have hT5 : 2 ^ 13 * min q₁ b.q_total * min b.q_on b.q_total ≤
      2 ^ 13 * min q₂ b.q_total * min b.q_on b.q_total :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hM)
  omega

theorem pqxdhTimeH_mono_q_off (S : Setup) (b : QueryBudget) {q₁ q₂ : ℕ} (hq : q₁ ≤ q₂)
    (T_A nIO : ℕ) :
    pqxdhTimeH S b q₁ T_A nIO ≤ pqxdhTimeH S b q₂ T_A nIO := by
  have hMono := stepCostBudgetSplitRAM_mono_q_off S b hq
  have hc : min (stepCostBudgetRAM S b) (SignalPqxdh.Security.stepCostBudgetSplitRAM S b q₁) ≤
      min (stepCostBudgetRAM S b) (SignalPqxdh.Security.stepCostBudgetSplitRAM S b q₂) := by omega
  unfold pqxdhTimeH MainSecurity.ramTime
  dsimp only
  have h1 := Nat.mul_le_mul_left MainSecurity.ramTimeK hc
  have h2 := Nat.mul_le_mul_right (nIO + 64) hc
  omega

theorem pqxdhTimeH_le_addrBudget (S : Setup) (b : QueryBudget) {q_off : ℕ}
    (hq : q_off ≤ b.q_ro + b.q_roRoot) (T_A nIO : ℕ) :
    pqxdhTimeH S b q_off T_A nIO ≤ pqxdhAddrBudget S b T_A nIO :=
  pqxdhTimeH_mono_q_off S b hq T_A nIO

theorem pqxdhRAMTimeMin_le_addrBudget (S : Setup) (b : QueryBudget) {q_off : ℕ}
    (hq : q_off ≤ b.q_ro + b.q_roRoot) (T_A nIO : ℕ) :
    pqxdhRAMTimeMin S b q_off nIO ≤ pqxdhAddrBudget S b T_A nIO := by
  have hMono := stepCostBudgetSplitRAM_mono_q_off S b hq
  have hc : min (stepCostBudgetRAM S b) (SignalPqxdh.Security.stepCostBudgetSplitRAM S b q_off) ≤
      min (stepCostBudgetRAM S b)
        (SignalPqxdh.Security.stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)) := by omega
  unfold pqxdhRAMTimeMin pqxdhRAMTime SignalPqxdh.Security.RAM.pqxdhRAMTimeSplit
    pqxdhAddrBudget pqxdhTimeH MainSecurity.ramTime
  dsimp only
  have hMinRam :
      min (MainSecurity.ramTimeK * stepCostBudgetRAM S b +
            MainSecurity.ramQueryIOK * ((b.q_total + 1) * (nIO + 1)) +
            MainSecurity.ramTime0)
          (MainSecurity.ramTimeK * SignalPqxdh.Security.stepCostBudgetSplitRAM S b q_off +
            MainSecurity.ramQueryIOK * ((b.q_total + 1) * (nIO + 1)) +
            MainSecurity.ramTime0) =
        MainSecurity.ramTimeK *
            min (stepCostBudgetRAM S b) (SignalPqxdh.Security.stepCostBudgetSplitRAM S b q_off) +
          MainSecurity.ramQueryIOK * ((b.q_total + 1) * (nIO + 1)) +
          MainSecurity.ramTime0 := by
    rcases le_total (stepCostBudgetRAM S b)
        (SignalPqxdh.Security.stepCostBudgetSplitRAM S b q_off) with hle | hle
    · rw [Nat.min_eq_left hle, Nat.min_eq_left]
      have := Nat.mul_le_mul_left MainSecurity.ramTimeK hle; omega
    · rw [Nat.min_eq_right hle, Nat.min_eq_right]
      have := Nat.mul_le_mul_left MainSecurity.ramTimeK hle; omega
  rw [hMinRam]
  have h1 := Nat.mul_le_mul_left MainSecurity.ramTimeK hc
  omega

theorem minT_add_nIO_le_pqxdhAddrBudget (S : Setup) (b : QueryBudget)
    {q_off T_unif T_split Q_unif Q_split T_ki nIO : ℕ}
    (hqOff : q_off ≤ b.q_ro + b.q_roRoot)
    (hTu : 2 * T_unif + 16 * Q_unif + 64 ≤ pqxdhRAMTime S b nIO)
    (hTs : 2 * T_split + 16 * Q_split + 64 ≤
      SignalPqxdh.Security.RAM.pqxdhRAMTimeSplit S b q_off nIO) :
    min T_unif T_split + nIO + 3 ≤ pqxdhAddrBudget S b T_ki nIO := by
  have hRamMin : min (pqxdhRAMTime S b nIO)
      (SignalPqxdh.Security.RAM.pqxdhRAMTimeSplit S b q_off nIO) ≤
      pqxdhAddrBudget S b T_ki nIO :=
    pqxdhRAMTimeMin_le_addrBudget S b hqOff T_ki nIO
  have hMinT : 2 * min T_unif T_split + 64 ≤ pqxdhAddrBudget S b T_ki nIO :=
    le_trans (le_min
      (le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.min_le_left _ _)) 64)
        (le_trans (Nat.add_le_add_right (Nat.le_add_right _ _) 64) hTu))
      (le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.min_le_right _ _)) 64)
        (le_trans (Nat.add_le_add_right (Nat.le_add_right _ _) 64) hTs))) hRamMin
  have hIO_le_addr : 1024 * (nIO + 1) ≤ pqxdhAddrBudget S b T_ki nIO := by
    unfold pqxdhAddrBudget pqxdhTimeH MainSecurity.linkOverhead
    dsimp only
    have h1 : nIO + 1 ≤ (b.q_total + 1) * (nIO + 1) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    omega
  omega

theorem minQ_le_pqxdhAddrBudget (S : Setup) (b : QueryBudget)
    {q_off T_unif T_split Q_unif Q_split T_ki nIO : ℕ}
    (hqOff : q_off ≤ b.q_ro + b.q_roRoot)
    (hTu : 2 * T_unif + 16 * Q_unif + 64 ≤ pqxdhRAMTime S b nIO)
    (hTs : 2 * T_split + 16 * Q_split + 64 ≤
      SignalPqxdh.Security.RAM.pqxdhRAMTimeSplit S b q_off nIO) :
    min Q_unif Q_split ≤ pqxdhAddrBudget S b T_ki nIO := by
  have hRamMin : min (pqxdhRAMTime S b nIO)
      (SignalPqxdh.Security.RAM.pqxdhRAMTimeSplit S b q_off nIO) ≤
      pqxdhAddrBudget S b T_ki nIO :=
    pqxdhRAMTimeMin_le_addrBudget S b hqOff T_ki nIO
  have hMinQ : 16 * min Q_unif Q_split + 64 ≤ pqxdhAddrBudget S b T_ki nIO :=
    le_trans (le_min
      (le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 16 (Nat.min_le_left _ _)) 64)
        (le_trans (Nat.add_le_add_right (Nat.le_add_left _ _) 64) hTu))
      (le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 16 (Nat.min_le_right _ _)) 64)
        (le_trans (Nat.add_le_add_right (Nat.le_add_left _ _) 64) hTs))) hRamMin
  omega

theorem unboundedSide_of_abstract {S : Setup} {b : QueryBudget} {w n T_A : ℕ}
    (hS : SetupFits32 S) (hw : RAMWordWindow w) (hn : ramWireMin ≤ n) (hnMax : n ≤ ramWireMax)
    (hOK : RAMWidthOK w (16 * pqxdhAddrBudget S b T_A (keyIndNIO n)) (keyIndNIO n)) :
    UnboundedSide S b w n := by
  have hn' : _root_.SignalPqxdh.Security.RAM.ramWireMin ≤ n := hn
  have hS' : _root_.SignalPqxdh.SetupFits32 S := hS
  refine ⟨hw, hn', hnMax, hS', ramWidthOK_mono_time ?_ hOK⟩
  have hle := pqxdhRAMTimeMin_le_addrBudget S b (Nat.le_add_right b.q_ro b.q_roRoot) T_A (keyIndNIO n)
  omega

theorem unboundedAuthSide_of_abstract {S : Setup} {b : QueryBudget} {w n T_A : ℕ}
    (hS : SetupFits32 S) (hw : RAMWordWindow w) (hn : authWireMin ≤ n) (hnMax : n ≤ ramWireMax)
    (hOK : RAMWidthOK w (16 * pqxdhAddrBudget S b T_A (authNIO n)) (authNIO n)) :
    UnboundedAuthSide S b w n := by
  have hn' : _root_.SignalPqxdh.Security.RAM.authWireMin ≤ n := hn
  have hS' : _root_.SignalPqxdh.SetupFits32 S := hS
  refine ⟨hw, hn', hnMax, hS', ramWidthOK_mono_time ?_ hOK⟩
  have hle := pqxdhRAMTimeMin_le_addrBudget S b le_rfl T_A (authNIO n)
  omega

/-- Single-point alias for the external game-adversary word-RAM class of `HeadlineAbstract`
(`GameAdvRAMWithin`, carrying canonical raw `.query` buffers + `AllQueriesFit n oa`). -/
abbrev ExtGameAdvRAM {ι : Type} (G : OracleSpec ι)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (w n T Q D : ℕ) (oa : OracleComp (unifSpec + G) Bool) : Prop :=
  GameAdvRAMWithin G w n T Q D oa

theorem allGameQueriesFit_of_extGameAdvRAM {ι : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {w n T Q D : ℕ} {oa : OracleComp (unifSpec + G) Bool}
    (hA : ExtGameAdvRAM G w n T Q D oa) :
    AllGameQueriesFit n oa :=
  hA.2

/-- Two-stage static `T₁ + T₂ ≤ 2 * T_H` time budget (`T₁ = T_H`, `T₂ = T_H`) used by
`InSecKemShCr` and `InSecAeadCpa` in `HeadlineAbstract`. -/
abbrev twoStageTimeH (T_H : ℕ) : ℕ := 2 * T_H

/-! ## 3. Named SC1/SC7p native transducer-linker hypotheses (`KeyIndTransducerLinks` & `AuthTransducerLinks`) -/

/-- **Named native transducer-linking obligation for `KeyInd` (`SC1` `TransducerLink1` + `SC7p`
`TransducerLink2`):**
Given `D_red < 2 ^ 80` (satisfied by `keyIndAdviceBudget = 2 ^ 35`), `SpqrOutBounded P`, a native
`(w, n, T_A, b.q_total, D_A)` `KeyIndAdversary` `A` in bank `0` (`< 2 ^ (w - 4)`), and per-kind
`RAMRedForAbstract` / `RAMRed2ForAbstract` certificates at `(n, keyIndNIO n)` (`256 * R.descBits ≤
D_red`, `touched < S_red`, and honest-challenger `respBits.length ≤ n`), linking `R` with `A`
produces native word-RAM adversaries `(sigNat, gdhNat, shcrNat)` within
`(T_H, twoStageTimeH T_H, pqxdhDescH D_red D_A)` (`T_H = pqxdhTimeH S b b.q_ro T_A (keyIndNIO n)`)
whose primitive advantages dominate `(sigAdvOf, gdhAdvOf, shcrAdvOf)`.

**Satisfiability witness:** `SC1`'s `NativePhaseReloc` + `TransducerLink1` (`compileAdvUnit ≤
512 * D_A`, bank-1 relocation `2 * T_red + 16 * Q_chal + 64 ≤ ramTime`, `256 * R.descBits ≤ D_red`,
`RAMPhaseHaltsContAt` → `ramRunHaltsAt` via `ramRunHaltsAt_of_supportAnsAt`, `.noneResp` fallback on
`respLen > n` unused along `SigDdhAnsHonest`) and `SC7p`'s `TransducerLink2`
(`State := RAMSnapshot R.r`, static `T₁ = T_H, T₂ = T_H` in `twoStageTimeH T_H = 2 * T_H`,
`KemShCr_eq_of_coup_ansAt` via `supportAnsAt` + `ShortAnsWitness` under `SpqrOutBounded P`). -/
structure KeyIndTransducerLinks (S : Setup) (D_red : ℕ) : Prop where
  sig_link :
    SetupFits32 S → D_red < 2 ^ 80 →
    ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P → SpqrOutBounded P →
    ∀ (b : QueryBudget) (w n T_A D_A : ℕ),
      let nIO := keyIndNIO n
      RAMWordWindow w → ramWireMin ≤ n → n ≤ ramWireMax →
      RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO → Fits w D_A →
      ∀ (A : BoundedAdv (KeyIndAdversary S) b),
        ExtGameAdvRAM (keyIndSpec S) w n T_A b.q_total D_A A.1.run →
        ∀ R_sig : OracleRAMTransducer,
          RAMRedForAbstract D_red S b w n nIO b.q_ro (keyIndKindCounts b) pqChalAnsBudget
            SigInHonest SigDdhAnsHonest sigChalPreds
            ![2 * min S.N_spk_tot S.N_recv, gdhQueryBudget S b, gdhPrimQueryBudget S b]
            (sigWire (keyIndGame S)) R_sig (KeyIndAdvOK S b) →
          let sig := sigAdvOf w R_sig (keyIndGame S) A.1.run b.q_total
            (2 * min S.N_spk_tot S.N_recv) (gdhQueryBudget S b) (gdhPrimQueryBudget S b)
          sig.Bounded →
          ∃ sigNat : GapSigEufCmaAdv,
            (sigNat.Bounded ∧ sigNat.q_sig ≤ 2 * min S.N_spk_tot S.N_recv ∧
              sigNat.q_ddh ≤ gdhQueryBudget S b ∧ sigNat.q_prim ≤ gdhPrimQueryBudget S b) ∧
            GapSigNativeRAMWithin w (pqxdhTimeH S b b.q_ro T_A nIO) (pqxdhDescH D_red D_A) sigNat ∧
            GapSigEufCma P P.isValidDhTriple sig ≤ GapSigEufCma P P.isValidDhTriple sigNat
  gdh_link :
    SetupFits32 S → D_red < 2 ^ 80 →
    ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P → SpqrOutBounded P →
    ∀ (b : QueryBudget) (w n T_A D_A : ℕ),
      let nIO := keyIndNIO n
      RAMWordWindow w → ramWireMin ≤ n → n ≤ ramWireMax →
      RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO → Fits w D_A →
      ∀ (A : BoundedAdv (KeyIndAdversary S) b),
        ExtGameAdvRAM (keyIndSpec S) w n T_A b.q_total D_A A.1.run →
        ∀ R_gdh : OracleRAMTransducer,
          RAMRedForAbstract D_red S b w n nIO b.q_ro (keyIndKindCounts b) pqChalAnsBudget
            GdhInHonest SigDdhAnsHonest gdhChalPreds
            ![gdhQueryBudget S b, 2 * min S.N_spk_tot S.N_recv, gdhPrimQueryBudget S b]
            (gdhWire (keyIndGame S)) R_gdh (KeyIndAdvOK S b) →
          let gdh := gdhAdvOf w R_gdh (keyIndGame S) A.1.run b.q_total
            (gdhQueryBudget S b) (2 * min S.N_spk_tot S.N_recv) (gdhPrimQueryBudget S b)
          gdh.Bounded →
          ∃ gdhNat : GapDhWithSignAdv,
            (gdhNat.Bounded ∧ gdhNat.q_ddh ≤ gdhQueryBudget S b ∧
              gdhNat.q_sig ≤ 2 * min S.N_spk_tot S.N_recv ∧
              gdhNat.q_prim ≤ gdhPrimQueryBudget S b) ∧
            GapDhNativeRAMWithin w (pqxdhTimeH S b b.q_ro T_A nIO) (pqxdhDescH D_red D_A) gdhNat ∧
            GapDhWithSign P P.isValidDhTriple P.pow8 gdh ≤
              GapDhWithSign P P.isValidDhTriple P.pow8 gdhNat
  shcr_link :
    SetupFits32 S → D_red < 2 ^ 80 →
    ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P → SpqrOutBounded P →
    ∀ (b : QueryBudget) (w n T_A D_A : ℕ),
      let nIO := keyIndNIO n
      RAMWordWindow w → ramWireMin ≤ n → n ≤ ramWireMax →
      RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO → Fits w D_A →
      ∀ (A : BoundedAdv (KeyIndAdversary S) b),
        ExtGameAdvRAM (keyIndSpec S) w n T_A b.q_total D_A A.1.run →
        ∀ R_shcr : TwoStageRAMTransducer,
          RAMRed2ForAbstract D_red S b w n nIO b.q_ro (keyIndKindCounts b) ShcrIn₁Honest
            ShcrIn₂Honest (primQueryBudget S b) (shcrWire (keyIndGame S)) R_shcr
            (fun _ => True) (KeyIndAdvOK S b) →
          let shcr := shcrAdvOf w R_shcr (keyIndGame S) A.1.run b.q_total (primQueryBudget S b)
          shcr.Bounded →
          ∃ shcrNat : KemShCrAdv,
            (shcrNat.Bounded ∧ shcrNat.q_prim ≤ primQueryBudget S b) ∧
            KemShCrNativeRAMWithin w (twoStageTimeH (pqxdhTimeH S b b.q_ro T_A nIO))
              (pqxdhDescH D_red D_A) shcrNat ∧
            KemShCr P shcr ≤ KemShCr P shcrNat

/-- **Named native transducer-linking obligation for `Auth` (`SC1` `TransducerLink1` + `SC7p`
`TransducerLink2`):**
7-arm counterpart of `KeyIndTransducerLinks` at `q_off = b.q_ro + b.q_roRoot`, `authWireMin ≤ n`,
and `nIO = authNIO n = max (n + 2 ^ 18) (2 ^ 20)`, producing existential native adversaries
`(sigNat, shcrNat, gdhNat, ckNat, mkNat, cpaNat, hmNat)` within `(T_H, twoStageTimeH T_H, D_H)`.

**Satisfiability witness:** `SC1`'s `TransducerLink1` (5 single-stage arms: `sig`, `gdh`, `ck`,
`msgk`, `int`) and `SC7p`'s `TransducerLink2` (2 two-stage arms: `shcr` and `cpa` at
`twoStageTimeH T_H = 2 * T_H`, Stage-2 input bound `n + 2 ^ 16 ≤ authNIO n`, `cpaChOK n` giving
`9 * |m_i| ≤ n` in `AeadCpaNativeRAMWithin`, and `ShortAnsWitness` under `SpqrOutBounded P`). -/
structure AuthTransducerLinks (S : Setup) (D_red : ℕ) : Prop where
  sig_link :
    SetupFits32 S → D_red < 2 ^ 80 →
    ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P → SpqrOutBounded P →
    ∀ (b : QueryBudget) (w n T_A D_A : ℕ),
      let nIO := authNIO n
      RAMWordWindow w → authWireMin ≤ n → n ≤ ramWireMax →
      RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO → Fits w D_A →
      ∀ (A : BoundedAdv (AuthAdversary S) b),
        ExtGameAdvRAM (authSpec S) w n T_A b.q_total D_A A.1.run →
        ∀ R_sig : OracleRAMTransducer,
          RAMRedForAbstract D_red S b w n nIO (b.q_ro + b.q_roRoot) (authKindCounts b)
            pqChalAnsBudget SigInHonest SigDdhAnsHonest sigChalPreds
            ![2 * min S.N_spk_tot S.N_recv, authGdhQueryBudget S b, gdhPrimQueryBudget S b]
            (sigWire (authGame S)) R_sig (AuthAdvOK S b) →
          let sig := sigAdvOf w R_sig (authGame S) A.1.run b.q_total
            (2 * min S.N_spk_tot S.N_recv) (authGdhQueryBudget S b) (gdhPrimQueryBudget S b)
          sig.Bounded →
          ∃ sigNat : GapSigEufCmaAdv,
            (sigNat.Bounded ∧ sigNat.q_sig ≤ 2 * min S.N_spk_tot S.N_recv ∧
              sigNat.q_ddh ≤ authGdhQueryBudget S b ∧ sigNat.q_prim ≤ gdhPrimQueryBudget S b) ∧
            GapSigNativeRAMWithin w (pqxdhTimeH S b (b.q_ro + b.q_roRoot) T_A nIO)
              (pqxdhDescH D_red D_A) sigNat ∧
            GapSigEufCma P P.isValidDhTriple sig ≤ GapSigEufCma P P.isValidDhTriple sigNat
  shcr_link :
    SetupFits32 S → D_red < 2 ^ 80 →
    ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P → SpqrOutBounded P →
    ∀ (b : QueryBudget) (w n T_A D_A : ℕ),
      let nIO := authNIO n
      RAMWordWindow w → authWireMin ≤ n → n ≤ ramWireMax →
      RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO → Fits w D_A →
      ∀ (A : BoundedAdv (AuthAdversary S) b),
        ExtGameAdvRAM (authSpec S) w n T_A b.q_total D_A A.1.run →
        ∀ R_shcr : TwoStageRAMTransducer,
          RAMRed2ForAbstract D_red S b w n nIO (b.q_ro + b.q_roRoot) (authKindCounts b)
            ShcrIn₁Honest ShcrIn₂Honest (primQueryBudget S b) (shcrWire (authGame S)) R_shcr
            (fun _ => True) (AuthAdvOK S b) →
          let shcr := shcrAdvOf w R_shcr (authGame S) A.1.run b.q_total (primQueryBudget S b)
          shcr.Bounded →
          ∃ shcrNat : KemShCrAdv,
            (shcrNat.Bounded ∧ shcrNat.q_prim ≤ primQueryBudget S b) ∧
            KemShCrNativeRAMWithin w (twoStageTimeH (pqxdhTimeH S b (b.q_ro + b.q_roRoot) T_A nIO))
              (pqxdhDescH D_red D_A) shcrNat ∧
            KemShCr P shcr ≤ KemShCr P shcrNat
  gdh_link :
    SetupFits32 S → D_red < 2 ^ 80 →
    ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P → SpqrOutBounded P →
    ∀ (b : QueryBudget) (w n T_A D_A : ℕ),
      let nIO := authNIO n
      RAMWordWindow w → authWireMin ≤ n → n ≤ ramWireMax →
      RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO → Fits w D_A →
      ∀ (A : BoundedAdv (AuthAdversary S) b),
        ExtGameAdvRAM (authSpec S) w n T_A b.q_total D_A A.1.run →
        ∀ R_gdh : OracleRAMTransducer,
          RAMRedForAbstract D_red S b w n nIO (b.q_ro + b.q_roRoot) (authKindCounts b)
            pqChalAnsBudget GdhInHonest SigDdhAnsHonest gdhChalPreds
            ![authGdhQueryBudget S b, 2 * min S.N_spk_tot S.N_recv, gdhPrimQueryBudget S b]
            (gdhWire (authGame S)) R_gdh (AuthAdvOK S b) →
          let gdh := gdhAdvOf w R_gdh (authGame S) A.1.run b.q_total
            (authGdhQueryBudget S b) (2 * min S.N_spk_tot S.N_recv) (gdhPrimQueryBudget S b)
          gdh.Bounded →
          ∃ gdhNat : GapDhWithSignAdv,
            (gdhNat.Bounded ∧ gdhNat.q_ddh ≤ authGdhQueryBudget S b ∧
              gdhNat.q_sig ≤ 2 * min S.N_spk_tot S.N_recv ∧
              gdhNat.q_prim ≤ gdhPrimQueryBudget S b) ∧
            GapDhNativeRAMWithin w (pqxdhTimeH S b (b.q_ro + b.q_roRoot) T_A nIO)
              (pqxdhDescH D_red D_A) gdhNat ∧
            GapDhWithSign P P.isValidDhTriple P.pow8 gdh ≤
              GapDhWithSign P P.isValidDhTriple P.pow8 gdhNat
  ck_link :
    SetupFits32 S → D_red < 2 ^ 80 →
    ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P → SpqrOutBounded P →
    ∀ (b : QueryBudget) (w n T_A D_A : ℕ),
      let nIO := authNIO n
      RAMWordWindow w → authWireMin ≤ n → n ≤ ramWireMax →
      RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO → Fits w D_A →
      ∀ (A : BoundedAdv (AuthAdversary S) b),
        ExtGameAdvRAM (authSpec S) w n T_A b.q_total D_A A.1.run →
        ∀ R_ck : OracleRAMTransducer,
          RAMRedForAbstract D_red S b w n nIO (b.q_ro + b.q_roRoot) (authKindCounts b)
            pqPrimAnsBudget CkInHonest PrimAnsHonest primChalPreds ![primQueryBudget S b]
            (ckWire (authGame S)) R_ck (AuthAdvOK S b) →
          let ck := ckAdvOf w R_ck (authGame S) A.1.run b.q_total (primQueryBudget S b)
          ck.Bounded →
          ∃ ckNat : PrfCkAdv,
            (ckNat.Bounded ∧ ckNat.q_prim ≤ primQueryBudget S b) ∧
            PrfCkNativeRAMWithin w (pqxdhTimeH S b (b.q_ro + b.q_roRoot) T_A nIO)
              (pqxdhDescH D_red D_A) ckNat ∧
            PrfChainKey P ck ≤ PrfChainKey P ckNat
  mk_link :
    SetupFits32 S → D_red < 2 ^ 80 →
    ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P → SpqrOutBounded P →
    ∀ (b : QueryBudget) (w n T_A D_A : ℕ),
      let nIO := authNIO n
      RAMWordWindow w → authWireMin ≤ n → n ≤ ramWireMax →
      RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO → Fits w D_A →
      ∀ (A : BoundedAdv (AuthAdversary S) b),
        ExtGameAdvRAM (authSpec S) w n T_A b.q_total D_A A.1.run →
        ∀ R_mk : OracleRAMTransducer,
          RAMRedForAbstract D_red S b w n nIO (b.q_ro + b.q_roRoot) (authKindCounts b)
            pqChalAnsBudget UnitInHonest MkAnsHonest mkChalPreds
            ![S.N_recv_tot + 1, primQueryBudget S b] (mkWire (authGame S)) R_mk (AuthAdvOK S b) →
          let mk := mkAdvOf w R_mk (authGame S) A.1.run b.q_total (S.N_recv_tot + 1)
            (primQueryBudget S b)
          mk.Bounded →
          ∃ mkNat : PrfMsgKeysAdv,
            (mkNat.Bounded ∧ mkNat.q_prf ≤ S.N_recv_tot + 1 ∧
              mkNat.q_prim ≤ primQueryBudget S b) ∧
            PrfMsgKeysNativeRAMWithin w (pqxdhTimeH S b (b.q_ro + b.q_roRoot) T_A nIO)
              (pqxdhDescH D_red D_A) mkNat ∧
            PrfMsgKeys P mk ≤ PrfMsgKeys P mkNat
  cpa_link :
    SetupFits32 S → D_red < 2 ^ 80 →
    ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P → SpqrOutBounded P →
    ∀ (b : QueryBudget) (w n T_A D_A : ℕ),
      let nIO := authNIO n
      RAMWordWindow w → authWireMin ≤ n → n ≤ ramWireMax →
      RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO → Fits w D_A →
      ∀ (A : BoundedAdv (AuthAdversary S) b),
        ExtGameAdvRAM (authSpec S) w n T_A b.q_total D_A A.1.run →
        ∀ R_cpa : TwoStageRAMTransducer,
          RAMRed2ForAbstract D_red S b w n nIO (b.q_ro + b.q_roRoot) (authKindCounts b)
            UnitInHonest CpaIn₂Honest (primQueryBudget S b) (cpaWire (authGame S)) R_cpa
            (cpaChOK n) (AuthAdvOK S b) →
          let cpa := cpaAdvOf w R_cpa (authGame S) A.1.run b.q_total (primQueryBudget S b)
          cpa.Bounded →
          ∃ cpaNat : AeadIndCpaAdv,
            (cpaNat.Bounded ∧ cpaNat.q_prim ≤ primQueryBudget S b) ∧
            AeadCpaNativeRAMWithin w n (twoStageTimeH (pqxdhTimeH S b (b.q_ro + b.q_roRoot) T_A nIO))
              (pqxdhDescH D_red D_A) cpaNat ∧
            AeadIndCpa P cpa ≤ AeadIndCpa P cpaNat
  int_link :
    SetupFits32 S → D_red < 2 ^ 80 →
    ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P → SpqrOutBounded P →
    ∀ (b : QueryBudget) (w n T_A D_A : ℕ),
      let nIO := authNIO n
      RAMWordWindow w → authWireMin ≤ n → n ≤ ramWireMax →
      RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO → Fits w D_A →
      ∀ (A : BoundedAdv (AuthAdversary S) b),
        ExtGameAdvRAM (authSpec S) w n T_A b.q_total D_A A.1.run →
        ∀ R_int : OracleRAMTransducer,
          RAMRedForAbstract D_red S b w n nIO (b.q_ro + b.q_roRoot) (authKindCounts b)
            pqChalAnsBudget UnitInHonest IntAnsHonest intChalPreds
            ![S.N_recv_tot + 1, primQueryBudget S b] (intWire (authGame S)) R_int (AuthAdvOK S b) →
          let int := intAdvOf w R_int (authGame S) A.1.run b.q_total (S.N_recv_tot + 1)
            (primQueryBudget S b)
          int.Bounded →
          ∃ hmNat : PrfHmacAdv,
            (hmNat.Bounded ∧ hmNat.q_prf ≤ S.N_recv_tot + 1 ∧
              hmNat.q_prim ≤ primQueryBudget S b) ∧
            PrfHmacNativeRAMWithin w (pqxdhTimeH S b (b.q_ro + b.q_roRoot) T_A nIO)
              (pqxdhDescH D_red D_A) hmNat ∧
            PrfHmac P int ≤ PrfHmac P hmNat

/-! ## 4. `*Abstract*_of_form1` and `*_of_kindHyps` bridges -/

/-- **Lemma 1a bridge (parameterized by `D_red`):** `Form1KeyIndForAbstract D_red S` +
`KeyIndTransducerLinks S D_red` + `D_red < 2 ^ 80` imply `PqxdhKeyIndAbstractδAt D_red S`. -/
theorem pqxdhKeyIndAbstractδAt_of_form1 {D_red : ℕ} {S : Setup}
    (hD80 : D_red < 2 ^ 80)
    (hF1 : Form1KeyIndForAbstract D_red S)
    (hTL : KeyIndTransducerLinks S D_red) :
    PqxdhKeyIndAbstractδAt D_red S := by
  intro hS P hP hSpqr δ hδ b w n T_A D_A _nIO hw hn hnMax hOK hDA A hA
  have hUnb : UnboundedSide S b w n := unboundedSide_of_abstract hS hw hn hnMax hOK
  obtain ⟨R_sig, R_gdh, R_shcr, hOK_sig, hOK_gdh, hOK_shcr, hAdv⟩ := hF1 b w n hUnb
  obtain ⟨hBSig, hBShcr, hBGdh, hBound⟩ := hAdv A (allGameQueriesFit_of_extGameAdvRAM hA)
  obtain ⟨sigNat, hSigB, hSigR, hSigLe⟩ :=
    hTL.sig_link hS hD80 P hP hSpqr b w n T_A D_A hw hn hnMax hOK hDA A hA R_sig hOK_sig hBSig
  obtain ⟨gdhNat, hGdhB, hGdhR, hGdhLe⟩ :=
    hTL.gdh_link hS hD80 P hP hSpqr b w n T_A D_A hw hn hnMax hOK hDA A hA R_gdh hOK_gdh hBGdh
  obtain ⟨shcrNat, hShcrB, hShcrR, hShcrLe⟩ :=
    hTL.shcr_link hS hD80 P hP hSpqr b w n T_A D_A hw hn hnMax hOK hDA A hA R_shcr hOK_shcr hBShcr
  refine (hBound P hP (spqrOutBoundedLinear_of_abstract hSpqr) δ hδ).trans ?_
  unfold pqxdhKeyIndInSecBoundδ
  exact pqxdhKeyIndAdvantageBoundActiveδ_mono
    (hSigLe.trans (le_inSecGapSig hSigB hSigR))
    (hShcrLe.trans (le_inSecKemShCr hShcrB hShcrR))
    (hGdhLe.trans (le_inSecGapDh hGdhB hGdhR))

/-- **Lemma 1a bridge at `keyIndAdviceBudget = 2 ^ 35`:** `Form1KeyIndForAbstract` →
`PqxdhKeyIndAbstractδ`. -/
theorem pqxdhKeyIndAbstractδ_of_form1 {S : Setup}
    (hF1 : Form1KeyIndForAbstract keyIndAdviceBudget S)
    (hTL : KeyIndTransducerLinks S keyIndAdviceBudget) :
    PqxdhKeyIndAbstractδ S :=
  pqxdhKeyIndAbstractδAt_of_form1 (by decide) hF1 hTL

/-- **Lemma 1b bridge (parameterized by `D_red`):** `Form1Auth1KeyForAbstract D_red S` +
`AuthTransducerLinks S D_red` + `D_red < 2 ^ 80` imply `PqxdhAuth1KeyAbstractδAt D_red S`. -/
theorem pqxdhAuth1KeyAbstractδAt_of_form1 {D_red : ℕ} {S : Setup}
    (hD80 : D_red < 2 ^ 80)
    (hF1 : Form1Auth1KeyForAbstract D_red S)
    (hTL : AuthTransducerLinks S D_red) :
    PqxdhAuth1KeyAbstractδAt D_red S := by
  intro hS P hP hSpqr δ hδ b w n T_A D_A _nIO hw hn hnMax hOK hDA A hA _T_H _D_H
  have hUnb : UnboundedAuthSide S b w n := unboundedAuthSide_of_abstract hS hw hn hnMax hOK
  obtain ⟨R_sig, R_gdhSend, R_gdhRecv, R_ckSend, R_ckRecv, R_mkSend, R_mkRecv, R_int, R_shcr, R_cpa,
    hOK_sig, hOK_gdhSend, hOK_gdhRecv, hOK_shcr, hOK_ckSend, hOK_ckRecv, hOK_mkSend, hOK_mkRecv,
    hOK_cpa, hOK_int, hAdv⟩ := hF1 b w n hUnb
  obtain ⟨hBSig, hBShcr, hBGdhSend, hBGdhRecv, hBCkSend, hBCkRecv, hBMkSend, hBMkRecv,
    hBCpa, hBInt, hBound⟩ := hAdv A (allGameQueriesFit_of_extGameAdvRAM hA)
  obtain ⟨sigNat, hSigB, hSigR, hSigLe⟩ :=
    hTL.sig_link hS hD80 P hP hSpqr b w n T_A D_A hw hn hnMax hOK hDA A hA R_sig hOK_sig hBSig
  obtain ⟨shcrNat, hShcrB, hShcrR, hShcrLe⟩ :=
    hTL.shcr_link hS hD80 P hP hSpqr b w n T_A D_A hw hn hnMax hOK hDA A hA R_shcr hOK_shcr hBShcr
  obtain ⟨gdhSendNat, hGdhSendB, hGdhSendR, hGdhSendLe⟩ :=
    hTL.gdh_link hS hD80 P hP hSpqr b w n T_A D_A hw hn hnMax hOK hDA A hA
      R_gdhSend hOK_gdhSend hBGdhSend
  obtain ⟨gdhRecvNat, hGdhRecvB, hGdhRecvR, hGdhRecvLe⟩ :=
    hTL.gdh_link hS hD80 P hP hSpqr b w n T_A D_A hw hn hnMax hOK hDA A hA
      R_gdhRecv hOK_gdhRecv hBGdhRecv
  obtain ⟨ckSendNat, hCkSendB, hCkSendR, hCkSendLe⟩ :=
    hTL.ck_link hS hD80 P hP hSpqr b w n T_A D_A hw hn hnMax hOK hDA A hA
      R_ckSend hOK_ckSend hBCkSend
  obtain ⟨ckRecvNat, hCkRecvB, hCkRecvR, hCkRecvLe⟩ :=
    hTL.ck_link hS hD80 P hP hSpqr b w n T_A D_A hw hn hnMax hOK hDA A hA
      R_ckRecv hOK_ckRecv hBCkRecv
  obtain ⟨mkSendNat, hMkSendB, hMkSendR, hMkSendLe⟩ :=
    hTL.mk_link hS hD80 P hP hSpqr b w n T_A D_A hw hn hnMax hOK hDA A hA
      R_mkSend hOK_mkSend hBMkSend
  obtain ⟨mkRecvNat, hMkRecvB, hMkRecvR, hMkRecvLe⟩ :=
    hTL.mk_link hS hD80 P hP hSpqr b w n T_A D_A hw hn hnMax hOK hDA A hA
      R_mkRecv hOK_mkRecv hBMkRecv
  obtain ⟨cpaNat, hCpaB, hCpaR, hCpaLe⟩ :=
    hTL.cpa_link hS hD80 P hP hSpqr b w n T_A D_A hw hn hnMax hOK hDA A hA R_cpa hOK_cpa hBCpa
  obtain ⟨hmNat, hHmB, hHmR, hHmLe⟩ :=
    hTL.int_link hS hD80 P hP hSpqr b w n T_A D_A hw hn hnMax hOK hDA A hA R_int hOK_int hBInt
  refine (hBound P hP (spqrOutBoundedLinear_of_abstract hSpqr) δ hδ).trans ?_
  exact pqxdhAuthAdvantageBoundδ_mono
    (hSigLe.trans (le_inSecGapSig hSigB hSigR))
    (hShcrLe.trans (le_inSecKemShCr hShcrB hShcrR))
    (max_le (hGdhSendLe.trans (le_inSecGapDh hGdhSendB hGdhSendR))
            (hGdhRecvLe.trans (le_inSecGapDh hGdhRecvB hGdhRecvR)))
    (max_le (hCkSendLe.trans (le_inSecPrfCk hCkSendB hCkSendR))
            (hCkRecvLe.trans (le_inSecPrfCk hCkRecvB hCkRecvR)))
    (max_le (hMkSendLe.trans (le_inSecPrfMsgKeys hMkSendB hMkSendR))
            (hMkRecvLe.trans (le_inSecPrfMsgKeys hMkRecvB hMkRecvR)))
    (hCpaLe.trans (le_inSecAeadCpa hCpaB hCpaR))
    (hHmLe.trans (le_inSecPrfHmac hHmB hHmR))

/-- **Lemma 1b bridge at `authAdviceBudget = 2 ^ 38`:** `Form1Auth1KeyForAbstract` →
`PqxdhAuth1KeyAbstractδ`. -/
theorem pqxdhAuth1KeyAbstractδ_of_form1 {S : Setup}
    (hF1 : Form1Auth1KeyForAbstract authAdviceBudget S)
    (hTL : AuthTransducerLinks S authAdviceBudget) :
    PqxdhAuth1KeyAbstractδ S :=
  pqxdhAuth1KeyAbstractδAt_of_form1 (by decide) hF1 hTL

/-- **Combined Lemma 1 bridge at `(D_ki, D_auth)`.** -/
theorem pqxdhAbstractδAt_of_form1 {D_ki D_auth : ℕ} {S : Setup}
    (hKi80 : D_ki < 2 ^ 80) (hAu80 : D_auth < 2 ^ 80)
    (hKi : Form1KeyIndForAbstract D_ki S) (hTLKi : KeyIndTransducerLinks S D_ki)
    (hAu : Form1Auth1KeyForAbstract D_auth S) (hTLAu : AuthTransducerLinks S D_auth) :
    PqxdhAbstractδAt D_ki D_auth S :=
  ⟨pqxdhKeyIndAbstractδAt_of_form1 hKi80 hKi hTLKi,
    pqxdhAuth1KeyAbstractδAt_of_form1 hAu80 hAu hTLAu⟩

/-- **Combined Lemma 1 bridge at `(2 ^ 35, 2 ^ 38)`.** -/
theorem pqxdhAbstractδ_of_form1 {S : Setup}
    (hKi : Form1KeyIndForAbstract keyIndAdviceBudget S)
    (hTLKi : KeyIndTransducerLinks S keyIndAdviceBudget)
    (hAu : Form1Auth1KeyForAbstract authAdviceBudget S)
    (hTLAu : AuthTransducerLinks S authAdviceBudget) :
    PqxdhAbstractδ S :=
  ⟨pqxdhKeyIndAbstractδ_of_form1 hKi hTLKi, pqxdhAuth1KeyAbstractδ_of_form1 hAu hTLAu⟩

/-- **Top-level PQXDH correctness + abstract word-RAM security at `(D_ki, D_auth)` from Form-1.** -/
theorem pqxdhCorrectAndSecureAbstractδAt_of_form1 {D_ki D_auth : ℕ}
    (hKi80 : D_ki < 2 ^ 80) (hAu80 : D_auth < 2 ^ 80)
    (hKi : ∀ S : Setup, Form1KeyIndForAbstract D_ki S)
    (hTLKi : ∀ S : Setup, KeyIndTransducerLinks S D_ki)
    (hAu : ∀ S : Setup, Form1Auth1KeyForAbstract D_auth S)
    (hTLAu : ∀ S : Setup, AuthTransducerLinks S D_auth) :
    PqxdhCorrectAndSecureAbstractδAt D_ki D_auth :=
  fun P S =>
    ⟨wellFormedδ_pqxdhCorrect P,
      pqxdhAbstractδAt_of_form1 hKi80 hAu80 (hKi S) (hTLKi S) (hAu S) (hTLAu S)⟩

/-- **Top-level PQXDH correctness + abstract word-RAM security (`2 ^ 35`, `2 ^ 38`) from Form-1.** -/
theorem pqxdhCorrectAndSecureAbstractδ_of_form1
    (hKi : ∀ S : Setup, Form1KeyIndForAbstract keyIndAdviceBudget S)
    (hTLKi : ∀ S : Setup, KeyIndTransducerLinks S keyIndAdviceBudget)
    (hAu : ∀ S : Setup, Form1Auth1KeyForAbstract authAdviceBudget S)
    (hTLAu : ∀ S : Setup, AuthTransducerLinks S authAdviceBudget) :
    PqxdhCorrectAndSecureAbstractδ :=
  pqxdhCorrectAndSecureAbstractδAt_of_form1 (by decide) (by decide) hKi hTLKi hAu hTLAu

/-! ## 5. Advice-budget (`D_red ≤ D_red'`) monotonicity and tight `(2 ^ 35, 2 ^ 38)` bridges -/

/-- **Parameterized Lemma 1a bridge from kind-split hypotheses (`D_red < 2 ^ 80`).** -/
theorem pqxdhKeyIndAbstractδAt_of_kindHyps {D_red : ℕ} {S : Setup}
    {advOK : QueryBudget → OracleComp (unifSpec + keyIndSpec S) Bool → Prop}
    (hD80 : D_red < 2 ^ 80)
    (HK : KeyIndUnboundedRAMHyps D_red S (pqxdhKeyInd1KeyKindCostedSims S).eval advOK)
    (HTL : KeyIndTransducerLinks S D_red)
    (hAdv : ∀ b oa, KeyIndAdvOK S b oa → advOK b oa :=
      by intro _ _ h; first | exact h | trivial) :
    PqxdhKeyIndAbstractδAt D_red S :=
  pqxdhKeyIndAbstractδAt_of_form1 hD80 (pqxdhKeyIndForAbstract_of_kindHyps D_red S HK hAdv) HTL

/-- **Parameterized Lemma 1b bridge from kind-split hypotheses (`D_red < 2 ^ 80`).** -/
theorem pqxdhAuth1KeyAbstractδAt_of_kindHyps {D_red : ℕ} {S : Setup}
    {advOK : QueryBudget → OracleComp (unifSpec + authSpec S) Bool → Prop}
    (hD80 : D_red < 2 ^ 80)
    (HA : Auth1KeyUnboundedRAMHyps D_red S (auth1KeyKindDslFamily S).R.eval advOK)
    (HTL : AuthTransducerLinks S D_red)
    (hAdv : ∀ b oa, AuthAdvOK S b oa → advOK b oa :=
      by intro _ _ h; first | exact h | trivial) :
    PqxdhAuth1KeyAbstractδAt D_red S :=
  pqxdhAuth1KeyAbstractδAt_of_form1 hD80 (pqxdhAuth1KeyForAbstract_of_kindHyps D_red S HA hAdv) HTL

/-- **Parameterized combined Lemma 1 bridge at `(D_ki, D_auth)` from kind-split hypotheses.** -/
theorem pqxdhAbstractδAt_of_kindHyps {D_ki D_auth : ℕ} {S : Setup}
    {advOK_ki : QueryBudget → OracleComp (unifSpec + keyIndSpec S) Bool → Prop}
    {advOK_au : QueryBudget → OracleComp (unifSpec + authSpec S) Bool → Prop}
    (hKi80 : D_ki < 2 ^ 80) (hAu80 : D_auth < 2 ^ 80)
    (HK : KeyIndUnboundedRAMHyps D_ki S (pqxdhKeyInd1KeyKindCostedSims S).eval advOK_ki)
    (HTLKi : KeyIndTransducerLinks S D_ki)
    (HA : Auth1KeyUnboundedRAMHyps D_auth S (auth1KeyKindDslFamily S).R.eval advOK_au)
    (HTLAu : AuthTransducerLinks S D_auth)
    (hAdvKi : ∀ b oa, KeyIndAdvOK S b oa → advOK_ki b oa :=
      by intro _ _ h; first | exact h | trivial)
    (hAdvAu : ∀ b oa, AuthAdvOK S b oa → advOK_au b oa :=
      by intro _ _ h; first | exact h | trivial) :
    PqxdhAbstractδAt D_ki D_auth S :=
  ⟨pqxdhKeyIndAbstractδAt_of_kindHyps hKi80 HK HTLKi hAdvKi,
    pqxdhAuth1KeyAbstractδAt_of_kindHyps hAu80 HA HTLAu hAdvAu⟩

/-- **Parameterized top-level PQXDH correctness + abstract word-RAM security at `(D_ki, D_auth)`
from kind-split hypotheses.** -/
theorem pqxdhCorrectAndSecureAbstractδAt_of_kindHyps {D_ki D_auth : ℕ}
    {advOK_ki : (S : Setup) → QueryBudget → OracleComp (unifSpec + keyIndSpec S) Bool → Prop}
    {advOK_au : (S : Setup) → QueryBudget → OracleComp (unifSpec + authSpec S) Bool → Prop}
    (hKi80 : D_ki < 2 ^ 80) (hAu80 : D_auth < 2 ^ 80)
    (HK : ∀ S : Setup,
      KeyIndUnboundedRAMHyps D_ki S (pqxdhKeyInd1KeyKindCostedSims S).eval (advOK_ki S))
    (HTLKi : ∀ S : Setup, KeyIndTransducerLinks S D_ki)
    (HA : ∀ S : Setup,
      Auth1KeyUnboundedRAMHyps D_auth S (auth1KeyKindDslFamily S).R.eval (advOK_au S))
    (HTLAu : ∀ S : Setup, AuthTransducerLinks S D_auth)
    (hAdvKi : ∀ S b oa, KeyIndAdvOK S b oa → advOK_ki S b oa :=
      by intro _ _ _ h; first | exact h | trivial)
    (hAdvAu : ∀ S b oa, AuthAdvOK S b oa → advOK_au S b oa :=
      by intro _ _ _ h; first | exact h | trivial) :
    PqxdhCorrectAndSecureAbstractδAt D_ki D_auth :=
  pqxdhCorrectAndSecureAbstractδAt_of_form1 hKi80 hAu80
    (fun S => pqxdhKeyIndForAbstract_of_kindHyps D_ki S (HK S) (hAdvKi S))
    HTLKi
    (fun S => pqxdhAuth1KeyForAbstract_of_kindHyps D_auth S (HA S) (hAdvAu S))
    HTLAu

/-- **Lemma 1a bridge from legacy `2 ^ 35` `KeyIndUnboundedRAMHyps`.** -/
theorem pqxdhKeyIndAbstractδ_of_kindHyps_35 {S : Setup}
    {advOK : QueryBudget → OracleComp (unifSpec + keyIndSpec S) Bool → Prop}
    (HK : KeyIndUnboundedRAMHyps (2 ^ 35) S (pqxdhKeyInd1KeyKindCostedSims S).eval advOK)
    (HTL : KeyIndTransducerLinks S (2 ^ 35))
    (hAdv : ∀ b oa, KeyIndAdvOK S b oa → advOK b oa :=
      by intro _ _ h; first | exact h | trivial) :
    PqxdhKeyIndAbstractδAt (2 ^ 35) S :=
  pqxdhKeyIndAbstractδAt_of_form1 (by decide)
    (pqxdhKeyIndForAbstract_of_kindHyps (2 ^ 35) S HK hAdv)
    HTL

/-- **Lemma 1b bridge from legacy `2 ^ 38` `Auth1KeyUnboundedRAMHyps`.** -/
theorem pqxdhAuth1KeyAbstractδ_of_kindHyps_38 {S : Setup}
    {advOK : QueryBudget → OracleComp (unifSpec + authSpec S) Bool → Prop}
    (HA : Auth1KeyUnboundedRAMHyps (2 ^ 38) S (auth1KeyKindDslFamily S).R.eval advOK)
    (HTL : AuthTransducerLinks S (2 ^ 38))
    (hAdv : ∀ b oa, AuthAdvOK S b oa → advOK b oa :=
      by intro _ _ h; first | exact h | trivial) :
    PqxdhAuth1KeyAbstractδAt (2 ^ 38) S :=
  pqxdhAuth1KeyAbstractδAt_of_form1 (by decide)
    (pqxdhAuth1KeyForAbstract_of_kindHyps (2 ^ 38) S HA hAdv)
    HTL

/-- **Combined Lemma 1 bridge from legacy `(2 ^ 35, 2 ^ 38)` kind-split hypotheses.** -/
theorem pqxdhAbstractδ_of_kindHyps_35_38 {S : Setup}
    {advOK_ki : QueryBudget → OracleComp (unifSpec + keyIndSpec S) Bool → Prop}
    {advOK_au : QueryBudget → OracleComp (unifSpec + authSpec S) Bool → Prop}
    (HK : KeyIndUnboundedRAMHyps (2 ^ 35) S (pqxdhKeyInd1KeyKindCostedSims S).eval advOK_ki)
    (HTLKi : KeyIndTransducerLinks S (2 ^ 35))
    (HA : Auth1KeyUnboundedRAMHyps (2 ^ 38) S (auth1KeyKindDslFamily S).R.eval advOK_au)
    (HTLAu : AuthTransducerLinks S (2 ^ 38))
    (hAdvKi : ∀ b oa, KeyIndAdvOK S b oa → advOK_ki b oa :=
      by intro _ _ h; first | exact h | trivial)
    (hAdvAu : ∀ b oa, AuthAdvOK S b oa → advOK_au b oa :=
      by intro _ _ h; first | exact h | trivial) :
    PqxdhAbstractδAt (2 ^ 35) (2 ^ 38) S :=
  ⟨pqxdhKeyIndAbstractδ_of_kindHyps_35 HK HTLKi hAdvKi,
    pqxdhAuth1KeyAbstractδ_of_kindHyps_38 HA HTLAu hAdvAu⟩

/-- **Top-level PQXDH correctness + abstract word-RAM security from legacy `(2 ^ 35, 2 ^ 38)`
kind-split hypotheses.** -/
theorem pqxdhCorrectAndSecureAbstractδ_of_kindHyps_35_38
    {advOK_ki : (S : Setup) → QueryBudget → OracleComp (unifSpec + keyIndSpec S) Bool → Prop}
    {advOK_au : (S : Setup) → QueryBudget → OracleComp (unifSpec + authSpec S) Bool → Prop}
    (HK : ∀ S : Setup,
      KeyIndUnboundedRAMHyps (2 ^ 35) S (pqxdhKeyInd1KeyKindCostedSims S).eval (advOK_ki S))
    (HTLKi : ∀ S : Setup, KeyIndTransducerLinks S (2 ^ 35))
    (HA : ∀ S : Setup,
      Auth1KeyUnboundedRAMHyps (2 ^ 38) S (auth1KeyKindDslFamily S).R.eval (advOK_au S))
    (HTLAu : ∀ S : Setup, AuthTransducerLinks S (2 ^ 38))
    (hAdvKi : ∀ S b oa, KeyIndAdvOK S b oa → advOK_ki S b oa :=
      by intro _ _ _ h; first | exact h | trivial)
    (hAdvAu : ∀ S b oa, AuthAdvOK S b oa → advOK_au S b oa :=
      by intro _ _ _ h; first | exact h | trivial) :
    PqxdhCorrectAndSecureAbstractδAt (2 ^ 35) (2 ^ 38) :=
  fun P S =>
    ⟨wellFormedδ_pqxdhCorrect P,
      pqxdhAbstractδ_of_kindHyps_35_38 (HK S) (HTLKi S) (HA S) (HTLAu S) (hAdvKi S) (hAdvAu S)⟩

/-- **Top-level PQXDH correctness + abstract word-RAM security (`keyIndAdviceBudget`,
`authAdviceBudget`) from kind-split hypotheses (`KeyIndUnboundedRAMHyps` +
`Auth1KeyUnboundedRAMHyps`).** -/
theorem pqxdhCorrectAndSecureAbstractδ_of_kindHyps
    {advOK_ki : (S : Setup) → QueryBudget → OracleComp (unifSpec + keyIndSpec S) Bool → Prop}
    {advOK_au : (S : Setup) → QueryBudget → OracleComp (unifSpec + authSpec S) Bool → Prop}
    (HK : ∀ S : Setup,
      KeyIndUnboundedRAMHyps keyIndAdviceBudget S (pqxdhKeyInd1KeyKindCostedSims S).eval
        (advOK_ki S))
    (HTLKi : ∀ S : Setup, KeyIndTransducerLinks S keyIndAdviceBudget)
    (HA : ∀ S : Setup,
      Auth1KeyUnboundedRAMHyps authAdviceBudget S (auth1KeyKindDslFamily S).R.eval (advOK_au S))
    (HTLAu : ∀ S : Setup, AuthTransducerLinks S authAdviceBudget)
    (hAdvKi : ∀ S b oa, KeyIndAdvOK S b oa → advOK_ki S b oa :=
      by intro _ _ _ h; first | exact h | trivial)
    (hAdvAu : ∀ S b oa, AuthAdvOK S b oa → advOK_au S b oa :=
      by intro _ _ _ h; first | exact h | trivial) :
    PqxdhCorrectAndSecureAbstractδ :=
  pqxdhCorrectAndSecureAbstractδ_of_form1
    (fun S => pqxdhKeyIndForAbstract_of_kindHyps keyIndAdviceBudget S (HK S) (hAdvKi S))
    HTLKi
    (fun S => pqxdhAuth1KeyForAbstract_of_kindHyps authAdviceBudget S (HA S) (hAdvAu S))
    HTLAu

end Computational.Proofs.WordRAM.Form1.Pqxdh.AbstractBridge
