/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTruncStats  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes  -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindBundle

/-!
# Truncating `KeyInd` Canonical Resource Assembly & Abstract Bridges (`CanonKiResT`)

Untrusted, proofs only. Parallel T-arm counterpart of the `KeyInd` definitions and theorems in
`PqCanonSimHoles` / `PqCanonRes`, routing `sig` and `gdh` through the scoped declared-width
truncating normalizer `CanonKiTrunc.canonKiTruncR` (`canonKiTSigR` / `canonKiTGdhR`), while reusing
`KeyInd.shcr` (`canonKiShcrHR2` / `canonKiShcrHNatRC2Of`) and all 7 `Auth` arms verbatim with zero
edits to `PqCanonSimHoles.lean` or `PqCanonRes.lean`.

* Per-query static bounds (`CanonKiTruncStats`): `dN = 27 ≤ 108`, `dL = 602 ≤ 1100`, `dW = 0 ≤ 64`,
  `dO = 7816 ≤ 31264` (`compReq ≤ 365000`, `dstMax ≤ 680000`, `compLen ≤ 900000`, `opW ≤ 10 ^ 7`).
* Per-query dynamic cost multiplier (`CanonKiCompInst.K_ki_le_L5`):
  **`K_ki = 58 ≤ 232 = L5 budget (mult 8120), 4×`**.
* Tight `descBits ≤ 2 ^ 27 ∧ 256 * descBits ≤ 2 ^ 35` over guarded
  `pqECNatAuthSigDdhG w hw (2 ^ 15)` (`2 ^ 17` non-DDH, `8` DDH).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiResT

open OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec Fits OracleRAMTransducer RAMMacros
  RAMWordWindow TransducerWireSpec TwoStageRAMTransducer TwoStageWireSpec wordsFor)
open _root_.ReductionDsl (CostedReduction GameCodec Ty pqAtomicOps pqAtomicSig pqSigAndDdhIface)
open _root_.SignalPqxdh (BoundedAdv Bytes CryptoWellFormedPrimitivesδ KeyIndAdversary Primitives
  QueryBudget Setup gdhPrimQueryBudget gdhQueryBudget isGameQuery isKeyIndOnlineQuery
  isKeyIndRoQuery primQueryBudget primSpec)
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface)
open _root_.SignalPqxdh.Security (KeyIndReductionFamily PqxdhKeyIndReductionBoundδ keyIndKindCounts)
open _root_.SignalPqxdh.Security.RAM (gdhWire keyIndGame shcrWire sigWire)
open _root_.SignalPqxdh.Security.Abstract (PqxdhAbstractδ PqxdhAbstractδAt
  PqxdhCorrectAndSecureAbstractδ PqxdhCorrectAndSecureAbstractδAt PqxdhKeyIndAbstractδ
  PqxdhKeyIndAbstractδAt authAdviceBudget keyIndAdviceBudget)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindBundle
  (pqxdhKeyInd1KeyKindCostedSims_securityδ)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs
  (pqxdhKeyInd1KeyKindCostedSims)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH
  (fgKeyInd1KeyGapDhKindAtomicProgH shcrKeyInd1KeyKindAtomicProgH sigKeyInd1KeyKindAtomicProgH)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (redOpsB redOps_of_redOpsB)
open Computational.Proofs.WordRAM.Compile.CompileRed (RedCode)
open Computational.Proofs.WordRAM.Compile.CompileSim (RedGenOK1 compileRedB)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (compileRed2B)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (concreteCompMapCfmCode
  concreteCompMapCfmCode_ok)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqEMF pqEMF_extOKOn_opB pqMFOpB)
open Computational.Proofs.WordRAM.Compile.PqSampR (pqSampR)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR atomicSampCodeR_ok35')
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthSigDdhAnsBridge)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (layW_bool layW_keyIndQ layW_pb layW_pbPair
  natRC)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (boolLay keyIndQLay keyIndRSer pbPairLay
  pbPairSer pbPqLay pbSer unitSer)
open Computational.Proofs.WordRAM.Native.PqQuerySer (pqAuthSigDdhQuerySer)
open Computational.Proofs.WordRAM.Form1.AdvTransfer (shcrYOK)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels withKindFuels2)
open Computational.Proofs.WordRAM.Form1.NativeCodecsLawful (lawful_primSigDdh_domain)
open Computational.Proofs.WordRAM.Form1.PqAuthAnsBg (AuthDomShort)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AbstractBridge (AuthTransducerLinks KeyIndTransducerLinks pqxdhAbstractδAt_of_form1 pqxdhAbstractδ_of_form1 pqxdhCorrectAndSecureAbstractδAt_of_form1 pqxdhCorrectAndSecureAbstractδ_of_form1 pqxdhKeyIndAbstractδAt_of_form1 pqxdhKeyIndAbstractδ_of_form1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Assembly (KeyIndReds)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthKernelSim (CompiledSim1 CompiledSim2Q)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (CanonAuthSigDdhTag CanonWidths
  QueriesArgIn QueryCodeOKArgOn RedQueriesArgIn ansBridgeReSamp canonAuthPrimR2
  gen_of_asmOps_argOn pqAuthPrimWireSecW pqAuthSigDdhW_ofQ_toQ pqAuthSigDdhWireSecW
  queriesArgIn_reSampC querySerReSamp tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiCompInst (CanonKeyIndKernelSimHT
  canonKiTGdhR canonKiTSigR keyIndAdvLinkSpqr_of_canonKernelSimHT)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc (canonKiTruncR canonKiTruncR_queriesIn
  redOpsB_canonKiTruncR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTruncStats
  (canonKiTGdh_descBits_35_of_unboundedSide canonKiTSig_descBits_35_of_unboundedSide)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (AuthSigDdhDomShort pqECNatAuthPrim)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (keyIndNativePrimAns
  keyIndNativeSigDdhAns redOpsB_pqSigDdhToAuthR redOpsB_reSampR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampIn1 clampIn2
  redOpsB_pqMFOpB_clampIn1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps (canonKiShcrHR2 gdhKH_pqMFOpB
  sigKH_pqMFOpB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (AuthCanonPhaseHyps CanonArm1PhaseOK CanonArm2PhaseOK KeyIndBudgetClamped clampBudget clampBudget_idem compiledSim2Q_toKernelSim2 dummyOracleRAMTransducer dummyTwoStageRAMTransducer form1Auth1KeyForAbstract_38_of_canonPhaseHyps gdhPrimQueryBudget_clampBudget gdhQueryBudget_clampBudget keyIndAdvOK_clampBudget keyIndBudgetClamped_clampBudget keyIndKindCounts_clampBudget pqxdhKeyIndAdvantageBoundActiveδ_mono_q_on pqxdhRAMTimeSplit_clampBudget_ki res1ForAbstract_of_canonArm1 res2ForAbstract_of_canonArm2 two_pow_18_le_keyIndNIO unboundedSide_clampBudget)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (KeyIndNatFuels
  canonKiShcrHNatRC2Of keyIndAnsCap keyIndPqMFRedsOf_shcr_desc_le_35)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auSigDdhCapG auSigDdhCapG_le auSigDdh_nativeAnsAG_eq nativeAnsAG nativeQueryCodeG pqECNatAuthSigDdhG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (Form1KeyIndForAbstract
  GdhInHonest KeyIndAdvLinkSpqr KeyIndUnboundedRAMHyps Res1ForAbstract Res2ForAbstract
  ShcrIn₁Honest ShcrIn₂Honest SigDdhAnsHonest SigInHonest UnboundedSide gdhChalPreds
  isQueryBoundP_min isQueryBoundP_mono_pred keyIndNIO pqChalAnsBudget pqxdhKeyIndForAbstract_of_hyps
  sigChalPreds)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (pqPrimToAuthR2 pqSigDdhToAuthR)

/-! ## 1. Truncating Native `RedCode`s & Total `keyIndPqMFRedsT` Family -/

/-- Native `RedCode` for `canonKiTSigR` over `(pqEMF w, pqECNatAuthSigDdhG w hw (2 ^ 15))` at
`FB := wordsFor w (keyIndNIO n) + 2`, `HB := FB + 3 + 2000000`, `dst := 3`. -/
@[expose] def canonKiTSigNatRCG (S : Setup) (b : QueryBudget) {w : Nat} (hw : 64 ≤ w)
    (n : Nat) (F : KeyIndNatFuels) : RedCode :=
  let FB := wordsFor w (keyIndNIO n) + 2
  let HB := FB + 3 + 2000000
  natRC (by omega) (pqEMF w) (pqECNatAuthSigDdhG w (by omega) (2 ^ 15))
    (canonKiTSigR S b w (by omega))
    FB HB F.sigXI F.sigXS F.sigXF F.sigTDI F.sigTSI F.sigTDS F.sigTSS F.sigTDF F.sigTSF
    (pbPqLay 32) (layW_pb (by omega) 32) (unitSer w [])
    (keyIndQLay S) (layW_keyIndQ S hw) (keyIndRSer w [])
    boolLay (layW_bool w) (pbPairSer w 1569 64 []) 3

/-- Native `RedCode` for `canonKiTGdhR` over `(pqEMF w, pqECNatAuthSigDdhG w hw (2 ^ 15))` at
`FB := wordsFor w (keyIndNIO n) + 2`, `HB := FB + 3 + 2000000`, `dst := 3`. -/
@[expose] def canonKiTGdhNatRCG (S : Setup) (b : QueryBudget) {w : Nat} (hw : 64 ≤ w)
    (n : Nat) (F : KeyIndNatFuels) : RedCode :=
  let FB := wordsFor w (keyIndNIO n) + 2
  let HB := FB + 3 + 2000000
  natRC (by omega) (pqEMF w) (pqECNatAuthSigDdhG w (by omega) (2 ^ 15))
    (canonKiTGdhR S b w (by omega))
    FB HB F.gdhXI F.gdhXS F.gdhXF F.gdhTDI F.gdhTSI F.gdhTDS F.gdhTSS F.gdhTDF F.gdhTSF
    (pbPairLay 32 32) (layW_pbPair (by omega) 32 32) (unitSer w [])
    (keyIndQLay S) (layW_keyIndQ S hw) (keyIndRSer w [])
    boolLay (layW_bool w) (pbSer w 32 []) 3

/-- **Truncating canonical hoisted macro-free `KeyIndReds`** (`pqEMF w`, `Bm = 35`): `sig` / `gdh`
use `canonKiTSigR` / `canonKiTGdhR`, while `shcr` reuses `canonKiShcrHR2` / `canonKiShcrHNatRC2Of`
verbatim. -/
@[expose] def keyIndPqMFRedsTOf (S : Setup) (b : QueryBudget) {w : Nat} (hw : 64 ≤ w)
    (n : Nat) (F : KeyIndNatFuels) : KeyIndReds where
  sig := withKindFuels
    (compileRedB 35 w (pqEMF w) (pqECNatAuthSigDdhG w (by omega) (2 ^ 15))
      (canonKiTSigR S b w (by omega)) (canonKiTSigNatRCG S b hw n F))
    F.sigKs
  shcr := withKindFuels2
    (compileRed2B 35 w (pqEMF w) (pqECNatAuthPrim w (by omega) keyIndAnsCap)
      (canonKiShcrHR2 S b w (by omega)) (canonKiShcrHNatRC2Of S b hw n F))
    F.shcrKsPre F.shcrKsPost
  gdh := withKindFuels
    (compileRedB 35 w (pqEMF w) (pqECNatAuthSigDdhG w (by omega) (2 ^ 15))
      (canonKiTGdhR S b w (by omega)) (canonKiTGdhNatRCG S b hw n F))
    F.gdhKs

/-- **Total `(b, w, n)` truncating canonical hoisted macro-free `KeyIndReds` family.** -/
@[expose] def keyIndPqMFRedsT (S : Setup) (F : QueryBudget → ℕ → ℕ → KeyIndNatFuels)
    (b : QueryBudget) (w n : ℕ) : KeyIndReds :=
  if hw : 64 ≤ w then
    keyIndPqMFRedsTOf S b hw n (F b w n)
  else
    { sig := dummyOracleRAMTransducer
      shcr := dummyTwoStageRAMTransducer
      gdh := dummyOracleRAMTransducer }

theorem keyIndPqMFRedsT_of_ge64 (S : Setup) (F : QueryBudget → ℕ → ℕ → KeyIndNatFuels)
    (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ) :
    keyIndPqMFRedsT S F b w n = keyIndPqMFRedsTOf S b hw n (F b w n) := by
  simp [keyIndPqMFRedsT, hw]

theorem keyIndPqMFRedsTOf_r_le (S : Setup) (b : QueryBudget) {w : Nat} (hw : 64 ≤ w)
    (n : Nat) (F : KeyIndNatFuels) :
    (keyIndPqMFRedsTOf S b hw n F).sig.r ≤ 256 ∧
      (keyIndPqMFRedsTOf S b hw n F).shcr.r ≤ 256 ∧
      (keyIndPqMFRedsTOf S b hw n F).gdh.r ≤ 256 :=
  ⟨show 16 ≤ 256 by decide, show 16 ≤ 256 by decide, show 16 ≤ 256 by decide⟩

/-- Tight `descBits ≤ 2 ^ 27 ∧ 256 * descBits ≤ 2 ^ 35` for `keyIndPqMFRedsTOf.sig`. -/
theorem keyIndPqMFRedsTOf_sig_desc_le_35 {S : Setup} {b : QueryBudget} {w n : Nat}
    (hs : UnboundedSide S b w n) (F : KeyIndNatFuels) :
    (keyIndPqMFRedsTOf S b hs.1.1 n F).sig.descBits ≤ 2 ^ 27 ∧
      256 * (keyIndPqMFRedsTOf S b hs.1.1 n F).sig.descBits ≤ 2 ^ 35 :=
  canonKiTSig_descBits_35_of_unboundedSide hs 35 F

/-- Tight `descBits ≤ 2 ^ 27 ∧ 256 * descBits ≤ 2 ^ 35` for `keyIndPqMFRedsTOf.gdh`. -/
theorem keyIndPqMFRedsTOf_gdh_desc_le_35 {S : Setup} {b : QueryBudget} {w n : Nat}
    (hs : UnboundedSide S b w n) (F : KeyIndNatFuels) :
    (keyIndPqMFRedsTOf S b hs.1.1 n F).gdh.descBits ≤ 2 ^ 27 ∧
      256 * (keyIndPqMFRedsTOf S b hs.1.1 n F).gdh.descBits ≤ 2 ^ 35 :=
  canonKiTGdh_descBits_35_of_unboundedSide hs 35 F

/-- Tight `descBits ≤ 2 ^ 27 ∧ 256 * descBits ≤ 2 ^ 35` for `keyIndPqMFRedsTOf.shcr`
(reused verbatim from `PqCanonSimHoles.keyIndPqMFRedsOf_shcr_desc_le_35`). -/
theorem keyIndPqMFRedsTOf_shcr_desc_le_35 {S : Setup} {b : QueryBudget} {w n : Nat}
    (hs : UnboundedSide S b w n) (F : KeyIndNatFuels) :
    (keyIndPqMFRedsTOf S b hs.1.1 n F).shcr.descBits ≤ 2 ^ 27 ∧
      256 * (keyIndPqMFRedsTOf S b hs.1.1 n F).shcr.descBits ≤ 2 ^ 35 :=
  keyIndPqMFRedsOf_shcr_desc_le_35 hs F

/-! ## 2. Closed `RedGenOK1 35` for `canonKiTSigR` / `canonKiTGdhR` -/

/-! ## 3. `KeyIndCompileSimHolesPqMFT` → `CanonKeyIndKernelSimHT` → `KeyIndAdvLinkSpqr` -/

/-- Parallel T-arm counterpart of `PqCanonRes.KeyIndCompileSimHolesPqMF` targeting `canonKiTruncR`
for `sig` and `gdh` (and reusing `shcr` verbatim). -/
structure KeyIndCompileSimHolesPqMFT (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w)
    (n : ℕ) (F : KeyIndNatFuels) (A : BoundedAdv (KeyIndAdversary S) b) where
  sig_sim : ∀ pk : Bytes, SigInHonest pk →
    CompiledSim1 (pqAuthSigDdhWireSecW tightWidths) (pqBaseSampFn w (by omega))
      (keyIndNativeSigDdhAns keyIndAnsCap) (AuthSigDdhDomShort 8192 8192 8192)
      (canonKiTruncR tightWidths
        (pqSigDdhToAuthR (clampIn1 (sigKeyInd1KeyKindAtomicProgH S b))))
      (sigWire (keyIndGame S)) (pqEMF w) (pqECNatAuthSigDdhG w (by omega) (2 ^ 15))
      (canonKiTSigNatRCG S b hw n F) F.sigKs w b.q_total A.1.run pk
  gdh_sim : ∀ U V : Bytes, GdhInHonest (U, V) →
    CompiledSim1 (pqAuthSigDdhWireSecW tightWidths) (pqBaseSampFn w (by omega))
      (keyIndNativeSigDdhAns keyIndAnsCap) (AuthSigDdhDomShort 8192 8192 8192)
      (canonKiTruncR tightWidths
        (pqSigDdhToAuthR (clampIn1 (fgKeyInd1KeyGapDhKindAtomicProgH S b))))
      (gdhWire (keyIndGame S)) (pqEMF w) (pqECNatAuthSigDdhG w (by omega) (2 ^ 15))
      (canonKiTGdhNatRCG S b hw n F) F.gdhKs w b.q_total A.1.run (U, V)
  shcr_sim : ∀ (pk sk : Bytes), ShcrIn₁Honest (pk, sk) →
    ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P →
    CompiledSim2Q (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w (by omega))
      (keyIndNativePrimAns keyIndAnsCap) (AuthDomShort 8192 8192 8192)
      (canonAuthPrimR2 tightWidths
        (pqPrimToAuthR2 (clampIn2 (shcrKeyInd1KeyKindAtomicProgH S b))))
      (shcrYOK P) (shcrWire (keyIndGame S))
      (pqEMF w) (pqECNatAuthPrim w (by omega) keyIndAnsCap)
      (canonKiShcrHNatRC2Of S b hw n F) F.shcrKsPre F.shcrKsPost w b.q_total A.1.run (pk, sk)

/-! ## 4. `KeyIndCanonPhaseHypsT` & Abstract Lemma 1 Headline Wrappers -/

/-- Parallel T-arm `KeyInd` phase-execution & kernel-simulation package over `keyIndPqMFRedsT`
(identical shape to `PqCanonRes.KeyIndCanonPhaseHyps`). -/
structure KeyIndCanonPhaseHypsT (S : Setup) where
  fuels : QueryBudget → ℕ → ℕ → KeyIndNatFuels
  sig_phase : ∀ b w n (hs : UnboundedSide S b w n), KeyIndBudgetClamped b →
    CanonArm1PhaseOK S b w n (keyIndNIO n) b.q_ro (keyIndKindCounts b) pqChalAnsBudget SigInHonest
      SigDdhAnsHonest sigChalPreds
      ![2 * min S.N_spk_tot S.N_recv, gdhQueryBudget S b, gdhPrimQueryBudget S b]
      (sigWire (keyIndGame S)) (keyIndPqMFRedsTOf S b hs.1.1 n (fuels b w n)).sig
      (UnboundedAssembly.KeyIndAdvOK S (clampBudget b))
  gdh_phase : ∀ b w n (hs : UnboundedSide S b w n), KeyIndBudgetClamped b →
    CanonArm1PhaseOK S b w n (keyIndNIO n) b.q_ro (keyIndKindCounts b) pqChalAnsBudget GdhInHonest
      SigDdhAnsHonest gdhChalPreds
      ![gdhQueryBudget S b, 2 * min S.N_spk_tot S.N_recv, gdhPrimQueryBudget S b]
      (gdhWire (keyIndGame S)) (keyIndPqMFRedsTOf S b hs.1.1 n (fuels b w n)).gdh
      (UnboundedAssembly.KeyIndAdvOK S (clampBudget b))
  shcr_phase : ∀ b w n (hs : UnboundedSide S b w n), KeyIndBudgetClamped b →
    CanonArm2PhaseOK S b w n (keyIndNIO n) b.q_ro (keyIndKindCounts b) ShcrIn₁Honest
      ShcrIn₂Honest (primQueryBudget S b) (shcrWire (keyIndGame S))
      (keyIndPqMFRedsTOf S b hs.1.1 n (fuels b w n)).shcr (fun _ => True)
      (UnboundedAssembly.KeyIndAdvOK S (clampBudget b))
  kernel_sim : ∀ b w n (hs : UnboundedSide S b w n), KeyIndBudgetClamped b →
    ∀ (A : BoundedAdv (KeyIndAdversary S) b),
    AllGameQueriesFit n A.1.run →
    CanonKeyIndKernelSimHT S b w keyIndAnsCap (by have := hs.1.1; omega)
      (keyIndPqMFRedsTOf S b hs.1.1 n (fuels b w n)) A

/-- Exposed local `clampBoundedAdvKeyInd` counterpart (since `PqCanonRes.clampBoundedAdvKeyInd`
is not `@[expose]` for cross-module `module` unfolding of `.1`). -/
@[expose] def clampBoundedAdvKeyIndT {S : Setup} {b : QueryBudget}
    (A : BoundedAdv (KeyIndAdversary S) b) : BoundedAdv (KeyIndAdversary S) (clampBudget b) :=
  ⟨A.1,
    isQueryBoundP_min A.1.run A.2.1
      (isQueryBoundP_mono_pred A.1.run
        (fun q hq => by cases q <;> simp [isKeyIndRoQuery, isGameQuery] at hq ⊢) A.2.2.2.2.1),
    A.2.2.1, A.2.2.2.1, A.2.2.2.2.1,
    isQueryBoundP_min A.1.run A.2.2.2.2.2
      (isQueryBoundP_mono_pred A.1.run
        (fun q hq => by cases q <;> simp [isKeyIndOnlineQuery, isGameQuery] at hq ⊢) A.2.2.2.2.1)⟩

/-- Clamps a `KeyIndReductionFamily` at `clampBudget b` using `clampBoundedAdvKeyIndT`. -/
@[expose] def clampKeyIndFamilyT {S : Setup} (RD : KeyIndReductionFamily S) :
    KeyIndReductionFamily S where
  sig b A := RD.sig (clampBudget b) (clampBoundedAdvKeyIndT A)
  shcr b A := RD.shcr (clampBudget b) (clampBoundedAdvKeyIndT A)
  gdh b A := RD.gdh (clampBudget b) (clampBoundedAdvKeyIndT A)

theorem clampKeyIndFamilyT_securityδ {S : Setup} {RD : KeyIndReductionFamily S}
    (hB : PqxdhKeyIndReductionBoundδ S RD) :
    PqxdhKeyIndReductionBoundδ S (clampKeyIndFamilyT RD) := by
  intro P hP δ hδ b A
  exact (hB P hP δ hδ (clampBudget b) (clampBoundedAdvKeyIndT A)).trans
    (pqxdhKeyIndAdvantageBoundActiveδ_mono_q_on (Nat.min_le_left b.q_on b.q_total) δ _ _ _)

/-- Tight `2 ^ 35` `KeyIndUnboundedRAMHyps` instantiation through `keyIndPqMFRedsT`. -/
def keyIndUnboundedRAMHyps_35_of_canonPhaseHypsT {S : Setup} (H : KeyIndCanonPhaseHypsT S) :
    KeyIndUnboundedRAMHyps (2 ^ 35) S
      (clampKeyIndFamilyT (pqxdhKeyInd1KeyKindCostedSims S).eval)
      (UnboundedAssembly.KeyIndAdvOK S) where
  reds b w n := keyIndPqMFRedsT S H.fuels (clampBudget b) w n
  sigRes b w n hs := by
    have hs' := unboundedSide_clampBudget hs
    have hb := keyIndBudgetClamped_clampBudget b
    rw [keyIndPqMFRedsT_of_ge64 S H.fuels (clampBudget b) hs'.1.1 n]
    refine PqCanonRes.res1ForAbstract_unclamp_ki (fun _ h => keyIndAdvOK_clampBudget h) ?_
    have hArm := H.sig_phase (clampBudget b) w n hs' hb
    rw [gdhQueryBudget_clampBudget S b, gdhPrimQueryBudget_clampBudget S b,
      clampBudget_idem b] at hArm
    exact res1ForAbstract_of_canonArm1
      (keyIndPqMFRedsTOf_sig_desc_le_35 hs' (H.fuels (clampBudget b) w n)).2
      (keyIndPqMFRedsTOf_r_le S (clampBudget b) hs'.1.1 n (H.fuels (clampBudget b) w n)).1
      (two_pow_18_le_keyIndNIO n) le_rfl le_rfl hArm
  gdhRes b w n hs := by
    have hs' := unboundedSide_clampBudget hs
    have hb := keyIndBudgetClamped_clampBudget b
    rw [keyIndPqMFRedsT_of_ge64 S H.fuels (clampBudget b) hs'.1.1 n]
    refine PqCanonRes.res1ForAbstract_unclamp_ki (fun _ h => keyIndAdvOK_clampBudget h) ?_
    have hArm := H.gdh_phase (clampBudget b) w n hs' hb
    rw [gdhQueryBudget_clampBudget S b, gdhPrimQueryBudget_clampBudget S b,
      clampBudget_idem b] at hArm
    exact res1ForAbstract_of_canonArm1
      (keyIndPqMFRedsTOf_gdh_desc_le_35 hs' (H.fuels (clampBudget b) w n)).2
      (keyIndPqMFRedsTOf_r_le S (clampBudget b) hs'.1.1 n (H.fuels (clampBudget b) w n)).2.2
      (two_pow_18_le_keyIndNIO n) le_rfl le_rfl hArm
  shcrRes b w n hs := by
    have hs' := unboundedSide_clampBudget hs
    have hb := keyIndBudgetClamped_clampBudget b
    rw [keyIndPqMFRedsT_of_ge64 S H.fuels (clampBudget b) hs'.1.1 n]
    refine PqCanonRes.res2ForAbstract_unclamp_ki (fun _ h => keyIndAdvOK_clampBudget h) ?_
    have hArm := H.shcr_phase (clampBudget b) w n hs' hb
    rw [clampBudget_idem b] at hArm
    exact res2ForAbstract_of_canonArm2
      (keyIndPqMFRedsTOf_shcr_desc_le_35 hs' (H.fuels (clampBudget b) w n)).2
      (keyIndPqMFRedsTOf_r_le S (clampBudget b) hs'.1.1 n (H.fuels (clampBudget b) w n)).2.1
      (two_pow_18_le_keyIndNIO n) le_rfl le_rfl hArm
  link b w n hs A hFit P hP hSpqr := by
    have hs' := unboundedSide_clampBudget hs
    have hb := keyIndBudgetClamped_clampBudget b
    rw [keyIndPqMFRedsT_of_ge64 S H.fuels (clampBudget b) hs'.1.1 n]
    have hL := keyIndAdvLinkSpqr_of_canonKernelSimHT hs'.1
      (H.kernel_sim (clampBudget b) w n hs' hb (clampBoundedAdvKeyIndT A) hFit) P hP hSpqr
    dsimp only [KeyIndAdvLinkSpqr, KeyIndReds.sigAdv, KeyIndReds.gdhAdv, KeyIndReds.shcrAdv] at hL ⊢
    rw [gdhQueryBudget_clampBudget S b, gdhPrimQueryBudget_clampBudget S b] at hL
    exact hL

/-- Tight `2 ^ 35` `Form1KeyIndForAbstract` from `KeyIndCanonPhaseHypsT`. -/
theorem form1KeyIndForAbstract_35_of_canonPhaseHypsT {S : Setup} (H : KeyIndCanonPhaseHypsT S) :
    Form1KeyIndForAbstract (2 ^ 35) S :=
  pqxdhKeyIndForAbstract_of_hyps (keyIndUnboundedRAMHyps_35_of_canonPhaseHypsT H)
    (clampKeyIndFamilyT_securityδ (pqxdhKeyInd1KeyKindCostedSims_securityδ S))

/-- Legacy `Form1KeyIndForAbstract (2 ^ 35) S` from `KeyIndCanonPhaseHypsT`. -/
theorem form1KeyIndForAbstract_of_canonPhaseHypsT {S : Setup} (H : KeyIndCanonPhaseHypsT S) :
    Form1KeyIndForAbstract (2 ^ 35) S :=
  form1KeyIndForAbstract_35_of_canonPhaseHypsT H

/-- Abstract Word-RAM Lemma 1a (`KeyInd`) at `D_red = 2 ^ 35`. -/
theorem pqxdhKeyIndAbstractδAt_35_of_canonPhaseHypsT {S : Setup}
    (HK : KeyIndCanonPhaseHypsT S) (HTL : KeyIndTransducerLinks S (2 ^ 35)) :
    PqxdhKeyIndAbstractδAt (2 ^ 35) S :=
  pqxdhKeyIndAbstractδAt_of_form1 (by decide) (form1KeyIndForAbstract_35_of_canonPhaseHypsT HK) HTL

/-- Legacy Abstract Word-RAM Lemma 1a (`KeyInd`) at `2 ^ 35`. -/
theorem pqxdhKeyIndAbstractδ_of_canonPhaseHypsT {S : Setup}
    (HK : KeyIndCanonPhaseHypsT S) (HTL : KeyIndTransducerLinks S (2 ^ 35)) :
    PqxdhKeyIndAbstractδAt (2 ^ 35) S :=
  pqxdhKeyIndAbstractδAt_35_of_canonPhaseHypsT HK HTL

/-- Combined Abstract Word-RAM Lemma 1 at `(2 ^ 35, 2 ^ 38)` (`Auth` reused verbatim). -/
theorem pqxdhAbstractδAt_35_38_of_canonPhaseHypsT {S : Setup}
    (HK : KeyIndCanonPhaseHypsT S) (HTLKi : KeyIndTransducerLinks S (2 ^ 35))
    (HA : AuthCanonPhaseHyps S) (HTLAu : AuthTransducerLinks S (2 ^ 38)) :
    PqxdhAbstractδAt (2 ^ 35) (2 ^ 38) S :=
  pqxdhAbstractδAt_of_form1 (by decide) (by decide)
    (form1KeyIndForAbstract_35_of_canonPhaseHypsT HK) HTLKi
    (form1Auth1KeyForAbstract_38_of_canonPhaseHyps HA) HTLAu

/-- Legacy combined Abstract Word-RAM Lemma 1 at `(2 ^ 35, 2 ^ 38)` (`Auth` reused verbatim). -/
theorem pqxdhAbstractδ_of_canonPhaseHypsT {S : Setup}
    (HK : KeyIndCanonPhaseHypsT S) (HTLKi : KeyIndTransducerLinks S (2 ^ 35))
    (HA : AuthCanonPhaseHyps S) (HTLAu : AuthTransducerLinks S (2 ^ 38)) :
    PqxdhAbstractδAt (2 ^ 35) (2 ^ 38) S :=
  pqxdhAbstractδAt_35_38_of_canonPhaseHypsT HK HTLKi HA HTLAu

/-- Top-level PQXDH correctness + Abstract Word-RAM Security (Lemma 1) at `(2 ^ 35, 2 ^ 38)`
(`Auth` reused verbatim). -/
theorem pqxdhCorrectAndSecureAbstractδAt_35_38_of_canonPhaseHypsT
    (HK : ∀ S : Setup, KeyIndCanonPhaseHypsT S)
    (HTLKi : ∀ S : Setup, KeyIndTransducerLinks S (2 ^ 35))
    (HA : ∀ S : Setup, AuthCanonPhaseHyps S)
    (HTLAu : ∀ S : Setup, AuthTransducerLinks S (2 ^ 38)) :
    PqxdhCorrectAndSecureAbstractδAt (2 ^ 35) (2 ^ 38) :=
  pqxdhCorrectAndSecureAbstractδAt_of_form1 (by decide) (by decide)
    (fun S => form1KeyIndForAbstract_35_of_canonPhaseHypsT (HK S)) HTLKi
    (fun S => form1Auth1KeyForAbstract_38_of_canonPhaseHyps (HA S)) HTLAu

/-- Legacy top-level PQXDH correctness + Abstract Word-RAM Security (Lemma 1) at `(2 ^ 35, 2 ^ 38)`. -/
theorem pqxdhCorrectAndSecureAbstractδ_of_canonPhaseHypsT
    (HK : ∀ S : Setup, KeyIndCanonPhaseHypsT S)
    (HTLKi : ∀ S : Setup, KeyIndTransducerLinks S (2 ^ 35))
    (HA : ∀ S : Setup, AuthCanonPhaseHyps S)
    (HTLAu : ∀ S : Setup, AuthTransducerLinks S (2 ^ 38)) :
    PqxdhCorrectAndSecureAbstractδAt (2 ^ 35) (2 ^ 38) :=
  pqxdhCorrectAndSecureAbstractδAt_35_38_of_canonPhaseHypsT HK HTLKi HA HTLAu

end Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiResT
