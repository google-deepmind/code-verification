/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKSendH -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqMFTightRawAuth -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.LenAIRfl
import Computational.Proofs.WordRAM.Compile.PqMFTightAuth
import Computational.Proofs.WordRAM.Compile.PqMFNodesAuth1
import Computational.Proofs.WordRAM.Compile.PqMFNodesKeyInd
import Computational.Proofs.WordRAM.Compile.PqMFTightAuthCodec
import Computational.Proofs.WordRAM.Compile.PqMFTightNoQHM
import Computational.Proofs.WordRAM.Compile.PqQueriesInAuthH
import Computational.Proofs.WordRAM.Form1.AuthGapDhKHSize
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst

/-!
# Macro-Free Word-RAM Compilation & `RawStats1` for Audit-M5 `gdhSend` (`PqMFAuthM5GdhSend`)

Untrusted, proofs only (`std3` axioms only). Defines the canonical truncating macro-free
Word-RAM transducer `authM5GdhSendRedOf` for `a1g2SendKindProgH` (Audit-M5 Arm 3, Case-C
`DH3`-only Gap-DH) and proves:
* `a1g2SendH_init_pb` & `a1g2SendH_init_nb` (reusing `a1g2H_handle_*` and `a1g2H_finish_*`
  verbatim since `handle` and `finish` are definitionally equal to `a1g2KindProgH`);
* `a1g2SendH_size_le`, `a1g2SendH_red_qin`, `a1g2SendH_inRange`;
* `auth_gdhSend_rawStats : RawStats1 (2 ^ 22) 69501 2352551 397001 196400000 780 783 0`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqMFAuthM5GdhSend

open _root_.MainSecurity (OracleRAMTransducer wordsFor)
open _root_.ReductionDsl (CostedReduction PB bits pqAtomicOps reductionSizeBudget)
open _root_.SignalPqxdh (QueryBudget Setup authSpec)
open _root_.SignalPqxdh.Costed (authCodec pqAuthSigAndDdhIface)
open _root_.SignalPqxdh.Security (stepCostBudget)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH
  (a1g2KindProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKSend
  (a1g2SendKindInit a1g2SendKindInit_size_le_kindInit)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKSendH
  (a1g2SendKindProgH)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileRed (RedCode)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Compile.PqMFNodesAuth1 (a1g2H_finish_nb a1g2H_handle_nb)
open Computational.Proofs.WordRAM.Compile.PqMFNodesKeyInd (compNB)
open Computational.Proofs.WordRAM.Compile.PqMFTightAuth (a1g2H_finish_pb a1g2H_handle_pb
  authPhaseB authPhaseB_clampPhase1 compNB_clampPhase1)
open Computational.Proofs.WordRAM.Compile.PqMFTightAuthCodec (auth_handlePC_small22
  natFinishPC_small22 natInitPC_small22 wordsFor_fb_hb2M_le_two_pow_192)
open Computational.Proofs.WordRAM.Compile.PqMFTightNoQHM (noQHM_authRSer noQHM_natFinishPC
  noQHM_natHandlePC noQHM_natInitPC noQHM_pbSer noQHM_pqAuthSigDdhQuerySer noQHM_unitSer)
open Computational.Proofs.WordRAM.Compile.PqMFTightRawAuth (generic_auth_raw1)
open Computational.Proofs.WordRAM.Compile.PqMFTightReloc (RawStats1)
open Computational.Proofs.WordRAM.Compile.PqQueriesInAuth (a1g2_finish)
open Computational.Proofs.WordRAM.Compile.PqQueriesInAuthH (a1g2H_handle)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (TagSmall)
open Computational.Proofs.WordRAM.Compile.PqQueryInst (pqAuthSigAndDdhTC)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI reSampR)
open Computational.Proofs.WordRAM.Form1.AuthGapDhKHSize (a1g2KindProgH_size_le)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT (canonAuTruncR
  canonKiTruncC_auth_stats)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthSigDdhTagInRange tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (a1g2H_inRange)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampExprSize clampIn1
  size_clampIn1_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (AuthNatFuels authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthSigDdhCapG auAuthSigDdhCapG_le
  pqECNatAuthSigDdhCapG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (UnboundedAuthSide authNIO)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (boolLay_phaseDesLen layW_authQ layW_bool
  layW_pbPair natRC pbPairLay_phaseDesLen pbSer_len sp_pbSer sp_unitSer unitSer_len)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (authQLay authRSer boolLay pbPairLay pbSer
  unitSer)
open Computational.Proofs.WordRAM.Native.PqQuerySer (pqAuthSigDdhQuerySer)

/-- Canonical truncating resampled `CostedReduction` for `a1g2SendKindProgH`. Shares `σ`, `handle`,
and `finish` definitionally (`rfl`) with `CanonAuFuelsT.canonAuTGdhR`. -/
@[expose] def canonAuTGdhSendR (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w) :
    CostedReduction pqAtomicOps (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
      (authSpec S) (authCodec S) (.prod (PB 32) (PB 32)) .unit .bool (PB 32) :=
  reSampR (pqBaseSampFn w hw0) (canonAuTruncR tightWidths (clampIn1 (a1g2SendKindProgH S b)))

/-- Macro-free `RedCode` for `canonAuTGdhSendR`. Notice `rc.handle` and `rc.fin` are definitionally
identical (`rfl`) to `(canonAuTGdhNatRCG S b hw n F).handle` and `.fin`. -/
@[expose] def canonAuTGdhSendNatRCG (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w)
    (n : ℕ) (F : AuthNatFuels) : RedCode :=
  let FB := wordsFor w (authNIO n) + 2
  let HB := FB + 3 + 2000000
  natRC (by omega) (pqAuthEMF w) (pqECNatAuthSigDdhCapG w (by omega) authAnsCap)
    (canonAuTGdhSendR S b w (by omega))
    FB HB F.gdhXI F.gdhXS F.gdhXF F.gdhTDI F.gdhTSI F.gdhTDS F.gdhTSS F.gdhTDF F.gdhTSF
    (pbPairLay 32 32) (layW_pbPair (by omega) 32 32) (unitSer w [])
    authQLay (layW_authQ hw) (authRSer w [])
    boolLay (layW_bool w) (pbSer w 32 []) 3

/-- Compiled macro-free Word-RAM transducer for `a1g2SendKindProgH`. -/
@[expose] def authM5GdhSendRedOf (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w)
    (n : ℕ) (F : AuthNatFuels) : OracleRAMTransducer :=
  withKindFuels
    (compileRedB 35 w (pqAuthEMF w) (pqECNatAuthSigDdhCapG w (by omega) authAnsCap)
      (canonAuTGdhSendR S b w (by omega)) (canonAuTGdhSendNatRCG S b hw n F))
    F.gdhKs

/-! ## `init` Static Bounds (`authPhaseB`, `compNB`, `size`, `QueriesIn`) -/

theorem a1g2SendH_init_pb (S : Setup) (b : QueryBudget) :
    authPhaseB 30000 30 30 (a1g2SendKindProgH S b).init = true := by
  simp only [a1g2SendKindProgH, a1g2SendKindInit,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.a1g2SendInitDsl,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.fgInitSend2Dsl,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sampleRoleSend2C,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sampleSpkPair2C,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bernoulliRatioC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV]
  repeat' split
  all_goals as_aux_lemma => kernel_rfl

theorem a1g2SendH_init_nb (S : Setup) (b : QueryBudget) :
    compNB 2000 (a1g2SendKindProgH S b).init = true := by
  simp only [a1g2SendKindProgH, a1g2SendKindInit,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.a1g2SendInitDsl,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.fgInitSend2Dsl,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sampleRoleSend2C,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sampleSpkPair2C,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bernoulliRatioC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV]
  repeat' split
  all_goals as_aux_lemma => kernel_rfl

theorem a1g2SendKindProgH_size_le (S : Setup) (b : QueryBudget) :
    (a1g2SendKindProgH S b).size ≤ reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) := by
  have hI := a1g2SendKindInit_size_le_kindInit S b
  have hG := a1g2KindProgH_size_le S b
  dsimp only [CostedReduction.size, a1g2SendKindProgH, a1g2KindProgH] at hG ⊢
  omega

private theorem qin_mapSamp {P : Computational.Proofs.SignalPqxdh.AtomicLift.aiAuthSigDdh.toIface.Tag → Prop}
    {Γ : List (ReductionDsl.Ty ReductionDsl.pqAtomicSig)}
    (s : _root_.SignalPqxdh.LegacyCosted.PSamp) :
    QueriesIn P (Computational.Proofs.SignalPqxdh.AtomicLift.mapSamp
      Computational.Proofs.SignalPqxdh.AtomicLift.aiAuthSigDdh s (Γ := Γ)) := by
  cases s <;> simp [Computational.Proofs.SignalPqxdh.AtomicLift.mapSamp, QueriesIn]

/-- `a1g2SendKindInit` issues zero oracle queries, so `QueriesIn P` holds for any predicate `P`. -/
theorem a1g2SendKindInit_queriesIn {P : pqAuthSigAndDdhIface.Tag → Prop}
    (S : Setup) (b : QueryBudget) : QueriesIn P (a1g2SendKindInit S b) := by
  change QueriesIn (I := Computational.Proofs.SignalPqxdh.AtomicLift.aiAuthSigDdh.toIface) P _
  simp only [a1g2SendKindInit,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.a1g2SendInitDsl,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.fgInitSend2Dsl,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sampleRoleSend2C,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sampleSpkPair2C,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bernoulliRatioC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp,
    _root_.ReductionDsl.Comp.iteC, _root_.ReductionDsl.Comp.sampleIndexC,
    _root_.ReductionDsl.Comp.sampleBoolC]
  repeat' split
  all_goals
    simp only [Computational.Proofs.SignalPqxdh.AtomicLift.mapComp,
      Computational.Proofs.SignalPqxdh.AtomicLift.mapSampCast,
      Computational.Proofs.SignalPqxdh.AtomicLift.mapSampH,
      Computational.Proofs.SignalPqxdh.AtomicLift.tlAuthSigDdh,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp,
      QueriesIn, true_and, and_true]
    repeat' (first | apply And.intro | exact qin_mapSamp _)

theorem a1g2SendH_red_qin {w : ℕ} (S : Setup) (b : QueryBudget) (hw : 64 ≤ w) :
    RedQueriesIn (TagSmall w pqAuthSigAndDdhTC.enc) (a1g2SendKindProgH S b) :=
  ⟨a1g2SendKindInit_queriesIn S b, a1g2H_handle S b hw, a1g2_finish S b hw⟩

theorem a1g2SendH_inRange (S : Setup) (b : QueryBudget) :
    RedQueriesIn (AuthSigDdhTagInRange tightWidths) (a1g2SendKindProgH S b) :=
  ⟨a1g2SendKindInit_queriesIn S b, (a1g2H_inRange S b).handle, (a1g2H_inRange S b).finish⟩

/-- **Exact `RawStats1` for `Auth.gdhSend` (`authM5GdhSendRedOf`)** at `N₀ = 2 ^ 22`. -/
theorem auth_gdhSend_rawStats {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) (F : AuthNatFuels) :
    RawStats1 (2 ^ 22) 69501 2352551 397001 196400000 780 783 0
      (authM5GdhSendRedOf S b hs.1.1 n F) := by
  obtain ⟨hFB, hHB⟩ := wordsFor_fb_hb2M_le_two_pow_192 hs.1 hs.2.2.2.2
  have hw0 : 0 < w := by have := hs.1.1; omega
  let P0 := clampIn1 (a1g2SendKindProgH S b)
  exact generic_auth_raw1 (I := pqAuthSigAndDdhIface) hs (pqBaseSampFn w hw0) rfl
    (auAuthSigDdhCapG authAnsCap) (auAuthSigDdhCapG_le (by decide))
    (pqAuthSigDdhQuerySer hw0) (noQHM_pqAuthSigDdhQuerySer hw0) P0 (canonAuTruncR tightWidths P0)
    (canonKiTruncC_auth_stats tightWidths P0.init) (canonKiTruncC_auth_stats tightWidths P0.handle)
    (canonKiTruncC_auth_stats tightWidths P0.finish) (canonAuTGdhSendNatRCG S b hs.1.1 n F) F.gdhKs
    (authPhaseB_clampPhase1 (a1g2SendH_init_pb S b)) (a1g2H_handle_pb S b) (a1g2H_finish_pb S b)
    (compNB_clampPhase1 (a1g2SendH_init_nb S b)) (a1g2H_handle_nb S b) (a1g2H_finish_nb S b)
    (by dsimp only [P0]; have h0 := size_clampIn1_le (a1g2SendKindProgH S b); have h1 := a1g2SendKindProgH_size_le S b; dsimp only [clampExprSize] at h0; omega)
    (fun l1 l2 l3 => ⟨
      natInitPC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ _ 3 hFB hHB l1 (by decide) (pbPairLay 32 32) (layW_pbPair (by have := hs.1.1; omega) 32 32) rfl (by decide) (by rw [pbPairLay_phaseDesLen]; decide) (unitSer w []) (by rw [unitSer_len]; decide) (sp_unitSer []),
      auth_handlePC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ 3 hFB l2 (by decide) (layW_authQ hs.1.1),
      natFinishPC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ 3 hFB l3 (by decide) boolLay (layW_bool w) rfl (by decide) (by rw [boolLay_phaseDesLen]; decide) (pbSer w 32 []) (by rw [pbSer_len]; decide) (sp_pbSer 32 [])⟩)
    (noQHM_natInitPC hw0 _ _ _ _ _ _ _ _ _ (noQHM_unitSer w []) 3)
    (noQHM_natHandlePC hw0 _ _ _ _ _ _ _ _ (noQHM_authRSer w []) 3)
    (noQHM_natFinishPC hw0 _ _ _ _ _ _ _ _ (noQHM_pbSer w 32 []) 3)

end Computational.Proofs.WordRAM.Compile.PqMFAuthM5GdhSend
