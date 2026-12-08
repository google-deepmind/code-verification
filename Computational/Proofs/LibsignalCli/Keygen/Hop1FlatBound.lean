/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.LegacyHeadlines.HeadlineKeygenAbstract
-- proof-setup: allow-public-import (CliKeygenAbstractLinks / CliKeygenAbstractLinksAt in exported signatures)
public import Computational.Proofs.LibsignalCli.Keygen.AbstractBridgeKeygen
import Computational.Specifications.LibsignalCli.CliBudgets
import Computational.Proofs.LibsignalCli.Keygen.DirBridge
import Computational.Proofs.LibsignalCli.Keygen.Hop1FixA
import Computational.Proofs.LibsignalCli.Keygen.Hop1PureLift
import Computational.Proofs.LibsignalCli.Keygen.Hop1PureReach
import Computational.Proofs.LibsignalCli.Keygen.Hop1PureWireStep
import Computational.Proofs.LibsignalCli.Keygen.Hop1TightCompile
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Analysis
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInst
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstAdapt
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstBank3
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCliInst

/-!
# Flat-Linked Word-RAM Closure for the `keygen` Hop-1 Adapter

Combines `Hop1TightCompile.hop1Keygen_flatStage1_bundle_of_reach_wire` (tight `N = 2 ^ 27`
relocated description `≤ 162M` bits, `init ≤ 340`, `handle ≤ 155,267`, `finish ≤ 114`),
`Hop1PureReach`, and `Hop1PureWireStep` with
`DirBridge.cliHaltedPointwiseCoupledKeygen_cliDslBA_hop1Keygen` and the parametric Stage-1 flat
linkers in `FlatCliModelInstBank3`, `FlatCliModelInstAdapt`, `FlatCliModelInst`, and
`FlatSessionPrologueCliInst` to close `CliKeygenAbstractLinks S ℓ` unconditionally at
`(2 ^ 29, 2 ^ 31, 2 ^ 33)`.
-/

set_option autoImplicit false

public section

namespace Computational.Proofs.LibsignalCli.Keygen.Hop1FlatBound

open scoped BigOperators
open _root_.MainSecurity (Fits RAMWidthOK ramLinkFactor ramTime)
open _root_.SignalPqxdh (QueryBudget Setup)
open CryptoGames.RFC7748 (X25519Pt)
open CryptoVerification.E2E.Abstract (
  cliAdapterStepCostMin cliAddrBudget cliGameAnsBudget cliKeygenGameAnsBudget cliTimeAdapted
  modelAddrBudget realMathOracles sessionIOBound
)
open CryptoVerification.SignalSession (realPEParamsWithKeygen)
open Computational.Proofs.LibsignalCli.Keygen.AbstractBridgeKeygen (
  CliKeygenAbstractLinks CliKeygenAbstractLinksAt
)
open Computational.Proofs.LibsignalCli.Keygen.DirBridge (
  cliHaltedPointwiseCoupledKeygen_cliDslBA_hop1Keygen
)
open Computational.Proofs.LibsignalCli.Keygen.Hop1FixA (
  cliAdapterKeygenStateTy cliDslBA_hop1Keygen cliDslBA_hop1Keygen_perInstanceQueryBounds
)
open Computational.Proofs.LibsignalCli.Keygen.Hop1PureLift (
  cliAdapterHop1KeygenPureSat
)
open Computational.Proofs.LibsignalCli.Keygen.Hop1PureReach (
  Hop1KeygenReach hop1KeygenReach_init hop1KeygenReach_step hop1Keygen_compFitsW_finish
  hop1Keygen_compFitsW_handle hop1Keygen_compFitsW_init
)
open Computational.Proofs.LibsignalCli.Keygen.Hop1PureWireStep (
  allBhKiQueriesFit_cliDslBA_hop1Keygen cliDslBA_hop1Keygen_allGameQueriesFit
  hop1Keygen_exactX_finish_le hop1Keygen_exactX_init_le hop1Keygen_resp_bits_le
  hop1Keygen_resp_bits_le_ansBound hop1Keygen_step_budget_kind0 hop1Keygen_step_budget_kind1
  hop1Keygen_wireQDom_finish hop1Keygen_wireQDom_handle_kindMatch hop1Keygen_wireQDom_init
)
open Computational.Proofs.LibsignalCli.Keygen.Hop1TightCompile (
  hop1Keygen_flatStage1_bundle_of_reach_wire hop1KindMatchQBufOK_to_onlyBh
)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Analysis (
  BundleBytesBounded HdrBytesBounded Hop1AnsPredSpec Hop1QueryXQSpec Hop1WidthCore
  InstTblBytesBounded hop1WidthCore_of_ramWidthOK ofAtomicVal
)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal (
  cliHop1AnsPred_bounds cliHop1QueryCodeTotal_xq_bounds cliHop1QueryCodecSpecTotal
)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (
  hwPos
)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInst (
  flatLink_cli_clause2_of_stage1
)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstAdapt (
  kiInner_hop1_adapt_of_stage1
)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstBank3 (
  flatLink_cli_clause1_of_stage1
)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCliInst (
  cli_sessLeafMPrimBoundFlat_tight33_of_stage1
)

private theorem ramWidthOK_mono_kg {w M₁ M₂ n₁ n₂ : ℕ}
    (hM : M₁ ≤ M₂) (hn : n₁ ≤ n₂) (h : RAMWidthOK w M₂ n₂) :
    RAMWidthOK w M₁ n₁ :=
  le_trans
    (Nat.succ_le_succ (Nat.log_mono_right (Nat.mul_le_mul_right _ (by omega))))
    h

private theorem cli_ramWidthOK_adapt_of_addrBudget_kg
    {S : Setup} {w ℓ qep : ℕ} {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {T_A n : ℕ}
    (hW : RAMWidthOK w (16 * cliAddrBudget S ℓ qep b qStart qs T_A n) (sessionIOBound ℓ qep n)) :
    RAMWidthOK w
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
        (sessionIOBound ℓ qep n))
      (sessionIOBound ℓ qep n) := by
  refine ramWidthOK_mono_kg ?_ le_rfl hW
  unfold cliAddrBudget cliTimeAdapted modelAddrBudget
  dsimp only
  omega

private theorem cliKeygenGameAnsBudget_eq (S : Setup) (ℓ qep : ℕ) :
    cliKeygenGameAnsBudget S ℓ qep = cliGameAnsBudget S ℓ qep := by
  funext gq
  rcases gq with (_ | _) | ⟨_, (((_ | _) | _) | _) | _⟩ <;> rfl

private theorem hop1KeygenReach_stepBudgetOK_kg (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart w : ℕ) (hw0 : 0 < w) (m : ℕ)
    (s : (cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0).σ.denote)
    (h : Hop1KeygenReach S ℓ b qStart w hw0 m s) :
    let s₀ := ofAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ) s
    ((∀ e ∈ s₀.2.2.1, e.2.1.length ≤ 15000) ∧
     (∀ e ∈ s₀.2.2.2.1, e.2.1.length ≤ 15000 ∧ e.2.2.length ≤ 15000) ∧
     (∀ e ∈ s₀.2.2.2.2.1, e.2.length ≤ 15000) ∧
     (∀ e ∈ s₀.2.2.2.2.2.1,
       BundleBytesBounded (2 ^ (w - 20)) e.2.1 ∧ HdrBytesBounded 15000 e.2.2)) ∧
    InstTblBytesBounded w s₀.1 ∧
    (∀ i, Fits w i → ∀ om, s₀.2.2.2.2.2.2 i = some om → HdrBytesBounded 15000 om.2) :=
  ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

section

attribute [local irreducible] cliAdapterHop1KeygenPureSat

/-- **Unconditional `0`-hypothesis flat-linked `CliKeygenAbstractLinks S ℓ` closer** at default
provable advice budgets `(2 ^ 29, 2 ^ 31, 2 ^ 33)` = `64 MiB / 256 MiB / 1 GiB` (flat exponent
`1` on `ramLinkFactor`), kept strictly disjoint from `CliElfLib`. -/
theorem cliKeygenAbstractLinks_closed (S : Setup) (ℓ : ℕ) :
    CliKeygenAbstractLinks S ℓ := by
  intro hS hℓ P hP δ_kem hKem qep b qStart qs hqs w n T_A D_A hWin hnMin nIO qDR qInst qTot
    hW hFitsD A hA_inst hCoins hA_ram MP b_ki T_ki T_prim T_sess cAdvK cSess Re
  rw [cliKeygenGameAnsBudget_eq] at hA_ram
  let X := realPEParamsWithKeygen.toUnreachedPrims realMathOracles
  let hw0 := hwPos hWin
  let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hWin hℓ
  let Reach := Hop1KeygenReach S ℓ b qStart w hw0
  have hW_adapt : RAMWidthOK w
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart qDR) qTot nIO) nIO :=
    cli_ramWidthOK_adapt_of_addrBudget_kg hW
  have hWC : Hop1WidthCore w ℓ qep n b.q_total qStart qDR :=
    hop1WidthCore_of_ramWidthOK hWin hW_adapt
  have hFitsDA : Fits w (ramLinkFactor * D_A) :=
    lt_of_le_of_lt (Nat.le_add_right _ _) hFitsD
  have hFitDA : Fits w D_A :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_left D_A (by decide : 0 < ramLinkFactor)) hFitsDA
  have hA : Hop1AnsPredSpec S ℓ w hw0 qcSpec.A := cliHop1AnsPred_bounds S ℓ w hw0
  have hQ : Hop1QueryXQSpec S ℓ w hw0 qcSpec.qc := cliHop1QueryCodeTotal_xq_bounds S ℓ w hWin
  obtain ⟨R₁, S_mem, stepMax, hrR1, hRelocR1, hL1I, hL1H, hL1F, hTimeR1,
      hStepFuelK, hKFuelLe, hStepFuel1, hPhases, hDeqHop1⟩ :=
    hop1Keygen_flatStage1_bundle_of_reach_wire S ℓ qep b qStart qs w n hWin hS.1 hℓ hW_adapt Reach
      (hop1Keygen_exactX_init_le S ℓ b qStart w hWin hA qcSpec.qc)
      (hop1Keygen_exactX_finish_le S ℓ b qStart w hWin hA qcSpec.qc)
      (hop1KeygenReach_init S ℓ b qStart w qTot hWin qcSpec.A)
      (hop1KeygenReach_step S ℓ qep b qStart qDR w n hWin hS.1 hℓ hWC hA)
      (hop1Keygen_compFitsW_init S ℓ b qStart w hWin qcSpec.A)
      (hop1Keygen_compFitsW_handle S ℓ qep b qStart qDR w n hWin hS.1 hℓ hWC hA)
      (hop1Keygen_compFitsW_finish S ℓ b qStart w hWin (qTot := qTot) qcSpec.A)
      (hop1Keygen_wireQDom_init S ℓ b qStart w nIO hw0 qcSpec.A)
      (hop1Keygen_wireQDom_handle_kindMatch S ℓ qep b qStart qDR w n hWin hℓ hWC qcSpec.A Reach)
      (hop1Keygen_wireQDom_finish S ℓ b qStart w nIO hw0 qcSpec.A)
      (hop1Keygen_resp_bits_le S ℓ b qStart w n hWin hA Reach)
      (hop1Keygen_resp_bits_le_ansBound S ℓ qep b qStart w n hWin hA Reach)
      (hop1Keygen_step_budget_kind0 S ℓ qep b qStart qDR w n hWin hS.1 hℓ hWC hA hQ Reach
        (hop1KeygenReach_stepBudgetOK_kg S ℓ b qStart w hw0))
      (hop1Keygen_step_budget_kind1 S ℓ qep b qStart w n hWin hA hQ)
  obtain ⟨InvL, hInitPh, hStepPh, hFinPh⟩ := hPhases
  have hBh := cliDslBA_hop1Keygen_perInstanceQueryBounds S ℓ A b qStart qs hA_inst
  have hFitIO := cliDslBA_hop1Keygen_allGameQueriesFit S ℓ qep n b qStart A hA_ram.2
  have hFitKi := allBhKiQueriesFit_cliDslBA_hop1Keygen S ℓ n b qStart A hA_ram.2
  refine ⟨cliDslBA_hop1Keygen S ℓ b qStart A, hBh,
    cliHaltedPointwiseCoupledKeygen_cliDslBA_hop1Keygen S ℓ hS hP qep hℓ b qStart qs hqs A hA_inst
      hCoins,
    ?_, ?_, ?_⟩
  · obtain ⟨_, _, _, advK_ram, _, _, _, _, _, hRamK, hDeqK, _, _, _, hSharedK⟩ :=
      flatLink_cli_clause1_of_stage1 S ℓ hS.1 X hP qep hℓ b qStart qs hqs
        w n T_A D_A hWin hnMin hW hFitsD A hA_inst hA_ram
        (cliDslBA_hop1Keygen S ℓ b qStart A) hBh hFitIO hFitKi
        R₁ hrR1 162000000 (by decide) hRelocR1 (by clear * - hL1I hL1H hL1F; omega)
        S_mem stepMax hTimeR1 hStepFuel1
        ⟨InvL, hInitPh,
          fun m rem snap gq hInv hrem hlen =>
            ⟨(hStepPh m rem snap gq hInv hrem hlen).1,
              hop1KindMatchQBufOK_to_onlyBh S ℓ nIO _ (hStepPh m rem snap gq hInv hrem hlen).2⟩,
          hFinPh⟩
        (hDeqHop1 A hA_inst hA_ram.2 X hP)
    exact ⟨advK_ram, hRamK, hDeqK, hSharedK⟩
  · intro hnMax
    exact (flatLink_cli_clause2_of_stage1 S ℓ hS.1 X hP δ_kem hKem qep hℓ b qStart qs hqs
      w n T_A D_A hWin hnMin hnMax hW hFitsDA
      (cliDslBA_hop1Keygen S ℓ b qStart A) hBh hFitIO hFitKi
      (fun {slotWords} G_geom hSlotIO hSlotA =>
        kiInner_hop1_adapt_of_stage1 S ℓ qep b qStart qs w n T_A D_A hWin hW_adapt hFitDA
          G_geom hSlotIO hSlotA A hA_inst hA_ram (cliDslBA_hop1Keygen S ℓ b qStart A)
          R₁ hrR1 (le_trans hRelocR1 (by decide)) (by clear * - hL1I hL1H hL1F; omega)
          S_mem stepMax hTimeR1 hStepFuelK hKFuelLe
          ⟨InvL, hInitPh,
            fun m rem snap gq hInv hrem hlen =>
              ⟨(hStepPh m rem snap gq hInv hrem hlen).1,
                hop1KindMatchQBufOK_to_onlyBh S ℓ nIO _ (hStepPh m rem snap gq hInv hrem hlen).2⟩,
            hFinPh⟩
          (hDeqHop1 A hA_inst hA_ram.2))).2.2.2
  · intro k hk flip
    exact cli_sessLeafMPrimBoundFlat_tight33_of_stage1 S ℓ hS.1 X hP qep hℓ b qStart qs hqs
      w n T_A D_A hWin hnMin hW hFitsDA A hA_inst hA_ram k hk flip
      (cliDslBA_hop1Keygen S ℓ b qStart A) hBh hFitIO
      R₁ hrR1 (le_trans hRelocR1 (by decide)) (le_trans hL1I (by decide))
      (le_trans hL1H (by decide)) (le_trans hL1F (by decide))
      S_mem stepMax hTimeR1 hStepFuel1 ⟨InvL, hInitPh, hStepPh, hFinPh⟩
      (hDeqHop1 A hA_inst hA_ram.2 X hP)

end

/-- Specialization of `cliKeygenAbstractLinks_closed` at explicit `(2 ^ 29, 2 ^ 31, 2 ^ 33)`. -/
theorem cliKeygenAbstractLinksAt_29_31_33_closed (S : Setup) (ℓ : ℕ) :
    CliKeygenAbstractLinksAt (2 ^ 29) (2 ^ 31) (2 ^ 33) S ℓ :=
  cliKeygenAbstractLinks_closed S ℓ

end Computational.Proofs.LibsignalCli.Keygen.Hop1FlatBound
