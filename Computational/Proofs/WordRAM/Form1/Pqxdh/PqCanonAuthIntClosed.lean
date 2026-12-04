/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthIntResBridge -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntExactX -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntHonest -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntSim -- proof-setup: allow-public-import

/-!
# Closed `#20 PQ-AU-SIM-int` & `#10 PQ-AU-RES-int` (`AuthIntCH` + `AuthIntQC`) Exports (`PqCanonAuthIntClosed`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).

Links `PqCanonAuthIntSim` and `AuthIntResBridge` with `PqCanonAuthIntExactX` (`auHmDynReachG`,
`auHmDynReach`) and `PqCanonAuthIntHonest` (`auHmHonestReach`) to discharge all dynamic and honest
reachability hypotheses with **zero residual hypotheses**, closing:
1. **`#20 PQ-AU-SIM-int`**: `auInt_kernel_closed` (`KernelSim1`) and `auInt_dom_hmDomShort_closed`
   (`CanonDom1`), plus `ramWireMax`-free `AuIntSide` witness `pqCanonAuthInt_closed_witness_regimeB_w192_n130`;
2. **`#10 PQ-AU-RES-int` (`AuthIntCH` & `AuthIntQC`)**: closed `authIntCH_closed : AuthIntCH S`,
   `authIntQC_closed : AuthIntQC S`, `auInt_chain_halts_closed : RAMHandleChainHaltsByKind ...`,
   `auInt_honestResp_closed : RAMHandleChainHonestResp ...`, and all per-phase producer hooks
   (`auIntPhaseFacts_closed`, `auInt_init_touched_lt_closed`, `auInt_step_touched_and_canon_closed`,
   `auInt_fin_touched_and_decode_closed`, `auInt_step_qfit_on_closed`, `auInt_dom_shortDom_closed`);
3. **Real-Hook Regime A (`w = 64, n = 2 ^ 20`) & `ramWireMax`-Free Regime B (`w = 192, n = 2 ^ 130`)
   Non-Vacuity Witnesses**: instantiated on a concrete game-querying `AuthAdversary`
   (`realQueryAuthAdv`, issuing both online `.initPrin 0` and offline `.roQuery [0x42]`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntClosed

open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec RAMCfg RAMMacros RAMSnapshot RAMWidthOK
  ShortAnsAt instBitCodecList instBitCodecUInt8 natToBits ramRunPhase stepFuel)
open _root_.SignalPqxdh (AuthAdversary AuthQuery AuthResponse BoundedAdv HasQueryBound QueryBudget
  Setup authSpec isAuthOnlineQuery isAuthRecvQuery isAuthRoQuery isAuthRoRootQuery isAuthSendQuery
  isGameQuery prfHmacSpec primSpec)
open _root_.SignalPqxdh.NativeCodecs (enc)
open _root_.SignalPqxdh.Costed (authCodec pqPrfHmacIface)
open _root_.SignalPqxdh.Security (authKindCounts)
open _root_.SignalPqxdh.Security.RAM (authGame authWireMin intWire)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (prfHmac1KeyKindProgH)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthIntResBridge (authIntCH_of_reach authIntQC_of_reach)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonPrfHmacR pqPrfHmacWireSecW tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (AuthHmDomShort CanonDom1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuHmR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (KernelSim1 pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthArmLeaves (AuIntPhaseFacts auHmJ auHmWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthChalLeaf (authAdv_kind_bounds)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntExactX (auHmDynReach auHmDynReachG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntHonest (auHmHonestReach)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntSim (AuHmShortDom AuIntSide auHmAns auIntPhaseFacts auInt_dom_hmDomShort auInt_dom_of_bounds auInt_dom_shortDom_of auInt_fin_touched_and_decode auInt_init_touched_lt auInt_kernel auInt_kernel_of_side auInt_step_touched_and_canon authHmDomShort_of_not_var canonAuHmTrans pqCanonWitnessBudgetA_q24)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (AuthIntCH AuthIntQC
  canonAuthHeadlineReds)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec (canonSpace)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (pqCanonQFix pqCanonQKind)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (pqCanonTouchedAt_witness_regimeB_w192_n130_q30
  pqCanonWitnessBudgetB pqCanonWitnessSetup pqCanonWitnessSetup_fits32 wireAnsPred)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auPrfHmacCapG nativeAnsAG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded AuthAdvOK
  IntAnsHonest RAMHandleChainHaltsByKind RAMHandleChainHonestResp UnboundedAuthSide UnitInHonest
  authNIO pqChalAnsBudget)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqPrfHmacAnsBridge)

/-! ## §1. Closed `#20 PQ-AU-SIM-int` Simulation Exports (Zero Residual Hypotheses) -/

/-- **Closed `#20 PQ-AU-SIM-int` `KernelSim1` export**: matches `AuthCanonKernelSimG.int_kernel`
(`PqCanonHeadline.lean`) and `AuthMkIntRes.authIntQC_of_kernelSim` (`hSim`) verbatim with **zero
residual hypotheses**! -/
theorem auInt_kernel_closed (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n)
    (A : BoundedAdv (AuthAdversary S) b) (hFit : AllGameQueriesFit n A.1.run) :
    KernelSim1 (pqPrfHmacWireSecW tightWidths) (pqBaseSampFn w (by have := hs.1.1; omega))
      (nativeAnsAG pqPrfHmacAnsBridge (auPrfHmacCapG authAnsCap))
      (canonPrfHmacR tightWidths (prfHmac1KeyKindProgH S b))
      (intWire (authGame S)) (canonAuthHeadlineReds S b w n).int w b.q_total A.1.run () :=
  auInt_kernel S b hs (auHmDynReach S b hs) A hFit

/-- **Closed `#20 PQ-AU-SIM-int` `CanonDom1` export**: matches `AuthCanonKernelSimG.int_dom`
(`PqCanonHeadline.lean`) verbatim with **zero residual hypotheses**! -/
theorem auInt_dom_hmDomShort_closed (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n)
    (A : BoundedAdv (AuthAdversary S) b) (hFit : AllGameQueriesFit n A.1.run) :
    CanonDom1 (pqBaseSampFn w (by have := hs.1.1; omega))
      (nativeAnsAG pqPrfHmacAnsBridge (auPrfHmacCapG authAnsCap))
      (AuthHmDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
      (canonPrfHmacR tightWidths (prfHmac1KeyKindProgH S b)) A.1.run () :=
  auInt_dom_hmDomShort S b hs (auHmDynReach S b hs) A hFit

/-! ## §2. Closed `#10 PQ-AU-RES-int` & `AuthIntQC` Exports (Zero Residual Hypotheses) -/

/-- **Closed `#10` `AuthIntCH S` export (`authIntCH_closed`)** with **zero residual hypotheses**! -/
theorem authIntCH_closed (S : Setup) : AuthIntCH S :=
  authIntCH_of_reach S (fun b _ _ hs => auHmDynReach S b hs)
    (fun b _ _ hs => auHmHonestReach S b hs (auHmDynReach S b hs))

/-- **Closed `#10` `AuthIntQC S` export (`authIntQC_closed`)** with **zero residual hypotheses**! -/
theorem authIntQC_closed (S : Setup) : AuthIntQC S :=
  authIntQC_of_reach S (fun b _ _ hs => auHmDynReach S b hs)

/-- **Closed `#10` `RAMHandleChainHaltsByKind` export (`auInt_chain_halts_closed`)** with **zero
residual hypotheses**! -/
theorem auInt_chain_halts_closed (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) :
    RAMHandleChainHaltsByKind (intWire (authGame S))
      (canonAuthHeadlineReds S b w n).int w RAMMacros.none 2 b.q_total (authKindCounts b)
      (pqCanonQFix S b (b.q_ro + b.q_roRoot)) (pqCanonQKind S b (b.q_ro + b.q_roRoot))
      (pqCanonQFix S b (b.q_ro + b.q_roRoot)) n (authNIO n)
      (canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)) pqChalAnsBudget :=
  ((authIntCH_closed S).ok b w n hs).chain_halts

/-- **Closed `#10` `RAMHandleChainHonestResp` export (`auInt_honestResp_closed`)** with **zero
residual hypotheses**! -/
theorem auInt_honestResp_closed (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) :
    RAMHandleChainHonestResp (intWire (authGame S))
      (canonAuthHeadlineReds S b w n).int w RAMMacros.none 2 b.q_total (authKindCounts b) n
      UnitInHonest IntAnsHonest :=
  ((authIntCH_closed S).ok b w n hs).honestResp

/-! ## §3. Real-Hook Game-Querying Adversary & Closed Regime A / Regime B Non-Vacuity Witnesses -/

/-- **Real game-querying `AuthAdversary`** (NOT `pure false`): issues an online `.initPrin 0`
query (`kind = 0`) followed by an offline `.roQuery [0x42]` query (`kind = 1` with non-empty
payload `[0x42]`), and branches non-trivially on both oracle responses! -/
@[expose] def realQueryAuthAdv (S : Setup) (hId : 0 < S.N_id) : AuthAdversary S where
  run := do
    let r1 ← (liftM ((unifSpec + authSpec S).query (.inr (.initPrin ⟨0, hId⟩))) :
      OracleComp (unifSpec + authSpec S) AuthResponse)
    let r2 ← (liftM ((unifSpec + authSpec S).query (.inr (.roQuery [0x42]))) :
      OracleComp (unifSpec + authSpec S) AuthResponse)
    return match r1, r2 with
      | .initPrinResp pk _, .drKeyResp _ => !pk.isEmpty
      | _, _ => false

theorem realQueryAuthAdv_bounded (S : Setup) (b : QueryBudget) (hId : 0 < S.N_id)
    (hRo : 1 ≤ b.q_ro) (hTot : 2 ≤ b.q_total) (hOn : 1 ≤ b.q_on) :
    AuthAdvOK S b (realQueryAuthAdv S hId).run := by
  unfold AuthAdvOK HasQueryBound.QueryBounded realQueryAuthAdv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [OracleComp.isQueryBoundP_query_bind_iff]
    simp only [isAuthRoQuery, not_false_eq_true, ↓reduceIte]
    refine ⟨Or.inl trivial, fun _ => ?_⟩
    rw [OracleComp.isQueryBoundP_query_bind_iff]
    simp only [isAuthRoQuery, ↓reduceIte]
    exact ⟨by omega, fun _ => OracleComp.isQueryBoundP_pure _ _ _⟩
  · rw [OracleComp.isQueryBoundP_query_bind_iff]
    simp only [isAuthSendQuery, not_false_eq_true, ↓reduceIte]
    refine ⟨Or.inl trivial, fun _ => ?_⟩
    rw [OracleComp.isQueryBoundP_query_bind_iff]
    simp only [isAuthSendQuery, not_false_eq_true, ↓reduceIte]
    exact ⟨Or.inl trivial, fun _ => OracleComp.isQueryBoundP_pure _ _ _⟩
  · rw [OracleComp.isQueryBoundP_query_bind_iff]
    simp only [isAuthRecvQuery, not_false_eq_true, ↓reduceIte]
    refine ⟨Or.inl trivial, fun _ => ?_⟩
    rw [OracleComp.isQueryBoundP_query_bind_iff]
    simp only [isAuthRecvQuery, not_false_eq_true, ↓reduceIte]
    exact ⟨Or.inl trivial, fun _ => OracleComp.isQueryBoundP_pure _ _ _⟩
  · rw [OracleComp.isQueryBoundP_query_bind_iff]
    simp only [isAuthRoRootQuery, not_false_eq_true, ↓reduceIte]
    refine ⟨Or.inl trivial, fun _ => ?_⟩
    rw [OracleComp.isQueryBoundP_query_bind_iff]
    simp only [isAuthRoRootQuery, not_false_eq_true, ↓reduceIte]
    exact ⟨Or.inl trivial, fun _ => OracleComp.isQueryBoundP_pure _ _ _⟩
  · rw [OracleComp.isQueryBoundP_query_bind_iff]
    have hg1 : isGameQuery (Sum.inr (AuthQuery.initPrin ⟨0, hId⟩) : ℕ ⊕ AuthQuery S) = true := rfl
    simp only [hg1, ↓reduceIte]
    refine ⟨Or.inr (by omega), fun _ => ?_⟩
    rw [OracleComp.isQueryBoundP_query_bind_iff]
    have hg2 : isGameQuery (Sum.inr (AuthQuery.roQuery [0x42]) : ℕ ⊕ AuthQuery S) = true := rfl
    simp only [hg2, ↓reduceIte]
    exact ⟨Or.inr (by omega), fun _ => OracleComp.isQueryBoundP_pure _ _ _⟩
  · rw [OracleComp.isQueryBoundP_query_bind_iff]
    simp only [isAuthOnlineQuery, ↓reduceIte]
    refine ⟨by omega, fun _ => ?_⟩
    rw [OracleComp.isQueryBoundP_query_bind_iff]
    simp only [isAuthOnlineQuery, not_false_eq_true, ↓reduceIte]
    exact ⟨Or.inl trivial, fun _ => OracleComp.isQueryBoundP_pure _ _ _⟩

theorem realQueryAuthAdv_fit_witness (q_cap : ℕ) (hq : 200 ≤ q_cap) :
    AllGameQueriesFit q_cap (realQueryAuthAdv pqCanonWitnessSetup (by decide)).run := by
  have h1 : (BitCodec.encode (AuthQuery.initPrin ⟨0, by decide⟩ :
      AuthQuery pqCanonWitnessSetup)).length ≤ 200 := by
    simp [BitCodec.encode, enc, natToBits]
  have h2 : (BitCodec.encode (AuthQuery.roQuery [0x42] :
      AuthQuery pqCanonWitnessSetup)).length ≤ 200 := by
    have hr : BitCodec.encode (AuthQuery.roQuery [0x42] : AuthQuery pqCanonWitnessSetup) =
        BitCodec.encode (8 : ℕ) ++ BitCodec.encode ([0x42] : List UInt8) := rfl
    rw [hr, List.length_append]
    have h8 : (BitCodec.encode (8 : ℕ)).length ≤ 20 := by
      simp [BitCodec.encode, natToBits]
    have hb : (BitCodec.encode ([0x42] : List UInt8)).length ≤ 40 := by
      decide
    omega
  change (BitCodec.encode (AuthQuery.initPrin ⟨0, by decide⟩ :
      AuthQuery pqCanonWitnessSetup)).length ≤ q_cap ∧
    ∀ _ : AuthResponse,
      (BitCodec.encode (AuthQuery.roQuery [0x42] :
        AuthQuery pqCanonWitnessSetup)).length ≤ q_cap ∧
      ∀ _ : AuthResponse, True
  exact ⟨le_trans h1 hq, fun _ => ⟨le_trans h2 hq, fun _ => trivial⟩⟩

/-- **Closed Regime A (`w = 64, n = 2 ^ 20, q_total = 2 ^ 24`) real-hook witness** on
`realQueryAuthAdv`: proves `KernelSim1`, `CanonDom1`, `RAMHandleChainHaltsByKind`,
`RAMHandleChainHonestResp`, `AuthIntCH`, and `AuthIntQC` with **zero residual hypotheses**! -/
theorem pqCanonAuthInt_closed_witness_regimeA_w64_n20 :
    let S := pqCanonWitnessSetup
    let b := pqCanonWitnessBudgetA_q24
    let A : BoundedAdv (AuthAdversary S) b :=
      ⟨realQueryAuthAdv S (by decide),
        realQueryAuthAdv_bounded S b (by decide) (by decide) (by decide) (by decide)⟩
    UnboundedAuthSide S b 64 (2 ^ 20) ∧
    KernelSim1 (pqPrfHmacWireSecW tightWidths) (pqBaseSampFn 64 (by decide))
      (nativeAnsAG pqPrfHmacAnsBridge (auPrfHmacCapG authAnsCap))
      (canonPrfHmacR tightWidths (prfHmac1KeyKindProgH S b))
      (intWire (authGame S)) (canonAuthHeadlineReds S b 64 (2 ^ 20)).int 64 b.q_total A.1.run () ∧
    CanonDom1 (pqBaseSampFn 64 (by decide))
      (nativeAnsAG pqPrfHmacAnsBridge (auPrfHmacCapG authAnsCap))
      (AuthHmDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
      (canonPrfHmacR tightWidths (prfHmac1KeyKindProgH S b)) A.1.run () ∧
    RAMHandleChainHaltsByKind (intWire (authGame S))
      (canonAuthHeadlineReds S b 64 (2 ^ 20)).int 64 RAMMacros.none 2 b.q_total (authKindCounts b)
      (pqCanonQFix S b (b.q_ro + b.q_roRoot)) (pqCanonQKind S b (b.q_ro + b.q_roRoot))
      (pqCanonQFix S b (b.q_ro + b.q_roRoot)) (2 ^ 20) (authNIO (2 ^ 20))
      (canonSpace S b (b.q_ro + b.q_roRoot) (authNIO (2 ^ 20))) pqChalAnsBudget ∧
    RAMHandleChainHonestResp (intWire (authGame S))
      (canonAuthHeadlineReds S b 64 (2 ^ 20)).int 64 RAMMacros.none 2 b.q_total (authKindCounts b)
      (2 ^ 20) UnitInHonest IntAnsHonest ∧
    AuthIntCH S ∧
    AuthIntQC S := by
  dsimp only
  let A : BoundedAdv (AuthAdversary pqCanonWitnessSetup) pqCanonWitnessBudgetA_q24 :=
    ⟨realQueryAuthAdv pqCanonWitnessSetup (by decide),
      realQueryAuthAdv_bounded pqCanonWitnessSetup pqCanonWitnessBudgetA_q24 (by decide)
        (by decide) (by decide) (by decide)⟩
  have hAU : UnboundedAuthSide pqCanonWitnessSetup pqCanonWitnessBudgetA_q24 64 (2 ^ 20) := by
    refine ⟨⟨by decide, by decide⟩, by decide, by decide, pqCanonWitnessSetup_fits32, ?_⟩
    unfold RAMWidthOK; decide
  have hFit : AllGameQueriesFit (2 ^ 20) A.1.run :=
    realQueryAuthAdv_fit_witness (2 ^ 20) (by decide)
  exact ⟨hAU,
    auInt_kernel_closed _ _ hAU A hFit,
    auInt_dom_hmDomShort_closed _ _ hAU A hFit,
    auInt_chain_halts_closed _ _ hAU,
    auInt_honestResp_closed _ _ hAU,
    authIntCH_closed _,
    authIntQC_closed _⟩

/-- **Closed Regime B (`w = 192, n = 2 ^ 130, q_total = 2 ^ 30, q_cap = 2 ^ 20`) real-hook witness**
on `realQueryAuthAdv`: proves `AuIntSide` + `KernelSim1` + `CanonDom1` at **`w = 192, n = 2 ^ 130`**
with **ZERO `UnboundedAuthSide` or `n ≤ ramWireMax` hypothesis**! -/
theorem pqCanonAuthInt_closed_witness_regimeB_w192_n130 :
    let S := pqCanonWitnessSetup
    let b := pqCanonWitnessBudgetB
    let A : BoundedAdv (AuthAdversary S) b :=
      ⟨realQueryAuthAdv S (by decide),
        realQueryAuthAdv_bounded S b (by decide) (by decide) (by decide) (by decide)⟩
    AuIntSide S b 192 (2 ^ 130) ∧
    KernelSim1 (pqPrfHmacWireSecW tightWidths) (pqBaseSampFn 192 (by decide))
      (nativeAnsAG pqPrfHmacAnsBridge (auPrfHmacCapG authAnsCap))
      (canonPrfHmacR tightWidths (prfHmac1KeyKindProgH S b))
      (intWire (authGame S)) (canonAuthHeadlineReds S b 192 (2 ^ 130)).int 192 b.q_total
      A.1.run () ∧
    CanonDom1 (pqBaseSampFn 192 (by decide))
      (nativeAnsAG pqPrfHmacAnsBridge (auPrfHmacCapG authAnsCap))
      (AuthHmDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
      (canonPrfHmacR tightWidths (prfHmac1KeyKindProgH S b)) A.1.run () := by
  dsimp only
  let A : BoundedAdv (AuthAdversary pqCanonWitnessSetup) pqCanonWitnessBudgetB :=
    ⟨realQueryAuthAdv pqCanonWitnessSetup (by decide),
      realQueryAuthAdv_bounded pqCanonWitnessSetup pqCanonWitnessBudgetB (by decide)
        (by decide) (by decide) (by decide)⟩
  have hW := pqCanonTouchedAt_witness_regimeB_w192_n130_q30
  have hSideB : AuIntSide pqCanonWitnessSetup pqCanonWitnessBudgetB 192 (2 ^ 130) :=
    ⟨hW.1, by unfold authWireMin; norm_num, hW.2.1, hW.2.2.2.1⟩
  have hD := auHmDynReachG pqCanonWitnessSetup pqCanonWitnessBudgetB (q_cap := 2 ^ 20)
    hSideB (by decide)
  have hFit : AllGameQueriesFit (2 ^ 20) A.1.run :=
    realQueryAuthAdv_fit_witness (2 ^ 20) (by decide)
  obtain ⟨hQ, hQ0, hQ1⟩ := authAdv_kind_bounds A
  exact ⟨hSideB,
    auInt_kernel_of_side _ _ hSideB (by decide) hD A hFit,
    auInt_dom_of_bounds _ _ hSideB hD (auHmAns 192 (by decide))
      (AuthHmDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) authHmDomShort_of_not_var hD.qShortStepOn
      (nativeAnsAG pqPrfHmacAnsBridge (auPrfHmacCapG authAnsCap))
      (fun _ _ _ h => h) (fun _ _ _ h => h)
      (AuthHmDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) (fun _ _ h => h)
      A.1.run hQ hQ0 hQ1 hFit⟩

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntClosed
