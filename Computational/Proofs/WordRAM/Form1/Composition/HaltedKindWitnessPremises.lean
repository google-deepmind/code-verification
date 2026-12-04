/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge -- proof-setup: allow-public-import AdvKMPrimLinkBSlack/KeyIndMPrimRAMWithinWords appear in the witness statements
public import Computational.Proofs.WordRAM.Form1.Cli.AbstractBridge -- proof-setup: allow-public-import concrete X25519Pt codec instances appear in the witness statements
import Computational.Proofs.LibsignalCli.ConcreteX25519Prims
import Computational.Proofs.SignalPqxdh.CwfPrimitives
import Computational.Proofs.WordRAM.Abstract.NonVacuityWitness
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness

/-!
# Real-Hook Witnesses for Every Premise of `AdvKMPrimLinkBSlack` (`HaltedKindWitnessPremises`)

**Checked by Lean.** Instantiates every premise of
`AdvKMPrimLinkBSlack (Pt := X25519Pt) modelAdviceBudget haltedKindWitnessSetup 256` at concrete,
real-hook values and returns the resulting existential `M_K` witness conclusion. The values are:

* `Pt := X25519Pt` (the real prime-order x-only Curve25519 subgroup), using the lawful fixed-width
  (`256`-bit) codec `instBitCodecX25519PtAbstract`;
* `P := modelPrims (realUnreachedPrims cwfPrimitives.kemKeyGen) realPEParams`
  (`CryptoWellFormedPrimitivesδ` via `cryptoWellFormedPrimitivesδ_realUnreachedPrims`, and
  `SpqrOutBounded` via `modelPrims_spqrOutBounded`);
* `C := realPEParams.C`, `K := realPEParams.Q.K`, `Dh := x25519Dh`, `δ_dh := x25519Delta`
  (`SessionGroupAndKemOK` via `realSessionGroupAndKemOK`);
* `haltedKindWitnessSetup` (`SetupFits32`), `haltedKindWitnessBudget`, `qep = 1`, `qStart = 1`,
  `qs = fun _ => 1`, `T_B = 1024`, `D_B_in = 1024`, `c_B = 0`;
* `B_A := pure false` (non-vacuous: every class hypothesis on `B_A` is discharged, including
  `BhMPrimOrGameRAMWithin` via `.pureGame` and `gameAdvRAMWithinAt_constFalse`).

Two regimes are exported:

* `advKMPrimLinkBSlack_witness_regimeA_w64_of_link`: `w = 64`, `n = 2 ^ 20`;
* `advKMPrimLinkBSlack_witness_regimeB_w192_n130_of_link`: `w = 192`, `n = 2 ^ 130`
  (no `n ≤ ramWireMax`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindWitnessPremises

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec RAMWidthOK RAMWordWindow ramLinkFactor)
open _root_.MainSecurity.RAMBound (AllGameQueriesFit)
open _root_.SignalPqxdh (BoundedAdv CryptoWellFormedPrimitivesδ KeyIndAdversary Primitives
  QueryBudget Setup keyIndSpec sampleKemKeyGen)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32 SpqrOutBounded keyIndAnsBudget)
open _root_.CryptoGames.RFC7748 (X25519Pt x25519DecT x25519Delta x25519Dh x25519EncPt x25519EncT)
open CryptoVerification.SignalSession (realPEParams)
open CryptoVerification.E2E (keyIndReductionBudget modelPrims realUnreachedPrims)
open CryptoVerification.E2E.Abstract (BhGA KeyIndMPrimRAMWithin ModelPrimBundle
  SessionGroupAndKemOK modelAddrBudget modelAdvKMPrimCap modelAdviceBudget modelTimeKi
  modelWireMin sessionGameAnsBound sessionIOBound)
open CryptoVerification.E2E.RAM (BhG)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (redsHalted)
open Computational.Proofs.E2E.Dsl.M4ReductionsIface (BhTargetAdvPerInstanceBounded)
open Computational.Proofs.LibsignalCli.ConcreteX25519Prims
  (cryptoWellFormedPrimitivesδ_realUnreachedPrims)
open Computational.Proofs.WordRAM.Abstract.NonVacuityWitness (evalDist_true_le_one
  gameAdvRAMWithinAt_constFalse)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (modelPrims_spqrOutBounded)
open Computational.Proofs.WordRAM.Form1.Cli.AbstractBridge (lawful_x25519Pt
  realSessionGroupAndKemOK x25519Pt_fixed_width)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (AdvKMPrimLinkBSlack
  AllBhKiQueriesFit BhMPrimOrGameRAMWithin KeyIndMPrimRAMWithinWords deqOnAnsAt
  allBhKiQueriesFit_of_allGameQueriesFit allGameQueriesFit_of_gameAdvRAMWithinAt
  n_le_sessionIOBound)
open SpecTests.SignalPqxdh (cwfPrimitives cwfPrimitives_kem_coll_bound fitBytes_length)

/-! ## 1. Concrete Setup, Budget, and Real Primitive Bundle -/

/-- Concrete multi-session `Setup` (every count `2`). -/
@[expose] def haltedKindWitnessSetup : Setup where
  N_id := 2
  N_recv := 2
  N_opk := 2
  N_no_opk := 2
  N_send_opk := 2
  N_send_no_opk := 2

/-- `haltedKindWitnessSetup` satisfies `SetupFits32`. -/
theorem haltedKindWitnessSetup_fits32 : SetupFits32 haltedKindWitnessSetup := by
  dsimp only [SetupFits32, haltedKindWitnessSetup]
  decide

/-- Concrete non-trivial query budget. -/
@[expose] def haltedKindWitnessBudget : QueryBudget where
  q_ro := 4
  q_roRoot := 2
  q_total := 4
  q_on := 2

/-- Kyber-1024-length KEM key generation (definitionally `cwfPrimitives.kemKeyGen`). -/
@[expose] def haltedKindWitnessKemKeyGen : List UInt8 → List UInt8 × List UInt8 :=
  fun seed => (SignalPqxdh.fitBytes 1568 (seed.take 32), SignalPqxdh.fitBytes 3168 seed)

/-- Real model primitives: `modelPrims (realUnreachedPrims _) realPEParams` (real XEdDSA,
X25519, SHA-512, AES-256 hooks). -/
@[expose] noncomputable def haltedKindWitnessP : Primitives :=
  modelPrims (realUnreachedPrims haltedKindWitnessKemKeyGen) realPEParams

private theorem sampleKemKeyGen_congr {B C : Primitives} (h : B.kemKeyGen = C.kemKeyGen) :
    sampleKemKeyGen B = sampleKemKeyGen C := by
  unfold sampleKemKeyGen
  rw [h]

/-- `haltedKindWitnessP` satisfies `CryptoWellFormedPrimitivesδ`. -/
theorem haltedKindWitnessP_cwfδ : CryptoWellFormedPrimitivesδ haltedKindWitnessP := by
  refine cryptoWellFormedPrimitivesδ_realUnreachedPrims haltedKindWitnessKemKeyGen
    (fun seed => ⟨fitBytes_length 1568 (seed.take 32), fitBytes_length 3168 seed⟩)
    (fun targetPk => ?_)
  rw [sampleKemKeyGen_congr
    (B := modelPrims (realUnreachedPrims haltedKindWitnessKemKeyGen) realPEParams)
    (C := cwfPrimitives) rfl]
  have hr := cwfPrimitives_kem_coll_bound targetPk
  have hne : 𝒟[do let (pk, _) ← sampleKemKeyGen cwfPrimitives; pure (pk == targetPk)] {true} ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (evalDist_true_le_one _)
  rw [← ENNReal.ofReal_toReal hne]
  calc ENNReal.ofReal _ ≤ ENNReal.ofReal (1 / (2 : ℝ) ^ 255) := ENNReal.ofReal_le_ofReal hr
    _ = 1 / (2 : ℝ≥0∞) ^ 255 := by
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow
        (by norm_num), ENNReal.ofReal_ofNat]

/-- `haltedKindWitnessP` satisfies `SpqrOutBounded`. -/
theorem haltedKindWitnessP_spqrOutBounded : SpqrOutBounded haltedKindWitnessP :=
  modelPrims_spqrOutBounded _ _

/-- The real `ModelPrimBundle 256 X25519Pt` used by both regimes. -/
@[expose] noncomputable def haltedKindWitnessMP : ModelPrimBundle 256 X25519Pt :=
  ⟨haltedKindWitnessP, ⟨realPEParams.C, realPEParams.Q.K, x25519Dh, x25519EncPt, x25519EncT,
    x25519DecT, 0⟩⟩

/-- Real `SessionGroupAndKemOK` at `ℓ = 256`. -/
theorem haltedKindWitness_sessionGroupAndKemOK :
    SessionGroupAndKemOK 256 realPEParams.C realPEParams.Q.K x25519Dh x25519EncPt x25519EncT
      x25519DecT x25519Delta :=
  realSessionGroupAndKemOK (by decide)

/-! ## 2. `B_A := pure false` Class Hypotheses -/

/-- The constant-`false` target adversary. -/
@[expose] def haltedKindWitnessBA : OracleComp (unifSpec + BhG haltedKindWitnessSetup 256) Bool :=
  pure false

theorem haltedKindWitnessBA_perInstance :
    BhTargetAdvPerInstanceBounded haltedKindWitnessSetup haltedKindWitnessBA
      haltedKindWitnessBudget 1 (fun _ => 1) :=
  ⟨isQueryBoundP_pure _ _ _, isQueryBoundP_pure _ _ _, isQueryBoundP_pure _ _ _,
    isQueryBoundP_pure _ _ _, isQueryBoundP_pure _ _ _, isQueryBoundP_pure _ _ _,
    isQueryBoundP_pure _ _ _, isQueryBoundP_pure _ _ _, fun _ _ => isQueryBoundP_pure _ _ _⟩

/-! ## 3. Generic Core: Every Premise Discharged at Any Admissible `(w, n)` -/

/-- **Core witness:** for any `(w, n)` with `64 ≤ w`, `RAMWordWindow w`, `modelWireMin ≤ n`,
`RAMWidthOK`, and `Fits`, the link `AdvKMPrimLinkBSlack` at the real-hook values yields the
existential `M_K` witness. -/
theorem advKMPrimLinkBSlack_witness_of_link (w n : ℕ)
    (h : AdvKMPrimLinkBSlack (Pt := X25519Pt) modelAdviceBudget haltedKindWitnessSetup 256)
    (hWin : RAMWordWindow w) (hnMin : modelWireMin ≤ n)
    (hW : RAMWidthOK w (16 * modelAddrBudget haltedKindWitnessSetup 256 1 haltedKindWitnessBudget
      1 (fun _ => 1) 1024 n) (sessionIOBound 256 1 n))
    (hFits : Fits w (ramLinkFactor * 1024 + modelAdviceBudget)) :
    let S := haltedKindWitnessSetup
    let b := haltedKindWitnessBudget
    let qs : ℕ → ℕ := fun _ => 1
    let qDR := ∑ k ∈ Finset.range 1, qs k
    let qInst := Finset.sup (Finset.range 1) qs
    let MP := haltedKindWitnessMP
    let b_ki := keyIndReductionBudget S 1 b
    let T_ki := modelTimeKi S 256 1 b 1 qs 1024 n
    let cAdvK := 0 + modelAdvKMPrimCap S 256 1 b 1 qs
    let D_B := ramLinkFactor * 1024 + modelAdviceBudget
    let Re := redsHalted (Pt := X25519Pt) S 256 haltedKindWitnessP realPEParams.C
      realPEParams.Q.K 1 x25519DecT x25519EncT b 1 qDR qInst
    ∃ (T_exec c_exec W_exec : ℕ) (advK_ram : BoundedAdv (KeyIndAdversary S) b_ki),
      T_exec + 64 * c_exec + 12 * W_exec ≤ T_ki ∧
      c_exec ≤ cAdvK ∧
      KeyIndMPrimRAMWithin 256 X25519Pt S MP w n T_ki D_B b_ki.q_total cAdvK advK_ram.1.run ∧
      KeyIndMPrimRAMWithinWords 256 S MP w n T_exec D_B b_ki.q_total c_exec W_exec
        advK_ram.1.run ∧
      deqOnAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S)
        (Re.kindRed.eval (fun _ => haltedKindWitnessBA) ()) advK_ram.1.run := by
  intro S b qs qDR qInst MP b_ki T_ki cAdvK D_B Re
  have hw : 64 ≤ w := hWin.1
  have hT : 8 ≤ 1024 := by decide
  have hD : 128 ≤ 1024 := by decide
  have hGame_n := gameAdvRAMWithinAt_constFalse (BhGA haltedKindWitnessSetup 256)
    (addrBound := 2 ^ (w - 4)) (n := n) (ansBudget := fun _ => sessionGameAnsBound 256 1 n)
    (Q := haltedKindWitnessBudget.q_total + 1 + qDR) hw le_rfl hT hD
  have hGame_io := gameAdvRAMWithinAt_constFalse (BhGA haltedKindWitnessSetup 256)
    (addrBound := 2 ^ (w - 4)) (n := sessionIOBound 256 1 n)
    (ansBudget := fun _ => sessionGameAnsBound 256 1 n)
    (Q := haltedKindWitnessBudget.q_total + 1 + qDR) hw le_rfl hT hD
  have hFitIO : AllGameQueriesFit (sessionIOBound 256 1 n) haltedKindWitnessBA :=
    allGameQueriesFit_of_gameAdvRAMWithinAt hGame_io
  have hFitKi : AllBhKiQueriesFit haltedKindWitnessSetup 256 n haltedKindWitnessBA :=
    allBhKiQueriesFit_of_allGameQueriesFit _ _ _ _ (allGameQueriesFit_of_gameAdvRAMWithinAt hGame_n)
  have hBhRAM : BhMPrimOrGameRAMWithin haltedKindWitnessSetup 256 haltedKindWitnessMP w
      (sessionIOBound 256 1 n) (sessionGameAnsBound 256 1 n) 1024 1024
      (haltedKindWitnessBudget.q_total + 1 + qDR) 0 haltedKindWitnessBA :=
    BhMPrimOrGameRAMWithin.pureGame rfl (by omega) (n_le_sessionIOBound 256 1 n) hGame_n
  exact h lawful_x25519Pt x25519Pt_fixed_width haltedKindWitnessSetup_fits32 haltedKindWitnessP
    realPEParams.C realPEParams.Q.K 1 x25519DecT x25519EncT x25519Dh x25519EncPt x25519Delta
    haltedKindWitnessP_cwfδ haltedKindWitnessP_spqrOutBounded
    haltedKindWitness_sessionGroupAndKemOK haltedKindWitnessBudget 1 (fun _ => 1)
    (fun _ _ => by decide) w n 1024 1024 0 hWin hnMin hW hFits haltedKindWitnessBA
    haltedKindWitnessBA_perInstance hFitIO hFitKi hBhRAM

/-! ## 4. Concrete Regimes -/

private theorem ramWidthOK_of_mul_lt_pow {w T n : ℕ} (h : (T + n + 1) * (w + 1) < 2 ^ w) :
    RAMWidthOK w T n := by
  unfold RAMWidthOK
  exact Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow (by positivity) h)

/-- **Regime A (`w = 64`, `n = 2 ^ 20`):** every premise of `AdvKMPrimLinkBSlack` at the real-hook
values is discharged, yielding the existential `M_K` witness. -/
theorem advKMPrimLinkBSlack_witness_regimeA_w64_of_link
    (h : AdvKMPrimLinkBSlack (Pt := X25519Pt) modelAdviceBudget haltedKindWitnessSetup 256) :
    let S := haltedKindWitnessSetup
    let b := haltedKindWitnessBudget
    let qs : ℕ → ℕ := fun _ => 1
    let qDR := ∑ k ∈ Finset.range 1, qs k
    let qInst := Finset.sup (Finset.range 1) qs
    let MP := haltedKindWitnessMP
    let b_ki := keyIndReductionBudget S 1 b
    let T_ki := modelTimeKi S 256 1 b 1 qs 1024 (2 ^ 20)
    let cAdvK := 0 + modelAdvKMPrimCap S 256 1 b 1 qs
    let D_B := ramLinkFactor * 1024 + modelAdviceBudget
    let Re := redsHalted (Pt := X25519Pt) S 256 haltedKindWitnessP realPEParams.C
      realPEParams.Q.K 1 x25519DecT x25519EncT b 1 qDR qInst
    ∃ (T_exec c_exec W_exec : ℕ) (advK_ram : BoundedAdv (KeyIndAdversary S) b_ki),
      T_exec + 64 * c_exec + 12 * W_exec ≤ T_ki ∧
      c_exec ≤ cAdvK ∧
      KeyIndMPrimRAMWithin 256 X25519Pt S MP 64 (2 ^ 20) T_ki D_B b_ki.q_total cAdvK
        advK_ram.1.run ∧
      KeyIndMPrimRAMWithinWords 256 S MP 64 (2 ^ 20) T_exec D_B b_ki.q_total c_exec W_exec
        advK_ram.1.run ∧
      deqOnAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S)
        (Re.kindRed.eval (fun _ => haltedKindWitnessBA) ()) advK_ram.1.run :=
  advKMPrimLinkBSlack_witness_of_link 64 (2 ^ 20) h ⟨le_rfl, by decide⟩ (by decide)
    (ramWidthOK_of_mul_lt_pow (by decide)) (by decide)

/-- **Regime B (`w = 192`, `n = 2 ^ 130`, no `n ≤ ramWireMax`):** every premise of
`AdvKMPrimLinkBSlack` at the real-hook values is discharged, yielding the existential `M_K`
witness. -/
theorem advKMPrimLinkBSlack_witness_regimeB_w192_n130_of_link
    (h : AdvKMPrimLinkBSlack (Pt := X25519Pt) modelAdviceBudget haltedKindWitnessSetup 256) :
    let S := haltedKindWitnessSetup
    let b := haltedKindWitnessBudget
    let qs : ℕ → ℕ := fun _ => 1
    let qDR := ∑ k ∈ Finset.range 1, qs k
    let qInst := Finset.sup (Finset.range 1) qs
    let MP := haltedKindWitnessMP
    let b_ki := keyIndReductionBudget S 1 b
    let T_ki := modelTimeKi S 256 1 b 1 qs 1024 (2 ^ 130)
    let cAdvK := 0 + modelAdvKMPrimCap S 256 1 b 1 qs
    let D_B := ramLinkFactor * 1024 + modelAdviceBudget
    let Re := redsHalted (Pt := X25519Pt) S 256 haltedKindWitnessP realPEParams.C
      realPEParams.Q.K 1 x25519DecT x25519EncT b 1 qDR qInst
    ∃ (T_exec c_exec W_exec : ℕ) (advK_ram : BoundedAdv (KeyIndAdversary S) b_ki),
      T_exec + 64 * c_exec + 12 * W_exec ≤ T_ki ∧
      c_exec ≤ cAdvK ∧
      KeyIndMPrimRAMWithin 256 X25519Pt S MP 192 (2 ^ 130) T_ki D_B b_ki.q_total cAdvK
        advK_ram.1.run ∧
      KeyIndMPrimRAMWithinWords 256 S MP 192 (2 ^ 130) T_exec D_B b_ki.q_total c_exec W_exec
        advK_ram.1.run ∧
      deqOnAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S)
        (Re.kindRed.eval (fun _ => haltedKindWitnessBA) ()) advK_ram.1.run :=
  advKMPrimLinkBSlack_witness_of_link 192 (2 ^ 130) h ⟨by decide, le_rfl⟩ (by decide)
    (ramWidthOK_of_mul_lt_pow (by decide)) (by decide)

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindWitnessPremises
