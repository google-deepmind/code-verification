/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`KindP6Obligations`, `CompiledHaltedKindForNative`, `compTwoOpsInst`, `compKindQueryCodecSpec17` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Close
-- proof-setup: allow-public-import (`AdvKMPrimLinkBSlack`, `AdvKMPrimLinkB`, `advKMPrimLinkBSlack_of_compiled` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.ModelAdvKLink
-- proof-setup: allow-public-import (`holesS`, `holesP`, `holesB`, `X25519Pt` in exported witness statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindHolesWitness
import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindStepFuel
import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindP6Base

/-!
# `#66 COMP-ADVK-1` Closed Assembly (`HaltedKindP6Closed`)

Untrusted, proofs only (`std3` axioms only, `0` option raises, `0` `ramWireMax`).

Assembles all 6 fields of `HaltedKindP6Obligations.KindP6Obligations` at `compTwoOpsInst` and
`compKindQueryCodecSpec17` (`KindFitsInit`, `KindFitsStep`, `KindFitsFin`, `KindStepFuel`,
`KindInitDesSerOK`, `KindFinDesSerOKG`) and closes:

* `kindP6Obligations_spec17`: all 6 fields of `KindP6Obligations` at `Spec17`;
* `compiledHaltedKindForNative_closed`: `ModelAdvKLink.CompiledHaltedKindForNative (Pt := Pt) S ℓ`
  unconditionally;
* `advKMPrimLinkBSlack_closed`: `AdvKMPrimLinkBSlack (Pt := Pt) modelAdviceBudget S ℓ`
  unconditionally;
* `advKMPrimLinkB_closed`: `AdvKMPrimLinkB (Pt := Pt) modelAdviceBudget S ℓ` unconditionally;
* 4 closed `0`-hypothesis `X25519Pt` Regime A / Regime B existential transducer witnesses
  (`compiledHaltedKind_witness_regimeA_w64`, `compiledHaltedKind_witness_regimeA_lmax`,
  `compiledHaltedKind_witness_regimeB_w192_n130`, `compiledHaltedKind_witness_regimeB_lmax`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Closed

open scoped BigOperators ENNReal
open _root_.MainSecurity (AllGameQueriesFit BitCodec LawfulBitCodec OracleRAMTransducer
  RAMMacros RAMWidthOK RAMWordWindow eqOnAnsAt ramTime)
open _root_.SignalPqxdh (KeyIndAdversary QueryBounded QueryBudget Setup keyIndSpec)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32 keyIndAnsBudget)
open _root_.CryptoGames.RFC7748 (X25519Pt x25519DecT x25519Delta x25519Dh x25519EncPt x25519EncT)
open CryptoVerification.SignalSession (realPEParams)
open CryptoVerification.E2E (bhKindCounts keyIndReductionBudget)
open CryptoVerification.E2E.Abstract (ModelPrimBundle modelAdviceBudget
  modelStepCostMin sessionIOBound simMPrimAdv)
open CryptoVerification.E2E.RAM (BhG kindWire modelRAMTime modelRAMTimeByKind modelWireMin)
open OracleComp OracleSpec
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (redsHalted)
open Computational.Proofs.E2E.Dsl.M4ReductionsIface (BhTargetAdvPerInstanceBounded)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (AdvKMPrimLinkB
  AdvKMPrimLinkBSlack AllBhKiQueriesFit deqOnAnsAt)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (mpArgsOfBundle)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst (CompKindQueryCodecSpec
  TwoUncoveredInlineOps)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit (compTwoOpsInst)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Obligations (KindFinDesSerOKG
  KindFitsFin KindFitsInit KindFitsStep KindInitDesSerOK KindP6Obligations KindStepFuel)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (compKindQueryCodecSpec17)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Close
  (compiledHaltedKindForNative_of_p6Obligations)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindStepFuel (kindFitsFin
  kindFitsInit_spec17 kindFitsStep_spec17_true kindStepFuel_spec17_true)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindP6Base (kindFin_desSerOKG
  kindInit_desSerOK)
open Computational.Proofs.WordRAM.Form1.Composition.ModelAdvKLink (CompiledHaltedKindForNative
  KindChainWithin KindObsChain advKMPrimLinkBSlack_of_compiled advKMPrimLinkB_of_compiled)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindHolesWitness (holesB holesP holesS
  holes_cwf holes_lawful holes_ptW holes_sess holes_spqr)

/-- Abstract-`Prop` constructor wrapper for `KindP6Obligations`: placing `(h1 : P1) .. (h6 : P6)`
before the `Eq` witnesses `(e1 : P1 = _) .. (e6 : P6 = _)` infers `P_i` directly from each field's
synthesized type without running `forallTelescopeReducing` on `KindFits*` / `Kind*DesSerOK*`. -/
private theorem mkOblGen {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (twoOps : TwoUncoveredInlineOps ℓ Pt w)
    (qcs : CompKindQueryCodecSpec S ℓ (mpArgsOfBundle MP) w (hwPos hWin) (sessionIOBound ℓ qep n))
    {P1 P2 P3 P4 P5 P6 : Prop}
    (h1 : P1) (h2 : P2) (h3 : P3) (h4 : P4) (h5 : P5) (h6 : P6)
    (e1 : P1 = KindFitsInit S ℓ MP qep w n hWin b qStart qs qcs)
    (e2 : P2 = KindFitsStep S ℓ MP qep w n hWin b qStart qs twoOps qcs)
    (e3 : P3 = KindFitsFin S ℓ MP qep w n hWin b qStart qs twoOps qcs)
    (e4 : P4 = KindStepFuel S ℓ MP qep w n hWin b qStart qs twoOps qcs)
    (e5 : P5 = KindInitDesSerOK S ℓ MP qep w n hWin b qStart qs twoOps qcs)
    (e6 : P6 = KindFinDesSerOKG S ℓ MP qep w n hWin b qStart qs twoOps qcs) :
    KindP6Obligations S ℓ MP qep w n hWin b qStart qs twoOps qcs :=
  @KindP6Obligations.mk Pt _ S ℓ MP qep w n hWin b qStart qs twoOps qcs
    (e1 ▸ h1) (e2 ▸ h2) (e3 ▸ h3) (e4 ▸ h4) (e5 ▸ h5) (e6 ▸ h6)

private theorem fitsInit_spec17 {Pt : Type} [DecidableEq Pt] [Zero Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) :
    KindFitsInit S ℓ MP qep w n hWin b qStart qs
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW) :=
  @kindFitsInit_spec17 Pt _ _ _ _ S ℓ MP qep w n hWin b qStart qs hLaw hPtW

private theorem fitsStep_spec17 {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hS : SetupFits32 S)
    (hW : RAMWidthOK w (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
      modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n))) (sessionIOBound ℓ qep n))
    (hℓ : ℓ < 10 ^ 6) :
    KindFitsStep S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin)
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW) :=
  @kindFitsStep_spec17_true Pt _ _ _ _ S ℓ MP qep w n hWin b qStart qs hLaw hPtW _ hS hW hℓ

private theorem fitsFin_spec17 {Pt : Type} [DecidableEq Pt] [Zero Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hW : RAMWidthOK w (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
      modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n))) (sessionIOBound ℓ qep n)) :
    KindFitsFin S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin)
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW) :=
  @kindFitsFin Pt _ S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin)
    (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW) hW

private theorem stepFuel_spec17 {Pt : Type} [DecidableEq Pt] [Zero Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hS : SetupFits32 S)
    (hW : RAMWidthOK w (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
      modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n))) (sessionIOBound ℓ qep n))
    (hℓ : ℓ < 10 ^ 6) :
    KindStepFuel S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin)
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW) :=
  @kindStepFuel_spec17_true Pt _ _ _ _ S ℓ MP qep w n hWin b qStart qs hLaw hPtW hS hW hℓ

private theorem initDS_spec17 {Pt : Type} [DecidableEq Pt] [Zero Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hW : RAMWidthOK w (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
      modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n))) (sessionIOBound ℓ qep n)) :
    KindInitDesSerOK S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin)
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW) :=
  @kindInit_desSerOK Pt _ S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin)
    (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW) hW

private theorem finDS_spec17 {Pt : Type} [DecidableEq Pt] [Zero Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hW : RAMWidthOK w (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
      modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n))) (sessionIOBound ℓ qep n)) :
    KindFinDesSerOKG S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin)
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW) :=
  @kindFin_desSerOKG Pt _ S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin)
    (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW) hW

/-- **Closed `KindP6Obligations` at `Spec17`**: all 6 fields (`KindFitsInit`, `KindFitsStep`,
`KindFitsFin`, `KindStepFuel`, `KindInitDesSerOK`, `KindFinDesSerOKG`) discharged at
`compTwoOpsInst` and `compKindQueryCodecSpec17`. -/
theorem kindP6Obligations_spec17 {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hS : SetupFits32 S)
    (hW : RAMWidthOK w (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
      modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n))) (sessionIOBound ℓ qep n))
    (hℓ : ℓ < 10 ^ 6) :
    KindP6Obligations S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin)
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW) :=
  @mkOblGen Pt _ S ℓ MP qep w n hWin b qStart qs
    (compTwoOpsInst ℓ Pt w hWin)
    (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW)
    _ _ _ _ _ _
    (@fitsInit_spec17 Pt _ _ _ _ S ℓ MP qep w n hWin b qStart qs hLaw hPtW)
    (@fitsStep_spec17 Pt _ _ _ _ _ S ℓ MP qep w n hWin b qStart qs hLaw hPtW hS hW hℓ)
    (@fitsFin_spec17 Pt _ _ _ _ S ℓ MP qep w n hWin b qStart qs hLaw hPtW hW)
    (@stepFuel_spec17 Pt _ _ _ _ S ℓ MP qep w n hWin b qStart qs hLaw hPtW hS hW hℓ)
    (@initDS_spec17 Pt _ _ _ _ S ℓ MP qep w n hWin b qStart qs hLaw hPtW hW)
    (@finDS_spec17 Pt _ _ _ _ S ℓ MP qep w n hWin b qStart qs hLaw hPtW hW)
    rfl rfl rfl rfl rfl rfl

/-- **Unconditional `#66 COMP-ADVK-1` ledger leaf (`ModelAdvKLink.CompiledHaltedKindForNative`)**,
discharging `ℓ < 10 ^ 6` directly from `hSess.plain_bound`. -/
theorem compiledHaltedKindForNative_closed {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) :
    CompiledHaltedKindForNative (Pt := Pt) S ℓ :=
  compiledHaltedKindForNative_of_p6Obligations S ℓ
    fun hLaw hPtW hS P C K qep decT encT Dh encPt _δ_dh _hP _hSp hSess b qStart qs _hqs
        w n hWin _hn hW =>
      let MP : ModelPrimBundle ℓ Pt := ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
      @kindP6Obligations_spec17 Pt _ _ _ _ _ S ℓ MP qep w n hWin b qStart qs hLaw hPtW hS hW
        hSess.plain_bound

/-- **Unconditional `AdvKMPrimLinkBSlack` at `2 ^ 58`** (`#66 COMP-ADVK-1`, legacy coarse bound). -/
theorem advKMPrimLinkBSlack_closed {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) :
    AdvKMPrimLinkBSlack (Pt := Pt) (2 ^ 58) S ℓ :=
  advKMPrimLinkBSlack_of_compiled (compiledHaltedKindForNative_closed S ℓ)

/-- **Unconditional `AdvKMPrimLinkB` at `2 ^ 58`** (`#66 COMP-ADVK-1`, legacy coarse bound). -/
theorem advKMPrimLinkB_closed {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) :
    AdvKMPrimLinkB (Pt := Pt) (2 ^ 58) S ℓ :=
  advKMPrimLinkB_of_compiled (compiledHaltedKindForNative_closed S ℓ)

/-- Closed existential transducer bundle unpacked at `(holesS, ℓ, holesP, realPEParams, holesB,
qep = 2, qStart = 2, qs = fun _ => 4, w, n)` for Check-9 `0`-hypothesis Regime A/B witnesses. -/
def CompiledHaltedKindWitnessBundle (ℓ w n : ℕ) : Prop :=
  let nIO := sessionIOBound ℓ 2 n
  let qDR := ∑ k ∈ Finset.range 2, (fun _ => 4) k
  let qInst := Finset.sup (Finset.range 2) (fun _ => 4)
  let qTot := holesB.q_total + 2 + qDR
  let cnt := bhKindCounts holesB 2 qDR
  let c_min := modelStepCostMin holesS ℓ 2 holesB 2 (fun _ => 4)
  let MP : ModelPrimBundle ℓ X25519Pt :=
    ⟨holesP, ⟨realPEParams.C, realPEParams.Q.K, x25519Dh, x25519EncPt, x25519EncT, x25519DecT, 0⟩⟩
  let b_ki := keyIndReductionBudget holesS 2 holesB
  let Re := redsHalted (Pt := X25519Pt) holesS ℓ holesP realPEParams.C realPEParams.Q.K 2
    x25519DecT x25519EncT holesB 2 qDR qInst
  ∃ (R_kind : OracleRAMTransducer) (S_R T_R_exec c_R_exec W_R_exec : ℕ),
    R_kind.r ≤ 256 ∧
    R_kind.descBits ≤ 2 ^ 50 ∧
    S_R ≤ 2 * (modelRAMTime holesS ℓ 2 holesB 2 (fun _ => 4) nIO +
      modelRAMTimeByKind holesS ℓ 2 holesB 2 (fun _ => 4) nIO) + nIO + 2 ∧
    c_R_exec ≤ c_min ∧
    2 * T_R_exec + 12 * W_R_exec + 128 * c_R_exec ≤
      4 * ramTime c_min qTot nIO + 2 ^ 17 * c_min ∧
    KindChainWithin (Pt := X25519Pt) holesS ℓ w nIO qTot (cnt 0) (cnt 1) S_R T_R_exec c_R_exec
      W_R_exec R_kind ∧
    KindObsChain holesS ℓ MP w nIO qTot (cnt 0) (cnt 1) R_kind ∧
    ∀ (B_A : OracleComp (unifSpec + BhG holesS ℓ) Bool),
      BhTargetAdvPerInstanceBounded holesS B_A holesB 2 (fun _ => 4) →
      AllGameQueriesFit nIO B_A →
      AllBhKiQueriesFit holesS ℓ n B_A →
      ∃ oa_resamp : OracleComp (unifSpec + keyIndSpec holesS) Bool,
        QueryBounded (⟨oa_resamp⟩ : KeyIndAdversary holesS) b_ki ∧
        AllGameQueriesFit n oa_resamp ∧
        eqOnAnsAt (spec := keyIndSpec holesS) (keyIndAnsBudget holesS) oa_resamp
          (simulateQ (simMPrimAdv ℓ X25519Pt MP (keyIndSpec holesS))
            (R_kind.evalKernel w RAMMacros.none (kindWire holesS ℓ X25519Pt) (fun _ => B_A) ()
              qTot)) ∧
        deqOnAnsAt (spec := keyIndSpec holesS) (keyIndAnsBudget holesS)
          (Re.kindRed.eval (fun _ => B_A) ()) oa_resamp

/-- Instantiate `CompiledHaltedKindWitnessBundle` directly from `compiledHaltedKindForNative_closed`
and `RAMWidthOK`. -/
theorem compiledHaltedKindWitnessBundle_of_w {ℓ w n : ℕ} (hℓ : ℓ < 10 ^ 6)
    (hWin : RAMWordWindow w) (hn : modelWireMin ≤ n)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime holesS ℓ 2 holesB 2 (fun _ => 4) (sessionIOBound ℓ 2 n) +
        modelRAMTimeByKind holesS ℓ 2 holesB 2 (fun _ => 4) (sessionIOBound ℓ 2 n)))
      (sessionIOBound ℓ 2 n)) :
    CompiledHaltedKindWitnessBundle ℓ w n :=
  compiledHaltedKindForNative_closed (Pt := X25519Pt) holesS ℓ
    holes_lawful holes_ptW (by unfold SetupFits32; decide) holesP realPEParams.C
    realPEParams.Q.K 2 x25519DecT x25519EncT x25519Dh x25519EncPt x25519Delta holes_cwf holes_spqr
    (holes_sess hℓ) holesB 2 (fun _ => 4)
    (fun _ _ => show 2 * (4 + 1) + 25002 < 2 ^ 32 by decide) w n hWin hn hW

/-- **Check-9 `0`-hypothesis closed witness — Regime A (`ℓ = 1, w = 64, n = 2 ^ 20`)**. -/
theorem compiledHaltedKind_witness_regimeA_w64 :
    CompiledHaltedKindWitnessBundle 1 64 (2 ^ 20) :=
  compiledHaltedKindWitnessBundle_of_w (by decide) ⟨by decide, by decide⟩
    (by unfold modelWireMin; decide) (by unfold RAMWidthOK; decide)

/-- **Check-9 `0`-hypothesis closed witness — Regime A maximal-`ℓ` (`ℓ = 999999, w = 64, n = 2 ^ 20`)**. -/
theorem compiledHaltedKind_witness_regimeA_lmax :
    CompiledHaltedKindWitnessBundle 999999 64 (2 ^ 20) :=
  compiledHaltedKindWitnessBundle_of_w (by decide) ⟨by decide, by decide⟩
    (by unfold modelWireMin; decide) (by unfold RAMWidthOK; decide)

/-- **Check-9 `0`-hypothesis closed witness — Regime B (`ℓ = 1, w = 192, n = 2 ^ 130`)**. -/
theorem compiledHaltedKind_witness_regimeB_w192_n130 :
    CompiledHaltedKindWitnessBundle 1 192 (2 ^ 130) :=
  compiledHaltedKindWitnessBundle_of_w (by decide) ⟨by decide, by decide⟩
    (by unfold modelWireMin; decide) (by unfold RAMWidthOK; decide)

/-- **Check-9 `0`-hypothesis closed witness — Regime B maximal-`ℓ` (`ℓ = 999999, w = 192, n = 2 ^ 130`)**. -/
theorem compiledHaltedKind_witness_regimeB_lmax :
    CompiledHaltedKindWitnessBundle 999999 192 (2 ^ 130) :=
  compiledHaltedKindWitnessBundle_of_w (by decide) ⟨by decide, by decide⟩
    (by unfold modelWireMin; decide) (by unfold RAMWidthOK; decide)

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Closed
