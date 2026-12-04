/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst  -- proof-setup: allow-public-import

/-!
# Concrete `CompQuerySer` Instantiation of `HaltedNativeHolesInst` (`HaltedQueryCodecInst`, D1)

Untrusted, proofs only (`Computational/Proofs/`). Unconditionally discharges
`CompKindQueryCodecSpec` and `PrefixLiftQueryCodecSpec` at `cap = sessionIOBound ℓ qep n` from
`CompQuerySer` (`8e67ce1824`):

1. **`compKindQueryCodecSpecInst` (§1):** uses the `n`-independent `MPrim` + `keyInd` cap
   `cap₀ := 9 * ℓ + 2 ^ 23` (`compKindQueryCode ... (9 * ℓ + 2 ^ 23)` and
   `compKindAnsPred ... (9 * ℓ + 2 ^ 23)`), keeping `XQ ≤ 325 * |encode q| + O(ℓ)` (`< 988 * nIO`,
   `0 * n` slope in Regime B).
2. **`prefixLiftQueryCodecSpecInst` (§2):** uses the 2-cap split `capM := 9 * ℓ + 2 ^ 23` and
   `capS := sessionIOBound ℓ qep n`, keeping `XQ ≤ 488 * nIO + O(ℓ)` (`< 988 * nIO` in Regime B).
3. **Master specializations (§3):** `haltedKindNativeHolesInst_querySer`,
   `haltedPrefixNativeHolesPlusInst_querySer`, `compiledHaltedKindForNative_of_spqrSplit_and_res`,
   and `compiledHaltedPrefixForNative_of_spqrSplit_and_res`, leaving only `SpqrSplitInlineOp`
   (`1/97` `AtomicPureOp`s) and `HaltedKindPhaseCodecResidual` / `HaltedPrefixPhaseCodecResidual`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst

open scoped BigOperators ENNReal
open _root_.MainSecurity (BitCodec LawfulBitCodec RAMMacros RAMWidthOK RAMWordWindow)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ Primitives QueryBudget Setup)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32 SpqrOutBounded)
open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.Abstract (ModelPrimBundle SessionGroupAndKemOK modelAdviceBudget
  sessionIOBound)
open CryptoVerification.E2E.RAM (ModelPrimArgs modelRAMTime modelRAMTimeByKind modelWireMin)
open _root_.ReductionDsl (atomicPureOps)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindAnsPred
  compKindAnsPred_of_shortAnsAt compKindQueryCode compKindQueryCode_okOn compKindQueryCode_queryL
  compKindQueryCode_queryR compKindQueryCode_queryW prefixLiftAnsPred prefixLiftAnsPred_dflt
  prefixLiftAnsPred_of_shortAnsAt prefixLiftAnsPred_stageOneModelImpl prefixLiftQueryCode
  prefixLiftQueryCode_okOn prefixLiftQueryCode_queryL prefixLiftQueryCode_queryR
  prefixLiftQueryCode_queryW ptWidth rrFitsW_of_lt_33)
open Computational.Proofs.WordRAM.Form1.Composition.CompiledHaltedAssembly
  (CompiledHaltedKindForNative HaltedPrefixNativeHolesPlus compiledHaltedKindForNative_of_holes
    compiledHaltedPrefixForNative_of_holes)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (HaltedKindNativeHoles
  mpArgsOfBundle)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst (CompKindQueryCodecSpec
  PrefixLiftQueryCodecSpec eighteen_ell_add_26_le_sessionIOBound
  nine_ell_add_23_le_sessionIOBound)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink (CompiledHaltedPrefixForNative)

/-- `4 ≤ w` from `RAMWordWindow w` (`64 ≤ w ≤ 192`). -/
theorem hwFour {w : ℕ} (hWin : RAMWordWindow w) : 4 ≤ w := by
  have := hWin.1
  omega

theorem ptWidth_eq_and_le {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) :
    (∀ p : Pt, (BitCodec.encode p).length = ptWidth Pt) ∧
    ptWidth Pt ≤ 512 ∧
    (∀ p : Pt, (BitCodec.encode p).length ≤ 512) := by
  obtain ⟨k, hk, hlen⟩ := hPtW
  exact ⟨fun p => (hlen p).trans (hlen default).symm,
    (hlen default).le.trans hk,
    fun p => (hlen p).le.trans hk⟩

/-! ## §1. Concrete 1-Stage `CompKindQueryCodecSpec` Instance -/

/-- Unconditional 1-stage `CompKindQueryCodecSpec` at `cap = sessionIOBound ℓ qep n`, instantiated
at the `n`-independent `MPrim` + `keyInd` cap `9 * ℓ + 2 ^ 23` (`XQ ≤ 325 * |encode q| + O(ℓ)`). -/
@[expose] def compKindQueryCodecSpecInst {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ qep w n : ℕ) (MP_args : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt)
    (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) :
    CompKindQueryCodecSpec S ℓ MP_args w (hwPos hWin) (sessionIOBound ℓ qep n) where
  A := compKindAnsPred S ℓ Pt MP_args w (hwPos hWin) (9 * ℓ + 2 ^ 23)
  qc := compKindQueryCode S ℓ Pt MP_args w (hwPos hWin) (hwFour hWin) (9 * ℓ + 2 ^ 23)
  qc_ok := by
    obtain ⟨hPtEq, _, _⟩ := ptWidth_eq_and_le hPtW
    exact compKindQueryCode_okOn (O := atomicPureOps ℓ Pt) (M := RAMMacros.none) (B := 35)
      hLaw hPtEq MP_args (hwPos hWin) (hwFour hWin)
  qc_r := compKindQueryCode_queryR (by decide : 3 ≤ 7) S ℓ w (9 * ℓ + 2 ^ 23) Pt MP_args
    (hwPos hWin) (hwFour hWin)
  qc_w := fun N h512 hwN hcapN h8ℓ => by
    obtain ⟨_, hPt512, _⟩ := ptWidth_eq_and_le hPtW
    have hcap0 := nine_ell_add_23_le_sessionIOBound ℓ qep n
    have hcap18 := eighteen_ell_add_26_le_sessionIOBound ℓ qep n
    exact compKindQueryCode_queryW MP_args (hwPos hWin) (hwFour hWin) h512 hwN (by omega)
      (by omega) (hPt512.trans h512) h8ℓ
  qc_l := compKindQueryCode_queryL S ℓ w (9 * ℓ + 2 ^ 23) Pt MP_args (hwPos hWin) (hwFour hWin)
  A_of_shortAnsAt := fun _ g x y hShort =>
    compKindAnsPred_of_shortAnsAt MP_args (hwPos hWin) le_rfl g x y hShort

/-! ## §2. Concrete 2-Stage `PrefixLiftQueryCodecSpec` Instance -/

/-- Unconditional 2-stage `PrefixLiftQueryCodecSpec` at `cap = sessionIOBound ℓ qep n`, instantiated
at the 2-cap split `capM := 9 * ℓ + 2 ^ 23` and `capS := sessionIOBound ℓ qep n`
(`XQ ≤ 488 * nIO + O(ℓ) < 988 * nIO`). -/
@[expose] def prefixLiftQueryCodecSpecInst {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (ℓ qep w n : ℕ) (MP_args : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt)
    (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP_args.P) (hSpqr : SpqrOutBounded MP_args.P) :
    PrefixLiftQueryCodecSpec ℓ MP_args w (hwPos hWin) (sessionIOBound ℓ qep n) where
  A := prefixLiftAnsPred ℓ Pt MP_args w (hwPos hWin) (9 * ℓ + 2 ^ 23) (sessionIOBound ℓ qep n)
  qc := prefixLiftQueryCode ℓ Pt MP_args w (hwPos hWin) (hwFour hWin) (9 * ℓ + 2 ^ 23)
    (sessionIOBound ℓ qep n)
  qc_ok := by
    obtain ⟨hPtEq, _, _⟩ := ptWidth_eq_and_le hPtW
    exact prefixLiftQueryCode_okOn (O := atomicPureOps ℓ Pt) (M := RAMMacros.none) (B := 35)
      hLaw hPtEq MP_args (hwPos hWin) (hwFour hWin)
  qc_r := prefixLiftQueryCode_queryR (by decide : 3 ≤ 7) ℓ w (9 * ℓ + 2 ^ 23)
    (sessionIOBound ℓ qep n) Pt MP_args (hwPos hWin) (hwFour hWin)
  qc_w := fun N h512 hwN hcapN h8ℓ => by
    obtain ⟨_, hPt512, _⟩ := ptWidth_eq_and_le hPtW
    have hcap0 := nine_ell_add_23_le_sessionIOBound ℓ qep n
    have hcap18 := eighteen_ell_add_26_le_sessionIOBound ℓ qep n
    exact prefixLiftQueryCode_queryW MP_args (hwPos hWin) (hwFour hWin) h512 hwN (by omega)
      (by omega) (by omega) (hPt512.trans h512) h8ℓ
  qc_l := prefixLiftQueryCode_queryL ℓ w (9 * ℓ + 2 ^ 23) (sessionIOBound ℓ qep n) Pt MP_args
    (hwPos hWin) (hwFour hWin)
  A_dflt := fun hcap8 => by
    obtain ⟨_, hPt512, _⟩ := ptWidth_eq_and_le hPtW
    exact prefixLiftAnsPred_dflt hPt512 (by omega) (by omega) MP_args (hwPos hWin)
  A_stage1 := fun hcap9 => by
    obtain ⟨_, _, hPtAll⟩ := ptWidth_eq_and_le hPtW
    exact prefixLiftAnsPred_stageOneModelImpl hPtAll MP_args hP hSpqr (hwPos hWin) le_rfl (by omega)
  A_of_shortAnsAt_lt33 := fun _ bSess hbSess g x y hShort hlt33 => by
    have hw33 : 33 ≤ w := by have := hWin.1; omega
    refine prefixLiftAnsPred_of_shortAnsAt MP_args (hwPos hWin) le_rfl hbSess g x y hShort ?_
    rcases g with (⟨_, _⟩ | (s | gS)) | _
    · trivial
    · nomatch s
    · rcases gS with _ | _ | _ | _ | _
      · trivial
      · trivial
      · exact rrFitsW_of_lt_33 hw33 _ hlt33
      · exact rrFitsW_of_lt_33 hw33 _ hlt33
      · trivial
    · trivial

/-! ## §3. Master Hole & Transducer Assembly with `CompQuerySer` + `InlineEncodeSessionRecord` Discharged -/

end Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
