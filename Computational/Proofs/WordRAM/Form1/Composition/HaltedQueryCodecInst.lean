/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst  -- proof-setup: allow-public-import

/-! # Concrete `CompQuerySer` Instantiation of `HaltedNativeHolesInst` (`HaltedQueryCodecInst`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst

open _root_.MainSecurity (BitCodec LawfulBitCodec RAMMacros RAMWordWindow)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ Setup)
open _root_.SignalPqxdh.Security.Abstract (SpqrOutBounded)
open CryptoVerification.E2E.Abstract (sessionIOBound)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (atomicPureOps)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindAnsPred
  compKindAnsPred_of_shortAnsAt compKindQueryCode compKindQueryCode_okOn compKindQueryCode_queryL
  compKindQueryCode_queryR compKindQueryCode_queryW prefixLiftAnsPred prefixLiftAnsPred_dflt
  prefixLiftAnsPred_of_shortAnsAt prefixLiftAnsPred_stageOneModelImpl prefixLiftQueryCode
  prefixLiftQueryCode_okOn prefixLiftQueryCode_queryL prefixLiftQueryCode_queryR
  prefixLiftQueryCode_queryW ptWidth rrFitsW_of_lt_33)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst (CompKindQueryCodecSpec
  PrefixLiftQueryCodecSpec eighteen_ell_add_26_le_sessionIOBound
  nine_ell_add_23_le_sessionIOBound)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos)

theorem hwFour {w : ℕ} (hWin : RAMWordWindow w) : 4 ≤ w := by
  have := hWin.1; omega

theorem ptWidth_eq_and_le {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) :
    (∀ p : Pt, (BitCodec.encode p).length = ptWidth Pt) ∧
    ptWidth Pt ≤ 512 ∧
    (∀ p : Pt, (BitCodec.encode p).length ≤ 512) := by
  obtain ⟨k, hk, hlen⟩ := hPtW
  exact ⟨fun p => (hlen p).trans (hlen default).symm,
    (hlen default).le.trans hk, fun p => (hlen p).le.trans hk⟩

@[expose] def compKindQueryCodecSpecInst {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ qep w n : ℕ) (MP_args : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt)
    (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) :
    CompKindQueryCodecSpec S ℓ MP_args w (hwPos hWin) (sessionIOBound ℓ qep n) where
  A := compKindAnsPred S ℓ Pt MP_args w (hwPos hWin) (9 * ℓ + 2 ^ 23)
  qc := compKindQueryCode S ℓ Pt MP_args w (hwPos hWin) (hwFour hWin) (9 * ℓ + 2 ^ 23)
  qc_ok := compKindQueryCode_okOn (O := atomicPureOps ℓ Pt) (M := RAMMacros.none) (B := 35)
    hLaw (ptWidth_eq_and_le hPtW).1 MP_args (hwPos hWin) (hwFour hWin)
  qc_r := compKindQueryCode_queryR (by decide : 3 ≤ 7) S ℓ w (9 * ℓ + 2 ^ 23) Pt MP_args
    (hwPos hWin) (hwFour hWin)
  qc_w := fun N h512 hwN hcapN h8ℓ => by
    have hcap0 := nine_ell_add_23_le_sessionIOBound ℓ qep n
    have hcap18 := eighteen_ell_add_26_le_sessionIOBound ℓ qep n
    exact compKindQueryCode_queryW MP_args (hwPos hWin) (hwFour hWin) h512 hwN (by omega)
      (by omega) ((ptWidth_eq_and_le hPtW).2.1.trans h512) h8ℓ
  qc_l := compKindQueryCode_queryL S ℓ w (9 * ℓ + 2 ^ 23) Pt MP_args (hwPos hWin) (hwFour hWin)
  A_of_shortAnsAt := fun _ g x y hShort =>
    compKindAnsPred_of_shortAnsAt MP_args (hwPos hWin) le_rfl g x y hShort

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
  qc_ok := prefixLiftQueryCode_okOn (O := atomicPureOps ℓ Pt) (M := RAMMacros.none) (B := 35)
    hLaw (ptWidth_eq_and_le hPtW).1 MP_args (hwPos hWin) (hwFour hWin)
  qc_r := prefixLiftQueryCode_queryR (by decide : 3 ≤ 7) ℓ w (9 * ℓ + 2 ^ 23)
    (sessionIOBound ℓ qep n) Pt MP_args (hwPos hWin) (hwFour hWin)
  qc_w := fun N h512 hwN hcapN h8ℓ => by
    have hcap0 := nine_ell_add_23_le_sessionIOBound ℓ qep n
    have hcap18 := eighteen_ell_add_26_le_sessionIOBound ℓ qep n
    exact prefixLiftQueryCode_queryW MP_args (hwPos hWin) (hwFour hWin) h512 hwN (by omega)
      (by omega) (by omega) ((ptWidth_eq_and_le hPtW).2.1.trans h512) h8ℓ
  qc_l := prefixLiftQueryCode_queryL ℓ w (9 * ℓ + 2 ^ 23) (sessionIOBound ℓ qep n) Pt MP_args
    (hwPos hWin) (hwFour hWin)
  A_dflt := fun hcap8 =>
    prefixLiftAnsPred_dflt (ptWidth_eq_and_le hPtW).2.1 (by omega) (by omega) MP_args (hwPos hWin)
  A_stage1 := fun hcap9 =>
    prefixLiftAnsPred_stageOneModelImpl (ptWidth_eq_and_le hPtW).2.2 MP_args hP hSpqr (hwPos hWin)
      le_rfl (by omega)
  A_of_shortAnsAt_lt33 := fun _ _ hbSess g x y hShort hlt33 => by
    have hw33 : 33 ≤ w := by have := hWin.1; omega
    refine prefixLiftAnsPred_of_shortAnsAt MP_args (hwPos hWin) le_rfl hbSess g x y hShort ?_
    rcases g with (⟨_, _⟩ | (s | (_ | _ | _ | _ | _))) | _
    all_goals first | trivial | exact rrFitsW_of_lt_33 hw33 _ hlt33

end Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
