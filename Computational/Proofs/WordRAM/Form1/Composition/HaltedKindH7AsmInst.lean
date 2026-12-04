/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`HaltedStepCertG`, `asmB` and the fuel props in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmAsm
-- proof-setup: allow-public-import (`trackK` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmTrack
-- proof-setup: allow-public-import (`dlArmB` in exported `dlArmBudget17`)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDlArmFullKCOK
-- proof-setup: allow-public-import (`dlPostB`, `dlBraidW` in exported `dlArmBudget17`)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDlPostTrKEOK
-- proof-setup: allow-public-import (`drReceiveBudget17`, `BqBraid17` in exported `dlArmBudget17`)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrReceiveKCOK
-- proof-setup: allow-public-import (`recvTailBudget`, `ijArmBudget17`, `crArmBudget17` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindRecvTailKCOK
-- proof-setup: allow-public-import (`prepB` in the exported `haltedStepCertG_xq17` budget)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGluePrepKEOK
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmGlueA
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmGlueFin
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDlArmCloseKCOK
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSpqrNegInitQryWitness
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSpqrRecvGlueMain
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindRecvTailCtPre

/-!
# Partial instantiation of the halted DR step certificate (`HaltedKindH7AsmInst`, #67 H7)

Untrusted, proofs only. `haltedStepCertG_xq17` instantiates `haltedStepCertG_of_parts` at
`compKindQueryCode17` (`Q_dom := True`) with the landed Bglue, SPQR, and receive-tail pieces:

* `hTop` := `topFuel` (P7, `HaltedKindH7AsmGlueA`) at `0`;
* `hInl` := `inlFuel` (P7, `HaltedKindH7AsmGlueA`) at `0`;
* `hTrk` := `trackFuel` (P7, `HaltedKindH7AsmTrack`) at `2 * negInitBudget17 + trackK`, with `hNeg`
  discharged by `spqrQryOK_negInit_xq17_sharp` (HLAY, `HaltedKindSpqrNegInitQryWitness`);
* `hFin` := `finFuel` (SC7p, `HaltedKindH7AsmGlueFin`) at `0`;
* `hSpqr` := `spqrRecvKCOK` (H-C, `HaltedKindSpqrRecvGlueMain`);
* `hDl` := `dlArmKCOK_xq17` (`dlArmKCOK_close` + `drReceiveKCOK_xq17` + `spqrQryOK_braidRecv_xq17`);
* `hRtA` := `recvTailKCOK_xq17` (`recvTailKCOK_xq17_of_dl` with `dlArmKCOK_xq17` and `spqrRecvKCOK`)
  at `recvTailBudget (dlArmBudget17 w ℓ) ijArmBudget17 crArmBudget17`.

Remaining premises: `hPrep` (Bglue, pending), `hTrA` / `hChA` (arms), and the P6 / numeric side
conditions.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmInst

open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.SignalPqxdh (QueryBudget Setup SetupFits32)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open CryptoVerification.E2E.Abstract (ModelPrimBundle sessionIOBound)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 ( hwPos )
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (hwFour)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (compKindQueryCode17)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachInst (kindQTot)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (mpArgsOfBundle)
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (drvTy sessHTy)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepKCOK (TrArmKCOK ChArmKCOK
  DlArmKCOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmPost (HaltedStepCertG)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Obligations (KindStepShp
  KindStepSem)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmStep (RecvTailKCOK stepQepC)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmGlue (GlueHyps PrepFuel)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGluePrepKEOK (prepB prepFuel)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindRecvTailCtPre (recvTailCtPre_holds)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmAsm (GsAllWF RecvTailCtPre
  asmB haltedStepCertG_of_parts)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmGlueA (topFuel inlFuel)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmTrack (trackFuel trackK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmGlueFin (finFuel)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDlArmFullKCOK (dlArmB dlArmB_eq
  dlCBw_mono)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindInTransitKCOK (dlCBw)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDlPostTrKEOK (dlBraidW dlPostB)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDlArmCloseKCOK (dlArmKCOK_close
  dlPostB_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrReceiveKCOK (BqBraid17
  drReceiveBudget17 drReceiveKCOK_xq17 spqrQryOK_braidRecv_xq17)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindRecvTailKCOK
  (recvTailKCOK_xq17_of_dl recvTailBudget recvTailBudget17_close_le ijArmBudget17 crArmBudget17)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSpqrNegInitQryWitness
  (spqrQryOK_negInit_xq17_sharp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSpqrRecvGlueMain (spqrRecvKCOK)

/-- Closed `.spqrNegotiateInit` query budget (`BqNeg = 600,000,000`) at `compKindQueryCode17`. -/
@[expose] def negInitBudget17 : ℕ := 600000000

/-- Closed Deliver-arm budget function (`BDl`) at `compKindQueryCode17`. -/
@[expose] def dlArmBudget17 (w ℓ : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  dlArmB w (drReceiveBudget17 ℓ) (fun q => dlPostB ℓ q (BqBraid17 ℓ (dlBraidW ℓ)))

/-- Closed `DlArmKCOK` at `compKindQueryCode17` (`cap ≤ 2 ^ 17`, `ℓ ≤ 999999`). -/
theorem dlArmKCOK_xq17 (S : Setup) (ℓ : ℕ) (Pt : Type)
    [BitCodec Pt] [DecidableEq Pt] [Inhabited Pt] [Zero Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hWin : RAMWordWindow w) (cap : ℕ)
    (hℓ : ℓ ≤ 999999) (hcap : cap ≤ 2 ^ 17)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) :
    DlArmKCOK S ℓ Pt MP w hWin cap
      (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin))
      (fun _ _ => True)
      (dlArmBudget17 w ℓ) := by
  let qc := compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)
  have hSpqr := spqrRecvKCOK S ℓ w cap Pt MP hWin qc (fun _ _ => True)
  exact dlArmKCOK_close hPt (by omega) (drReceiveBudget17 ℓ) (BqBraid17 ℓ (dlBraidW ℓ))
    (drReceiveKCOK_xq17 S ℓ w cap Pt MP hWin hℓ (hcap.trans (by decide)) hPt hSpqr)
    (spqrQryOK_braidRecv_xq17 S ℓ w Pt MP hWin (dlBraidW ℓ))

/-- Closed `RecvTailKCOK` at `compKindQueryCode17` (`cap ≤ 2 ^ 17`, `ℓ ≤ 999999`), with both
`hDl` and `hSpqr` discharged. -/
theorem recvTailKCOK_xq17 (S : Setup) (ℓ : ℕ) (Pt : Type)
    [BitCodec Pt] [DecidableEq Pt] [Inhabited Pt] [Zero Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hWin : RAMWordWindow w) (cap : ℕ)
    (hℓ : ℓ ≤ 999999) (hcap : cap ≤ 2 ^ 17)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) :
    RecvTailKCOK S ℓ Pt MP w hWin cap
      (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin))
      (fun _ _ => True)
      (recvTailBudget (dlArmBudget17 w ℓ) ijArmBudget17 crArmBudget17) := by
  let qc := compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)
  have hSpqr := spqrRecvKCOK S ℓ w cap Pt MP hWin qc (fun _ _ => True)
  exact recvTailKCOK_xq17_of_dl S ℓ Pt MP w hWin cap hℓ hPt
    (dlArmKCOK_xq17 S ℓ Pt MP w hWin cap hℓ hcap hPt) hSpqr

/-- Per-`qInst` Deliver coefficient over the whole RAM word window (`35 ≤ w`, `ℓ ≤ 999999`):
`2·dlCBw w (2ℓ+130000) + 100 ≤ 14240708 ≤ 51000·346`. -/
theorem dlArm_perq_w35 {w ℓ : ℕ} (hw : 35 ≤ w) (hℓ : ℓ ≤ 999999) :
    2 * dlCBw w (2 * ℓ + 130000) + 100 ≤ 14240708 := by
  have h1 := dlCBw_mono w (show 2 * ℓ + 130000 ≤ 2 * 999999 + 130000 by omega)
  have h2 : (9 * (2 * 999999 + 130000) + 1) / w ≤ (9 * (2 * 999999 + 130000) + 1) / 35 :=
    Nat.div_le_div_left hw (by norm_num)
  have h3 : (9 * (2 * 999999 + 130000) + 1) / 35 = 547713 := by norm_num
  unfold dlCBw at h1 ⊢
  omega

/-- Closed Deliver-arm bound over the RAM word window (`35 ≤ w`; abstract `Bdr`/`Bq`). -/
theorem dlArmB_close_le_w35 {w ℓ q Wc Bq : ℕ} (Bdr : ℕ → ℕ) (hw : 35 ≤ w) (hℓ : ℓ ≤ 999999)
    (hBdr : Bdr Wc ≤ 201 * Wc + 146433155060) (hBq : Bq ≤ 14974213015) :
    dlArmB w Bdr (fun q => dlPostB ℓ q Bq) ℓ q Wc ≤ 51000 * (346 * q + 4275000) + 201 * Wc := by
  rw [dlArmB_eq]
  have h2 : q * (2 * dlCBw w (2 * ℓ + 130000) + 100) ≤ q * 14240708 :=
    Nat.mul_le_mul_left q (dlArm_perq_w35 hw hℓ)
  have h3 := dlPostB_le (q := q) (Bq := Bq) hℓ
  omega

/-- Closed arithmetic bound for `dlArmBudget17` (`35 ≤ w`, `ℓ ≤ 999999`). -/
theorem dlArmBudget17_close_le {w ℓ q Wc : ℕ} (hw : 35 ≤ w) (hℓ : ℓ ≤ 999999) :
    dlArmBudget17 w ℓ ℓ q Wc ≤ 51000 * (346 * q + 4275000) + 201 * Wc := by
  refine dlArmB_close_le_w35 (drReceiveBudget17 ℓ) hw hℓ ?_ ?_
  · unfold drReceiveBudget17; omega
  · unfold BqBraid17 dlBraidW; omega

/-- Closed arithmetic bound for `recvTailBudget` at `dlArmBudget17` (`35 ≤ w`, `ℓ ≤ 999999`). -/
theorem recvTailBudget_xq17_close_le {w ℓ q qep Wc : ℕ} (hw : 35 ≤ w) (hℓ : ℓ ≤ 999999) :
    recvTailBudget (dlArmBudget17 w ℓ) ijArmBudget17 crArmBudget17 ℓ q qep Wc ≤
      51000 * (346 * q + 4275000) + 255 * Wc :=
  recvTailBudget17_close_le hℓ (dlArmBudget17_close_le hw hℓ)

section Cert

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [BitCodec Pt] [Inhabited Pt]
  (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
  (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
  (G : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote → Prop)

/-- **DR step certificate at `compKindQueryCode17`, with Top / Inl / Track (`hNeg`) / Fin /
RecvTail (`hDl` + `hSpqr`) / tag-filter count (`hCt`, `recvTailCtPre_holds`) / Prep (`prepFuel`, at `prepB`) discharged.** -/
theorem haltedStepCertG_xq17 {BTr BCh : ℕ → ℕ → ℕ → ℕ}
    (hℓ : ℓ ≤ 999999) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hShp : KindStepShp S ℓ MP qep w n hWin b qStart qs)
    (hSem : KindStepSem S ℓ MP qep w n hWin b qStart qs)
    (hS : SetupFits32 S)
    (hTrA : TrArmKCOK S ℓ Pt (mpArgsOfBundle MP) w hWin (2 ^ 17)
      (compKindQueryCode17 S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin) (hwFour hWin))
      (fun _ _ => True) BTr)
    (hChA : ChArmKCOK S ℓ Pt (mpArgsOfBundle MP) w hWin (2 ^ 17)
      (compKindQueryCode17 S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin) (hwFour hWin))
      (fun _ _ => True) BCh)
    (hH : GlueHyps (Pt := Pt) ℓ qep w n b qStart qs)
    (hGs : ∀ s, G s → GsAllWF S ℓ s)
    (hk : kindQTot b qStart qs ≤ 2 ^ 144)
    (hFq : ∀ k ≤ kindQTot b qStart qs, Fits w (Finset.sup (Finset.range qStart) qs +
      stepQepC (Finset.sup (Finset.range qStart) qs) qep + k + 2 ^ 34))
    (hFw : Fits w (16 * w * (sessionIOBound ℓ qep n + 4 * ℓ + 2 ^ 23))) :
    HaltedStepCertG S ℓ w (2 ^ 17) Pt (mpArgsOfBundle MP) hWin
      (compKindQueryCode17 S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin) (hwFour hWin))
      (fun _ _ => True) b
      (sessionIOBound ℓ qep n) qStart (Finset.sup (Finset.range qStart) qs) qep
      (kindQTot b qStart qs) G
      (asmB 0 (prepB b (sessionIOBound ℓ qep n)) 0 (2 * negInitBudget17 + trackK) 0
        (BTr ℓ (Finset.sup (Finset.range qStart) qs)
          (stepQepC (Finset.sup (Finset.range qStart) qs) qep))
        (BCh ℓ (Finset.sup (Finset.range qStart) qs)
          (stepQepC (Finset.sup (Finset.range qStart) qs) qep))
        (recvTailBudget (dlArmBudget17 w ℓ) ijArmBudget17 crArmBudget17 ℓ
          (Finset.sup (Finset.range qStart) qs)
          (stepQepC (Finset.sup (Finset.range qStart) qs) qep) (sessionIOBound ℓ qep n))) :=
  haltedStepCertG_of_parts S ℓ MP qep w n hWin b qStart qs
    (compKindQueryCode17 S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin) (hwFour hWin))
    (fun _ _ => True) G hShp hSem
    (topFuel S ℓ MP qep w n hWin b qStart qs _ _ G)
    (prepFuel S ℓ MP qep w n hWin b qStart qs _ _ G hS)
    (inlFuel S ℓ MP qep w n hWin b qStart qs _ _ G)
    (trackFuel S ℓ MP qep w n hWin b qStart qs _ _ G negInitBudget17
      (spqrQryOK_negInit_xq17_sharp S ℓ w Pt (mpArgsOfBundle MP) hWin))
    (finFuel S ℓ MP qep w n hWin b qStart qs _ _ G)
    hTrA hChA
    (recvTailKCOK_xq17 S ℓ Pt (mpArgsOfBundle MP) w hWin (2 ^ 17) hℓ le_rfl hPt)
    hH hGs (recvTailCtPre_holds S ℓ MP qep w n b qStart qs G) hk hFq hFw

end Cert

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmInst
