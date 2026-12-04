/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`KEOK`, `KCOK` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr
-- proof-setup: allow-public-import (`ArmShpIn` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShp
-- proof-setup: allow-public-import (`GsTransWF` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGsTransWFDef

/-!
# Per-arm `KCOK` statements of the halted DR step (`HaltedKindStepKCOK`, #66 GENERIC-KOK)

Untrusted, statements only (proofs live in the arm files and the glue). The `KindOK` of the
lowered DR step `stepC` is reduced to five **arm `KCOK` statements**, one per DR arm, in the
generic-context style of `HaltedKindStepShp` (`Γ`, `P`, `gsE`, `shE`, `argE` arbitrary):

* **word fit** `Fits w (q [+ qep] + k + 2 ^ 33)` (loop bounds `q` / `qep`, list lengths `≤ k`,
  nat slots `≤ k + 2 ^ 32`);
* **pre**: a `KEOK` of the input tuple `.pair gsE (.pair shE argE)` with post `ArmShpIn k` on
  `(gs, sh)` and bound `Bin`;
* **post** `True` (fits + cost only; the glue upgrades it to `ArmShpPost k` from P4a's
  `*ArmShp` KSuppNF facts via `KindOK.post_of_KSuppNF`);
* **bound** `Bin + B_arm ℓ q [qep]`, with `B_arm` a closed bound function supplied by the arm
  owner.

**Ciphertext length guard (Dl / Ij only).** The deliver and inject arms run
gated pure ops (`ratchetKeyAdmissibleE`, `signalMsgParse`, …) on the raw ciphertext
`c = x.2.2.2 : B 32` of `argE`, which the `ArmShpIn` pre does not constrain. Their pre therefore
additionally carries `(aEnc ℓ Pt (.bytes 32) c).length ≤ Wc` (definitionally
`HaltedKindDrRecvSem.bLen ℓ Pt c ≤ Wc`) for a new `∀`-bound `Wc`, with the word-fit premise
`Fits w (16 * w * (Wc + 4 * ℓ + 2 ^ 23))` (gate input `16 * w` bits per block, covering both
gate operands: the argument ciphertext `≤ Wc` and the static `gsShpK` record ciphertext
(`≥ 2ℓ + 2^21` blocks at `L := 2ℓ + 2^22`;
the gate `opIo` counts both operands at the max block count, `≈ 4ℓ + 2^22`)) and bound `B_arm … Wc`. The glue instantiates `Wc := nIO` (`c`
is a subterm of the step input `Cd.qenc t`, `|encode t| ≤ nIO`); the fit premise follows from
`fitsWc_of_ramWidthOK` below with the headline `hWin`, `hW`, `two048_le_headlineT` and `ℓ < 10 ^ 6`. Both also carry `GsTransWF ℓ gs` (transcript ciphertexts `≤ 2ℓ + 130000`, see below; glue-discharged). `Tr` / `Ch` / `Cr` are unchanged.

Owners: `TrArmKCOK` / `ChArmKCOK` and the glue (P3); `DlArmKCOK` / `IjArmKCOK` / `CrArmKCOK` (P4b).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepKCOK

open _root_.MainSecurity (BitCodec Fits RAMWordWindow RAMWidthOK)
open _root_.SignalPqxdh (Setup)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (Env Expr Ty atomicSig B e2eKeyIndTargetIface)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KEOK KCOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShp (ArmShpIn)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGsTransWFDef (GsTransWF)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl (sessHTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps (gsAtomicTy haltedDrDlArmC
  haltedDrIjArmC haltedDrCrArmC)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps (haltedDrTrArmC haltedDrChArmC)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch (trArgAtomicTy chArgAtomicTy)

/-! `GsTransWF` (Dl / Ij pre conjunct) is defined once in
`HaltedKindGsTransWFDef` (shared with the preservation module).
It is used to charge `bytesEq` in `e2eInTransitE` dynamically:
`blobEqExtra ≤ 35 + 13 * ((9 * R + 1) / w)` with `R = 2 * ℓ + 130000`. -/

/-- **Regime A witness** (`w = 64`): the per-entry dynamic `bytesEq` charge under `GsTransWF` fits
the per-iteration `51000 * 82` budget for every `ℓ < 10 ^ 6`. -/
theorem gsTransWF_cost_regimeA (ℓ : ℕ) (hℓ : ℓ < 10 ^ 6) :
    35 + 13 * ((9 * (2 * ℓ + 130000) + 1) / 64) ≤ 51000 * 82 := by
  omega

/-- **Regime B witness** (`w = 192`). -/
theorem gsTransWF_cost_regimeB (ℓ : ℕ) (hℓ : ℓ < 10 ^ 6) :
    35 + 13 * ((9 * (2 * ℓ + 130000) + 1) / 192) ≤ 51000 * 82 := by
  omega

/-- The charge is antitone in `w`: the `w = 64` witness covers every `64 ≤ w`. -/
theorem gsTransWF_cost_of_le (ℓ w : ℕ) (hℓ : ℓ < 10 ^ 6) (hw : 64 ≤ w) :
    35 + 13 * ((9 * (2 * ℓ + 130000) + 1) / w) ≤ 51000 * 82 :=
  (Nat.add_le_add_left (Nat.mul_le_mul_left 13 (Nat.div_le_div_left hw (by decide))) 35).trans
    (gsTransWF_cost_regimeA ℓ hℓ)

section Stmts

variable (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt) (w : ℕ)
  (hWin : RAMWordWindow w) (cap : ℕ) (qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin)))
  (Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop)

set_option hygiene false in
/-- Local abbreviation for the E2E op set. -/
local notation "KO" => _root_.ReductionDsl.atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

/-- **Transmit arm** `KCOK` (`trArmC` of the step ops is `haltedDrTrArmC … q (2 + 1) qep`). -/
@[expose] def TrArmKCOK (BTr : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (k q qep : ℕ), cap ≤ 2 ^ 17 → k + 1 ≤ 2 ^ 144 → Fits w (q + qep + k + 2 ^ 34) →
  ∀ (Γ : List (Ty (atomicSig ℓ Pt))) (P : Env Γ → Prop)
    (gsE : Expr KO Γ (gsAtomicTy ℓ Pt)) (shE : Expr KO Γ (sessHTy ℓ Pt))
    (argE : Expr KO Γ (trArgAtomicTy ℓ Pt)) (Bin : ℕ),
    KEOK S ℓ w cap MP hWin qc Q_dom P (.pair gsE (.pair shE argE))
      (fun _ x => ArmShpIn ℓ k x.1 x.2.1) Bin →
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (haltedDrTrArmC (e2eKeyIndTargetIface S ℓ Pt) rfl q (2 + 1) qep gsE shE argE)
      (fun _ _ => True) (Bin + BTr ℓ q qep)

/-- **Challenge arm** `KCOK` (`chArmC` of the step ops is `haltedDrChArmC … q (2 + 1) qep`). -/
@[expose] def ChArmKCOK (BCh : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (k q qep : ℕ), cap ≤ 2 ^ 17 → k + 1 ≤ 2 ^ 144 → Fits w (q + qep + k + 2 ^ 34) →
  ∀ (Γ : List (Ty (atomicSig ℓ Pt))) (P : Env Γ → Prop)
    (gsE : Expr KO Γ (gsAtomicTy ℓ Pt)) (shE : Expr KO Γ (sessHTy ℓ Pt))
    (argE : Expr KO Γ (chArgAtomicTy ℓ Pt)) (Bin : ℕ),
    KEOK S ℓ w cap MP hWin qc Q_dom P (.pair gsE (.pair shE argE))
      (fun _ x => ArmShpIn ℓ k x.1 x.2.1) Bin →
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (haltedDrChArmC (e2eKeyIndTargetIface S ℓ Pt) rfl q (2 + 1) qep gsE shE argE)
      (fun _ _ => True) (Bin + BCh ℓ q qep)

/-- **Deliver arm** `KCOK`. -/
@[expose] def DlArmKCOK (BDl : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (k q Wc : ℕ), cap ≤ 2 ^ 17 → k + 1 ≤ 2 ^ 144 → Fits w (q + k + 2 ^ 33) →
  Fits w (16 * w * (Wc + 4 * ℓ + 2 ^ 23)) →
  ∀ (Γ : List (Ty (atomicSig ℓ Pt))) (P : Env Γ → Prop)
    (gsE : Expr KO Γ (gsAtomicTy ℓ Pt)) (shE : Expr KO Γ (sessHTy ℓ Pt))
    (argE : Expr KO Γ (.prod .bool (B 32))) (Bin : ℕ),
    KEOK S ℓ w cap MP hWin qc Q_dom P (.pair gsE (.pair shE argE))
      (fun _ x => ArmShpIn ℓ k x.1 x.2.1 ∧ (aEnc ℓ Pt (.bytes 32) x.2.2.2).length ≤ Wc ∧
        GsTransWF ℓ x.1) Bin →
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (haltedDrDlArmC (e2eKeyIndTargetIface S ℓ Pt) rfl q gsE shE argE)
      (fun _ _ => True) (Bin + BDl ℓ q Wc)

/-- **Inject arm** `KCOK`. -/
@[expose] def IjArmKCOK (BIj : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (k q qep Wc : ℕ), cap ≤ 2 ^ 17 → k + 1 ≤ 2 ^ 144 → Fits w (q + qep + k + 2 ^ 33) →
  Fits w (16 * w * (Wc + 4 * ℓ + 2 ^ 23)) →
  ∀ (Γ : List (Ty (atomicSig ℓ Pt))) (P : Env Γ → Prop)
    (gsE : Expr KO Γ (gsAtomicTy ℓ Pt)) (shE : Expr KO Γ (sessHTy ℓ Pt))
    (argE : Expr KO Γ (.prod .bool (B 32))) (Bin : ℕ),
    KEOK S ℓ w cap MP hWin qc Q_dom P (.pair gsE (.pair shE argE))
      (fun _ x => ArmShpIn ℓ k x.1 x.2.1 ∧ (aEnc ℓ Pt (.bytes 32) x.2.2.2).length ≤ Wc ∧
        GsTransWF ℓ x.1) Bin →
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (haltedDrIjArmC (e2eKeyIndTargetIface S ℓ Pt) rfl q qep gsE shE argE)
      (fun _ _ => True) (Bin + BIj ℓ q qep Wc)

/-- **Corr arm** `KCOK`. -/
@[expose] def CrArmKCOK (BCr : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k q : ℕ), cap ≤ 2 ^ 17 → k + 1 ≤ 2 ^ 144 → Fits w (q + k + 2 ^ 33) →
  ∀ (Γ : List (Ty (atomicSig ℓ Pt))) (P : Env Γ → Prop)
    (gsE : Expr KO Γ (gsAtomicTy ℓ Pt)) (shE : Expr KO Γ (sessHTy ℓ Pt))
    (argE : Expr KO Γ .bool) (Bin : ℕ),
    KEOK S ℓ w cap MP hWin qc Q_dom P (.pair gsE (.pair shE argE))
      (fun _ x => ArmShpIn ℓ k x.1 x.2.1) Bin →
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (haltedDrCrArmC (e2eKeyIndTargetIface S ℓ Pt) rfl q gsE shE argE)
      (fun _ _ => True) (Bin + BCr ℓ q)

end Stmts

/-! ## Witnesses for the Dl / Ij ciphertext premise -/

/-- **Ciphertext word-fit** from the headline width premise: `RAMWordWindow w`, `RAMWidthOK w T nIO`
with `2048 * (nIO + 1) ≤ T` (`two048_le_headlineT` for the frozen headline `T`) and `ℓ < 10 ^ 6` give
`Fits w (16 * w * (nIO + 4 * ℓ + 2 ^ 23))`, i.e. the Dl / Ij premise at `Wc := nIO`. -/
theorem fitsWc_of_ramWidthOK {w T nIO ℓ : ℕ} (hWin : RAMWordWindow w) (hW : RAMWidthOK w T nIO)
    (hT : 2048 * (nIO + 1) ≤ T) (hℓ : ℓ < 10 ^ 6) :
    Fits w (16 * w * (nIO + 4 * ℓ + 2 ^ 23)) := by
  obtain ⟨hw64, hw192⟩ := hWin
  have hlog : Nat.log 2 ((T + nIO + 1) * (w + 1)) < w := Nat.lt_of_succ_le hW
  have hne : (T + nIO + 1) * (w + 1) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have hlt : (T + nIO + 1) * (w + 1) < 2 ^ w :=
    (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) hne).mp hlog
  have hP : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have h1 : 2048 * (nIO + 1) * (w + 1) ≤ (T + nIO + 1) * (w + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have e0 : 16 * w * (nIO + 4 * ℓ + 2 ^ 23) = 16 * (w * nIO) + 16 * w * (4 * ℓ + 2 ^ 23) :=
    by ring
  have e2 : 2048 * (nIO + 1) * (w + 1) = 2048 * (w * nIO) + 2048 * nIO + 2048 * w + 2048 := by
    ring
  have hB : 16 * w * (4 * ℓ + 2 ^ 23) ≤ 16 * 192 * (4 * 10 ^ 6 + 2 ^ 23) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ hw192)
      (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Nat.le_of_lt hℓ)) _)
  have e64 : (2 : ℕ) ^ 64 = 18446744073709551616 := by norm_num
  have e6 : (10 : ℕ) ^ 6 = 1000000 := by norm_num
  have e23 : (2 : ℕ) ^ 23 = 8388608 := by norm_num
  rw [e64] at hP
  rw [e6, e23] at hB
  rw [e23] at e0
  unfold Fits
  rw [e23]
  omega

/-- Regime A instantiation (`w = 64`) of the Dl / Ij ciphertext premise at `Wc := nIO`. -/
theorem fitsWc_regimeA {T nIO ℓ : ℕ} (hW : RAMWidthOK 64 T nIO) (hT : 2048 * (nIO + 1) ≤ T)
    (hℓ : ℓ < 10 ^ 6) : Fits 64 (16 * 64 * (nIO + 4 * ℓ + 2 ^ 23)) :=
  fitsWc_of_ramWidthOK (by unfold RAMWordWindow; omega) hW hT hℓ

/-- Regime B instantiation (`w = 192`, `ℓ = 999999`) of the Dl / Ij ciphertext premise at
`Wc := nIO`. -/
theorem fitsWc_regimeB {T nIO : ℕ} (hW : RAMWidthOK 192 T nIO) (hT : 2048 * (nIO + 1) ≤ T) :
    Fits 192 (16 * 192 * (nIO + 4 * 999999 + 2 ^ 23)) :=
  fitsWc_of_ramWidthOK (by unfold RAMWordWindow; omega) hW hT (by decide)

/-- Regime A numeric sanity (`w = 64`, wire bound `n = 2^20` as `Wc`, `ℓ = 999999`). -/
example : Fits 64 (16 * 64 * (2 ^ 20 + 4 * 999999 + 2 ^ 23)) := by unfold Fits; decide

/-- Regime B numeric sanity (`w = 192`, `n = 2^130` as `Wc`, `ℓ = 999999`). -/
example : Fits 192 (16 * 192 * (2 ^ 130 + 4 * 999999 + 2 ^ 23)) := by unfold Fits; decide

/-! ### Fuel-fit helpers (Dr / Ij per-step budget)

`btot_fit_split`: when the `Wc` term and the `ℓ` / constant slack occupy disjoint pieces of `nIO`
(`Wc + S ≤ nIO`), the per-bit coefficient `cW` and the slack coefficient `a` are each bounded by
`285` separately. Named Regime A / B instances at `Wc := n + 16ℓ + 2^21` below. -/

/-- Split fuel fit against `51000 * cOrig + 285 * (nIO + 1)`. -/
theorem btot_fit_split (BTot nIO ℓ cOrig cW Wc cL K a S : Nat)
    (hS : Wc + S ≤ nIO) (hcW : cW ≤ 285) (ha : a ≤ 285)
    (hC : 8 * (ℓ / 32) + 42 ≤ cOrig)
    (hB : BTot ≤ cW * Wc + cL * ℓ + K)
    (hK : cL * ℓ + K ≤ a * S + 51000 * (8 * (ℓ / 32) + 42)) :
    BTot ≤ 51000 * cOrig + 285 * (nIO + 1) := by
  have h1 : cW * Wc ≤ 285 * Wc := Nat.mul_le_mul_right _ hcW
  have h2 : a * S ≤ 285 * S := Nat.mul_le_mul_right _ ha
  have h3 : 285 * (Wc + S) ≤ 285 * nIO := Nat.mul_le_mul_left _ hS
  have h4 : 51000 * (8 * (ℓ / 32) + 42) ≤ 51000 * cOrig := Nat.mul_le_mul_left _ hC
  rw [Nat.mul_add] at h3
  omega

/-- Disjointness at `Wc := n + 16ℓ + 2^21`, `S := 2ℓ + 2^28 - 2^21` against the
`sessionIOBound ℓ qep n` shape (unfolded). -/
theorem wcSplit_le_sessionIO (n ℓ L : Nat) :
    (n + 16 * ℓ + 2 ^ 21) + (2 * ℓ + 2 ^ 28 - 2 ^ 21) ≤
      n + (18 * ℓ + 2 ^ 28 + 64 * (L + 1)) + 2 ^ 23 := by omega

/-- Dr slack at P4b's estimate (3 IO ops, a = 120), any ℓ. -/
theorem drSplit_slack (ℓ : Nat) :
    3 * (3400 * ℓ) + 3 * 10500000000 ≤
      120 * (2 * ℓ + 2 ^ 28 - 2 ^ 21) + 51000 * (8 * (ℓ / 32) + 42) := by omega

/-- Regime A (w = 64, n = 2^20, ℓ < 10^6): Dr fit with cW = 200, a = 120. -/
theorem btot_fit_split_regimeA (BTot ℓ L h : Nat) (hℓ : ℓ < 10 ^ 6)
    (hh : 8 * (ℓ / 32) + 42 ≤ h)
    (hB : BTot ≤ 200 * (2 ^ 20 + 16 * ℓ + 2 ^ 21) + 3 * 3400 * ℓ + 3 * 10500000000) :
    BTot ≤ 51000 * h + 285 * ((2 ^ 20 + (18 * ℓ + 2 ^ 28 + 64 * (L + 1)) + 2 ^ 23) + 1) := by
  have _ := hℓ
  exact btot_fit_split BTot _ ℓ h 200 (2 ^ 20 + 16 * ℓ + 2 ^ 21) (3 * 3400) (3 * 10500000000) 120
    (2 * ℓ + 2 ^ 28 - 2 ^ 21) (wcSplit_le_sessionIO _ ℓ L) (by decide) (by decide) hh hB
    (by have := drSplit_slack ℓ; omega)

/-- Regime B (w = 192, n = 2^130, ℓ = 999999): Dr fit with cW = 200, a = 120. -/
theorem btot_fit_split_regimeB (BTot L h : Nat)
    (hh : 8 * (999999 / 32) + 42 ≤ h)
    (hB : BTot ≤ 200 * (2 ^ 130 + 16 * 999999 + 2 ^ 21) + 3 * 3400 * 999999 + 3 * 10500000000) :
    BTot ≤ 51000 * h + 285 * ((2 ^ 130 + (18 * 999999 + 2 ^ 28 + 64 * (L + 1)) + 2 ^ 23) + 1) :=
  btot_fit_split BTot _ 999999 h 200 (2 ^ 130 + 16 * 999999 + 2 ^ 21) (3 * 3400) (3 * 10500000000) 120
    (2 * 999999 + 2 ^ 28 - 2 ^ 21) (wcSplit_le_sessionIO _ 999999 L) (by decide) (by decide) hh hB
    (by have := drSplit_slack 999999; omega)


/-- **Unsplit Dr / Ij fit at `Wc := nIO`** (adversary-injected `c` is bounded only by `nIO`): with
per-op sharp XQ constants (only `spqrBraidRecv` has the `2^20` static cap) the Dr constant is
`≤ 1.1e10`, absorbed by `85 * (18ℓ + 2^28)` slack at `cW = 200`. Valid for every `w` (Regime A
and B alike: no `w` dependence). -/
theorem btot_fit_nIO_cW200 (BTot nIO ℓ h : Nat) (hnIO : 18 * ℓ + 2 ^ 28 ≤ nIO)
    (hh : 8 * (ℓ / 32) + 42 ≤ h)
    (hB : BTot ≤ 200 * nIO + 3 * 3400 * ℓ + 11000000000) :
    BTot ≤ 51000 * h + 285 * (nIO + 1) := by
  generalize hP : (2 : Nat) ^ 28 = P at hnIO
  generalize hK : (11000000000 : Nat) = K at hB
  have hKP : K ≤ 85 * P := by
    rw [← hP, ← hK]; exact Nat.le_of_ble_eq_true rfl
  have hq : ℓ < 32 * (ℓ / 32) + 32 := by
    have := Nat.lt_div_mul_add (a := ℓ) (b := 32) (by decide)
    rw [Nat.mul_comm] at this; exact this
  generalize ℓ / 32 = q at hq hh
  omega

/-- Regime A instance (`w = 64`, `n = 2^20`, `nIO = sessionIOBound` unfolded). -/
theorem btot_fit_nIO_cW200_regimeA (BTot ℓ L h : Nat) (hh : 8 * (ℓ / 32) + 42 ≤ h)
    (hB : BTot ≤ 200 * (2 ^ 20 + (18 * ℓ + 2 ^ 28 + 64 * (L + 1)) + 2 ^ 23) + 3 * 3400 * ℓ +
      11000000000) :
    BTot ≤ 51000 * h + 285 * ((2 ^ 20 + (18 * ℓ + 2 ^ 28 + 64 * (L + 1)) + 2 ^ 23) + 1) :=
  btot_fit_nIO_cW200 BTot _ ℓ h
    (Nat.le_add_right_of_le (Nat.le_add_left_of_le (Nat.le_add_right _ _))) hh hB

/-- Regime B instance (`w = 192`, `n = 2^130`, `ℓ = 999999`). -/
theorem btot_fit_nIO_cW200_regimeB (BTot L h : Nat) (hh : 8 * (999999 / 32) + 42 ≤ h)
    (hB : BTot ≤ 200 * (2 ^ 130 + (18 * 999999 + 2 ^ 28 + 64 * (L + 1)) + 2 ^ 23) +
      3 * 3400 * 999999 + 11000000000) :
    BTot ≤ 51000 * h + 285 * ((2 ^ 130 + (18 * 999999 + 2 ^ 28 + 64 * (L + 1)) + 2 ^ 23) + 1) :=
  btot_fit_nIO_cW200 BTot _ 999999 h
    (Nat.le_add_right_of_le (Nat.le_add_left_of_le (Nat.le_add_right _ _))) hh hB

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepKCOK
