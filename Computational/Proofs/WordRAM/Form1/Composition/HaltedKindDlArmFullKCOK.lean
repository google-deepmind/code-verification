/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`DlArmKCOK`, `DrReceiveKCOK`, `KEOK` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDlPostKEOK
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKiQueryOkKEOKRo

/-!
# Deliver arm `KCOK`, assembly (`HaltedKindDlArmFullKCOK`, #66 GENERIC-KOK H3b)

Untrusted, proofs only. `DlArmKCOK` from the three pieces of `haltedDrDlArmC`:
`findRev_min_keok` (pulled back from its one-slot frame), `runLiftedDlCore_kcok`, and the
post-tracker leaf `kemOnDeliverPostAtomicE`, taken as the proof-side premise `DlPostOK`
(discharged by `kemOnDeliverPost_keok` under the H3 braid query premise).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDlArmFullKCOK

open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.SignalPqxdh (Setup)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (Env Expr Ty Var atomicSig atomicE2EOps B)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW ValFitsW)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KEOK KCOK KEOK.pair
  kindSessHShp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (KCOK.ret KCOK.bind
  KCOK.conseq KEOK.renExpr)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKiQueryOkKEOKRo (KEOK.struct)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShp (ArmShpIn)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepKCOK (DlArmKCOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvKCOK (DrReceiveKCOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGsTransWFDef (GsTransWF)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (renExpr)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps (gsAtomicTy haltedDrDlArmC)
open Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl (sessHTy kemTrackT kemOnDeliverPostAtomicE)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindInTransitKCOK (dlCBw dlGateOK_of_fits)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDlArmKCOK (runLiftedDlCore_kcok)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDlPostKEOK (dlTripT FrPre
  findRev_min_keok)

set_option hygiene false in
/-- Local abbreviation for the E2E op set. -/
local notation "KO" => _root_.ReductionDsl.atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

section Stmts

variable (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt) (w : ℕ)
  (hWin : RAMWordWindow w) (cap : ℕ) (qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin)))
  (Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop)

/-- **Post-tracker leaf** of the deliver arm (proof-side premise): in any frame, from a `KEOK` of
the let-tuple `(qB, (jOpt, (rrOpt, tr)))` whose tracker has the `kindSessHShp k` tracker shape,
`kemOnDeliverPostAtomicE q` has `KEOK` within `Bin + Bpost q`. -/
@[expose] def DlPostOK (Bpost : ℕ → ℕ) : Prop :=
  ∀ (k q : ℕ), cap ≤ 2 ^ 17 → k + 1 ≤ 2 ^ 144 → Fits w (q + k + 2 ^ 33) →
  ∀ (Γ : List (Ty (atomicSig ℓ Pt))) (P : Env Γ → Prop)
    (qBE : Expr KO Γ .bool) (jOptE : Expr KO Γ (.opt .nat))
    (rrOptE : Expr KO Γ (.opt (_root_.ReductionDsl.recvResultT (ℓ := ℓ) (Pt := Pt))))
    (trE : Expr KO Γ (kemTrackT ℓ Pt)) (Bin : ℕ),
    KEOK S ℓ w cap MP hWin qc Q_dom P (.pair qBE (.pair jOptE (.pair rrOptE trE)))
      (fun _ x => Sat (aEnc ℓ Pt) (kemTrackT ℓ Pt) (kindSessHShp ℓ k).1 x.2.2.2) Bin →
    KEOK S ℓ w cap MP hWin qc Q_dom P
      (kemOnDeliverPostAtomicE (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
        (encT := MP.sp.encT) q qBE jOptE rrOptE trE)
      (fun _ _ => True) (Bin + Bpost q)

end Stmts

/-- Deliver-arm bound: `findRev` + lifted core + post-tracker leaf. -/
@[expose] def dlArmB (w : ℕ) (Bdr Bpost : ℕ → ℕ) (ℓ q Wc : ℕ) : ℕ :=
  q * (dlCBw w (2 * ℓ + 130000) + 100) + (q * dlCBw w (2 * ℓ + 130000) + Bdr Wc + 6) + Bpost q

section Assembly

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hWin : RAMWordWindow w} {cap : ℕ}
  {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] in
private theorem envFitsW_get' {S₀ : _root_.ReductionDsl.Sig} {w₀ : ℕ}
    {enc : (b : S₀.Base) → S₀.den b → List Bool} :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (ρ : Env Γ),
      EnvFitsW w₀ enc ρ → ∀ v : Var Γ t, ValFitsW w₀ enc t (ρ.get v)
  | _ :: _, _, .cons _ _, h, .zero => h.1
  | _ :: _, _, .cons _ ρ, h, .succ v => envFitsW_get' ρ h.2 v

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] in
/-- Head renaming `[t] → t :: Γ`. -/
private def ren1 {t : Ty (atomicSig ℓ Pt)} {Γ : List (Ty (atomicSig ℓ Pt))} :
    ∀ {u}, Var [t] u → Var (t :: Γ) u
  | _, .zero => .zero
  | _, .succ v => nomatch v

/-- **Deliver arm `KCOK`** from `DrReceiveKCOK Bdr` and the post-tracker leaf `DlPostOK Bpost`. -/
theorem dlArmKCOK_of (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (Bdr Bpost : ℕ → ℕ)
    (hDr : DrReceiveKCOK S ℓ w cap Pt MP hWin qc Q_dom Bdr)
    (hPost : DlPostOK S ℓ Pt MP w hWin cap qc Q_dom Bpost) :
    DlArmKCOK S ℓ Pt MP w hWin cap qc Q_dom (dlArmB w Bdr Bpost) := by
  intro k q Wc hcap hk hFq hF Γ P gsE shE argE Bin hin
  have hFc : Fits w (16 * w * (Wc + 64)) := by
    unfold Fits at hF ⊢
    refine Nat.lt_of_le_of_lt ?_ hF
    apply Nat.mul_le_mul_left
    omega
  unfold haltedDrDlArmC
  refine KCOK.conseq (KCOK.bind (KCOK.ret hin) ?_) (fun _ h _ => h) (fun _ _ _ _ h => h)
    (B := Bin + (q * (dlCBw w (2 * ℓ + 130000) + 100) +
      ((0 + (q * dlCBw w (2 * ℓ + 130000) + Bdr Wc + 6)) +
        (0 + (0 + ((0 + Bpost q) + 0))))))
    (by unfold dlArmB; omega)
  -- findRev, pulled back from the one-slot frame.
  have hfr := findRev_min_keok (S := S) (MP := MP) (hWin := hWin) (cap := cap) (qc := qc)
    (Q_dom := Q_dom) k q Wc hPt hFq hF
  refine KCOK.bind (Qa := fun _ _ => True) (KCOK.ret ?_) ?_
  · have hren := KEOK.renExpr (Γ := [dlTripT ℓ Pt]) (Δ := dlTripT ℓ Pt :: Γ)
      (fun v => ren1 v) hfr
      (P' := fun ρ' => P (envTl ρ') ∧
        (ArmShpIn ℓ k (envHd ρ').1 (envHd ρ').2.1 ∧
          (aEnc ℓ Pt (.bytes 32) (envHd ρ').2.2.2).length ≤ Wc ∧ GsTransWF ℓ (envHd ρ').1))
      (Q' := fun _ _ => True) (fun ρ' hp' hρ' => by
        match ρ', hp', hρ' with
        | .cons x ρ0, ⟨_, ⟨⟨hgs, _⟩, ⟨hsh, hwf⟩⟩, hc, _⟩, hρ' =>
          refine ⟨.cons x .nil, ?_, ?_, ?_, fun _ _ => trivial⟩
          · exact ⟨hgs, hsh, hwf, hc⟩
          · exact ⟨hρ'.1, trivial⟩
          · intro u v
            cases v with
            | zero => rfl
            | succ v => exact nomatch v)
    exact hren
  -- Lifted core.
  refine KCOK.bind (Qa := fun _ _ => True)
    (runLiftedDlCore_kcok k q Wc (2 * ℓ + 2 ^ 22) (2 * ℓ + 130000) Bdr hPt hFq hk hFc
      (dlGateOK_of_fits w Wc hF) hDr (B0 := 0)
      (KEOK.struct _ rfl fun ρ h => ?_)) ?_
  · match ρ, h with
    | .cons _ (.cons _ _), ⟨⟨_, ⟨⟨hgs, hwfw⟩, _⟩, hc, hT⟩, _⟩ =>
      exact ⟨hgs, hwfw, hc, hT⟩
  -- Final tuple with the post-tracker leaf.
  refine KCOK.conseq (KCOK.ret (KEOK.pair (KEOK.struct (Q := fun _ _ => True) _ rfl
      fun _ _ => trivial)
    (KEOK.pair (KEOK.struct (Q := fun _ _ => True) _ rfl fun _ _ => trivial)
      (KEOK.pair (hPost k q hcap hk hFq _ _ _ _ _ _ 0 (KEOK.struct _ rfl fun ρ h => ?_))
        (KEOK.struct (Q := fun _ _ => True) _ rfl fun _ _ => trivial)))))
    (fun _ h _ => h) (fun _ _ _ _ _ => trivial) (Nat.le_refl _)
  match ρ, h with
  | .cons _ (.cons _ (.cons _ _)), ⟨⟨⟨_, ⟨_, ⟨hsh, _⟩⟩, _, _⟩, _⟩, _⟩ =>
    exact hsh.1

end Assembly

/-! ### Per-`q` (`qInst`) coefficient witnesses for `dlArmB`
`dlArmB w Bdr Bpost ℓ q Wc = q * (2 * dlCBw w R + 100) + Bdr Wc + 6 + Bpost q` at `R = 2ℓ+130000`.
Budget per `qInst` is `51000 * 346 = 17646000` (P7's `cDl = 346`). -/

theorem dlArmB_eq (w : ℕ) (Bdr Bpost : ℕ → ℕ) (ℓ q Wc : ℕ) :
    dlArmB w Bdr Bpost ℓ q Wc =
      q * (2 * dlCBw w (2 * ℓ + 130000) + 100) + (Bdr Wc + 6) + Bpost q := by
  unfold dlArmB; ring

theorem dlCBw_mono (w : ℕ) {R R' : ℕ} (h : R ≤ R') : dlCBw w R ≤ dlCBw w R' := by
  unfold dlCBw
  have : (9 * R + 1) / w ≤ (9 * R' + 1) / w := Nat.div_le_div_right (by omega)
  omega

/-- **Regime A** per-`qInst` coefficient: `64 ≤ w`, `ℓ ≤ 2^20` ⇒ `≤ 8143188 = 159.67·51000`. -/
theorem dlArm_perq_regimeA {w ℓ : ℕ} (hw : 64 ≤ w) (hℓ : ℓ ≤ 2 ^ 20) :
    2 * dlCBw w (2 * ℓ + 130000) + 100 ≤ 8143188 := by
  have h1 := dlCBw_mono w (show 2 * ℓ + 130000 ≤ 2 * 2 ^ 20 + 130000 by omega)
  have h2 : dlCBw w (2 * 2 ^ 20 + 130000) ≤ dlCBw 64 (2 * 2 ^ 20 + 130000) := by
    unfold dlCBw
    have : (9 * (2 * 2 ^ 20 + 130000) + 1) / w ≤ (9 * (2 * 2 ^ 20 + 130000) + 1) / 64 :=
      Nat.div_le_div_left hw (by decide)
    omega
  have h3 : dlCBw 64 (2 * 2 ^ 20 + 130000) = 4071544 := by decide
  omega

/-- **Regime B** per-`qInst` coefficient: `w = 192`, `ℓ ≤ 999999` ⇒ `≤ 2596088 = 50.9·51000`. -/
theorem dlArm_perq_regimeB {ℓ : ℕ} (hℓ : ℓ ≤ 999999) :
    2 * dlCBw 192 (2 * ℓ + 130000) + 100 ≤ 2596088 := by
  have h1 := dlCBw_mono 192 (show 2 * ℓ + 130000 ≤ 2 * 999999 + 130000 by omega)
  have h3 : dlCBw 192 (2 * 999999 + 130000) = 1297994 := by decide
  omega

/-- Remaining per-`qInst` headroom for `Bpost`'s `q`-coefficient under `cDl = 346`, Regime A. -/
theorem dlArm_perq_budget {w ℓ cP : ℕ} (hw : 64 ≤ w) (hℓ : ℓ ≤ 2 ^ 20) (hP : cP ≤ 9000000) :
    2 * dlCBw w (2 * ℓ + 130000) + 100 + cP ≤ 51000 * 346 := by
  have := dlArm_perq_regimeA hw hℓ
  omega

/-- **Regime A** per-`qInst` coefficient at the shared `ℓ ≤ 999999` bound (composes with the
`DrReceiveKCOK`/`BqBraid17` witnesses): `64 ≤ w` ⇒ `≤ 7787950 = 152.7·51000`. -/
theorem dlArm_perq_regimeA_l6 {w ℓ : ℕ} (hw : 64 ≤ w) (hℓ : ℓ ≤ 999999) :
    2 * dlCBw w (2 * ℓ + 130000) + 100 ≤ 7787950 := by
  have h1 := dlCBw_mono w (show 2 * ℓ + 130000 ≤ 2 * 999999 + 130000 by omega)
  have h2 : dlCBw w (2 * 999999 + 130000) ≤ dlCBw 64 (2 * 999999 + 130000) := by
    unfold dlCBw
    have : (9 * (2 * 999999 + 130000) + 1) / w ≤ (9 * (2 * 999999 + 130000) + 1) / 64 :=
      Nat.div_le_div_left hw (by decide)
    omega
  have h3 : dlCBw 64 (2 * 999999 + 130000) = 3893925 := by decide
  omega

/-- Per-`qInst` budget under `cDl = 346` at `ℓ ≤ 999999`, any `64 ≤ w`, `Bpost_q ≤ 9·10^6`. -/
theorem dlArm_perq_budget_l6 {w ℓ cP : ℕ} (hw : 64 ≤ w) (hℓ : ℓ ≤ 999999) (hP : cP ≤ 9000000) :
    2 * dlCBw w (2 * ℓ + 130000) + 100 + cP ≤ 51000 * 346 := by
  have := dlArm_perq_regimeA_l6 hw hℓ
  omega

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDlArmFullKCOK
