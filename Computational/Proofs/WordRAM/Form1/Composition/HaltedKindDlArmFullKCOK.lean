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

Untrusted, proofs only.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDlArmFullKCOK

open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.SignalPqxdh (Setup)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (Env Expr Ty Var atomicSig)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat)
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
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps (haltedDrDlArmC)
open Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl (kemTrackT kemOnDeliverPostAtomicE)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindInTransitKCOK (dlCBw
  dlGateOK_of_fits)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDlArmKCOK (runLiftedDlCore_kcok)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDlPostKEOK (dlTripT findRev_min_keok)

set_option hygiene false in
local notation "KO" => _root_.ReductionDsl.atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

section Stmts

variable (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt) (w : ℕ)
  (hWin : RAMWordWindow w) (cap : ℕ) (qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin)))
  (Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop)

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

@[expose] def dlArmB (w : ℕ) (Bdr Bpost : ℕ → ℕ) (ℓ q Wc : ℕ) : ℕ :=
  q * (dlCBw w (2 * ℓ + 130000) + 100) + (q * dlCBw w (2 * ℓ + 130000) + Bdr Wc + 6) + Bpost q

section Assembly

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hWin : RAMWordWindow w} {cap : ℕ}
  {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] in
private def ren1 {t : Ty (atomicSig ℓ Pt)} {Γ : List (Ty (atomicSig ℓ Pt))} :
    ∀ {u}, Var [t] u → Var (t :: Γ) u
  | _, .zero => .zero
  | _, .succ v => nomatch v

theorem dlArmKCOK_of (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (Bdr Bpost : ℕ → ℕ)
    (hDr : DrReceiveKCOK S ℓ w cap Pt MP hWin qc Q_dom Bdr)
    (hPost : DlPostOK S ℓ Pt MP w hWin cap qc Q_dom Bpost) :
    DlArmKCOK S ℓ Pt MP w hWin cap qc Q_dom (dlArmB w Bdr Bpost) := by
  intro k q Wc hcap hk hFq hF Γ P gsE shE argE Bin hin
  have hFc : Fits w (16 * w * (Wc + 64)) := by
    unfold Fits at hF ⊢; exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hF
  unfold haltedDrDlArmC
  refine KCOK.conseq (KCOK.bind (KCOK.ret hin) ?_) (fun _ h _ => h) (fun _ _ _ _ h => h)
    (B := Bin + (q * (dlCBw w (2 * ℓ + 130000) + 100) +
      ((0 + (q * dlCBw w (2 * ℓ + 130000) + Bdr Wc + 6)) +
        (0 + (0 + ((0 + Bpost q) + 0))))))
    (by unfold dlArmB; omega)
  have hfr := findRev_min_keok (S := S) (MP := MP) (hWin := hWin) (cap := cap) (qc := qc)
    (Q_dom := Q_dom) k q Wc hPt hFq hF
  refine KCOK.bind (Qa := fun _ _ => True) (KCOK.ret ?_) ?_
  · refine KEOK.renExpr (Γ := [dlTripT ℓ Pt]) (Δ := dlTripT ℓ Pt :: Γ) (fun v => ren1 v) hfr
      (P' := fun ρ' => P (envTl ρ') ∧
        (ArmShpIn ℓ k (envHd ρ').1 (envHd ρ').2.1 ∧
          (aEnc ℓ Pt (.bytes 32) (envHd ρ').2.2.2).length ≤ Wc ∧ GsTransWF ℓ (envHd ρ').1))
      (Q' := fun _ _ => True) fun ρ' hp' hρ' => ?_
    match ρ', hp', hρ' with
    | .cons x _, ⟨_, ⟨⟨hgs, _⟩, ⟨hsh, hwf⟩⟩, hc, _⟩, hρ' =>
      refine ⟨.cons x .nil, ⟨hgs, hsh, hwf, hc⟩, ⟨hρ'.1, trivial⟩, ?_, fun _ _ => trivial⟩
      intro _ v; cases v with | zero => rfl | succ v => exact nomatch v
  refine KCOK.bind (Qa := fun _ _ => True)
    (runLiftedDlCore_kcok k q Wc (2 * ℓ + 2 ^ 22) (2 * ℓ + 130000) Bdr hPt hFq hk hFc
      (dlGateOK_of_fits w Wc hF) hDr (B0 := 0)
      (KEOK.struct _ rfl fun | .cons _ (.cons _ _), ⟨⟨_, ⟨⟨hgs, hwfw⟩, _⟩, hc, hT⟩, _⟩ => ⟨hgs, hwfw, hc, hT⟩)) ?_
  exact KCOK.conseq (KCOK.ret (KEOK.pair (KEOK.struct (Q := fun _ _ => True) _ rfl fun _ _ => trivial)
    (KEOK.pair (KEOK.struct (Q := fun _ _ => True) _ rfl fun _ _ => trivial)
      (KEOK.pair (hPost k q hcap hk hFq _ _ _ _ _ _ 0 (KEOK.struct _ rfl fun
          | .cons _ (.cons _ (.cons _ _)), ⟨⟨⟨_, ⟨_, ⟨hsh, _⟩⟩, _, _⟩, _⟩, _⟩ => hsh.1))
        (KEOK.struct (Q := fun _ _ => True) _ rfl fun _ _ => trivial)))))
    (fun _ h _ => h) (fun _ _ _ _ _ => trivial) le_rfl

end Assembly

theorem dlArmB_eq (w : ℕ) (Bdr Bpost : ℕ → ℕ) (ℓ q Wc : ℕ) :
    dlArmB w Bdr Bpost ℓ q Wc =
      q * (2 * dlCBw w (2 * ℓ + 130000) + 100) + (Bdr Wc + 6) + Bpost q := by
  unfold dlArmB; ring

theorem dlCBw_mono (w : ℕ) {R R' : ℕ} (h : R ≤ R') : dlCBw w R ≤ dlCBw w R' := by
  unfold dlCBw; have := Nat.div_le_div_right (c := w) (show 9 * R + 1 ≤ 9 * R' + 1 by omega); omega

theorem dlArm_perq_regimeA_l6 {w ℓ : ℕ} (hw : 64 ≤ w) (hℓ : ℓ ≤ 999999) :
    2 * dlCBw w (2 * ℓ + 130000) + 100 ≤ 7787950 := by
  have h1 := dlCBw_mono w (show 2 * ℓ + 130000 ≤ 2 * 999999 + 130000 by omega)
  have h2 : dlCBw w (2 * 999999 + 130000) ≤ dlCBw 64 (2 * 999999 + 130000) := by
    unfold dlCBw
    have := Nat.div_le_div_left (a := 9 * (2 * 999999 + 130000) + 1) hw (by decide); omega
  have h3 : dlCBw 64 (2 * 999999 + 130000) = 3893925 := by decide
  omega

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDlArmFullKCOK
