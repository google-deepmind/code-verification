/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`TopFuel` … `FinFuel`, `StepPre` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmGlue
-- proof-setup: allow-public-import (`RecvTailKCOK`, `RecvTailCtLe`, `stepQepC` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmStep
-- proof-setup: allow-public-import (`SessArmOK`, `armShpIn_of_stepArmPre`, `trackE_shp_step`)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpGlue
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPrepGhostSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishStartCert
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD

/-!
# Assembly of the halted DR step fuel (`HaltedKindH7AsmAsm`, #67 H7 assembly, lane (C))

Untrusted, proofs only.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmAsm

open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.SignalPqxdh (QueryBudget Setup)
open CryptoVerification.E2E.Abstract (ModelPrimBundle sessionIOBound)
open _root_.ReductionDsl (Env Ty atomicSig)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KEOK.pure)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (KEOK.conseq KCOK.conseq
  KCOK.ret KCOK.bind KCOK.caseSum_pure)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishStartCert (KEOK.post_and_ksupp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp (kSupp_of_nf)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachInst (kindQTot)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (mpArgsOfBundle)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (drvTy sessHTy)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGsTransWFDef (GsTransWF)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepKCOK (TrArmKCOK ChArmKCOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk (stOps stepCtx armCtx topE
  prepE tagE StepArmPre stepArmPre_cons)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpGlue (SessArmOK StepShpPre
  stepShpPre_of_reach trackE_shp_step armShpIn_of_stepArmPre)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachSplit (kindReach_iff)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmPost (HaltedStepFuel
  HaltedStepCertG haltedStepCertG_of_fuel)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Obligations (KindStepShp
  KindStepSem)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmStep (stepQepC RecvTailCtLe
  RecvTailKCOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmGlue (StepPre GlueHyps TopFuel
  PrepFuel InlFuel TrackFuel FinFuel)

@[expose] def GsAllWF (S : Setup) (ℓ : ℕ) {Pt : Type}
    (s : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote) : Prop :=
  ∀ d ∈ s.1.2.2.2.1, ∀ gs ∈ d.2.2.2.2.2, GsTransWF ℓ gs

section Gs

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
  {MP : CryptoVerification.E2E.RAM.ModelPrimArgs ℓ Pt}

omit [BitCodec Pt] in
theorem gsTrans_of_stepArmPre {Γ' : List (Ty (atomicSig ℓ Pt))} (b : QueryBudget) (qSt : ℕ)
    (P : Env (stepCtx S ℓ Pt Γ') → Prop) (RT)
    (hP : ∀ ρ, P ρ → GsAllWF S ℓ (envHd (envTl ρ)))
    (ρ4 : Env (armCtx S ℓ Pt Γ'))
    (h : StepArmPre (MP := MP) P RT b qSt ρ4) :
    GsTransWF ℓ (envHd (envTl ρ4)).1 := by
  match ρ4 with
  | .cons sh (.cons act (.cons po (.cons top ρ))) =>
    obtain ⟨hPρ, htop, hpo, hinr, -⟩ := (stepArmPre_cons P RT b qSt sh act po top ρ).1 h
    obtain ⟨hmem, hg⟩ := HaltedKindPrepGhostSem.appLiftPrep_inr_mem (stOps ℓ MP) _ _ _ _ _ act
      (hpo.symm.trans hinr)
    subst htop
    match ρ, hPρ with
    | .cons _ (.cons _ _), hPρ => exact hP _ hPρ _ hmem act.1 hg

end Gs

section P6

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
  (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
  (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
  (qc : QueryCode (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)))
  (Q_dom : ∀ g : (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)).dom g).denote → Prop)
  (G : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote → Prop)

@[expose] def RecvTailCtPre : Prop :=
  ∀ (m : ℕ) (Γ' : List (Ty (atomicSig ℓ Pt))) (ρ4 : Env (armCtx S ℓ Pt Γ')),
    StepArmPre (MP := mpArgsOfBundle MP) (StepPre S ℓ qep w n b qStart qs G m)
      (fun _ _ => True) (onlineClampedBudget b) qStart ρ4 →
    ∀ tail, (tagE (MP := mpArgsOfBundle MP) Γ').eval ρ4 = .inr (.inr tail) →
      RecvTailCtLe ℓ Pt (sessionIOBound ℓ qep n) tail

@[expose] def asmB (Btop Bprep Binl Btrk Bfin BTr BCh BRt : ℕ) : ℕ :=
  Btop + (Bprep + (0 + max Binl (Btrk + ((0 + max BTr (0 + max BCh BRt)) + Bfin))))

omit [DecidableEq Pt] [SampleableType Pt] in
private theorem haltedStepFuel_of_parts {Btop Bprep Binl Btrk Bfin : ℕ} {BTr BCh : ℕ → ℕ → ℕ → ℕ}
    {BRt : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hTop : TopFuel S ℓ MP qep w n hWin b qStart qs qc Q_dom G Btop)
    (hPrep : PrepFuel S ℓ MP qep w n hWin b qStart qs qc Q_dom G Bprep)
    (hInl : InlFuel S ℓ MP qep w n hWin b qStart qs qc Q_dom G Binl)
    (hTrk : TrackFuel S ℓ MP qep w n hWin b qStart qs qc Q_dom G Btrk)
    (hFin : FinFuel S ℓ MP qep w n hWin b qStart qs qc Q_dom G Bfin)
    (hTrA : TrArmKCOK S ℓ Pt (mpArgsOfBundle MP) w hWin (2 ^ 17) qc Q_dom BTr)
    (hChA : ChArmKCOK S ℓ Pt (mpArgsOfBundle MP) w hWin (2 ^ 17) qc Q_dom BCh)
    (hRtA : RecvTailKCOK S ℓ Pt (mpArgsOfBundle MP) w hWin (2 ^ 17) qc Q_dom BRt)
    (hH : GlueHyps (Pt := Pt) ℓ qep w n b qStart qs)
    (hGs : ∀ s, G s → GsAllWF S ℓ s)
    (hCt : RecvTailCtPre S ℓ MP qep w n b qStart qs G)
    (hk : kindQTot b qStart qs ≤ 2 ^ 144)
    (hFq : ∀ k ≤ kindQTot b qStart qs, Fits w (Finset.sup (Finset.range qStart) qs +
      stepQepC (Finset.sup (Finset.range qStart) qs) qep + k + 2 ^ 34))
    (hFw : Fits w (16 * w * (sessionIOBound ℓ qep n + 4 * ℓ + 2 ^ 23))) :
    HaltedStepFuel S ℓ MP qep w n hWin b qStart qs qc Q_dom G
      (asmB Btop Bprep Binl Btrk Bfin
        (BTr ℓ (Finset.sup (Finset.range qStart) qs)
          (stepQepC (Finset.sup (Finset.range qStart) qs) qep))
        (BCh ℓ (Finset.sup (Finset.range qStart) qs)
          (stepQepC (Finset.sup (Finset.range qStart) qs) qep))
        (BRt ℓ (Finset.sup (Finset.range qStart) qs)
          (stepQepC (Finset.sup (Finset.range qStart) qs) qep) (sessionIOBound ℓ qep n))) := by
  intro m Γ'
  have hkle : kindQTot b qStart qs - (m + 1) ≤ kindQTot b qStart qs := Nat.sub_le _ _
  have hk1 : kindQTot b qStart qs - (m + 1) + 1 ≤ 2 ^ 144 := by
    rcases Nat.lt_or_ge m (kindQTot b qStart qs) with h | h
    · exact Nat.le_trans (by omega) hk
    · rw [Nat.sub_eq_zero_of_le (by omega)]; exact Nat.one_le_two_pow
  have hShp : ∀ ρ : Env (stepCtx S ℓ Pt Γ'), StepPre S ℓ qep w n b qStart qs G m ρ →
      StepShpPre S ℓ Pt (kindQTot b qStart qs - (m + 1)) (envHd (envTl ρ)) := fun
    | .cons _ (.cons _ _), ⟨⟨_, hR, _⟩, _⟩ =>
      let hR' := (kindReach_iff _ _ _ _ _ _ _ _).1 hR; stepShpPre_of_reach hR'.1 hR'.2
  have hGsP : ∀ ρ : Env (stepCtx S ℓ Pt Γ'), StepPre S ℓ qep w n b qStart qs G m ρ →
      GsAllWF S ℓ (envHd (envTl ρ)) := fun
    | .cons _ (.cons _ _), ⟨_, hG⟩ => hGs _ hG
  refine KCOK.bind (Qa := fun ρ y => y = (topE (MP := mpArgsOfBundle MP) Γ').eval ρ)
    (KCOK.ret (KEOK.conseq (hTop hH m Γ') (fun _ h _ => h) (fun _ _ _ _ h => h) le_rfl)) ?_
  refine KCOK.bind (Qa := fun ρ y =>
      y = (prepE (MP := mpArgsOfBundle MP) Γ' (onlineClampedBudget b) qStart).eval ρ)
    (KCOK.ret (KEOK.conseq (hPrep hH m Γ') (fun _ h _ => h) (fun _ _ _ _ h => h) le_rfl)) ?_
  refine KCOK.caseSum_pure (by trivial) (Qe := fun ρ y => envHd ρ = y) (Be := 0)
    (KEOK.pure _ (by trivial) (fun _ _ _ => by trivial)
      (fun | .cons _ _, _, _ => rfl) (fun _ _ _ => le_rfl))
    (KCOK.ret (KEOK.conseq (hInl hH m Γ') (fun _ h _ => h) (fun _ _ _ _ h => h) (le_max_left _ _))) ?_
  refine KCOK.conseq (KCOK.bind (Qa := fun _ sh => SessArmOK ℓ (kindQTot b qStart qs - (m + 1)) sh)
    (KCOK.ret (KEOK.conseq (KEOK.post_and_ksupp (hTrk hH m Γ')
      (kSupp_of_nf (trackE_shp_step (MP := mpArgsOfBundle MP) (cap := 2 ^ 17) hWin
        (onlineClampedBudget b) qStart (kindQTot b qStart qs - (m + 1))
        (StepPre S ℓ qep w n b qStart qs G m) hShp)))
      (fun _ h _ => h) (fun _ _ _ _ h => h.2) le_rfl)) ?_)
    (fun _ h _ => h) (fun _ _ _ _ h => h) (le_max_right _ _)
  refine KCOK.conseq (KCOK.bind (Qa := fun _ _ => True) ?_ (KCOK.ret (KEOK.conseq (hFin hH m Γ')
    (fun _ h _ => ⟨h.1.1, trivial⟩) (fun _ _ _ _ _ => trivial) le_rfl)))
    (fun _ h _ => h) (fun _ _ _ _ h => h) le_rfl
  refine KCOK.caseSum_pure (by trivial)
    (Qe := fun ρ y => (tagE (MP := mpArgsOfBundle MP) Γ').eval ρ = y) (Be := 0)
    (KEOK.pure _ (by trivial) (fun _ _ _ => by trivial) (fun _ _ _ => rfl) (fun _ _ _ => le_rfl)) ?_ ?_
  · exact KCOK.conseq (hTrA (kindQTot b qStart qs - (m + 1)) (Finset.sup (Finset.range qStart) qs)
      (stepQepC (Finset.sup (Finset.range qStart) qs) qep) le_rfl hk1 (hFq _ hkle) _ _
      (.fst .v2) .v1 .v0 0
      (KEOK.pure _ (by trivial) (fun _ _ _ => by trivial)
        (fun
          | .cons _ (.cons sh (.cons act ρ3)), h, _ =>
            armShpIn_of_stepArmPre (MP := mpArgsOfBundle MP) (onlineClampedBudget b) qStart
              (kindQTot b qStart qs - (m + 1)) _ hShp (.cons sh (.cons act ρ3)) h.1)
        (fun _ _ _ => le_rfl)))
      (fun _ h _ => h) (fun _ _ _ _ h => h) (by rw [Nat.zero_add]; exact le_max_left _ _)
  refine KCOK.conseq (KCOK.caseSum_pure (by trivial) (Qe := fun ρ y => envHd ρ = y) (Be := 0)
    (KEOK.pure _ (by trivial) (fun _ _ _ => by trivial)
      (fun | .cons _ _, _, _ => rfl) (fun _ _ _ => le_rfl)) ?_ ?_)
    (fun _ h _ => h) (fun _ _ _ _ h => h) (le_max_right _ _)
  · exact KCOK.conseq (hChA (kindQTot b qStart qs - (m + 1)) (Finset.sup (Finset.range qStart) qs)
      (stepQepC (Finset.sup (Finset.range qStart) qs) qep) le_rfl hk1 (hFq _ hkle) _ _
      (.fst .v3) .v2 .v0 0
      (KEOK.pure _ (by trivial) (fun _ _ _ => by trivial)
        (fun
          | .cons _ (.cons _ (.cons sh (.cons act ρ3))), h, _ =>
            armShpIn_of_stepArmPre (MP := mpArgsOfBundle MP) (onlineClampedBudget b) qStart
              (kindQTot b qStart qs - (m + 1)) _ hShp (.cons sh (.cons act ρ3)) h.1.1)
        (fun _ _ _ => le_rfl)))
      (fun _ h _ => h) (fun _ _ _ _ h => h) (by rw [Nat.zero_add]; exact le_max_left _ _)
  · exact KCOK.conseq (hRtA (kindQTot b qStart qs - (m + 1)) (Finset.sup (Finset.range qStart) qs)
      (stepQepC (Finset.sup (Finset.range qStart) qs) qep) (sessionIOBound ℓ qep n) le_rfl hk1
      (by have := hFq _ hkle; simp only [Fits] at this ⊢; omega) hFw _ _ (.fst .v3) .v2 .v0 0
      (KEOK.pure _ (by trivial) (fun _ _ _ => by trivial)
        (fun
          | .cons tl (.cons _ (.cons sh (.cons act ρ3))), ⟨⟨hA, htag⟩, htl⟩, _ =>
            ⟨armShpIn_of_stepArmPre (MP := mpArgsOfBundle MP) (onlineClampedBudget b) qStart
              (kindQTot b qStart qs - (m + 1)) _ hShp (.cons sh (.cons act ρ3)) hA,
             gsTrans_of_stepArmPre (MP := mpArgsOfBundle MP) (onlineClampedBudget b) qStart _
              (fun _ sh => SessArmOK ℓ (kindQTot b qStart qs - (m + 1)) sh) hGsP
              (.cons sh (.cons act ρ3)) hA,
             hCt m Γ' (.cons sh (.cons act ρ3)) ⟨hA.1, trivial⟩ tl
              (htag.trans (congrArg Sum.inr htl))⟩)
        (fun _ _ _ => le_rfl)))
      (fun _ h _ => h) (fun _ _ _ _ h => h) (by rw [Nat.zero_add]; exact le_max_right _ _)

omit [DecidableEq Pt] [SampleableType Pt] in
theorem haltedStepCertG_of_parts {Btop Bprep Binl Btrk Bfin : ℕ} {BTr BCh : ℕ → ℕ → ℕ → ℕ}
    {BRt : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hShp : KindStepShp S ℓ MP qep w n hWin b qStart qs)
    (hSem : KindStepSem S ℓ MP qep w n hWin b qStart qs)
    (hTop : TopFuel S ℓ MP qep w n hWin b qStart qs qc Q_dom G Btop)
    (hPrep : PrepFuel S ℓ MP qep w n hWin b qStart qs qc Q_dom G Bprep)
    (hInl : InlFuel S ℓ MP qep w n hWin b qStart qs qc Q_dom G Binl)
    (hTrk : TrackFuel S ℓ MP qep w n hWin b qStart qs qc Q_dom G Btrk)
    (hFin : FinFuel S ℓ MP qep w n hWin b qStart qs qc Q_dom G Bfin)
    (hTrA : TrArmKCOK S ℓ Pt (mpArgsOfBundle MP) w hWin (2 ^ 17) qc Q_dom BTr)
    (hChA : ChArmKCOK S ℓ Pt (mpArgsOfBundle MP) w hWin (2 ^ 17) qc Q_dom BCh)
    (hRtA : RecvTailKCOK S ℓ Pt (mpArgsOfBundle MP) w hWin (2 ^ 17) qc Q_dom BRt)
    (hH : GlueHyps (Pt := Pt) ℓ qep w n b qStart qs)
    (hGs : ∀ s, G s → GsAllWF S ℓ s)
    (hCt : RecvTailCtPre S ℓ MP qep w n b qStart qs G)
    (hk : kindQTot b qStart qs ≤ 2 ^ 144)
    (hFq : ∀ k ≤ kindQTot b qStart qs, Fits w (Finset.sup (Finset.range qStart) qs +
      stepQepC (Finset.sup (Finset.range qStart) qs) qep + k + 2 ^ 34))
    (hFw : Fits w (16 * w * (sessionIOBound ℓ qep n + 4 * ℓ + 2 ^ 23))) :
    HaltedStepCertG S ℓ w (2 ^ 17) Pt (mpArgsOfBundle MP) hWin qc Q_dom b
      (sessionIOBound ℓ qep n) qStart (Finset.sup (Finset.range qStart) qs) qep
      (kindQTot b qStart qs) G
      (asmB Btop Bprep Binl Btrk Bfin
        (BTr ℓ (Finset.sup (Finset.range qStart) qs)
          (stepQepC (Finset.sup (Finset.range qStart) qs) qep))
        (BCh ℓ (Finset.sup (Finset.range qStart) qs)
          (stepQepC (Finset.sup (Finset.range qStart) qs) qep))
        (BRt ℓ (Finset.sup (Finset.range qStart) qs)
          (stepQepC (Finset.sup (Finset.range qStart) qs) qep) (sessionIOBound ℓ qep n))) :=
  haltedStepCertG_of_fuel S ℓ MP qep w n hWin b qStart qs qc Q_dom hShp hSem
    (haltedStepFuel_of_parts S ℓ MP qep w n hWin b qStart qs qc Q_dom G hTop hPrep hInl hTrk hFin
      hTrA hChA hRtA hH hGs hCt hk hFq hFw)

end P6

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmAsm
