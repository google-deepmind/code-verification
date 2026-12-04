/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`KEOK`, `compKindIface`, `hwPos` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.DynSites
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppExpr
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK

/-!
# `KEOK` projection rules: `fst` / `snd` (`HaltedKindKEOKProj`, #67 Dl arm)

Untrusted, proofs only. Compositional `KEOK` rules for the product projections, companions to
`KEOK.pair`. Both handle `qFree = true` (pure `ret`) and `qFree = false`
(`.bind (lowerKindE ea) (.ret (head (.var 0)))`) internally. The post of the projection is the
existential image of the pair post:

* `KEOK.fst`: `Qa ρ p` ⟹ `fun ρ x => ∃ y, Qa ρ (x, y)`, cost `Ba`.
* `KEOK.snd`: `Qa ρ p` ⟹ `fun ρ y => ∃ x, Qa ρ (x, y)`, cost `Ba`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKEOKProj

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMWordWindow)
open _root_.SignalPqxdh (Setup keyIndSpec)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (Comp Env Expr Iface Ops Sig Ty atomicE2EOps atomicSig)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.OpQuery (qFree)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (modelRawTbl)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW exprFitsW gsupp wireEval)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (KindOK lowerKindE
  lowerKindE_pure)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KEOK isPureE2EOp_of_qFree)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppExpr (lowerKindE_fst_nq
  lowerKindE_snd_nq)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsPureE2EOp)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)

/-- Unpack a `KindOK` triple for a `ret` (local copy of the private helper in
`HaltedKindSimExpr`). -/
private theorem kindOK_ret_unpack {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {A : AnsPred I} {Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop} {W : SiteD O I}
    {Γ : List (Ty S₀)} {t : Ty S₀} {P : Env Γ → Prop} {e : Expr O Γ t}
    {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (h : KindOK w enc A Q_dom W P (.ret e) Q B) (ρ : Env Γ)
    (hp : P ρ) (hρ : EnvFitsW w enc ρ) :
    exprFitsW w enc e ρ ∧ Q ρ (e.eval ρ) ∧ exprWork W.f e ρ ≤ B := by
  have hf : exprFitsW w enc e ρ := h.sok.fits ρ hp hρ
  have hmem : e.eval ρ ∈ gsupp I A (wireEval (Comp.ret e : Comp O I Γ t) ρ) := by
    simp [wireEval, gsupp]
  exact ⟨hf, h.sok.post ρ hp hρ (e.eval ρ) hmem, h.sok.dyn ρ hp hρ⟩

/-- Compositional `fst` rule for `KEOK` (handles both `qFree = true` and `qFree = false`). -/
theorem KEOK.fst {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    {ea : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.prod a b)}
    {Qa : Env Γ → (Ty.prod a b).denote → Prop} {Ba : ℕ}
    (ha : KEOK S ℓ w cap MP hWin qc Q_dom P ea Qa Ba) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (.fst ea) (fun ρ x => ∃ y, Qa ρ (x, y)) Ba := by
  by_cases hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.fst ea) = true
  · have hp := isPureE2EOp_of_qFree (keyIndSpec S) MP (.fst ea) hq
    have hpa : ExprOps IsPureE2EOp ea := hp
    unfold KEOK at ha ⊢
    rw [lowerKindE_pure S ℓ MP w (hwPos hWin) ea hpa] at ha
    rw [lowerKindE_pure S ℓ MP w (hwPos hWin) (.fst ea) hp]
    refine KindOK.ret _ _ _
      (fun ρ hPρ hρ => (kindOK_ret_unpack ha ρ hPρ hρ).1)
      (fun ρ hPρ hρ => by
        have hqa := (kindOK_ret_unpack ha ρ hPρ hρ).2.1
        rw [HaltedKindSimBase.pureifyExpr_eval] at hqa
        rw [HaltedKindSimBase.pureifyExpr_eval (.fst ea) hp ρ]
        exact ⟨_, hqa⟩)
      (fun ρ hPρ hρ => (kindOK_ret_unpack ha ρ hPρ hρ).2.2)
  · have hqf : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.fst ea) = false :=
      Bool.eq_false_iff.2 hq
    unfold KEOK
    rw [lowerKindE_fst_nq S ℓ MP w (hwPos hWin) ea hqf]
    refine (ha.bind (KindOK.ret _ _ _ (B := 0)
      (fun _ _ _ => by trivial)
      (fun ρ' ⟨_, hqa⟩ _ => by
        rcases ρ' with _ | ⟨p, ρ⟩
        exact ⟨p.2, hqa⟩)
      (fun _ _ _ => le_rfl))).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- Compositional `snd` rule for `KEOK` (handles both `qFree = true` and `qFree = false`). -/
theorem KEOK.snd {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    {ea : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.prod a b)}
    {Qa : Env Γ → (Ty.prod a b).denote → Prop} {Ba : ℕ}
    (ha : KEOK S ℓ w cap MP hWin qc Q_dom P ea Qa Ba) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (.snd ea) (fun ρ y => ∃ x, Qa ρ (x, y)) Ba := by
  by_cases hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.snd ea) = true
  · have hp := isPureE2EOp_of_qFree (keyIndSpec S) MP (.snd ea) hq
    have hpa : ExprOps IsPureE2EOp ea := hp
    unfold KEOK at ha ⊢
    rw [lowerKindE_pure S ℓ MP w (hwPos hWin) ea hpa] at ha
    rw [lowerKindE_pure S ℓ MP w (hwPos hWin) (.snd ea) hp]
    refine KindOK.ret _ _ _
      (fun ρ hPρ hρ => (kindOK_ret_unpack ha ρ hPρ hρ).1)
      (fun ρ hPρ hρ => by
        have hqa := (kindOK_ret_unpack ha ρ hPρ hρ).2.1
        rw [HaltedKindSimBase.pureifyExpr_eval] at hqa
        rw [HaltedKindSimBase.pureifyExpr_eval (.snd ea) hp ρ]
        exact ⟨_, hqa⟩)
      (fun ρ hPρ hρ => (kindOK_ret_unpack ha ρ hPρ hρ).2.2)
  · have hqf : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.snd ea) = false :=
      Bool.eq_false_iff.2 hq
    unfold KEOK
    rw [lowerKindE_snd_nq S ℓ MP w (hwPos hWin) ea hqf]
    refine (ha.bind (KindOK.ret _ _ _ (B := 0)
      (fun _ _ _ => by trivial)
      (fun ρ' ⟨_, hqa⟩ _ => by
        rcases ρ' with _ | ⟨p, ρ⟩
        exact ⟨p.1, hqa⟩)
      (fun _ _ _ => le_rfl))).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKEOKProj
