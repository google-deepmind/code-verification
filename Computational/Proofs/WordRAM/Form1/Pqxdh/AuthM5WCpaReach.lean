/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaIntBase -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WIntReach -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReach -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntRespMax -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.Spec

/-!
# Audit-M5 `Auth.cpa` `liftPrimToHmC` Bridge, Fixed-Point Shapes, & `.worst`+`respMax` Certificates (`AuthM5WCpaReach`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).
Lifts `pqAuthPrimIface` computations to `pqPrfHmacIface` via `liftPrimToHmC` (preserving `canon`,
`compRename`, `gsupp`, `compFitsW`, and `compQFit`), defines the CPA fixed-point shapes
(`cpaM5FpS`, `cpaM5PayS`, `cpaYInS`, `cpaChOutS`), and kernel-checks `queriesInTightB` plus
`.worst` + `checkRespShpB` for all 6 phases (`init`, `handlePre` 12 arms, `chDone`, `resume`,
`handlePost` 12 arms, `finish`) of `aeadCpaM5_1KeyKindProgH`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaReach

open OracleComp OracleSpec
open _root_.ReductionDsl (Comp Env Expr Iface PB Ty Var anyML consumeFirstML findML foldML iterM
  mapML pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (QueryBudget Setup authMaxAdLen authMaxMsgLen authMaxWireLen)
open _root_.SignalPqxdh.Costed (AuthPTag authCodec pqAuthPrimIface pqPrfHmacIface)
open Computational.Proofs.SignalPqxdh.AtomicLift (compRename liftRen)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  aNoneAtomicE authRecvQAtomicTy authSendQAtomicTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (m5CorruptB
  m5GenOpkB m5GenSpkB m5InitPrin1KeyB m5RegisterB)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH (shA)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpa (cpaM5BaseArmC
  cpaM5RoArmC cpaM5RoRootArmC m5CpaChOutAtomTy m5CpaPayloadAtomTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaH (
  aeadCpaM5_1KeyKindProgH cpaM5KindChDoneHC cpaM5KindFinishHC cpaM5KindInitHC cpaM5KindResumeHC
  cpaM5RecvArmHC cpaM5SendPostArmHC cpaM5SendPreArmHC cpaM5WrapInlH m5CpaPreAtomHTy
  m5CpaShadowStHTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (shadowArmC)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ansGuard gsupp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WIntReach (b16S b32S bKemS bPkS bSpqrS bW0S
  bW32S bWPkS fstS m5ShFpS shFpS sidFpS sndS u0Lin)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (CanonWidths canonAuthPTagQuery
  canonAuthPrimC canonPrfHmacC canonPrfHmacQuery mapQueryComp tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReachEval (AnsMode B_ad_worst B_byte0
  EvalParams Lin10 VShp VShpOK evalCompShp leShp r01FreeB shiftU0Shp shiftU1Shp shpFitsB w14FreeB
  wfShp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReachSound (evalCompShp_canonPrfHmacC
  queriesInTightB queriesIn_of_queriesInTightB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReach (B_ad_short B_dom0 B_mk0
  B_pend_arg B_pend_expr B_resp_off_worst B_resp_on_worst B_resp_ro32 L_list0 N_nat0 nat32Shp
  qFullShp qRecvArgShp qSendArgShp sndShp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntRespMax (checkRespShpB)

/-! ## §1. `liftPrimToHmC` Bridge (`pqAuthPrimIface → pqPrfHmacIface`) -/

/-- Pure tag-inclusion lift from `pqAuthPrimIface` to `pqPrfHmacIface` (`g ↦ Sum.inl g`). -/
@[expose] def liftPrimToHmC {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} :
    Comp pqAtomicOps pqAuthPrimIface Γ t → Comp pqAtomicOps pqPrfHmacIface Γ t
  | .ret e => .ret e
  | .bind c k => .bind (liftPrimToHmC c) (liftPrimToHmC k)
  | .ite b c d => .ite b (liftPrimToHmC c) (liftPrimToHmC d)
  | .caseOpt e n s => .caseOpt e (liftPrimToHmC n) (liftPrimToHmC s)
  | .caseSum e l r => .caseSum e (liftPrimToHmC l) (liftPrimToHmC r)
  | .sample s e => Comp.sample (I := pqPrfHmacIface) s e
  | .query g e => Comp.query (I := pqPrfHmacIface) (Sum.inl g) e
  | .iter n e body => .iter n e (liftPrimToHmC body)
  | .findM K l p => .findM K l (liftPrimToHmC p)
  | .anyM K l p => .anyM K l (liftPrimToHmC p)
  | .mapM K l f => .mapM K l (liftPrimToHmC f)
  | .consumeFirstM K l p mk => .consumeFirstM K l (liftPrimToHmC p) mk
  | .foldM K l z f => .foldM K l z (liftPrimToHmC f)

/-- Answer predicate lift (`Sum.inr _ ↦ False`, vacuously discharging HMAC answer obligations). -/
@[expose] def liftAnsPr (A : AnsPred pqAuthPrimIface) : AnsPred pqPrfHmacIface
  | .inl t, x, y => A t x y
  | .inr _, _, _ => False

/-- Query domain predicate lift (`Sum.inr _ ↦ True`). -/
@[expose] def liftQPr (Q : ∀ g : pqAuthPrimIface.Tag, (pqAuthPrimIface.dom g).denote → Prop) :
    ∀ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote → Prop
  | .inl t, x => Q t x
  | .inr _, _ => True

theorem liftPrimToHmC_compRename {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ξ : ∀ {a}, Var Γ a → Var Δ a) (c : Comp pqAtomicOps pqAuthPrimIface Γ t) :
    liftPrimToHmC (compRename ξ c) = compRename ξ (liftPrimToHmC c) := by
  induction c generalizing Δ with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind _ _ ih1 ih2 => exact congrArg₂ Comp.bind (ih1 ξ) (ih2 (liftRen ξ))
  | ite _ _ _ ih1 ih2 => exact congrArg₂ (Comp.ite _) (ih1 ξ) (ih2 ξ)
  | caseOpt _ _ _ ih1 ih2 => exact congrArg₂ (Comp.caseOpt _) (ih1 ξ) (ih2 (liftRen ξ))
  | caseSum _ _ _ ih1 ih2 => exact congrArg₂ (Comp.caseSum _) (ih1 (liftRen ξ)) (ih2 (liftRen ξ))
  | iter n _ _ ih => exact congrArg (Comp.iter n _) (ih (liftRen ξ))
  | findM K _ _ ih => exact congrArg (Comp.findM K _) (ih (liftRen ξ))
  | anyM K _ _ ih => exact congrArg (Comp.anyM K _) (ih (liftRen ξ))
  | mapM K _ _ ih => exact congrArg (Comp.mapM K _) (ih (liftRen ξ))
  | consumeFirstM K _ _ _ ih => exact congrArg (fun q => Comp.consumeFirstM K _ q _) (ih (liftRen ξ))
  | foldM K _ _ _ ih => exact congrArg (Comp.foldM K _ _) (ih (liftRen (liftRen ξ)))

private theorem liftPrimToHmC_canonAuthPTagQuery (W : CanonWidths) {Γ : List (Ty pqAtomicSig)}
    (g : AuthPTag) (e : Expr pqAtomicOps Γ (pqAuthPrimIface.dom g)) :
    liftPrimToHmC (canonAuthPTagQuery W (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') g e) =
      canonPrfHmacQuery W (.inl g) e := by
  rcases g with t1 | t1
  · cases t1 <;> rfl
  · cases t1 with
    | rootCreateChain | deriveMsgKeys _ | chainKdfSeed | chainKdfNext => rfl
    | spqrInitSend _ _ =>
        dsimp only [canonPrfHmacQuery, canonAuthPTagQuery]
        split_ifs with h
        · rcases h with ⟨rfl, rfl⟩; rfl
        · rfl
    | spqrInitRecv _ _ | aeadEnc _ _ _ | aeadDec _ _ _ =>
        dsimp only [canonPrfHmacQuery, canonAuthPTagQuery]
        split_ifs with h
        · subst h; rfl
        · rfl

theorem liftPrimToHmC_canon (W : CanonWidths) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t) :
    liftPrimToHmC (canonAuthPrimC W c) = canonPrfHmacC W (liftPrimToHmC c) := by
  induction c with
  | ret _ | sample _ _ => rfl
  | query g e => exact liftPrimToHmC_canonAuthPTagQuery W g e
  | bind _ _ ih1 ih2 => exact congrArg₂ Comp.bind ih1 ih2
  | ite _ _ _ ih1 ih2 => exact congrArg₂ (Comp.ite _) ih1 ih2
  | caseOpt _ _ _ ih1 ih2 => exact congrArg₂ (Comp.caseOpt _) ih1 ih2
  | caseSum _ _ _ ih1 ih2 => exact congrArg₂ (Comp.caseSum _) ih1 ih2
  | iter n _ _ ih => exact congrArg (Comp.iter n _) ih
  | findM K _ _ ih => exact congrArg (Comp.findM K _) ih
  | anyM K _ _ ih => exact congrArg (Comp.anyM K _) ih
  | mapM K _ _ ih => exact congrArg (Comp.mapM K _) ih
  | consumeFirstM K _ _ _ ih => exact congrArg (fun q => Comp.consumeFirstM K _ q _) ih
  | foldM K _ _ _ ih => exact congrArg (Comp.foldM K _ _) ih

private def liftPrimWireImpl :
    QueryImpl (unifSpec + wireSpec pqAuthPrimIface)
      (OracleComp (unifSpec + wireSpec pqPrfHmacIface))
  | .inl n => (liftM ((unifSpec + wireSpec pqPrfHmacIface).query (.inl n)) :
      OracleComp (unifSpec + wireSpec pqPrfHmacIface) _)
  | .inr ⟨g, x⟩ => (liftM ((unifSpec + wireSpec pqPrfHmacIface).query (.inr ⟨.inl g, x⟩)) :
      OracleComp (unifSpec + wireSpec pqPrfHmacIface) _)

private theorem simulateQ_liftPrimWireImpl_iterM {α : Type}
    (f : α → OracleComp (unifSpec + wireSpec pqAuthPrimIface) α) (n : ℕ) (a : α) :
    simulateQ liftPrimWireImpl (iterM f n a) = iterM (fun x => simulateQ liftPrimWireImpl (f x)) n a := by
  induction n generalizing a with
  | zero => simp [iterM]
  | succ n ih => simp [iterM, simulateQ_bind, ih]

private theorem simulateQ_liftPrimWireImpl_findML {α : Type}
    (p : α → OracleComp (unifSpec + wireSpec pqAuthPrimIface) Bool) (xs : List α) :
    simulateQ liftPrimWireImpl (findML p xs) = findML (fun x => simulateQ liftPrimWireImpl (p x)) xs := by
  induction xs with
  | nil => simp [findML]
  | cons x xs ih =>
      simp only [findML, simulateQ_bind]; congr 1; ext b; cases b <;> simp [ih]

private theorem simulateQ_liftPrimWireImpl_anyML {α : Type}
    (p : α → OracleComp (unifSpec + wireSpec pqAuthPrimIface) Bool) (xs : List α) :
    simulateQ liftPrimWireImpl (anyML p xs) = anyML (fun x => simulateQ liftPrimWireImpl (p x)) xs := by
  induction xs with
  | nil => simp [anyML]
  | cons x xs ih =>
      simp only [anyML, simulateQ_bind]; congr 1; ext b; cases b <;> simp [ih]

private theorem simulateQ_liftPrimWireImpl_mapML {α β : Type}
    (f : α → OracleComp (unifSpec + wireSpec pqAuthPrimIface) β) (xs : List α) :
    simulateQ liftPrimWireImpl (mapML f xs) = mapML (fun x => simulateQ liftPrimWireImpl (f x)) xs := by
  induction xs with
  | nil => simp [mapML]
  | cons x xs ih =>
      simp only [mapML, simulateQ_bind]; congr 1; ext y; simp [ih]

private theorem simulateQ_liftPrimWireImpl_consumeFirstML {α : Type}
    (p : α → OracleComp (unifSpec + wireSpec pqAuthPrimIface) Bool) (mk : α → α) (xs : List α) :
    simulateQ liftPrimWireImpl (consumeFirstML p mk xs) =
      consumeFirstML (fun x => simulateQ liftPrimWireImpl (p x)) mk xs := by
  induction xs with
  | nil => simp [consumeFirstML]
  | cons x xs ih =>
      simp only [consumeFirstML, simulateQ_bind]; congr 1; ext b; cases b <;> simp [ih]

private theorem simulateQ_liftPrimWireImpl_foldML {α β : Type}
    (f : α → β → OracleComp (unifSpec + wireSpec pqAuthPrimIface) β) (z : β) (xs : List α) :
    simulateQ liftPrimWireImpl (foldML f z xs) =
      foldML (fun x acc => simulateQ liftPrimWireImpl (f x acc)) z xs := by
  induction xs generalizing z with
  | nil => simp [foldML]
  | cons x xs ih =>
      simp only [foldML, simulateQ_bind]; congr 1; ext acc; exact ih acc

private theorem simulateQ_liftPrimWireImpl_unif {α : Type}
    (oa : OracleComp unifSpec α) :
    simulateQ liftPrimWireImpl (simulateQ (Computational.Proofs.WordRAM.Compile.Interface.wireCoins pqAuthPrimIface) oa) =
      simulateQ (Computational.Proofs.WordRAM.Compile.Interface.wireCoins pqPrfHmacIface) oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind q mx ih =>
      simp only [simulateQ_bind, simulateQ_query,
        Computational.Proofs.WordRAM.Compile.Interface.wireCoins]
      congr 1; funext x; exact ih x

private theorem simulateQ_liftPrimWireImpl_wireEval {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t) (ρ : Env Γ) :
    simulateQ liftPrimWireImpl (wireEval c ρ) = wireEval (liftPrimToHmC c) ρ := by
  induction c with
  | ret _ => simp [liftPrimToHmC, wireEval]
  | bind _ _ ih1 ih2 =>
      simp only [liftPrimToHmC, wireEval, simulateQ_bind, ih1]; congr 1; ext x; exact ih2 _
  | ite b _ _ ih1 ih2 =>
      simp only [liftPrimToHmC, wireEval]; split_ifs <;> [exact ih1 ρ; exact ih2 ρ]
  | caseOpt e _ _ ih1 ih2 =>
      simp only [liftPrimToHmC, wireEval]; cases e.eval ρ <;> [exact ih1 ρ; exact ih2 _]
  | caseSum e _ _ ih1 ih2 =>
      simp only [liftPrimToHmC, wireEval]; cases e.eval ρ <;> [exact ih1 _; exact ih2 _]
  | sample s e =>
      exact simulateQ_liftPrimWireImpl_unif (pqAuthPrimIface.smp.samp s (e.eval ρ))
  | query g e => rfl
  | iter n e _ ih =>
      dsimp only [liftPrimToHmC, wireEval]
      rw [simulateQ_liftPrimWireImpl_iterM]
      congr 1; funext a; exact ih _
  | findM K l _ ih =>
      dsimp only [liftPrimToHmC, wireEval]
      rw [simulateQ_liftPrimWireImpl_findML]
      congr 1; funext x; exact ih _
  | anyM K l _ ih =>
      dsimp only [liftPrimToHmC, wireEval]
      rw [simulateQ_liftPrimWireImpl_anyML]
      congr 1; funext x; exact ih _
  | mapM K l _ ih =>
      dsimp only [liftPrimToHmC, wireEval]
      rw [simulateQ_liftPrimWireImpl_mapML]
      congr 1; funext x; exact ih _
  | consumeFirstM K l _ _ ih =>
      dsimp only [liftPrimToHmC, wireEval]
      rw [simulateQ_liftPrimWireImpl_consumeFirstML]
      congr 1; funext x; exact ih _
  | foldM K l z _ ih =>
      dsimp only [liftPrimToHmC, wireEval]
      rw [simulateQ_liftPrimWireImpl_foldML]
      congr 1; funext x acc; exact ih _

private theorem support_ansGuard_inr {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T)
    (A : AnsPred I) (g : I.Tag) (x : (I.dom g).denote) :
    support (ansGuard I A (.inr ⟨g, x⟩)).run =
      {o | ∃ y : (I.cod g).denote, (A g x y ∧ o = some y) ∨ (¬A g x y ∧ o = none)} := by
  classical
  ext o
  simp only [ansGuard, OptionT.run_bind, OptionT.run_lift, Option.elimM,
    mem_support_bind_iff, support_pure, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, ⟨y, -, rfl⟩, ho⟩
    refine ⟨y, ?_⟩
    by_cases h : A g x y
    · exact Or.inl ⟨h, by simp [Option.elim_some, h] at ho; exact ho⟩
    · exact Or.inr ⟨h, by simp [Option.elim_some, h] at ho; exact ho⟩
  · rintro ⟨y, ho⟩
    refine ⟨some y, ⟨y, by simp; trivial, rfl⟩, ?_⟩
    change o ∈ support (if A g x y then pure y else failure : OptionT (OracleComp (unifSpec + wireSpec I)) _).run
    by_cases h : A g x y
    · rcases ho with ⟨-, rfl⟩ | ⟨hn, -⟩
      · simp [h]; rfl
      · exact absurd h hn
    · rcases ho with ⟨hy, -⟩ | ⟨-, rfl⟩
      · exact absurd hy h
      · simp [h]; rfl

private theorem gsupp_simulateQ_liftPrimWireImpl (A : AnsPred pqAuthPrimIface) {α : Type}
    (oa : OracleComp (unifSpec + wireSpec pqAuthPrimIface) α) :
    gsupp pqPrfHmacIface (liftAnsPr A) (simulateQ liftPrimWireImpl oa) =
      gsupp pqAuthPrimIface A oa := by
  have hSupp : support (simulateQ (ansGuard pqPrfHmacIface (liftAnsPr A)) (simulateQ liftPrimWireImpl oa)).run =
      support (simulateQ (ansGuard pqAuthPrimIface A) oa).run := by
    induction oa using OracleComp.inductionOn with
    | pure a => simp
    | query_bind q mx ih =>
        rcases q with u | ⟨g, x⟩
        · simp [liftPrimWireImpl, ansGuard, Option.elimM, ih]
        · have hq : support (simulateQ (ansGuard pqPrfHmacIface (liftAnsPr A))
              (simulateQ liftPrimWireImpl (liftM ((unifSpec + wireSpec pqAuthPrimIface).query (.inr ⟨g, x⟩))))).run =
              support (simulateQ (ansGuard pqAuthPrimIface A)
                (liftM ((unifSpec + wireSpec pqAuthPrimIface).query (.inr ⟨g, x⟩)))).run := by
            have h1 : simulateQ liftPrimWireImpl (liftM ((unifSpec + wireSpec pqAuthPrimIface).query (.inr ⟨g, x⟩))) =
                (liftM ((unifSpec + wireSpec pqPrfHmacIface).query (.inr ⟨.inl g, x⟩)) :
                  OracleComp (unifSpec + wireSpec pqPrfHmacIface) _) := by
              simp only [simulateQ_query, liftPrimWireImpl]; exact id_map _
            have h2 : simulateQ (ansGuard pqPrfHmacIface (liftAnsPr A))
                (simulateQ liftPrimWireImpl (liftM ((unifSpec + wireSpec pqAuthPrimIface).query (.inr ⟨g, x⟩)))) =
                ansGuard pqPrfHmacIface (liftAnsPr A) (.inr ⟨.inl g, x⟩) := by
              rw [h1]; exact (simulateQ_query _ _).trans (id_map _)
            have h3 : simulateQ (ansGuard pqAuthPrimIface A)
                (liftM ((unifSpec + wireSpec pqAuthPrimIface).query (.inr ⟨g, x⟩))) =
                ansGuard pqAuthPrimIface A (.inr ⟨g, x⟩) :=
              (simulateQ_query _ _).trans (id_map _)
            rw [h2, h3]
            exact (support_ansGuard_inr pqPrfHmacIface (liftAnsPr A) (.inl g) x).trans
              (support_ansGuard_inr pqAuthPrimIface A g x).symm
          rw [simulateQ_bind, simulateQ_bind, simulateQ_bind, OptionT.run_bind, OptionT.run_bind]
          simp only [Option.elimM, support_bind, hq]
          refine Set.iUnion_congr fun o => Set.iUnion_congr fun _ => ?_
          cases o with
          | none => rfl
          | some v => exact ih v
  unfold gsupp; rw [hSupp]

theorem liftPrimToHmC_gsupp (A : AnsPred pqAuthPrimIface) {Γ : List (Ty pqAtomicSig)}
    {t : Ty pqAtomicSig} (c : Comp pqAtomicOps pqAuthPrimIface Γ t) (ρ : Env Γ) :
    gsupp pqPrfHmacIface (liftAnsPr A) (wireEval (liftPrimToHmC c) ρ) =
      gsupp pqAuthPrimIface A (wireEval c ρ) := by
  rw [← simulateQ_liftPrimWireImpl_wireEval, gsupp_simulateQ_liftPrimWireImpl]

theorem liftPrimToHmC_compFitsW (w : Nat) (enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool)
    (A : AnsPred pqAuthPrimIface) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t) (ρ : Env Γ) :
    compFitsW w enc (liftAnsPr A) (liftPrimToHmC c) ρ ↔ compFitsW w enc A c ρ := by
  induction c with
  | ret _ | sample _ _ | query _ _ => exact Iff.rfl
  | bind c k ihc ihk =>
      dsimp only [liftPrimToHmC, compFitsW]
      rw [liftPrimToHmC_gsupp A c ρ]
      exact and_congr (ihc ρ) (forall₂_congr fun x _ => and_congr Iff.rfl (ihk _))
  | ite b _ _ ih1 ih2 =>
      dsimp only [liftPrimToHmC, compFitsW]
      exact and_congr Iff.rfl (by split_ifs <;> [exact ih1 ρ; exact ih2 ρ])
  | caseOpt e _ _ ih1 ih2 =>
      dsimp only [liftPrimToHmC, compFitsW]
      exact and_congr Iff.rfl (by cases e.eval ρ <;> [exact ih1 ρ; exact ih2 _])
  | caseSum e _ _ ih1 ih2 =>
      dsimp only [liftPrimToHmC, compFitsW]
      exact and_congr Iff.rfl (by cases e.eval ρ <;> [exact ih1 _; exact ih2 _])
  | iter n e body ih =>
      dsimp only [liftPrimToHmC, compFitsW]
      refine and_congr Iff.rfl (and_congr Iff.rfl (forall₂_congr fun j _ => ?_))
      have hG : gsupp pqPrfHmacIface (liftAnsPr A)
          (iterM (fun a => wireEval (liftPrimToHmC body) (.cons a ρ)) j (e.eval ρ)) =
          gsupp pqAuthPrimIface A (iterM (fun a => wireEval body (.cons a ρ)) j (e.eval ρ)) := by
        rw [← gsupp_simulateQ_liftPrimWireImpl, simulateQ_liftPrimWireImpl_iterM]
        congr 2; funext a; exact (simulateQ_liftPrimWireImpl_wireEval body _).symm
      rw [hG]
      exact forall₂_congr fun a _ => and_congr Iff.rfl (ih _)
  | findM K l p ih | anyM K l p ih | mapM K l p ih =>
      dsimp only [liftPrimToHmC, compFitsW]
      exact and_congr Iff.rfl (and_congr Iff.rfl (forall₂_congr fun x _ => ih _))
  | consumeFirstM K l p mk ih =>
      dsimp only [liftPrimToHmC, compFitsW]
      exact and_congr Iff.rfl (and_congr Iff.rfl (forall₂_congr fun x _ => and_congr (ih _) Iff.rfl))
  | foldM K l z f ih =>
      dsimp only [liftPrimToHmC, compFitsW]
      refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
        (forall₃_congr fun j _ x => forall_congr' fun _ => ?_)))
      have hG : gsupp pqPrfHmacIface (liftAnsPr A)
          (foldML (fun x acc => wireEval (liftPrimToHmC f) (.cons x (.cons acc ρ)))
            (z.eval ρ) ((l.eval ρ).take j)) =
          gsupp pqAuthPrimIface A
            (foldML (fun x acc => wireEval f (.cons x (.cons acc ρ)))
              (z.eval ρ) ((l.eval ρ).take j)) := by
        rw [← gsupp_simulateQ_liftPrimWireImpl, simulateQ_liftPrimWireImpl_foldML]
        congr 2; funext x' acc; exact (simulateQ_liftPrimWireImpl_wireEval f _).symm
      rw [hG]
      exact forall₂_congr fun acc _ => and_congr Iff.rfl (ih _)

theorem liftPrimToHmC_compQFit (A : AnsPred pqAuthPrimIface)
    (Q : ∀ g : pqAuthPrimIface.Tag, (pqAuthPrimIface.dom g).denote → Prop)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t) (ρ : Env Γ) :
    compQFit (liftAnsPr A) (liftQPr Q) (liftPrimToHmC c) ρ ↔ compQFit A Q c ρ := by
  induction c with
  | ret _ | sample _ _ | query _ _ => exact Iff.rfl
  | bind c k ihc ihk =>
      dsimp only [liftPrimToHmC, compQFit]
      rw [liftPrimToHmC_gsupp A c ρ]
      exact and_congr (ihc ρ) (forall₂_congr fun x _ => ihk _)
  | ite b _ _ ih1 ih2 =>
      dsimp only [liftPrimToHmC, compQFit]; split_ifs <;> [exact ih1 ρ; exact ih2 ρ]
  | caseOpt e _ _ ih1 ih2 =>
      dsimp only [liftPrimToHmC, compQFit]; cases e.eval ρ <;> [exact ih1 ρ; exact ih2 _]
  | caseSum e _ _ ih1 ih2 =>
      dsimp only [liftPrimToHmC, compQFit]; cases e.eval ρ <;> [exact ih1 _; exact ih2 _]
  | iter n e body ih =>
      dsimp only [liftPrimToHmC, compQFit]
      refine forall₂_congr fun j _ => ?_
      have hG : gsupp pqPrfHmacIface (liftAnsPr A)
          (iterM (fun a => wireEval (liftPrimToHmC body) (.cons a ρ)) j (e.eval ρ)) =
          gsupp pqAuthPrimIface A (iterM (fun a => wireEval body (.cons a ρ)) j (e.eval ρ)) := by
        rw [← gsupp_simulateQ_liftPrimWireImpl, simulateQ_liftPrimWireImpl_iterM]
        congr 2; funext a; exact (simulateQ_liftPrimWireImpl_wireEval body _).symm
      rw [hG]
      exact forall₂_congr fun a _ => ih _
  | findM K l p ih | anyM K l p ih | mapM K l p ih | consumeFirstM K l p _ ih =>
      dsimp only [liftPrimToHmC, compQFit]
      exact forall₂_congr fun x _ => ih _
  | foldM K l z f ih =>
      dsimp only [liftPrimToHmC, compQFit]
      refine forall₃_congr fun j _ x => forall_congr' fun _ => ?_
      have hG : gsupp pqPrfHmacIface (liftAnsPr A)
          (foldML (fun x acc => wireEval (liftPrimToHmC f) (.cons x (.cons acc ρ)))
            (z.eval ρ) ((l.eval ρ).take j)) =
          gsupp pqAuthPrimIface A
            (foldML (fun x acc => wireEval f (.cons x (.cons acc ρ)))
              (z.eval ρ) ((l.eval ρ).take j)) := by
        rw [← gsupp_simulateQ_liftPrimWireImpl, simulateQ_liftPrimWireImpl_foldML]
        congr 2; funext x' acc; exact (simulateQ_liftPrimWireImpl_wireEval f _).symm
      rw [hG]
      exact forall₂_congr fun acc _ => ih _

/-! ## §2. CPA Fixed-Point Shapes (`cpaM5FpS`, `cpaM5PayS`, `cpaYInS`, `cpaChOutS`) & Metadata -/

/-- Sampler index scale for `aeadCpaM5_1KeyKindProgH` (`cpaM5N0 S b ≥ min b.q_total S.N_send_tot`). -/
@[expose] def cpaM5N0 (_S : Setup) (b : QueryBudget) : Nat :=
  max 1 b.q_total

@[expose] def u01p1Lin : Lin10 := ⟨1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1⟩
@[expose] def n2Lin : Lin10 := ⟨0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0⟩
@[expose] def bAdS : VShp := .bytes ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 961715⟩
@[expose] def bRoKeyS : VShp := .bytes ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 87411⟩

/-- Fixed-point abstract state shape for `aeadCpaM5_1KeyKindProgH S b`. -/
@[expose] def cpaM5FpS : VShp :=
  .prod (.prod m5ShFpS (.prod (.nat n2Lin) (.prod (.nat u0Lin) .fixed))) shFpS

@[expose] def cpaPrinEntryS : VShp := .prod b32S (.prod bPkS (.prod b32S (.prod bPkS .fixed)))
@[expose] def cpaPkbS : VShp :=
  .prod bW0S (.prod .fixed (.prod bW0S (.prod bW0S (.prod (.opt (.prod .fixed bW0S))
    (.prod .fixed (.prod bW0S bW0S))))))
@[expose] def cpaDrKeyS : VShp := .prod b32S (.prod b32S b32S)
@[expose] def cpaRoCacheS : VShp := .list u01p1Lin (.prod bRoKeyS cpaDrKeyS)
@[expose] def cpaRootRoCacheS : VShp := .list u01p1Lin (.prod (.prod bW32S bWPkS) (.prod b32S b32S))
@[expose] def cpaPrepSendS : VShp :=
  .prod sidFpS
  (.prod cpaPrinEntryS
  (.prod (.opt (.prod nat32Shp cpaPrinEntryS))
  (.prod (.prod .fixed (.prod .fixed (.prod .fixed (.prod .fixed .fixed))))
  (.prod cpaPkbS
  (.prod (.prod bW0S bW0S)
  (.prod (.prod b32S (.prod bPkS (.prod bKemS (.prod bKemS (.prod b32S (.prod bPkS b32S))))))
  (.prod cpaDrKeyS
  (.prod (.prod b32S b32S)
  (.prod bW0S (.prod cpaRoCacheS cpaRootRoCacheS))))))))))

/-- Fixed-point abstract payload shape for `m5CpaPayloadAtomTy`. -/
@[expose] def cpaM5PayS : VShp :=
  .prod cpaPrepSendS (.prod bPkS (.prod bPkS (.prod (.opt bSpqrS) (.prod bSpqrS bAdS))))

/-- Stage-2 challenge ciphertext shape for `.opt (PB authMaxWireLen)` (`cpaYInS`). -/
@[expose] def cpaYInS : VShp := .opt (.bytes (Lin10.const 932075))

/-- Stage-1 challenge triple output shape `(ad, (m0, m1))` for `m5CpaChOutAtomTy`. -/
@[expose] def cpaChOutS : VShp := .prod bAdS (.prod bW0S bW0S)

theorem cpaM5FpS_meta_ok :
    wfShp m5CpaShadowStHTy cpaM5FpS = true ∧
    shpFitsB B_byte0 L_list0 N_nat0 cpaM5FpS = true ∧
    w14FreeB cpaM5FpS = true ∧
    r01FreeB cpaM5FpS = true := by
  decide

theorem cpaM5PayS_meta_ok :
    wfShp m5CpaPayloadAtomTy cpaM5PayS = true ∧
    shpFitsB B_byte0 L_list0 N_nat0 cpaM5PayS = true ∧
    w14FreeB cpaM5PayS = true ∧
    r01FreeB cpaM5PayS = true := by
  decide

theorem cpaYInS_meta_ok :
    wfShp (.opt (PB authMaxWireLen)) cpaYInS = true ∧
    shpFitsB B_byte0 L_list0 N_nat0 cpaYInS = true ∧
    w14FreeB cpaYInS = true ∧
    r01FreeB cpaYInS = true := by
  decide

theorem cpaChOutS_meta_ok :
    wfShp m5CpaChOutAtomTy cpaChOutS = true ∧
    shpFitsB B_byte0 L_list0 N_nat0 cpaChOutS = true := by
  decide

theorem wf_shiftU0_cpaM5Fp : wfShp m5CpaShadowStHTy (shiftU0Shp cpaM5FpS) = true := by decide
theorem wf_shiftU1_cpaM5Fp : wfShp m5CpaShadowStHTy (shiftU1Shp cpaM5FpS) = true := by decide
theorem w14Free_shiftU0_cpaM5Fp : w14FreeB (shiftU0Shp cpaM5FpS) = true := by decide
theorem w14Free_shiftU1_cpaM5Fp : w14FreeB (shiftU1Shp cpaM5FpS) = true := by decide

/-! ## §3. Individual CPA `dispatchAuthQ` Arms (Shared Between `handlePre` & `handlePost`) -/

@[expose] def cpaM5Arm1 (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqAuthPrimIface [.nat, m5CpaShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R m5CpaShadowStHTy) :=
  shadowArmC (sh := shA) (cpaM5BaseArmC (fun mst u => m5InitPrin1KeyB false F.K_on mst u))

@[expose] def cpaM5Arm2 (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqAuthPrimIface [.nat, m5CpaShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R m5CpaShadowStHTy) :=
  shadowArmC (sh := shA) (cpaM5BaseArmC (fun mst u => m5CorruptB false F.K_on mst u))

@[expose] def cpaM5Arm3 (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqAuthPrimIface [.prod .nat .nat, m5CpaShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R m5CpaShadowStHTy) :=
  shadowArmC (sh := shA) (cpaM5BaseArmC (fun mst x => m5GenSpkB false F.K_on mst x))

@[expose] def cpaM5Arm4 (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqAuthPrimIface [.prod .nat (.prod .nat .nat), m5CpaShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R m5CpaShadowStHTy) :=
  shadowArmC (sh := shA) (cpaM5BaseArmC (fun mst x => m5GenOpkB false F.K_on mst x))

@[expose] def cpaM5Arm5Pre (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqAuthPrimIface [authSendQAtomicTy, m5CpaShadowStHTy, (authCodec S).Q]
      m5CpaPreAtomHTy :=
  cpaM5SendPreArmHC S F true

@[expose] def cpaM5Arm6Pre (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqAuthPrimIface [authSendQAtomicTy, m5CpaShadowStHTy, (authCodec S).Q]
      m5CpaPreAtomHTy :=
  cpaM5SendPreArmHC S F false

@[expose] def cpaM5Arm5Post (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqAuthPrimIface [authSendQAtomicTy, m5CpaShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R m5CpaShadowStHTy) :=
  cpaM5SendPostArmHC S F true

@[expose] def cpaM5Arm6Post (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqAuthPrimIface [authSendQAtomicTy, m5CpaShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R m5CpaShadowStHTy) :=
  cpaM5SendPostArmHC S F false

@[expose] def cpaM5Arm7 (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqAuthPrimIface [authRecvQAtomicTy, m5CpaShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R m5CpaShadowStHTy) :=
  cpaM5RecvArmHC S F true

@[expose] def cpaM5Arm8 (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqAuthPrimIface [authRecvQAtomicTy, m5CpaShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R m5CpaShadowStHTy) :=
  cpaM5RecvArmHC S F false

@[expose] def cpaM5Arm9 (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqAuthPrimIface [PB 192, m5CpaShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R m5CpaShadowStHTy) :=
  shadowArmC (sh := shA) (cpaM5RoArmC F.K_cap)

@[expose] def cpaM5Arm10 (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqAuthPrimIface [.prod (PB 32) (PB 32), m5CpaShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R m5CpaShadowStHTy) :=
  shadowArmC (sh := shA) (cpaM5RoRootArmC F.K_cap)

@[expose] def cpaM5Arm11 (S : Setup) :
    Comp pqAtomicOps pqAuthPrimIface [.unit, m5CpaShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R m5CpaShadowStHTy) :=
  .ret (.pair aNoneAtomicE .v1)

@[expose] def cpaM5Arm12 (S : Setup) :
    Comp pqAtomicOps pqAuthPrimIface [PB 32, m5CpaShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R m5CpaShadowStHTy) :=
  shadowArmC (sh := shA) (cpaM5BaseArmC (fun mst sk => m5RegisterB false mst sk))

/-! ## §4. Checkers & `canonPrfHmacC` Transfer Lemmas -/

@[expose] def checkCpaInitB (mode : AnsMode) (B_byte : Lin10) (st : VShp)
    (c : Comp pqAtomicOps pqPrfHmacIface [.unit] (.prod .unit m5CpaShadowStHTy)) : Bool :=
  let r := evalCompShp false mode B_byte B_mk0 B_dom0 B_byte B_byte L_list0 N_nat0 [.fixed] c
  r.1 && leShp (sndShp r.2) st

@[expose] def checkCpaChDoneB (mode : AnsMode) (st_in chOut : VShp)
    (c : Comp pqAtomicOps pqPrfHmacIface [m5CpaShadowStHTy, .bool] m5CpaChOutAtomTy) : Bool :=
  let r := evalCompShp false mode B_byte0 B_mk0 B_dom0
    (if mode == .worst then B_ad_worst else B_ad_short) B_byte0 L_list0 N_nat0 [st_in, .fixed] c
  r.1 && leShp r.2 chOut

@[expose] def checkCpaResumeWorstB (st_in pay_in y_in st_out : VShp) (B_resp : Lin10) (capResp : Nat)
    {S : Setup}
    (c : Comp pqAtomicOps pqPrfHmacIface [m5CpaShadowStHTy, m5CpaPayloadAtomTy, .opt (PB authMaxWireLen)]
      (.prod (authCodec S).R m5CpaShadowStHTy)) : Bool :=
  let r := evalCompShp false .worst B_byte0 B_mk0 B_dom0 B_ad_worst B_byte0 L_list0 N_nat0
    [st_in, pay_in, y_in] c
  match r.2 with
  | .prod rShp sOut =>
      r.1 && leShp sOut st_out && shpFitsB B_resp L_list0 N_nat0 rShp && checkRespShpB capResp rShp
  | _ => false

@[expose] def checkCpaResumeShortB (st_in pay_in y_in st_out : VShp) (B_resp : Lin10)
    {S : Setup}
    (c : Comp pqAtomicOps pqPrfHmacIface [m5CpaShadowStHTy, m5CpaPayloadAtomTy, .opt (PB authMaxWireLen)]
      (.prod (authCodec S).R m5CpaShadowStHTy)) : Bool :=
  let r := evalCompShp false .short B_byte0 B_mk0 B_dom0 B_ad_short B_byte0 L_list0 N_nat0
    [st_in, pay_in, y_in] c
  match r.2 with
  | .prod rShp sOut =>
      r.1 && leShp sOut st_out && shpFitsB B_resp L_list0 N_nat0 rShp
  | _ => false

@[expose] def checkCpaFinB (mode : AnsMode) (B_byte B_arg : Lin10) (st_in y_in : VShp)
    (c : Comp pqAtomicOps pqPrfHmacIface [m5CpaShadowStHTy, .bool, .opt (PB authMaxWireLen)] .bool) : Bool :=
  (evalCompShp false mode B_byte B_mk0 B_dom0 B_byte B_arg L_list0 N_nat0 [st_in, .fixed, y_in] c).1

@[expose] def checkCpaArmWorstRespB (st_in st_out : VShp) (B_resp : Lin10) (capResp : Nat)
    (argShp : VShp) {argT : Ty pqAtomicSig} {S : Setup}
    (c : Comp pqAtomicOps pqPrfHmacIface [argT, m5CpaShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R m5CpaShadowStHTy)) : Bool :=
  let r := evalCompShp false .worst B_byte0 B_mk0 B_dom0 B_ad_worst B_byte0 L_list0 N_nat0
    [argShp, st_in, qFullShp] c
  match r.2 with
  | .prod rShp sOut =>
      r.1 && leShp sOut st_out && shpFitsB B_resp L_list0 N_nat0 rShp && checkRespShpB capResp rShp
  | _ => false

@[expose] def checkCpaArmShortB (st_in st_out : VShp) (B_resp : Lin10)
    (argShp : VShp) {argT : Ty pqAtomicSig} {S : Setup}
    (c : Comp pqAtomicOps pqPrfHmacIface [argT, m5CpaShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R m5CpaShadowStHTy)) : Bool :=
  let r := evalCompShp false .short B_byte0 B_mk0 B_dom0 B_ad_short B_byte0 L_list0 N_nat0
    [argShp, st_in, qFullShp] c
  match r.2 with
  | .prod rShp sOut =>
      r.1 && leShp sOut st_out && shpFitsB B_resp L_list0 N_nat0 rShp
  | _ => false

@[expose] def checkCpaSendPreWorstB (st_in st_outL chOut pay_out st_outR : VShp)
    (B_resp : Lin10) (capResp : Nat) {S : Setup}
    (c : Comp pqAtomicOps pqPrfHmacIface [authSendQAtomicTy, m5CpaShadowStHTy, (authCodec S).Q]
      m5CpaPreAtomHTy) : Bool :=
  let r := evalCompShp false .worst B_byte0 B_mk0 B_dom0 B_ad_worst B_byte0 L_list0 N_nat0
    [qSendArgShp, st_in, qFullShp] c
  match r.2 with
  | .sum (.prod rShp sL) (.prod chS (.prod payS sR)) =>
      r.1 && leShp sL st_outL && shpFitsB B_resp L_list0 N_nat0 rShp &&
        checkRespShpB capResp rShp && leShp chS chOut && leShp payS pay_out && leShp sR st_outR
  | _ => false

@[expose] def checkCpaSendPreShortB (st_in st_outL chOut pay_out st_outR : VShp)
    (B_resp : Lin10) {S : Setup}
    (c : Comp pqAtomicOps pqPrfHmacIface [authSendQAtomicTy, m5CpaShadowStHTy, (authCodec S).Q]
      m5CpaPreAtomHTy) : Bool :=
  let r := evalCompShp false .short B_byte0 B_mk0 B_dom0 B_ad_short B_byte0 L_list0 N_nat0
    [qSendArgShp, st_in, qFullShp] c
  match r.2 with
  | .sum (.prod rShp sL) (.prod chS (.prod payS sR)) =>
      r.1 && leShp sL st_outL && shpFitsB B_resp L_list0 N_nat0 rShp &&
        leShp chS chOut && leShp payS pay_out && leShp sR st_outR
  | _ => false

theorem checkCpaInitB_canon {mode : AnsMode} (hmode : mode = .worst ∨ mode = .short)
    {B_byte : Lin10} {st : VShp}
    {c : Comp pqAtomicOps pqPrfHmacIface [.unit] (.prod .unit m5CpaShadowStHTy)}
    (hq : queriesInTightB c = true) (hok : checkCpaInitB mode B_byte st c = true) :
    checkCpaInitB mode B_byte st (canonPrfHmacC tightWidths c) = true := by
  have h1 : (evalCompShp false mode B_byte B_mk0 B_dom0 B_byte B_byte L_list0 N_nat0
      [.fixed] c).1 = true := by
    simp only [checkCpaInitB, Bool.and_eq_true] at hok; exact hok.1
  have hEq := evalCompShp_canonPrfHmacC tightWidths hmode c false [.fixed]
    (queriesIn_of_queriesInTightB c hq) h1
  dsimp only [checkCpaInitB] at hok ⊢; rwa [hEq]

theorem checkCpaChDoneB_canon {mode : AnsMode} (hmode : mode = .worst ∨ mode = .short)
    {st_in chOut : VShp}
    {c : Comp pqAtomicOps pqPrfHmacIface [m5CpaShadowStHTy, .bool] m5CpaChOutAtomTy}
    (hq : queriesInTightB c = true) (hok : checkCpaChDoneB mode st_in chOut c = true) :
    checkCpaChDoneB mode st_in chOut (canonPrfHmacC tightWidths c) = true := by
  have h1 : (evalCompShp false mode B_byte0 B_mk0 B_dom0
      (if mode == .worst then B_ad_worst else B_ad_short) B_byte0 L_list0 N_nat0
      [st_in, .fixed] c).1 = true := by
    simp only [checkCpaChDoneB, Bool.and_eq_true] at hok; exact hok.1
  have hEq := evalCompShp_canonPrfHmacC tightWidths hmode c false [st_in, .fixed]
    (queriesIn_of_queriesInTightB c hq) h1
  dsimp only [checkCpaChDoneB] at hok ⊢; rwa [hEq]

theorem checkCpaResumeWorstB_canon {st_in pay_in y_in st_out : VShp} {B_resp : Lin10}
    {capResp : Nat} {S : Setup}
    {c : Comp pqAtomicOps pqPrfHmacIface [m5CpaShadowStHTy, m5CpaPayloadAtomTy, .opt (PB authMaxWireLen)]
      (.prod (authCodec S).R m5CpaShadowStHTy)}
    (hq : queriesInTightB c = true)
    (hok : checkCpaResumeWorstB st_in pay_in y_in st_out B_resp capResp c = true) :
    checkCpaResumeWorstB st_in pay_in y_in st_out B_resp capResp (canonPrfHmacC tightWidths c) = true := by
  have h1 : (evalCompShp false .worst B_byte0 B_mk0 B_dom0 B_ad_worst B_byte0 L_list0 N_nat0
      [st_in, pay_in, y_in] c).1 = true := by
    dsimp only [checkCpaResumeWorstB] at hok; split at hok
    · simp only [Bool.and_eq_true] at hok; exact hok.1.1.1
    · exact Bool.noConfusion hok
  have hEq := evalCompShp_canonPrfHmacC tightWidths (Or.inl rfl) c false [st_in, pay_in, y_in]
    (queriesIn_of_queriesInTightB c hq) h1
  dsimp only [checkCpaResumeWorstB] at hok ⊢; rwa [hEq]

theorem checkCpaResumeShortB_canon {st_in pay_in y_in st_out : VShp} {B_resp : Lin10} {S : Setup}
    {c : Comp pqAtomicOps pqPrfHmacIface [m5CpaShadowStHTy, m5CpaPayloadAtomTy, .opt (PB authMaxWireLen)]
      (.prod (authCodec S).R m5CpaShadowStHTy)}
    (hq : queriesInTightB c = true)
    (hok : checkCpaResumeShortB st_in pay_in y_in st_out B_resp c = true) :
    checkCpaResumeShortB st_in pay_in y_in st_out B_resp (canonPrfHmacC tightWidths c) = true := by
  have h1 : (evalCompShp false .short B_byte0 B_mk0 B_dom0 B_ad_short B_byte0 L_list0 N_nat0
      [st_in, pay_in, y_in] c).1 = true := by
    dsimp only [checkCpaResumeShortB] at hok; split at hok
    · simp only [Bool.and_eq_true] at hok; exact hok.1.1
    · exact Bool.noConfusion hok
  have hEq := evalCompShp_canonPrfHmacC tightWidths (Or.inr rfl) c false [st_in, pay_in, y_in]
    (queriesIn_of_queriesInTightB c hq) h1
  dsimp only [checkCpaResumeShortB] at hok ⊢; rwa [hEq]

theorem checkCpaFinB_canon {mode : AnsMode} (hmode : mode = .worst ∨ mode = .short)
    {B_byte B_arg : Lin10} {st_in y_in : VShp}
    {c : Comp pqAtomicOps pqPrfHmacIface [m5CpaShadowStHTy, .bool, .opt (PB authMaxWireLen)] .bool}
    (hq : queriesInTightB c = true) (hok : checkCpaFinB mode B_byte B_arg st_in y_in c = true) :
    checkCpaFinB mode B_byte B_arg st_in y_in (canonPrfHmacC tightWidths c) = true := by
  have hEq := evalCompShp_canonPrfHmacC tightWidths hmode c false [st_in, .fixed, y_in]
    (queriesIn_of_queriesInTightB c hq) hok
  dsimp only [checkCpaFinB] at hok ⊢; rwa [hEq]

theorem checkCpaArmWorstRespB_canon {st_in st_out : VShp} {B_resp : Lin10} {capResp : Nat}
    {argShp : VShp} {argT : Ty pqAtomicSig} {S : Setup}
    {c : Comp pqAtomicOps pqPrfHmacIface [argT, m5CpaShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R m5CpaShadowStHTy)}
    (hq : queriesInTightB c = true)
    (hok : checkCpaArmWorstRespB st_in st_out B_resp capResp argShp c = true) :
    checkCpaArmWorstRespB st_in st_out B_resp capResp argShp (canonPrfHmacC tightWidths c) = true := by
  have h1 : (evalCompShp false .worst B_byte0 B_mk0 B_dom0 B_ad_worst B_byte0 L_list0 N_nat0
      [argShp, st_in, qFullShp] c).1 = true := by
    dsimp only [checkCpaArmWorstRespB] at hok; split at hok
    · simp only [Bool.and_eq_true] at hok; exact hok.1.1.1
    · exact Bool.noConfusion hok
  have hEq := evalCompShp_canonPrfHmacC tightWidths (Or.inl rfl) c false [argShp, st_in, qFullShp]
    (queriesIn_of_queriesInTightB c hq) h1
  dsimp only [checkCpaArmWorstRespB] at hok ⊢; rwa [hEq]

theorem checkCpaArmShortB_canon {st_in st_out : VShp} {B_resp : Lin10}
    {argShp : VShp} {argT : Ty pqAtomicSig} {S : Setup}
    {c : Comp pqAtomicOps pqPrfHmacIface [argT, m5CpaShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R m5CpaShadowStHTy)}
    (hq : queriesInTightB c = true)
    (hok : checkCpaArmShortB st_in st_out B_resp argShp c = true) :
    checkCpaArmShortB st_in st_out B_resp argShp (canonPrfHmacC tightWidths c) = true := by
  have h1 : (evalCompShp false .short B_byte0 B_mk0 B_dom0 B_ad_short B_byte0 L_list0 N_nat0
      [argShp, st_in, qFullShp] c).1 = true := by
    dsimp only [checkCpaArmShortB] at hok; split at hok
    · simp only [Bool.and_eq_true] at hok; exact hok.1.1
    · exact Bool.noConfusion hok
  have hEq := evalCompShp_canonPrfHmacC tightWidths (Or.inr rfl) c false [argShp, st_in, qFullShp]
    (queriesIn_of_queriesInTightB c hq) h1
  dsimp only [checkCpaArmShortB] at hok ⊢; rwa [hEq]

theorem checkCpaSendPreWorstB_canon {st_in st_outL chOut pay_out st_outR : VShp}
    {B_resp : Lin10} {capResp : Nat} {S : Setup}
    {c : Comp pqAtomicOps pqPrfHmacIface [authSendQAtomicTy, m5CpaShadowStHTy, (authCodec S).Q]
      m5CpaPreAtomHTy}
    (hq : queriesInTightB c = true)
    (hok : checkCpaSendPreWorstB st_in st_outL chOut pay_out st_outR B_resp capResp c = true) :
    checkCpaSendPreWorstB st_in st_outL chOut pay_out st_outR B_resp capResp
      (canonPrfHmacC tightWidths c) = true := by
  have h1 : (evalCompShp false .worst B_byte0 B_mk0 B_dom0 B_ad_worst B_byte0 L_list0 N_nat0
      [qSendArgShp, st_in, qFullShp] c).1 = true := by
    dsimp only [checkCpaSendPreWorstB] at hok; split at hok
    · simp only [Bool.and_eq_true] at hok; exact hok.1.1.1.1.1.1
    · exact Bool.noConfusion hok
  have hEq := evalCompShp_canonPrfHmacC tightWidths (Or.inl rfl) c false [qSendArgShp, st_in, qFullShp]
    (queriesIn_of_queriesInTightB c hq) h1
  dsimp only [checkCpaSendPreWorstB] at hok ⊢; rwa [hEq]

theorem checkCpaSendPreShortB_canon {st_in st_outL chOut pay_out st_outR : VShp}
    {B_resp : Lin10} {S : Setup}
    {c : Comp pqAtomicOps pqPrfHmacIface [authSendQAtomicTy, m5CpaShadowStHTy, (authCodec S).Q]
      m5CpaPreAtomHTy}
    (hq : queriesInTightB c = true)
    (hok : checkCpaSendPreShortB st_in st_outL chOut pay_out st_outR B_resp c = true) :
    checkCpaSendPreShortB st_in st_outL chOut pay_out st_outR B_resp
      (canonPrfHmacC tightWidths c) = true := by
  have h1 : (evalCompShp false .short B_byte0 B_mk0 B_dom0 B_ad_short B_byte0 L_list0 N_nat0
      [qSendArgShp, st_in, qFullShp] c).1 = true := by
    dsimp only [checkCpaSendPreShortB] at hok; split at hok
    · simp only [Bool.and_eq_true] at hok; exact hok.1.1.1.1.1
    · exact Bool.noConfusion hok
  have hEq := evalCompShp_canonPrfHmacC tightWidths (Or.inr rfl) c false [qSendArgShp, st_in, qFullShp]
    (queriesIn_of_queriesInTightB c hq) h1
  dsimp only [checkCpaSendPreShortB] at hok ⊢; rwa [hEq]

/-! ## §5. Kernel-Checked `queriesInTightB` & `.worst`+`respMax` Certificates -/

theorem m5CpaNonStep_queriesInTightB (S : Setup) (b : QueryBudget) (F : AuthKindFuels) :
    queriesInTightB (liftPrimToHmC (cpaM5KindInitHC S b)) = true ∧
    queriesInTightB (liftPrimToHmC cpaM5KindChDoneHC) = true ∧
    queriesInTightB (liftPrimToHmC (cpaM5KindResumeHC S)) = true ∧
    queriesInTightB (liftPrimToHmC (cpaM5KindFinishHC S F)) = true := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals (as_aux_lemma => kernel_rfl)

theorem m5CpaArms_queriesInTightB (S : Setup) (F : AuthKindFuels) :
    queriesInTightB (liftPrimToHmC (cpaM5Arm1 S F)) = true ∧
    queriesInTightB (liftPrimToHmC (cpaM5Arm2 S F)) = true ∧
    queriesInTightB (liftPrimToHmC (cpaM5Arm3 S F)) = true ∧
    queriesInTightB (liftPrimToHmC (cpaM5Arm4 S F)) = true ∧
    queriesInTightB (liftPrimToHmC (cpaM5Arm5Pre S F)) = true ∧
    queriesInTightB (liftPrimToHmC (cpaM5Arm6Pre S F)) = true ∧
    queriesInTightB (liftPrimToHmC (cpaM5Arm5Post S F)) = true ∧
    queriesInTightB (liftPrimToHmC (cpaM5Arm6Post S F)) = true ∧
    queriesInTightB (liftPrimToHmC (cpaM5Arm7 S F)) = true ∧
    queriesInTightB (liftPrimToHmC (cpaM5Arm8 S F)) = true ∧
    queriesInTightB (liftPrimToHmC (cpaM5Arm9 S F)) = true ∧
    queriesInTightB (liftPrimToHmC (cpaM5Arm10 S F)) = true ∧
    queriesInTightB (liftPrimToHmC (cpaM5Arm11 S)) = true ∧
    queriesInTightB (liftPrimToHmC (cpaM5Arm12 S)) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (as_aux_lemma => kernel_rfl)

private theorem m5CpaChDone_raw_worst_ok :
    checkCpaChDoneB .worst cpaM5FpS cpaChOutS (liftPrimToHmC cpaM5KindChDoneHC) = true := by
  as_aux_lemma => kernel_rfl

private theorem m5CpaResume_raw_worst_ok (S : Setup) :
    checkCpaResumeWorstB cpaM5FpS cpaM5PayS cpaYInS (shiftU0Shp cpaM5FpS)
      B_resp_on_worst 67110912 (liftPrimToHmC (cpaM5KindResumeHC S)) = true := by
  as_aux_lemma => kernel_rfl

private theorem m5CpaFinish_raw_worst_ok (S : Setup) (F : AuthKindFuels) :
    checkCpaFinB .worst B_pend_expr B_pend_arg cpaM5FpS cpaYInS
      (liftPrimToHmC (cpaM5KindFinishHC S F)) = true := by
  as_aux_lemma => kernel_rfl

theorem m5CpaNonStep_worst_ok (S : Setup) (b : QueryBudget) (F : AuthKindFuels) :
    checkCpaChDoneB .worst cpaM5FpS cpaChOutS
      (canonPrfHmacC tightWidths (liftPrimToHmC cpaM5KindChDoneHC)) = true ∧
    checkCpaResumeWorstB cpaM5FpS cpaM5PayS cpaYInS (shiftU0Shp cpaM5FpS)
      B_resp_on_worst 67110912
      (canonPrfHmacC tightWidths (liftPrimToHmC (cpaM5KindResumeHC S))) = true ∧
    checkCpaFinB .worst B_pend_expr B_pend_arg cpaM5FpS cpaYInS
      (canonPrfHmacC tightWidths (liftPrimToHmC (cpaM5KindFinishHC S F))) = true := by
  obtain ⟨_, qCD, qRes, qFin⟩ := m5CpaNonStep_queriesInTightB S b F
  exact ⟨checkCpaChDoneB_canon (Or.inl rfl) qCD m5CpaChDone_raw_worst_ok,
    checkCpaResumeWorstB_canon qRes (m5CpaResume_raw_worst_ok S),
    checkCpaFinB_canon (Or.inl rfl) qFin (m5CpaFinish_raw_worst_ok S F)⟩

private theorem m5CpaArms_light_raw_worst_ok (S : Setup) (F : AuthKindFuels) :
    let s1 := shiftU0Shp cpaM5FpS
    let s2 := shiftU1Shp cpaM5FpS
    checkCpaArmWorstRespB cpaM5FpS s1 B_resp_off_worst 67110912 nat32Shp (liftPrimToHmC (cpaM5Arm1 S F)) = true ∧
    checkCpaArmWorstRespB cpaM5FpS s1 B_resp_off_worst 67110912 nat32Shp (liftPrimToHmC (cpaM5Arm2 S F)) = true ∧
    checkCpaArmWorstRespB cpaM5FpS s1 B_resp_off_worst 67110912 (.prod nat32Shp nat32Shp) (liftPrimToHmC (cpaM5Arm3 S F)) = true ∧
    checkCpaArmWorstRespB cpaM5FpS s1 B_resp_off_worst 67110912 (.prod nat32Shp (.prod nat32Shp nat32Shp)) (liftPrimToHmC (cpaM5Arm4 S F)) = true ∧
    checkCpaArmWorstRespB cpaM5FpS s2 B_resp_ro32 3000 (.bytes (Lin10.wireW 1)) (liftPrimToHmC (cpaM5Arm9 S F)) = true ∧
    checkCpaArmWorstRespB cpaM5FpS s2 B_resp_ro32 3000 (.prod (.bytes (Lin10.wireW 1)) (.bytes (Lin10.wireW 1))) (liftPrimToHmC (cpaM5Arm10 S F)) = true ∧
    checkCpaArmWorstRespB cpaM5FpS s1 B_resp_off_worst 67110912 .fixed (liftPrimToHmC (cpaM5Arm11 S)) = true ∧
    checkCpaArmWorstRespB cpaM5FpS s1 B_resp_off_worst 67110912 (.bytes (Lin10.wireW 1)) (liftPrimToHmC (cpaM5Arm12 S)) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (as_aux_lemma => kernel_rfl)

private theorem m5CpaArm5Pre_raw_worst_ok (S : Setup) (F : AuthKindFuels) :
    checkCpaSendPreWorstB cpaM5FpS (shiftU0Shp cpaM5FpS) cpaChOutS cpaM5PayS cpaM5FpS
      B_resp_on_worst 67110912 (liftPrimToHmC (cpaM5Arm5Pre S F)) = true := by
  as_aux_lemma => kernel_rfl

private theorem m5CpaArm6Pre_raw_worst_ok (S : Setup) (F : AuthKindFuels) :
    checkCpaSendPreWorstB cpaM5FpS (shiftU0Shp cpaM5FpS) cpaChOutS cpaM5PayS cpaM5FpS
      B_resp_on_worst 67110912 (liftPrimToHmC (cpaM5Arm6Pre S F)) = true := by
  as_aux_lemma => kernel_rfl

private theorem m5CpaArm5Post_raw_worst_ok (S : Setup) (F : AuthKindFuels) :
    checkCpaArmWorstRespB cpaM5FpS (shiftU0Shp cpaM5FpS) B_resp_on_worst 67110912
      qSendArgShp (liftPrimToHmC (cpaM5Arm5Post S F)) = true := by
  as_aux_lemma => kernel_rfl

private theorem m5CpaArm6Post_raw_worst_ok (S : Setup) (F : AuthKindFuels) :
    checkCpaArmWorstRespB cpaM5FpS (shiftU0Shp cpaM5FpS) B_resp_on_worst 67110912
      qSendArgShp (liftPrimToHmC (cpaM5Arm6Post S F)) = true := by
  as_aux_lemma => kernel_rfl

private theorem m5CpaArm7_raw_worst_ok (S : Setup) (F : AuthKindFuels) :
    checkCpaArmWorstRespB cpaM5FpS (shiftU0Shp cpaM5FpS) B_resp_on_worst 67110912
      qRecvArgShp (liftPrimToHmC (cpaM5Arm7 S F)) = true := by
  as_aux_lemma => kernel_rfl

private theorem m5CpaArm8_raw_worst_ok (S : Setup) (F : AuthKindFuels) :
    checkCpaArmWorstRespB cpaM5FpS (shiftU0Shp cpaM5FpS) B_resp_on_worst 67110912
      qRecvArgShp (liftPrimToHmC (cpaM5Arm8 S F)) = true := by
  as_aux_lemma => kernel_rfl

theorem m5CpaArms_worst_ok (S : Setup) (F : AuthKindFuels) :
    let s1 := shiftU0Shp cpaM5FpS
    let s2 := shiftU1Shp cpaM5FpS
    checkCpaArmWorstRespB cpaM5FpS s1 B_resp_off_worst 67110912 nat32Shp (canonPrfHmacC tightWidths (liftPrimToHmC (cpaM5Arm1 S F))) = true ∧
    checkCpaArmWorstRespB cpaM5FpS s1 B_resp_off_worst 67110912 nat32Shp (canonPrfHmacC tightWidths (liftPrimToHmC (cpaM5Arm2 S F))) = true ∧
    checkCpaArmWorstRespB cpaM5FpS s1 B_resp_off_worst 67110912 (.prod nat32Shp nat32Shp) (canonPrfHmacC tightWidths (liftPrimToHmC (cpaM5Arm3 S F))) = true ∧
    checkCpaArmWorstRespB cpaM5FpS s1 B_resp_off_worst 67110912 (.prod nat32Shp (.prod nat32Shp nat32Shp)) (canonPrfHmacC tightWidths (liftPrimToHmC (cpaM5Arm4 S F))) = true ∧
    checkCpaSendPreWorstB cpaM5FpS s1 cpaChOutS cpaM5PayS cpaM5FpS B_resp_on_worst 67110912 (canonPrfHmacC tightWidths (liftPrimToHmC (cpaM5Arm5Pre S F))) = true ∧
    checkCpaSendPreWorstB cpaM5FpS s1 cpaChOutS cpaM5PayS cpaM5FpS B_resp_on_worst 67110912 (canonPrfHmacC tightWidths (liftPrimToHmC (cpaM5Arm6Pre S F))) = true ∧
    checkCpaArmWorstRespB cpaM5FpS s1 B_resp_on_worst 67110912 qSendArgShp (canonPrfHmacC tightWidths (liftPrimToHmC (cpaM5Arm5Post S F))) = true ∧
    checkCpaArmWorstRespB cpaM5FpS s1 B_resp_on_worst 67110912 qSendArgShp (canonPrfHmacC tightWidths (liftPrimToHmC (cpaM5Arm6Post S F))) = true ∧
    checkCpaArmWorstRespB cpaM5FpS s1 B_resp_on_worst 67110912 qRecvArgShp (canonPrfHmacC tightWidths (liftPrimToHmC (cpaM5Arm7 S F))) = true ∧
    checkCpaArmWorstRespB cpaM5FpS s1 B_resp_on_worst 67110912 qRecvArgShp (canonPrfHmacC tightWidths (liftPrimToHmC (cpaM5Arm8 S F))) = true ∧
    checkCpaArmWorstRespB cpaM5FpS s2 B_resp_ro32 3000 (.bytes (Lin10.wireW 1)) (canonPrfHmacC tightWidths (liftPrimToHmC (cpaM5Arm9 S F))) = true ∧
    checkCpaArmWorstRespB cpaM5FpS s2 B_resp_ro32 3000 (.prod (.bytes (Lin10.wireW 1)) (.bytes (Lin10.wireW 1))) (canonPrfHmacC tightWidths (liftPrimToHmC (cpaM5Arm10 S F))) = true ∧
    checkCpaArmWorstRespB cpaM5FpS s1 B_resp_off_worst 67110912 .fixed (canonPrfHmacC tightWidths (liftPrimToHmC (cpaM5Arm11 S))) = true ∧
    checkCpaArmWorstRespB cpaM5FpS s1 B_resp_off_worst 67110912 (.bytes (Lin10.wireW 1)) (canonPrfHmacC tightWidths (liftPrimToHmC (cpaM5Arm12 S))) = true := by
  obtain ⟨q1, q2, q3, q4, q5p, q6p, q5q, q6q, q7, q8, q9, q10, q11, q12⟩ := m5CpaArms_queriesInTightB S F
  obtain ⟨r1, r2, r3, r4, r9, r10, r11, r12⟩ := m5CpaArms_light_raw_worst_ok S F
  exact ⟨checkCpaArmWorstRespB_canon q1 r1, checkCpaArmWorstRespB_canon q2 r2,
    checkCpaArmWorstRespB_canon q3 r3, checkCpaArmWorstRespB_canon q4 r4,
    checkCpaSendPreWorstB_canon q5p (m5CpaArm5Pre_raw_worst_ok S F),
    checkCpaSendPreWorstB_canon q6p (m5CpaArm6Pre_raw_worst_ok S F),
    checkCpaArmWorstRespB_canon q5q (m5CpaArm5Post_raw_worst_ok S F),
    checkCpaArmWorstRespB_canon q6q (m5CpaArm6Post_raw_worst_ok S F),
    checkCpaArmWorstRespB_canon q7 (m5CpaArm7_raw_worst_ok S F),
    checkCpaArmWorstRespB_canon q8 (m5CpaArm8_raw_worst_ok S F),
    checkCpaArmWorstRespB_canon q9 r9, checkCpaArmWorstRespB_canon q10 r10,
    checkCpaArmWorstRespB_canon q11 r11, checkCpaArmWorstRespB_canon q12 r12⟩

/-! ## §6. Shared 2-Kind CPA State & Payload Invariants (`CpaM5Reach2`, `CpaM5PayOK`) -/

@[expose] def cpaM5BaseParams (S : Setup) (b : QueryBudget) (q_cap c0 c1 : Nat) : EvalParams :=
  { u0 := c0, u1 := c1, N0 := cpaM5N0 S b,
    w1 := 0, w2 := 0, w3 := 0, w4 := 0,
    W0 := q_cap / 9, r0 := 0, r1 := 0 }

@[expose] def CpaM5Reach2 (S : Setup) (b : QueryBudget) (q_cap c0 c1 : Nat)
    (s : m5CpaShadowStHTy.denote) : Prop :=
  VShpOK (cpaM5BaseParams S b q_cap c0 c1) m5CpaShadowStHTy s cpaM5FpS

@[expose] def CpaM5PayOK (S : Setup) (b : QueryBudget) (q_cap c0 c1 : Nat)
    (pay : m5CpaPayloadAtomTy.denote) : Prop :=
  VShpOK (cpaM5BaseParams S b q_cap c0 c1) m5CpaPayloadAtomTy pay cpaM5PayS

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaReach
