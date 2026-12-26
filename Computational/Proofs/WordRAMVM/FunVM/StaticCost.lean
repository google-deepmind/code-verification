/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAMVM.FunVM.Syntax -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Compile -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.CompileOps -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.DriverBase -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.StaticSafety -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.WireCodec -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.WireCodecRT -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Lib.Avl -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.BudgetDom -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEntryEval -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKoskHelpers -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrWitnessProg -- proof-setup: allow-public-import

/-!
# Generic `FunVM` Static Cost Checker & Shared `SigDdhW` Driver Glue (`FunVM.StaticCost`)

Reusable static cost-analysis engine for `FunVM` programs and shared `SigDdhW` oracle-handler
lemmas, unifying both 2-handler relational cost lifting (`SigWitnessDriver`) and 1-handler
polynomial step bounding (`GdhWitnessDriver`):
1. `SameTree` / `OptRel` coupling and 1-handler diagonal bridge (`diag_of_support` / `support_of_diag`),
   plus `EvalOk` & `StaticSafety` wrapper lemmas.
2. Pure-statement evaluation, `q = 0` handler invariance, AVL purity, and oracle-swap helpers.
3. Variable-modification (`stmtWritesVar`), loop-cursor (`extractLoopCursor`), and list-accumulator
   (`checkAccBody`) analyses with `StmtRefines` preservation.
4. Unified `FValBytesLe`, `VmLayout`, `AbsKind` value lattice, generic `CostAlg` / `CostRelSpec`,
   `stepPureAtom`, `stepStmt`, `stepStmt_sound`, `buildTblAux_sound`, and `checkFnList_sound`.
5. Shared `SigDdhW` codec bounds, splitter-free `fvalToPrimQuery_eq` / `fvalToPrimSigDdhQuery_eq`,
   `fvalOracleResp2_primSigDdh`, and `Nat` / `AvlTree` / `FValNatOnly` utilities.
-/

set_option autoImplicit false

namespace Computational.Proofs.WordRAMVM.FunVM.StaticCost

open _root_.MainSecurity (BitCodec Fits ShortAnsAt wordsFor specAnsAt restrictAnsAt)
open _root_.SignalPqxdh (Setup Bytes PrimQuery DdhQuery KeyIndQuery primSpec)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32 primAnsBudget)
open Computational.Proofs.WordRAMVM.FunVM.Syntax (FVal FVar FEnv FStmt FFunc FProg FCost
  WireSchema OracleHandler evalFStmt evalFStmtStep mkCalleeEnv evalPureAtom fOptBind fOptMap
  sampleBytes sampleBytes_length evalFStmt_skip evalFStmt_seq evalFStmt_ifTrue_true
  evalFStmt_ifTrue_false evalFStmt_whileTrue_false evalFStmt_whileTrue_true evalFStmt_call)
open Computational.Proofs.WordRAMVM.FunVM.Compile (restrictOracleHandler)
open Computational.Proofs.WordRAMVM.FunVM.CompileOps (costLe)
open Computational.Proofs.WordRAMVM.FunVM.DriverBase (FunCallOk)
open Computational.Proofs.WordRAMVM.FunVM.StaticSafety (StaticCfg ValRegOk FValSmall
  FValSmallList FValNatOnly FValNatOnlyList FValOracleResp2 FValStateFields ProgStaticOk
  StmtRefines EvalOk needCallDepth addQCost mapAddQ evalOk_ret_typed funCallOk_of_evalOk_zero)
open Computational.Proofs.WordRAMVM.FunVM.WireCodec (encode encodeBranch_eq)
open Computational.Proofs.WordRAMVM.FunVM.WireCodecRT (encStepBase encStepPerBit decStepBase
  decStepPerBit decHeapBase decHeapPerBit decHeapBound)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Avl (AvlTree HasAvlFns)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto (primQueryToFVal primAnsToFVal
  primQueryTag primQueryPayToFVal primRespToFVal primQuerySchema primRespSchema
  primQueryBranches primAnsBranches fvalToPrimQuery fvalToOpt fvalToBytes fvalToMessageKeys
  messageKeysToFVal optToFVal drKeyToFVal seqList)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.BudgetDom (FValSmallLike
  prim_codec_bounds mem_support_map_iff')
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib (SigDdhW sigDdhAnsBudget
  primSigDdhQuerySchema primSigDdhRespSchema sigAndDdhQuerySchema sigAndDdhRespSchema
  primSigDdhQueryToFVal fvalToPrimSigDdhQuery fvalToSigAndDdhQuery fvalToSigQuery
  fvalToDdhQuery primSigDdhRespToFVal sigDdhQueryCap sigDdhAnsCap ddhQueryCap ddhAnsCap
  primSigDdhSpec_shortAnsAt_nonempty sigDdhOracleHandlerZero emitPrimSigDdhShort
  liftPrimOracleStmt shortAns_sigDdh_prim_iff shortAns_sigDdh_sig_len
  encode_primQuery_eq encode_primResp_eq)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg (avlBaseId keyIndQueryToFVal
  sessionIdToFVal preKeyBundleToFVal handshakeHdrToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase (evalPureBlock
  evalFStmt_of_evalPureBlock map_congr_support shortAns_bytes_len)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEntryEval (isRoQuery queryBytesLe)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKoskHelpers (EmitShort)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrWitnessProg (shcrMaxB shcrQMax shcrAMax)

public section

-- ============================================================================
-- Section 1: `SameTree`, `OptRel`, & `EvalOk` Utilities
-- ============================================================================

/-- Lockstep tree-shape coupling on `OracleComp` trees. -/
inductive SameTree {ι : Type} {spec : OracleSpec ι} {α β : Type}
    (R : α → β → Prop) : OracleComp spec α → OracleComp spec β → Prop
  | pure {a b} : R a b → SameTree R (.pure a) (.pure b)
  | liftBind {q : spec.Domain} {f : spec.Range q → OracleComp spec α}
      {g : spec.Range q → OracleComp spec β} :
      (∀ r, SameTree R (f r) (g r)) →
      SameTree R (.liftBind q f) (.liftBind q g)

theorem SameTree.refl {ι : Type} {spec : OracleSpec ι} {α : Type}
    {R : α → α → Prop} (hR : ∀ x, R x x) :
    ∀ (m : OracleComp spec α), SameTree R m m
  | .pure a => .pure (hR a)
  | .liftBind _ f => .liftBind (fun r => SameTree.refl hR (f r))

theorem SameTree.mono {ι : Type} {spec : OracleSpec ι} {α β : Type}
    {R R' : α → β → Prop} (hImp : ∀ a b, R a b → R' a b)
    {m1 : OracleComp spec α} {m2 : OracleComp spec β} (h : SameTree R m1 m2) :
    SameTree R' m1 m2 := by
  induction h with
  | pure hr => exact .pure (hImp _ _ hr)
  | liftBind _ ih => exact .liftBind ih

private theorem SameTree.bind {ι : Type} {spec : OracleSpec ι} {α β γ δ : Type}
    {R : α → β → Prop} {R' : γ → δ → Prop}
    {m1 : OracleComp spec α} {m2 : OracleComp spec β}
    {f : α → OracleComp spec γ} {g : β → OracleComp spec δ}
    (hm : SameTree R m1 m2) (hfg : ∀ a b, R a b → SameTree R' (f a) (g b)) :
    SameTree R' (m1 >>= f) (m2 >>= g) := by
  induction hm with
  | pure hr => exact hfg _ _ hr
  | liftBind _ ih => exact .liftBind ih

theorem SameTree.map {ι : Type} {spec : OracleSpec ι} {α β γ δ : Type}
    {R : γ → δ → Prop} {f : α → γ} {g : β → δ}
    {m1 : OracleComp spec α} {m2 : OracleComp spec β}
    (hm : SameTree (fun a b => R (f a) (g b)) m1 m2) :
    SameTree R (f <$> m1) (g <$> m2) := by
  induction hm with
  | pure hr => exact .pure hr
  | liftBind _ ih => exact .liftBind ih

theorem SameTree.add_support_left {ι : Type} {spec : OracleSpec ι} {α β : Type}
    {R : α → β → Prop} {m1 : OracleComp spec α} {m2 : OracleComp spec β}
    (h : SameTree R m1 m2) :
    SameTree (fun a b => a ∈ support m1 ∧ R a b) m1 m2 := by
  induction h with
  | pure hR => exact .pure ⟨by simp, hR⟩
  | liftBind _ ih =>
    exact .liftBind fun r => (ih r).mono fun _ _ ⟨hMem, hR⟩ =>
      ⟨PFunctor.FreeM.mem_support_liftBind.mpr ⟨r, hMem⟩, hR⟩

theorem freeM_map_map {ι : Type} {spec : OracleSpec ι} {α β γ : Type}
    (g : β → γ) (f : α → β) (m : OracleComp spec α) :
    g <$> (f <$> m) = (fun x => g (f x)) <$> m := by
  induction m with
  | pure _ => rfl
  | queryBind q k ih =>
    change PFunctor.FreeM.liftBind q (fun r => g <$> (f <$> k r)) =
      PFunctor.FreeM.liftBind q (fun r => (fun x => g (f x)) <$> k r)
    congr 1; funext r; exact ih r

private theorem SameTree.of_map_left {ι : Type} {spec : OracleSpec ι} {α β γ : Type}
    {f : α → β} {R : β → γ → Prop} {m : OracleComp spec α} {m2 : OracleComp spec γ}
    (h : SameTree R (f <$> m) m2) :
    ∃ m' : OracleComp spec (α × γ),
      Prod.fst <$> m' = m ∧ Prod.snd <$> m' = m2 ∧ ∀ p ∈ support m', R (f p.1) p.2 := by
  induction m generalizing m2 with
  | pure a =>
    cases h with
    | @pure _ b hr =>
      refine ⟨.pure (a, b), rfl, rfl, ?_⟩
      intro p hp
      have hp' : p ∈ support (Pure.pure (a, b) : OracleComp spec (α × γ)) := hp
      simp only [support_pure, Set.mem_singleton_iff] at hp'
      subst hp'; exact hr
  | queryBind q k ih =>
    cases h with
    | @liftBind _ _ g hg =>
      have hEx : ∀ r, ∃ mr : OracleComp spec (α × γ),
          Prod.fst <$> mr = k r ∧ Prod.snd <$> mr = g r ∧ ∀ p ∈ support mr, R (f p.1) p.2 :=
        fun r => ih r (hg r)
      choose mR hFst hSnd hSupp using hEx
      refine ⟨.liftBind q mR, ?_, ?_, ?_⟩
      · change PFunctor.FreeM.liftBind q (fun r => Prod.fst <$> mR r) = .liftBind q k
        congr 1; funext r; exact hFst r
      · change PFunctor.FreeM.liftBind q (fun r => Prod.snd <$> mR r) = .liftBind q g
        congr 1; funext r; exact hSnd r
      · intro p hp
        rw [PFunctor.FreeM.mem_support_liftBind] at hp
        rcases hp with ⟨r, hr⟩
        exact hSupp r p hr

private theorem support_nonempty_freeM {ι : Type} {spec : OracleSpec ι}
    (hNE : ∀ q : spec.Domain, Nonempty (spec.Range q)) {α : Type} (m : OracleComp spec α) :
    (support m).Nonempty := by
  induction m with
  | pure a => exact ⟨a, by simp⟩
  | queryBind q _ ih =>
    let ⟨r⟩ := hNE q
    let ⟨x, hx⟩ := ih r
    exact ⟨x, PFunctor.FreeM.mem_support_liftBind.mpr ⟨r, hx⟩⟩

private theorem bind_eq_of_support {ι : Type} {W : OracleSpec ι} {α β : Type}
    {m : OracleComp W α} {k1 k2 : α → OracleComp W β}
    (h : ∀ a ∈ support m, k1 a = k2 a) :
    (m >>= k1) = (m >>= k2) := by
  induction m with
  | pure a => exact h a (by simp)
  | queryBind q f ih =>
    change OracleComp.queryBind q (fun u => f u >>= k1) =
           OracleComp.queryBind q (fun u => f u >>= k2)
    congr 1; funext u
    exact ih u (fun a ha => h a (PFunctor.FreeM.mem_support_liftBind.mpr ⟨u, ha⟩))

/-- Relational postcondition on `Option (FEnv × FCost)` outputs of `evalFStmt`. -/
@[expose] def OptRel (P : FEnv → FCost → FCost → Prop) :
    Option (FEnv × FCost) → Option (FEnv × FCost) → Prop
  | none, none => True
  | some (e0, c0), some (e1, c1) => e1 = e0 ∧ P e0 c0 c1
  | _, _ => False

theorem SameTree.fOptMap {ι : Type} {W : OracleSpec ι}
    {P Q : FEnv → FCost → FCost → Prop}
    {f1 f2 : FEnv × FCost → FEnv × FCost}
    {m1 m2 : OracleComp (unifSpec + W) (Option (FEnv × FCost))}
    (h : SameTree (OptRel P) m1 m2)
    (hStep : ∀ e c0 c1, P e c0 c1 →
      (f2 (e, c1)).1 = (f1 (e, c0)).1 ∧ Q (f1 (e, c0)).1 (f1 (e, c0)).2 (f2 (e, c1)).2) :
    SameTree (OptRel Q) (Syntax.fOptMap f1 m1) (Syntax.fOptMap f2 m2) := by
  unfold Syntax.fOptMap
  refine SameTree.bind h fun o1 o2 hO => ?_
  cases o1 with
  | none => cases o2 with | none => exact .pure trivial | some _ => exact False.elim hO
  | some p1 =>
    cases o2 with
    | none => exact False.elim hO
    | some p2 =>
      rcases p1 with ⟨e0, c0⟩; rcases p2 with ⟨e1, c1⟩
      rcases hO with ⟨rfl, hP⟩
      exact .pure (hStep e1 c0 c1 hP)

theorem SameTree.fOptBind {ι : Type} {W : OracleSpec ι}
    {P Q : FEnv → FCost → FCost → Prop}
    {m1 m2 : OracleComp (unifSpec + W) (Option (FEnv × FCost))}
    {k1 k2 : FEnv × FCost → OracleComp (unifSpec + W) (Option (FEnv × FCost))}
    (h : SameTree (OptRel P) m1 m2)
    (hK : ∀ e c0 c1, P e c0 c1 → SameTree (OptRel Q) (k1 (e, c0)) (k2 (e, c1))) :
    SameTree (OptRel Q) (Syntax.fOptBind m1 k1) (Syntax.fOptBind m2 k2) := by
  unfold Syntax.fOptBind
  refine SameTree.bind h fun o1 o2 hO => ?_
  cases o1 with
  | none => cases o2 with | none => exact .pure trivial | some _ => exact False.elim hO
  | some p1 =>
    cases o2 with
    | none => exact False.elim hO
    | some p2 =>
      rcases p1 with ⟨e0, c0⟩; rcases p2 with ⟨e1, c1⟩
      rcases hO with ⟨rfl, hP⟩
      exact hK e1 c0 c1 hP

theorem SameTree.diag_of_support {ι : Type} {W : OracleSpec ι}
    {P : FEnv → FCost → FCost → Prop}
    {m : OracleComp (unifSpec + W) (Option (FEnv × FCost))}
    (h : ∀ e c, some (e, c) ∈ support m → P e c c) :
    SameTree (OptRel P) m m := by
  refine (SameTree.add_support_left (SameTree.refl (fun _ => rfl) m)).mono fun o0 o1 ⟨hMem, hEq⟩ => ?_
  subst hEq
  cases o0 with
  | none => trivial
  | some ec => exact ⟨rfl, h ec.1 ec.2 hMem⟩

theorem SameTree.support_of_diag {ι : Type} {W : OracleSpec ι}
    {P : FEnv → FCost → FCost → Prop}
    {m : OracleComp (unifSpec + W) (Option (FEnv × FCost))}
    (h : SameTree (OptRel P) m m) {e : FEnv} {c : FCost}
    (hMem : some (e, c) ∈ support m) : P e c c := by
  induction m with
  | pure o =>
    cases h with
    | pure hR =>
      have hMem' : some (e, c) ∈ support (Pure.pure o : OracleComp (unifSpec + W) (Option (FEnv × FCost))) := hMem
      simp only [support_pure, Set.mem_singleton_iff] at hMem'
      subst hMem'
      exact hR.2
  | queryBind q f ih =>
    cases h with
    | liftBind hK =>
      rw [PFunctor.FreeM.mem_support_liftBind] at hMem
      rcases hMem with ⟨r, hr⟩
      exact ih r (hK r) hr

theorem SameTree.lift_evalOk {ι : Type} {W : OracleSpec ι}
    {oh0 oh1 : OracleHandler W} {p : FProg} {fuel : Nat} {s : FStmt} {env : FEnv}
    {α : Type} {comp : OracleComp (unifSpec + W) α}
    {post0 : α → FEnv → FCost → Prop} {P : FEnv → FCost → FCost → Prop}
    (hEv0 : EvalOk oh0 p fuel s env comp post0)
    (hST : SameTree (OptRel P) (evalFStmt oh0 p fuel s env) (evalFStmt oh1 p fuel s env)) :
    EvalOk oh1 p fuel s env comp (fun a e c1 => ∃ c0, post0 a e c0 ∧ P e c0 c1) := by
  rcases hEv0 with ⟨m0, hComp, hPost0, hEval0⟩
  rw [hEval0] at hST
  rcases SameTree.of_map_left hST with ⟨m', hFst, hSnd, hSupp⟩
  let g : (α × FEnv × FCost) × Option (FEnv × FCost) → α × FEnv × FCost :=
    fun p => (p.1.1, p.1.2.1, match p.2 with | some (_, c1) => c1 | none => {})
  refine ⟨g <$> m', ?_, ?_, ?_⟩
  · rw [freeM_map_map]
    have hEq : (fun x : (α × FEnv × FCost) × Option (FEnv × FCost) => (g x).1) =
        (fun x => Prod.fst (Prod.fst x)) := rfl
    rw [hEq, ← freeM_map_map, hFst, hComp]
  · intro u hu
    rw [mem_support_map_iff'] at hu
    rcases hu with ⟨⟨⟨a, e0, c0⟩, o1⟩, hMem, rfl⟩
    have hM0 : (a, e0, c0) ∈ support m0 := by
      rw [← hFst, mem_support_map_iff']
      exact ⟨((a, e0, c0), o1), hMem, rfl⟩
    have hRel := hSupp _ hMem
    cases o1 with
    | none => exact False.elim hRel
    | some p1 =>
      rcases p1 with ⟨e1, c1⟩
      rcases hRel with ⟨rfl, hP⟩
      exact ⟨c0, hPost0 _ hM0, hP⟩
  · rw [freeM_map_map, ← hSnd]
    symm
    refine map_congr_support fun p hMem => ?_
    rcases p with ⟨⟨a, e0, c0⟩, o1⟩
    have hRel := hSupp _ hMem
    cases o1 with
    | none => exact False.elim hRel
    | some p1 =>
      rcases p1 with ⟨e1, c1⟩
      rcases hRel with ⟨rfl, _⟩
      rfl

theorem mem_support_fOptBind_some {ι : Type} {W : OracleSpec ι} {α β : Type}
    {m : OracleComp (unifSpec + W) (Option α)}
    {k : α → OracleComp (unifSpec + W) (Option β)}
    {y : β} (h : some y ∈ support (fOptBind m k)) :
    ∃ x, some x ∈ support m ∧ some y ∈ support (k x) := by
  unfold fOptBind at h
  rw [mem_support_bind_iff] at h
  rcases h with ⟨o, ho, hk⟩
  cases o with
  | none => simp only [support_pure, Set.mem_singleton_iff] at hk; cases hk
  | some x => exact ⟨x, ho, hk⟩

theorem mem_support_fOptMap_some {ι : Type} {W : OracleSpec ι} {α β : Type}
    {f : α → β} {m : OracleComp (unifSpec + W) (Option α)}
    {y : β} (h : some y ∈ support (fOptMap f m)) :
    ∃ x, some x ∈ support m ∧ f x = y := by
  unfold fOptMap at h
  rw [mem_support_bind_iff] at h
  rcases h with ⟨o, ho, hf⟩
  cases o with
  | none => simp only [support_pure, Set.mem_singleton_iff] at hf; cases hf
  | some x =>
    simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hf
    exact ⟨x, ho, hf.symm⟩

theorem mem_support_of_eq {ι : Type} {spec : OracleSpec ι} {α : Type}
    {a b : OracleComp spec α} {x : α} (h : a = b) (hb : x ∈ support b) : x ∈ support a :=
  h ▸ hb

theorem evalOk_of_shcr {ι : Type} {W : OracleSpec ι} {oh : OracleHandler W}
    {p : FProg} {fuel : Nat} {s : FStmt} {env : FEnv}
    {α : Type} {comp : OracleComp (unifSpec + W) α} {post : α → FEnv → FCost → Prop}
    (h : Pqxdh.KeyInd.ShcrEvalBase.EvalOk oh p fuel s env comp post) :
    EvalOk oh p fuel s env comp post := h

theorem shcr_of_evalOk {ι : Type} {W : OracleSpec ι} {oh : OracleHandler W}
    {p : FProg} {fuel : Nat} {s : FStmt} {env : FEnv}
    {α : Type} {comp : OracleComp (unifSpec + W) α} {post : α → FEnv → FCost → Prop}
    (h : EvalOk oh p fuel s env comp post) :
    Pqxdh.KeyInd.ShcrEvalBase.EvalOk oh p fuel s env comp post := h

theorem evalOk_of_prog_eq {ι : Type} {W : OracleSpec ι} {oh : OracleHandler W}
    {p1 p2 : FProg} {fuel : Nat} {s : FStmt} {env : FEnv}
    {α : Type} {comp : OracleComp (unifSpec + W) α} {post : α → FEnv → FCost → Prop}
    (hEq : evalFStmt oh p1 fuel s env = evalFStmt oh p2 fuel s env)
    (h : Pqxdh.KeyInd.ShcrEvalBase.EvalOk oh p2 fuel s env comp post) :
    EvalOk oh p1 fuel s env comp post := by
  rcases h with ⟨m, h1, h2, h3⟩; exact ⟨m, h1, h2, hEq.trans h3⟩

theorem evalOk_of_oh_eq {ι : Type} {W : OracleSpec ι} {oh0 oh1 : OracleHandler W}
    {p : FProg} {fuel : Nat} {s : FStmt} {env : FEnv}
    {α : Type} {comp : OracleComp (unifSpec + W) α} {post : α → FEnv → FCost → Prop}
    (hEq : evalFStmt oh1 p fuel s env = evalFStmt oh0 p fuel s env)
    (h : EvalOk oh0 p fuel s env comp post) :
    EvalOk oh1 p fuel s env comp post := by
  rcases h with ⟨m, h1, h2, h3⟩; exact ⟨m, h1, h2, hEq.trans h3⟩

theorem evalOk_mono {ι : Type} {W : OracleSpec ι} {oh : OracleHandler W}
    {p : FProg} {fuel : Nat} {s : FStmt} {env : FEnv}
    {α : Type} {comp : OracleComp (unifSpec + W) α} {post1 post2 : α → FEnv → FCost → Prop}
    (h : EvalOk oh p fuel s env comp post1) (hImp : ∀ a e c, post1 a e c → post2 a e c) :
    EvalOk oh p fuel s env comp post2 := by
  rcases h with ⟨m, h1, h2, h3⟩
  exact ⟨m, h1, fun p hp => hImp p.1 p.2.1 p.2.2 (h2 p hp), h3⟩

theorem evalOk_restrict {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (ansBW : W.Domain → Nat) {oh : OracleHandler W} {p : FProg} {fuel : Nat}
    {s : FStmt} {env : FEnv} {α : Type} {comp : OracleComp (unifSpec + W) α}
    {post : α → FEnv → FCost → Prop}
    (h : Pqxdh.KeyInd.ShcrEvalBase.EvalOk oh p fuel s env comp post) :
    Pqxdh.KeyInd.ShcrEvalBase.EvalOk (restrictOracleHandler ansBW oh) p fuel s env
      (simulateQ (restrictAnsAt (spec := W) ansBW) comp) post := by
  rcases h with ⟨m, h1, h2, h3⟩
  refine ⟨simulateQ (restrictAnsAt (spec := W) ansBW) m, ?_, ?_, ?_⟩
  · rw [← simulateQ_map, h1]
  · intro x hx
    exact h2 x (Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.BudgetDom.mem_support_of_restrictAnsAt ansBW hx)
  · rw [← simulateQ_map, ← h3]
    exact (Compile.simulateQ_restrictAnsAt_evalFStmt ansBW oh p fuel s env).symm

theorem evalOk_ifTrue_true {ι : Type} {W : OracleSpec ι} {oh : OracleHandler W}
    {p : FProg} {fuel : Nat} {cond : FVar} {sT sE : FStmt} {env : FEnv}
    {α : Type} {comp : OracleComp (unifSpec + W) α} {post : α → FEnv → FCost → Prop}
    (hc : env cond = .bool true)
    (hT : EvalOk oh p fuel sT env comp (fun a e c => post a e ({ steps := 1 } + c))) :
    EvalOk oh p fuel (.ifTrue cond sT sE) env comp post := by
  rcases hT with ⟨m, h1, h2, h3⟩
  refine ⟨(fun x => (x.1, x.2.1, { steps := 1 } + x.2.2)) <$> m, ?_, ?_, ?_⟩
  · rw [freeM_map_map]; exact h1
  · intro x hx
    rw [mem_support_map_iff'] at hx
    rcases hx with ⟨y, hy, rfl⟩
    exact h2 y hy
  · rw [evalFStmt_ifTrue_true _ _ _ _ _ _ _ hc, h3, Syntax.fOptMap, freeM_map_map,
      map_eq_bind_pure_comp, map_eq_bind_pure_comp, bind_assoc]
    simp only [pure_bind, Function.comp_def]

theorem evalOk_ifTrue_false {ι : Type} {W : OracleSpec ι} {oh : OracleHandler W}
    {p : FProg} {fuel : Nat} {cond : FVar} {sT sE : FStmt} {env : FEnv}
    {α : Type} {comp : OracleComp (unifSpec + W) α} {post : α → FEnv → FCost → Prop}
    (hc : env cond = .bool false)
    (hE : EvalOk oh p fuel sE env comp (fun a e c => post a e ({ steps := 1 } + c))) :
    EvalOk oh p fuel (.ifTrue cond sT sE) env comp post := by
  rcases hE with ⟨m, h1, h2, h3⟩
  refine ⟨(fun x => (x.1, x.2.1, { steps := 1 } + x.2.2)) <$> m, ?_, ?_, ?_⟩
  · rw [freeM_map_map]; exact h1
  · intro x hx
    rw [mem_support_map_iff'] at hx
    rcases hx with ⟨y, hy, rfl⟩
    exact h2 y hy
  · rw [evalFStmt_ifTrue_false _ _ _ _ _ _ _ hc, h3, Syntax.fOptMap, freeM_map_map,
      map_eq_bind_pure_comp, map_eq_bind_pure_comp, bind_assoc]
    simp only [pure_bind, Function.comp_def]

theorem addQCost_zero_id (c : FCost) : addQCost 0 0 0 c = c := by
  cases c; simp [addQCost]

theorem mapAddQ_zero_eq_id : mapAddQ 0 0 0 = id := by
  funext x
  cases x with
  | none => rfl
  | some vc =>
    cases vc with
    | mk e c => simp only [mapAddQ, Option.map, id, addQCost_zero_id]

theorem prog_getElem_of_getElem? {p : FProg} {i : Nat} {fn : FFunc}
    (hi : i < Array.size p) (h : p[i]? = some fn) : p[i]'hi = fn := by
  have h1 := Array.getElem?_eq_getElem hi
  rw [h1] at h; exact Option.some.inj h

theorem prog_arity_of_getElem? {p : FProg} {i : Nat} {fn : FFunc}
    (hi : i < Array.size p) (h : p[i]? = some fn) : (p[i]'hi).arity = fn.arity :=
  congrArg FFunc.arity (prog_getElem_of_getElem? hi h)

theorem evalOk_ret_typed_of_getElem? {ιW : Type} {W : OracleSpec ιW}
    {cfg : StaticCfg} {w B0 M stepPerQ bulkPerQ heapPerQ H S_lim fuel callDepth fnId : Nat}
    {oh0 oh1 : OracleHandler W} {p : FProg} {fn : FFunc}
    (hProg : ProgStaticOk cfg w B0 M stepPerQ bulkPerQ heapPerQ oh0 oh1 p)
    (hFn : fnId < Array.size p) (hGet : p[fnId]? = some fn)
    (hGen : cfg.isGenericFnId fnId = true)
    {argVals : List FVal} {α : Type} {comp : OracleComp (unifSpec + W) α}
    {post : α → FEnv → FCost → Prop}
    (hAr : argVals.length = fn.arity)
    (hArgs : ∀ i (hi : i < argVals.length), ValRegOk cfg B0 M H (cfg.effFnArgReg fnId i) argVals[i])
    (hCD : needCallDepth H (cfg.effFnRoBudget fnId) (cfg.effFnStaticDepth fnId) ≤ callDepth)
    (hFit : B0 + cfg.stepInc * S_lim + 6 < 2 ^ w)
    (hEv : EvalOk oh0 p fuel fn.body (mkCalleeEnv argVals) comp post)
    (hSteps : ∀ y e' c0, post y e' c0 → c0.steps ≤ S_lim) :
    EvalOk oh0 p fuel fn.body (mkCalleeEnv argVals) comp
      (fun y e' c0 => post y e' c0 ∧
        ValRegOk cfg (B0 + cfg.stepInc * c0.steps) M (H + cfg.effFnRoBudget fnId)
          (cfg.effFnRetReg fnId) (e' 0)) := by
  have hEq : p[fnId]'hFn = fn := prog_getElem_of_getElem? hFn hGet
  have hT := evalOk_ret_typed (callDepth := callDepth) (H := H) (S_lim := S_lim)
    hProg hFn hGen (hEq ▸ hAr) hArgs hCD hFit (hEq ▸ hEv) hSteps
  exact hEq ▸ hT

theorem funCallOk_of_evalOk_zero_of_getElem? {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansBW : W.Domain → Nat}
    {cfg : StaticCfg} {w B0 M stepPerQ bulkPerQ heapPerQ H fuel callDepth fnId : Nat}
    {oh0 oh1 : OracleHandler W} {p : FProg} {fn : FFunc}
    (hProg : ProgStaticOk cfg w B0 M stepPerQ bulkPerQ heapPerQ
      (restrictOracleHandler ansBW oh0) (restrictOracleHandler ansBW oh1) p)
    (hNE : ∀ q : W.Domain, ∃ a : W.Range q, ShortAnsAt W ansBW q a)
    (hFn : fnId < Array.size p) (hGet : p[fnId]? = some fn)
    (hGen : cfg.isGenericFnId fnId = true)
    {argVals : List FVal} {α : Type} {comp : OracleComp (unifSpec + W) α}
    {budget : FCost} {Post : α → FVal → Prop} {post : α → FEnv → FCost → Prop}
    (hAr : argVals.length = fn.arity)
    (hArgs : ∀ i (hi : i < argVals.length), ValRegOk cfg B0 M H (cfg.effFnArgReg fnId i) argVals[i])
    (hCD : needCallDepth H (cfg.effFnRoBudget fnId) (cfg.effFnStaticDepth fnId) ≤ callDepth)
    (hFit : B0 + cfg.stepInc * budget.steps + 6 < 2 ^ w)
    (hEv : EvalOk (restrictOracleHandler ansBW oh0) p fuel fn.body (mkCalleeEnv argVals)
      (simulateQ (restrictAnsAt ansBW) comp) post)
    (hPost : ∀ y e' c0, post y e' c0 →
      costLe (addQCost stepPerQ bulkPerQ heapPerQ c0) budget ∧ Post y (e' 0)) :
    FunCallOk w ansBW oh1 p hFn fuel callDepth argVals comp budget Post := by
  have hEq : p[fnId]'hFn = fn := prog_getElem_of_getElem? hFn hGet
  exact funCallOk_of_evalOk_zero hProg hNE hFn hGen (hEq ▸ hAr) hArgs hCD hFit (hEq ▸ hEv) hPost

-- ============================================================================
-- Section 2: Pure Statements, `q = 0`, AVL Purity, & Oracle Swap
-- ============================================================================

/-- True iff `s` is composed exclusively of `.skip`, `.seq`, and pure atoms. -/
@[expose] def isPureSeq : FStmt → Bool
  | .skip => true
  | .seq s1 s2 => isPureSeq s1 && isPureSeq s2
  | .ifTrue .. | .whileTrue .. | .call .. | .randBytes .. | .oracle .. => false
  | _ => true

/-- Pure evaluator for `isPureSeq` statements. -/
@[expose] def evalPureStmt : FStmt → FEnv → Option (FEnv × FCost)
  | .skip, env => some (env, {})
  | .seq s1 s2, env =>
      match evalPureStmt s1 env with
      | none => none
      | some (e1, c1) =>
          match evalPureStmt s2 e1 with
          | none => none
          | some (e2, c2) => some (e2, c1 + c2)
  | s, env => evalPureAtom s env

theorem evalFStmt_eq_evalPureStmt {ι : Type} {W : OracleSpec ι}
    (oh : OracleHandler W) (p : FProg) (fuel : Nat) (s : FStmt) (env : FEnv)
    (hP : isPureSeq s = true) :
    evalFStmt oh p fuel s env = pure (evalPureStmt s env) := by
  induction s generalizing env with
  | skip => exact evalFStmt_skip oh p fuel env
  | seq s1 s2 ih1 ih2 =>
    simp only [isPureSeq, Bool.and_eq_true] at hP
    rw [evalFStmt_seq, ih1 env hP.1]
    cases h1 : evalPureStmt s1 env with
    | none => simp [evalPureStmt, h1, fOptBind]
    | some p1 =>
      simp only [evalPureStmt, h1, fOptBind, pure_bind]
      rw [ih2 p1.1 hP.2]
      cases h2 : evalPureStmt s2 p1.1 with
      | none => simp [fOptMap]
      | some p2 => simp [fOptMap]
  | ifTrue _ _ _ _ _ | whileTrue _ _ _ | call _ _ _ | randBytes _ _ | oracle _ _ _ _ _ _ =>
    cases hP
  | _ =>
    cases fuel <;> rfl

private theorem evalPureStmt_eq_evalPureBlock (s : FStmt) (env : FEnv) (hP : isPureSeq s = true) :
    evalPureStmt s env = evalPureBlock s env := by
  induction s generalizing env with
  | skip => rfl
  | seq s1 s2 ih1 ih2 =>
    simp only [isPureSeq, Bool.and_eq_true] at hP
    simp only [evalPureStmt, evalPureBlock, ih1 env hP.1]
    cases evalPureBlock s1 env with
    | none => rfl
    | some p1 =>
      rcases p1 with ⟨e1, c1⟩
      simp only [ih2 e1 hP.2]
      cases evalPureBlock s2 e1 <;> rfl
  | ifTrue _ _ _ _ _ | whileTrue _ _ _ | call _ _ _ | randBytes _ _ | oracle _ _ _ _ _ _ =>
    cases hP
  | _ => rfl

theorem evalPureBlock_eq_none_evalFStmt {ι : Type} {W : OracleSpec ι}
    (oh : OracleHandler W) (p : FProg) (fuel : Nat) {s : FStmt} {env : FEnv}
    (hp : isPureSeq s = true) (h : evalPureBlock s env = none) :
    evalFStmt oh p fuel s env = pure none := by
  rw [evalFStmt_eq_evalPureStmt oh p fuel s env hp, evalPureStmt_eq_evalPureBlock s env hp, h]

theorem evalFStmt_pureBlock_oh_indep {ι : Type} {W : OracleSpec ι}
    (oh1 oh2 : OracleHandler W) (p : FProg) (fuel : Nat) {s : FStmt}
    (hp : isPureSeq s = true) (env : FEnv) :
    evalFStmt oh1 p fuel s env = evalFStmt oh2 p fuel s env := by
  rw [evalFStmt_eq_evalPureStmt oh1 p fuel s env hp, evalFStmt_eq_evalPureStmt oh2 p fuel s env hp]

theorem evalFStmt_seq_pure {ι : Type} {W : OracleSpec ι} {oh : OracleHandler W}
    {p : FProg} {fuel : Nat} {s1 s2 : FStmt} {env e1 : FEnv} {c1 : FCost}
    (h1 : evalFStmt oh p fuel s1 env = pure (some (e1, c1))) :
    evalFStmt oh p fuel (.seq s1 s2) env =
      fOptMap (fun p2 => (p2.1, c1 + p2.2)) (evalFStmt oh p fuel s2 e1) := by
  rw [evalFStmt_seq, h1]; rfl

theorem evalFStmt_seq_pureBlock {ι : Type} {W : OracleSpec ι} (oh : OracleHandler W) (p : FProg)
    (fuel : Nat) {s1 s2 : FStmt} {env env1 : FEnv} {c1 : FCost}
    (h1 : evalPureBlock s1 env = some (env1, c1)) :
    evalFStmt oh p fuel (.seq s1 s2) env =
      fOptMap (fun ec => (ec.1, c1 + ec.2)) (evalFStmt oh p fuel s2 env1) :=
  evalFStmt_seq_pure (evalFStmt_of_evalPureBlock fuel h1)

theorem evalFStmt_seq_none {ι : Type} {W : OracleSpec ι} {oh : OracleHandler W}
    {p : FProg} {fuel : Nat} {s1 s2 : FStmt} {env : FEnv}
    (h1 : evalFStmt oh p fuel s1 env = pure none) :
    evalFStmt oh p fuel (.seq s1 s2) env = pure none := by
  rw [evalFStmt_seq, h1]; rfl

theorem evalFStmt_seq_assoc {ι : Type} {W : OracleSpec ι} (oh : OracleHandler W)
    (p : FProg) (fuel : Nat) (s1 s2 s3 : FStmt) (env : FEnv) :
    evalFStmt oh p fuel (.seq (.seq s1 s2) s3) env =
      evalFStmt oh p fuel (.seq s1 (.seq s2 s3)) env := by
  rw [evalFStmt_seq, evalFStmt_seq, evalFStmt_seq]
  simp only [Syntax.fOptBind, Syntax.fOptMap, bind_assoc]
  congr 1; funext o1
  cases o1 with
  | none => simp
  | some p1 =>
    rcases p1 with ⟨e1, c1⟩
    dsimp only
    rw [evalFStmt_seq]
    simp only [Syntax.fOptBind, Syntax.fOptMap, bind_assoc]
    congr 1; funext o2
    cases o2 with
    | none => simp
    | some p2 =>
      rcases p2 with ⟨e2, c2⟩
      simp only [bind_assoc, pure_bind]
      congr 1; funext o3
      cases o3 with
      | none => rfl
      | some p3 =>
        rcases p3 with ⟨e3, c3⟩
        dsimp only
        simp only [pure_bind, Syntax.FCost.add_assoc]

theorem evalFStmt_seq_congr_right {ι : Type} {W : OracleSpec ι} (oh : OracleHandler W)
    (p : FProg) (fuel : Nat) (s1 s2 s2' : FStmt) (env : FEnv)
    (h : ∀ e, evalFStmt oh p fuel s2 e = evalFStmt oh p fuel s2' e) :
    evalFStmt oh p fuel (.seq s1 s2) env = evalFStmt oh p fuel (.seq s1 s2') env := by
  rw [evalFStmt_seq, evalFStmt_seq]
  simp only [Syntax.fOptBind]
  congr 1; funext o1
  cases o1 with
  | none => rfl
  | some p1 => rcases p1 with ⟨e1, c1⟩; dsimp only; rw [h e1]

theorem evalFStmt_reassoc_oracle {ι : Type} {W : OracleSpec ι} (oh : OracleHandler W)
    (p : FProg) (fuel : Nat) (A B C D E : FStmt) (env : FEnv) :
    evalFStmt oh p fuel (.seq A (.seq (.seq B (.seq C D)) E)) env =
      evalFStmt oh p fuel (.seq (.seq A B) (.seq C (.seq D E))) env := by
  rw [evalFStmt_seq_assoc]
  refine evalFStmt_seq_congr_right oh p fuel A _ _ env fun e => ?_
  rw [evalFStmt_seq_assoc]
  refine evalFStmt_seq_congr_right oh p fuel B _ _ e fun e' => ?_
  rw [evalFStmt_seq_assoc]

theorem evalFStmt_oracle_eq {ι : Type} {W : OracleSpec ι} {oh1 oh2 : OracleHandler W}
    (p : FProg) (fuel : Nat) (dst : FVar) (qs rs : WireSchema) (qV qcV acV : FVar) (env : FEnv)
    (hEq : ∀ qCap aCap, env qcV = .nat qCap → env acV = .nat aCap →
      oh1 qs rs (env qV) qCap aCap = oh2 qs rs (env qV) qCap aCap) :
    evalFStmt oh1 p fuel (.oracle dst qs rs qV qcV acV) env =
    evalFStmt oh2 p fuel (.oracle dst qs rs qV qcV acV) env := by
  cases fuel <;>
    (simp only [evalFStmt, evalFStmtStep]
     cases h1 : env qcV <;> try rfl
     cases h2 : env acV <;> try rfl
     simp only [hEq _ _ h1 h2])

theorem evalOk_seq_pureAtom {ι : Type} {W : OracleSpec ι} {oh : OracleHandler W}
    {p : FProg} {fuel : Nat} {a s : FStmt} {env e1 : FEnv} {c1 : FCost}
    {α : Type} {comp : OracleComp (unifSpec + W) α} {post : α → FEnv → FCost → Prop}
    (hPure : isPureSeq a = true) (hA : evalPureAtom a env = some (e1, c1))
    (hNoSeq : ∀ s1 s2, a ≠ .seq s1 s2) (hNoSkip : a ≠ .skip)
    (hS : EvalOk oh p fuel s e1 comp (fun y e2 c2 => post y e2 (c1 + c2))) :
    EvalOk oh p fuel (.seq a s) env comp post := by
  have hEvA : evalFStmt oh p fuel a env = pure (some (e1, c1)) := by
    rw [evalFStmt_eq_evalPureStmt oh p fuel a env hPure]
    cases a with
    | skip => exact absurd rfl hNoSkip
    | seq s1 s2 => exact absurd rfl (hNoSeq s1 s2)
    | _ => exact congrArg pure hA
  rcases hS with ⟨m, h1, h2, h3⟩
  refine ⟨(fun x => (x.1, x.2.1, c1 + x.2.2)) <$> m, ?_, ?_, ?_⟩
  · rw [freeM_map_map]; exact h1
  · intro x hx
    rw [mem_support_map_iff'] at hx
    rcases hx with ⟨y, hy, rfl⟩
    exact h2 y hy
  · rw [evalFStmt_seq_pure hEvA, h3, Syntax.fOptMap, freeM_map_map,
      map_eq_bind_pure_comp, map_eq_bind_pure_comp, bind_assoc]
    simp only [pure_bind, Function.comp_def]

private theorem evalPureAtom_q_zero {s : FStmt} {env e : FEnv} {c : FCost}
    (h : evalPureAtom s env = some (e, c)) : c.q = 0 := by
  cases s <;> simp only [evalPureAtom] at h <;>
    (try split at h) <;> (try split at h) <;>
    first
    | (simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2])
    | (simp only [Option.map_eq_some_iff] at h; rcases h with ⟨_, _, hEq⟩;
       simp only [Prod.mk.injEq] at hEq; rw [← hEq.2])
    | cases h

private theorem fOptBind_q_zero_extract {ι : Type} {W : OracleSpec ι}
    (hNE : ∀ q : (unifSpec + W).Domain, Nonempty ((unifSpec + W).Range q))
    {m1 : OracleComp (unifSpec + W) (Option (FEnv × FCost))}
    {m2 : FEnv → OracleComp (unifSpec + W) (Option (FEnv × FCost))}
    {d : FCost}
    (hQ : ∀ r ∈ support (fOptBind m1 fun p1 =>
        fOptMap (fun p2 => (p2.1, d + p1.2 + p2.2)) (m2 p1.1)),
      ∃ e c, r = some (e, c) ∧ c.q = 0) :
    (∀ r ∈ support m1, ∃ e c, r = some (e, c) ∧ c.q = 0) ∧
    (∀ e1 c1, some (e1, c1) ∈ support m1 →
      ∀ r ∈ support (m2 e1), ∃ e c, r = some (e, c) ∧ c.q = 0) := by
  have h1 : ∀ r ∈ support m1, ∃ e c, r = some (e, c) ∧ c.q = 0 := by
    intro r hr
    cases r with
    | none =>
      have hN : none ∈ support (fOptBind m1 fun p1 =>
          fOptMap (fun p2 => (p2.1, d + p1.2 + p2.2)) (m2 p1.1)) := by
        rw [fOptBind, mem_support_bind_iff]; exact ⟨none, hr, by simp⟩
      rcases hQ none hN with ⟨_, _, hEq, _⟩; cases hEq
    | some ec1 =>
      rcases ec1 with ⟨e1, c1⟩
      rcases support_nonempty_freeM hNE (m2 e1) with ⟨r2, hr2⟩
      have hM : (match r2 with | none => none | some (e2, c2) => some (e2, d + c1 + c2)) ∈
          support (fOptBind m1 fun p1 =>
            fOptMap (fun p2 => (p2.1, d + p1.2 + p2.2)) (m2 p1.1)) := by
        rw [fOptBind, mem_support_bind_iff]
        refine ⟨some (e1, c1), hr, ?_⟩
        dsimp only; rw [fOptMap, mem_support_bind_iff]
        refine ⟨r2, hr2, ?_⟩; cases r2 <;> simp
      cases r2 with
      | none => rcases hQ none hM with ⟨_, _, hEq, _⟩; cases hEq
      | some ec2 =>
        rcases hQ _ hM with ⟨_, _, hEq, hq0⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at hEq
        rw [← hEq.2] at hq0
        exact ⟨e1, c1, rfl, Nat.eq_zero_of_add_eq_zero_left (Nat.eq_zero_of_add_eq_zero_right hq0)⟩
  refine ⟨h1, fun e1 c1 hr1 r2 hr2 => ?_⟩
  have hM : (match r2 with | none => none | some (e2, c2) => some (e2, d + c1 + c2)) ∈
      support (fOptBind m1 fun p1 =>
        fOptMap (fun p2 => (p2.1, d + p1.2 + p2.2)) (m2 p1.1)) := by
    rw [fOptBind, mem_support_bind_iff]
    refine ⟨some (e1, c1), hr1, ?_⟩
    dsimp only; rw [fOptMap, mem_support_bind_iff]
    refine ⟨r2, hr2, ?_⟩; cases r2 <;> simp
  cases r2 with
  | none => rcases hQ none hM with ⟨_, _, hEq, _⟩; cases hEq
  | some ec2 =>
    rcases hQ _ hM with ⟨_, _, hEq, hq0⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at hEq
    rw [← hEq.2] at hq0
    exact ⟨ec2.1, ec2.2, rfl, Nat.eq_zero_of_add_eq_zero_left hq0⟩

private theorem fOptMap_q_zero_extract {ι : Type} {W : OracleSpec ι}
    {m : OracleComp (unifSpec + W) (Option (FEnv × FCost))}
    {fE : FEnv → FEnv} {d : FCost}
    (hQ : ∀ r ∈ support (fOptMap (fun p => (fE p.1, d + p.2)) m),
      ∃ e c, r = some (e, c) ∧ c.q = 0) :
    ∀ r ∈ support m, ∃ e c, r = some (e, c) ∧ c.q = 0 := by
  intro r hr
  have hM : (match r with | none => none | some p => some (fE p.1, d + p.2)) ∈
      support (fOptMap (fun p => (fE p.1, d + p.2)) m) := by
    rw [fOptMap, mem_support_bind_iff]
    refine ⟨r, hr, ?_⟩; cases r <;> simp
  cases r with
  | none => rcases hQ none hM with ⟨_, _, hEq, _⟩; cases hEq
  | some ec =>
    rcases hQ _ hM with ⟨_, _, hEq, hq0⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at hEq
    rw [← hEq.2] at hq0
    exact ⟨ec.1, ec.2, rfl, Nat.eq_zero_of_add_eq_zero_left hq0⟩

private theorem evalFStmtStep_eq_of_q_zero {ι : Type} {W : OracleSpec ι}
    (hNE : ∀ q : (unifSpec + W).Domain, Nonempty ((unifSpec + W).Range q))
    {oh0 oh1 : OracleHandler W}
    (hPos : ∀ qS aS qV qC aC v c, some (v, c) ∈ support (oh0 qS aS qV qC aC) → 1 ≤ c.q)
    {p : FProg}
    {rec0 rec1 : FStmt → FEnv → OracleComp (unifSpec + W) (Option (FEnv × FCost))}
    (hRec : ∀ s env, (∀ r ∈ support (rec0 s env), ∃ e c, r = some (e, c) ∧ c.q = 0) →
      rec1 s env = rec0 s env)
    (s : FStmt) (env : FEnv)
    (hQ : ∀ r ∈ support (evalFStmtStep oh0 p rec0 s env), ∃ e c, r = some (e, c) ∧ c.q = 0) :
    evalFStmtStep oh1 p rec1 s env = evalFStmtStep oh0 p rec0 s env := by
  induction s generalizing env with
  | seq s1 s2 ih1 ih2 =>
    have hQ' : ∀ r ∈ support (fOptBind (evalFStmtStep oh0 p rec0 s1 env) fun p1 =>
        fOptMap (fun p2 => (p2.1, ({} : FCost) + p1.2 + p2.2))
          (evalFStmtStep oh0 p rec0 s2 p1.1)), ∃ e c, r = some (e, c) ∧ c.q = 0 := by
      simpa only [evalFStmtStep, Syntax.FCost.add_zero_left] using hQ
    rcases fOptBind_q_zero_extract hNE hQ' with ⟨hQ1, hQ2⟩
    simp only [evalFStmtStep]
    rw [ih1 env hQ1]
    unfold fOptBind
    exact bind_eq_of_support fun o ho => by
      cases o with
      | none => rfl
      | some p1 => exact congrArg (fOptMap _) (ih2 p1.1 (hQ2 p1.1 p1.2 ho))
  | ifTrue c sT sE ihT ihE =>
    simp only [evalFStmtStep] at hQ ⊢
    cases hC : env c with
    | bool b =>
      cases b with
      | true =>
        simp only [hC] at hQ ⊢
        exact congrArg (fOptMap _) (ihT env (fOptMap_q_zero_extract (fE := id) (d := { steps := 1 }) hQ))
      | false =>
        simp only [hC] at hQ ⊢
        exact congrArg (fOptMap _) (ihE env (fOptMap_q_zero_extract (fE := id) (d := { steps := 1 }) hQ))
    | _ => rfl
  | whileTrue c body _ =>
    simp only [evalFStmtStep] at hQ ⊢
    cases hC : env c with
    | bool b =>
      cases b with
      | false => rfl
      | true =>
        simp only [hC] at hQ ⊢
        rcases fOptBind_q_zero_extract hNE (d := { steps := 1 }) hQ with ⟨hQB, hQW⟩
        rw [hRec body env hQB]
        unfold fOptBind
        exact bind_eq_of_support fun o ho => by
          cases o with
          | none => rfl
          | some p1 => exact congrArg (fOptMap _) (hRec (.whileTrue c body) p1.1 (hQW p1.1 p1.2 ho))
    | _ => rfl
  | call d fnId args =>
    simp only [evalFStmtStep] at hQ ⊢
    cases hAt : p[fnId]? with
    | none => rfl
    | some fn =>
      by_cases hAr : args.length = fn.arity
      · simp only [hAt, hAr, ↓reduceIte] at hQ ⊢
        exact congrArg (fOptMap _) (hRec fn.body (mkCalleeEnv (args.map env))
          (fOptMap_q_zero_extract (fE := fun e' => Function.update env d (e' 0)) hQ))
      · simp only [hAr, ↓reduceIte]
  | oracle d qS aS qV qcV acV =>
    simp only [evalFStmtStep] at hQ ⊢
    cases hQC : env qcV with
    | nat qCap =>
      cases hAC : env acV with
      | nat aCap =>
        simp only [hQC, hAC] at hQ
        rcases support_nonempty_freeM hNE (oh0 qS aS (env qV) qCap aCap) with ⟨ro, hro⟩
        have hM : (match ro with | none => none | some (v, c) => some (Function.update env d v, c)) ∈
            support (Syntax.fOptMap (fun x => (Function.update env d x.1, x.2))
              (oh0 qS aS (env qV) qCap aCap)) := by
          rw [Syntax.fOptMap, mem_support_bind_iff]
          refine ⟨ro, hro, ?_⟩; cases ro <;> simp
        cases ro with
        | none => rcases hQ none hM with ⟨_, _, hEq, _⟩; cases hEq
        | some vc =>
          rcases hQ _ hM with ⟨_, _, hEq, hq0⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at hEq
          rw [← hEq.2] at hq0
          have h1 := hPos qS aS (env qV) qCap aCap vc.1 vc.2 hro
          rw [hq0] at h1; cases h1
      | _ => rfl
    | _ => rfl
  | _ => rfl

theorem evalFStmt_eq_of_q_zero {ι : Type} {W : OracleSpec ι}
    (hNE : ∀ q : (unifSpec + W).Domain, Nonempty ((unifSpec + W).Range q))
    {oh0 oh1 : OracleHandler W}
    (hPos : ∀ qS aS qV qC aC v c, some (v, c) ∈ support (oh0 qS aS qV qC aC) → 1 ≤ c.q)
    {p : FProg} (fuel : Nat) (s : FStmt) (env : FEnv)
    (hQ : ∀ r ∈ support (evalFStmt oh0 p fuel s env), ∃ e c, r = some (e, c) ∧ c.q = 0) :
    evalFStmt oh1 p fuel s env = evalFStmt oh0 p fuel s env := by
  induction fuel generalizing s env with
  | zero =>
    exact evalFStmtStep_eq_of_q_zero hNE hPos
      (fun _ _ h => by rcases h none (by simp) with ⟨_, _, hEq, _⟩; cases hEq) s env hQ
  | succ fuel ih =>
    exact evalFStmtStep_eq_of_q_zero hNE hPos (fun s' e' h => ih s' e' h) s env hQ

/-- Syntactic check that `s` has no `.oracle` and only calls AVL functions `fid ≤ 4`. -/
@[expose] def avlStmtOk : FStmt → Bool
  | .oracle .. => false
  | .seq s1 s2 => avlStmtOk s1 && avlStmtOk s2
  | .ifTrue _ sT sE => avlStmtOk sT && avlStmtOk sE
  | .whileTrue _ b => avlStmtOk b
  | .call _ fid _ => Nat.ble fid 4
  | _ => true

private theorem avl_body_ok {p : FProg} (hAvl : HasAvlFns p avlBaseId)
    {fnId : Nat} (hLe4 : fnId ≤ 4) {fn : FFunc} (hAt : p[fnId]? = some fn) :
    avlStmtOk fn.body = true := by
  match fnId with
  | 0 => have h0 := hAvl.get_height; dsimp only [Lib.Avl.avlHeightId, avlBaseId] at h0; rw [hAt] at h0; cases h0; decide
  | 1 => have h1 := hAvl.get_mkNode; dsimp only [Lib.Avl.avlMkNodeId, avlBaseId] at h1; rw [hAt] at h1; cases h1; decide
  | 2 => have h2 := hAvl.get_balance; dsimp only [Lib.Avl.avlBalanceId, avlBaseId] at h2; rw [hAt] at h2; cases h2; decide
  | 3 => have h3 := hAvl.get_get; dsimp only [Lib.Avl.avlGetId, avlBaseId] at h3; rw [hAt] at h3; cases h3; decide
  | 4 => have h4 := hAvl.get_insert; dsimp only [Lib.Avl.avlInsertId, avlBaseId] at h4; rw [hAt] at h4; cases h4; decide
  | k + 5 => exact absurd hLe4 (Nat.not_le_of_gt (Nat.succ_le_succ (Nat.le_add_left 4 k)))

private theorem evalFStmtStep_avl_ok {ι : Type} {W : OracleSpec ι}
    (oh0 oh1 : OracleHandler W) {p : FProg} (hAvl : HasAvlFns p avlBaseId)
    {rec0 rec1 : FStmt → FEnv → OracleComp (unifSpec + W) (Option (FEnv × FCost))}
    (hRec : ∀ s env, avlStmtOk s = true →
      rec1 s env = rec0 s env ∧ ∀ e c, some (e, c) ∈ support (rec0 s env) → c.q = 0)
    (s : FStmt) (env : FEnv) (hOk : avlStmtOk s = true) :
    evalFStmtStep oh1 p rec1 s env = evalFStmtStep oh0 p rec0 s env ∧
    ∀ e c, some (e, c) ∈ support (evalFStmtStep oh0 p rec0 s env) → c.q = 0 := by
  induction s generalizing env with
  | skip =>
    refine ⟨rfl, fun e c h => ?_⟩
    simp only [evalFStmtStep, support_pure, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq] at h
    rw [h.2]
  | seq s1 s2 ih1 ih2 =>
    simp only [avlStmtOk, Bool.and_eq_true] at hOk
    have h1 := ih1 env hOk.1
    refine ⟨?_, ?_⟩
    · simp only [evalFStmtStep]; rw [h1.1]
      unfold fOptBind
      exact bind_eq_of_support fun o _ => by
        cases o with | none => rfl | some p1 => exact congrArg (fOptMap _) (ih2 p1.1 hOk.2).1
    · intro e c hMem
      simp only [evalFStmtStep] at hMem
      rcases mem_support_fOptBind_some hMem with ⟨⟨e1, c1⟩, hM1, hM2⟩
      rcases mem_support_fOptMap_some hM2 with ⟨⟨e2, c2⟩, hM2', hEq⟩
      rcases Prod.mk.inj hEq with ⟨_, rfl⟩
      show c1.q + c2.q = 0
      rw [h1.2 e1 c1 hM1, (ih2 e1 hOk.2).2 e2 c2 hM2']
  | ifTrue cond sT sE ihT ihE =>
    simp only [avlStmtOk, Bool.and_eq_true] at hOk
    simp only [evalFStmtStep]
    cases hC : env cond with
    | bool b =>
      cases b with
      | true =>
        have hT := ihT env hOk.1
        refine ⟨congrArg (fOptMap _) hT.1, fun e c hMem => ?_⟩
        rcases mem_support_fOptMap_some hMem with ⟨⟨e1, c1⟩, hM1, hEq⟩
        rcases Prod.mk.inj hEq with ⟨_, rfl⟩
        show 0 + c1.q = 0; rw [hT.2 e1 c1 hM1]
      | false =>
        have hE := ihE env hOk.2
        refine ⟨congrArg (fOptMap _) hE.1, fun e c hMem => ?_⟩
        rcases mem_support_fOptMap_some hMem with ⟨⟨e1, c1⟩, hM1, hEq⟩
        rcases Prod.mk.inj hEq with ⟨_, rfl⟩
        show 0 + c1.q = 0; rw [hE.2 e1 c1 hM1]
    | _ => exact ⟨rfl, fun _ _ h => by simp at h⟩
  | whileTrue cond body _ =>
    simp only [avlStmtOk] at hOk
    simp only [evalFStmtStep]
    cases hC : env cond with
    | bool b =>
      cases b with
      | false =>
        refine ⟨rfl, fun e c hMem => ?_⟩
        simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq] at hMem
        rw [hMem.2]
      | true =>
        have hB := hRec body env hOk
        refine ⟨?_, ?_⟩
        · rw [hB.1]; unfold fOptBind
          exact bind_eq_of_support fun o _ => by
            cases o with | none => rfl | some p1 => exact congrArg (fOptMap _) (hRec (.whileTrue cond body) p1.1 hOk).1
        · intro e c hMem
          rcases mem_support_fOptBind_some hMem with ⟨⟨e1, c1⟩, hM1, hM2⟩
          rcases mem_support_fOptMap_some hM2 with ⟨⟨e2, c2⟩, hM2', hEq⟩
          rcases Prod.mk.inj hEq with ⟨_, rfl⟩
          show (0 + c1.q) + c2.q = 0
          rw [hB.2 e1 c1 hM1, (hRec (.whileTrue cond body) e1 hOk).2 e2 c2 hM2']
    | _ => exact ⟨rfl, fun _ _ h => by simp at h⟩
  | call d fnId args =>
    simp only [avlStmtOk] at hOk
    have hLe4 : fnId ≤ 4 := Nat.ble_eq.mp hOk
    simp only [evalFStmtStep]
    cases hAt : p[fnId]? with
    | none => exact ⟨rfl, fun _ _ h => by simp at h⟩
    | some fn =>
      by_cases hAr : args.length = fn.arity
      · simp only [hAr, ↓reduceIte]
        have hBodyOk : avlStmtOk fn.body = true := avl_body_ok hAvl hLe4 hAt
        have hC := hRec fn.body (mkCalleeEnv (args.map env)) hBodyOk
        refine ⟨congrArg (fOptMap _) hC.1, fun e c hMem => ?_⟩
        rcases mem_support_fOptMap_some hMem with ⟨⟨e1, c1⟩, hM1, hEq⟩
        rcases Prod.mk.inj hEq with ⟨_, rfl⟩
        show 0 + c1.q = 0; rw [hC.2 e1 c1 hM1]
      · simp only [hAr, ↓reduceIte]; exact ⟨trivial, fun _ _ h => by simp at h⟩
  | randBytes d nb =>
    refine ⟨rfl, fun e c hMem => ?_⟩
    simp only [evalFStmtStep, mem_support_bind_iff] at hMem
    rcases hMem with ⟨bs, _, hEq⟩
    simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq] at hEq
    rw [hEq.2]
  | oracle _ _ _ _ _ _ => cases hOk
  | _ =>
    refine ⟨rfl, fun e c hMem => ?_⟩
    simp only [evalFStmtStep, support_pure, Set.mem_singleton_iff] at hMem
    exact evalPureAtom_q_zero hMem.symm

private theorem evalFStmt_avl_stmt_ok {ι : Type} {W : OracleSpec ι}
    {oh0 oh1 : OracleHandler W} {p : FProg} (hAvl : HasAvlFns p avlBaseId)
    (fuel : Nat) (s : FStmt) (env : FEnv) (hOk : avlStmtOk s = true) :
    evalFStmt oh1 p fuel s env = evalFStmt oh0 p fuel s env ∧
    ∀ e c, some (e, c) ∈ support (evalFStmt oh0 p fuel s env) → c.q = 0 := by
  induction fuel generalizing s env with
  | zero => exact evalFStmtStep_avl_ok oh0 oh1 hAvl (fun _ _ _ => ⟨rfl, fun _ _ h => by simp at h⟩) s env hOk
  | succ fuel ih => exact evalFStmtStep_avl_ok oh0 oh1 hAvl (fun s' e' h => ih s' e' h) s env hOk

theorem evalFStmt_avl_ok {ι : Type} {W : OracleSpec ι}
    {oh0 oh1 : OracleHandler W} {p : FProg} (hAvl : HasAvlFns p avlBaseId)
    {fuel fnId : Nat} (hLt5 : fnId < 5) (env : FEnv)
    {fn : FFunc} (hAt : p[fnId]? = some fn) :
    evalFStmt oh1 p fuel fn.body env = evalFStmt oh0 p fuel fn.body env ∧
    ∀ e c, some (e, c) ∈ support (evalFStmt oh0 p fuel fn.body env) → c.q = 0 := by
  exact evalFStmt_avl_stmt_ok hAvl fuel fn.body env (avl_body_ok hAvl (Nat.le_of_lt_succ hLt5) hAt)

/-- Syntactic check that `s` contains no `.oracle` statement directly (`@FStmt.rec`, no `brecOn`). -/
@[expose] noncomputable def noOracleStmtB (s : FStmt) : Bool :=
  @FStmt.rec (fun _ => Bool) true (fun _ _ a b => a && b)
    (fun _ _ => true) (fun _ => true) (fun _ _ => true) (fun _ _ => true) (fun _ _ => true) (fun _ _ => true)
    (fun _ _ _ _ => true) (fun _ _ => true) (fun _ _ => true) (fun _ _ _ => true) (fun _ _ _ _ => true) (fun _ _ _ => true)
    (fun _ _ => true) (fun _ _ => true) (fun _ => true) (fun _ _ _ => true) (fun _ _ => true) (fun _ _ => true)
    (fun _ _ => true) (fun _ _ => true) (fun _ _ _ => true) (fun _ _ _ => true) (fun _ _ _ => true) (fun _ _ _ _ => true)
    (fun _ _ _ => true) (fun _ _ _ => true) (fun _ _ => true)
    (fun _ _ _ a b => a && b) (fun _ _ ih => ih) (fun _ _ _ => true) (fun _ _ => true) (fun _ _ _ _ _ _ => false) s

/-- Syntactic check that every `.call` in `s` targets a function satisfying `P` (`@FStmt.rec`, no `brecOn`). -/
@[expose] noncomputable def stmtCallsInB (P : Nat → Bool) (s : FStmt) : Bool :=
  @FStmt.rec (fun _ => Bool) true (fun _ _ a b => a && b)
    (fun _ _ => true) (fun _ => true) (fun _ _ => true) (fun _ _ => true) (fun _ _ => true) (fun _ _ => true)
    (fun _ _ _ _ => true) (fun _ _ => true) (fun _ _ => true) (fun _ _ _ => true) (fun _ _ _ _ => true) (fun _ _ _ => true)
    (fun _ _ => true) (fun _ _ => true) (fun _ => true) (fun _ _ _ => true) (fun _ _ => true) (fun _ _ => true)
    (fun _ _ => true) (fun _ _ => true) (fun _ _ _ => true) (fun _ _ _ => true) (fun _ _ _ => true) (fun _ _ _ _ => true)
    (fun _ _ _ => true) (fun _ _ _ => true) (fun _ _ => true)
    (fun _ _ _ a b => a && b) (fun _ _ ih => ih) (fun _ fid _ => P fid) (fun _ _ => true) (fun _ _ _ _ _ _ => true) s

private theorem noOracleStmtB_seq (s1 s2 : FStmt) : noOracleStmtB (.seq s1 s2) = (noOracleStmtB s1 && noOracleStmtB s2) := rfl
private theorem noOracleStmtB_ifTrue (c : FVar) (s1 s2 : FStmt) : noOracleStmtB (.ifTrue c s1 s2) = (noOracleStmtB s1 && noOracleStmtB s2) := rfl
private theorem noOracleStmtB_whileTrue (c : FVar) (b : FStmt) : noOracleStmtB (.whileTrue c b) = noOracleStmtB b := rfl
private theorem stmtCallsInB_seq (P : Nat → Bool) (s1 s2 : FStmt) : stmtCallsInB P (.seq s1 s2) = (stmtCallsInB P s1 && stmtCallsInB P s2) := rfl
private theorem stmtCallsInB_ifTrue (P : Nat → Bool) (c : FVar) (s1 s2 : FStmt) : stmtCallsInB P (.ifTrue c s1 s2) = (stmtCallsInB P s1 && stmtCallsInB P s2) := rfl
private theorem stmtCallsInB_whileTrue (P : Nat → Bool) (c : FVar) (b : FStmt) : stmtCallsInB P (.whileTrue c b) = stmtCallsInB P b := rfl
private theorem stmtCallsInB_call (P : Nat → Bool) (d : FVar) (fid : Nat) (args : List FVar) : stmtCallsInB P (.call d fid args) = P fid := rfl

/-- List checker for `allowed` closure across a program's function table. -/
@[expose] noncomputable def checkAllowedList (allowed : Nat → Bool) : Nat → List FFunc → Bool
  | _, [] => true
  | i, f :: fs =>
    (!(allowed i && noOracleStmtB f.body) || stmtCallsInB allowed f.body) &&
      checkAllowedList allowed (i + 1) fs

theorem checkAllowedList_sound (allowed : Nat → Bool) :
    ∀ (base : Nat) (fs : List FFunc) (j : Nat) (g : FFunc),
      checkAllowedList allowed base fs = true →
      fs[j]? = some g →
      allowed (base + j) = true →
      noOracleStmtB g.body = true →
      stmtCallsInB allowed g.body = true
  | _, [], _, _, _, hM, _, _ => by cases hM
  | base, _ :: _, 0, _, hOk, hM, hA, hN => by
    cases hM; simp only [checkAllowedList, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hOk
    rw [Nat.add_zero] at hA
    rcases hOk.1 with hF | hT
    · simp [hA, hN] at hF
    · exact hT
  | base, _ :: fs, j + 1, g, hOk, hM, hA, hN => by
    simp only [checkAllowedList, Bool.and_eq_true] at hOk
    have hEq : base + (j + 1) = (base + 1) + j := by rw [Nat.add_assoc, Nat.add_comm 1 j]
    exact checkAllowedList_sound allowed (base + 1) fs j g hOk.2 hM (hEq ▸ hA) hN

theorem evalFStmt_oracle_swap {ι : Type} {W : OracleSpec ι}
    {oh1 oh2 : OracleHandler W} {p : FProg} (allowed : Nat → Bool)
    (hClosed : ∀ (fnId : Nat) (fn : FFunc), allowed fnId = true → p[fnId]? = some fn →
      noOracleStmtB fn.body = true → stmtCallsInB allowed fn.body = true)
    (hLeaf : ∀ (fnId : Nat) (fn : FFunc) (fuel : Nat) (argVals : List FVal),
      allowed fnId = true → p[fnId]? = some fn → noOracleStmtB fn.body = false →
      argVals.length = fn.arity →
      evalFStmt oh1 p fuel fn.body (mkCalleeEnv argVals) =
      evalFStmt oh2 p fuel fn.body (mkCalleeEnv argVals))
    (fuel : Nat) (s : FStmt) (env : FEnv)
    (hNo : noOracleStmtB s = true) (hAl : stmtCallsInB allowed s = true) :
    evalFStmt oh1 p fuel s env = evalFStmt oh2 p fuel s env := by
  induction fuel using Nat.strong_induction_on generalizing s env with
  | _ fuel ihFuel =>
    induction s generalizing env with
    | seq s1 s2 ih1 ih2 =>
      rw [noOracleStmtB_seq, Bool.and_eq_true] at hNo
      rw [stmtCallsInB_seq, Bool.and_eq_true] at hAl
      rw [evalFStmt_seq, evalFStmt_seq, ih1 env hNo.1 hAl.1]
      unfold fOptBind
      exact bind_eq_of_support fun r _ => by
        cases r with
        | none => rfl
        | some ec => exact congrArg (fOptMap _) (ih2 ec.1 hNo.2 hAl.2)
    | ifTrue c sT sE ihT ihE =>
      rw [noOracleStmtB_ifTrue, Bool.and_eq_true] at hNo
      rw [stmtCallsInB_ifTrue, Bool.and_eq_true] at hAl
      cases hC : env c with
      | bool b => cases b with
        | true =>
          rw [evalFStmt_ifTrue_true (hc := hC), evalFStmt_ifTrue_true (hc := hC)]
          exact congrArg (fOptMap _) (ihT env hNo.1 hAl.1)
        | false =>
          rw [evalFStmt_ifTrue_false (hc := hC), evalFStmt_ifTrue_false (hc := hC)]
          exact congrArg (fOptMap _) (ihE env hNo.2 hAl.2)
      | _ => cases fuel <;> simp [evalFStmt, evalFStmtStep, hC]
    | whileTrue c body _ =>
      cases fuel with
      | zero => simp [evalFStmt, evalFStmtStep]
      | succ f' =>
        rw [noOracleStmtB_whileTrue] at hNo
        rw [stmtCallsInB_whileTrue] at hAl
        cases hC : env c with
        | bool b => cases b with
          | false => rw [evalFStmt_whileTrue_false (hc := hC), evalFStmt_whileTrue_false (hc := hC)]
          | true =>
            rw [evalFStmt_whileTrue_true (hc := hC), evalFStmt_whileTrue_true (hc := hC)]
            rw [ihFuel f' (Nat.lt_succ_self f') body env hNo hAl]
            unfold fOptBind
            exact bind_eq_of_support fun r _ => by
              cases r with
              | none => rfl
              | some ec =>
                exact congrArg (fOptMap _)
                  (ihFuel f' (Nat.lt_succ_self f') (.whileTrue c body) ec.1 hNo hAl)
        | _ => simp [evalFStmt, evalFStmtStep, hC]
    | call dst fnId args =>
      cases fuel with
      | zero => simp [evalFStmt, evalFStmtStep]
      | succ f' =>
        rw [stmtCallsInB_call] at hAl
        cases hGet : p[fnId]? with
        | none => simp [evalFStmt, evalFStmtStep, hGet]
        | some fn =>
          by_cases hAr : args.length = fn.arity
          · rw [evalFStmt_call (hfn := hGet) (harity := hAr),
                evalFStmt_call (hfn := hGet) (harity := hAr)]
            have hSub : evalFStmt oh1 p f' fn.body (mkCalleeEnv (args.map env)) =
                evalFStmt oh2 p f' fn.body (mkCalleeEnv (args.map env)) := by
              cases hN : noOracleStmtB fn.body with
              | true =>
                exact ihFuel f' (Nat.lt_succ_self f') fn.body
                  (mkCalleeEnv (args.map env)) hN (hClosed fnId fn hAl hGet hN)
              | false =>
                exact hLeaf fnId fn f' (args.map env) hAl hGet hN (by simp [hAr])
            rw [hSub]
          · simp [evalFStmt, evalFStmtStep, hGet, hAr]
    | oracle _ _ _ _ _ _ => cases hNo
    | _ => cases fuel <;> rfl

theorem stmtRefines_pres_noOracle {cfg : StaticCfg} {B0 : Nat} (allowed : Nat → Bool)
    {s0 s : FStmt} (h : StmtRefines cfg B0 s0 s) :
    noOracleStmtB s = noOracleStmtB s0 ∧ stmtCallsInB allowed s = stmtCallsInB allowed s0 := by
  induction h with
  | refl _ => exact ⟨rfl, rfl⟩
  | constNat _ _ _ _ _ => exact ⟨rfl, rfl⟩
  | seq _ _ ih1 ih2 =>
    exact ⟨by rw [noOracleStmtB_seq, noOracleStmtB_seq, ih1.1, ih2.1],
           by rw [stmtCallsInB_seq, stmtCallsInB_seq, ih1.2, ih2.2]⟩
  | ifTrue _ _ _ ih1 ih2 =>
    exact ⟨by rw [noOracleStmtB_ifTrue, noOracleStmtB_ifTrue, ih1.1, ih2.1],
           by rw [stmtCallsInB_ifTrue, stmtCallsInB_ifTrue, ih1.2, ih2.2]⟩
  | whileTrue _ _ ih =>
    exact ⟨by rw [noOracleStmtB_whileTrue, noOracleStmtB_whileTrue, ih.1],
           by rw [stmtCallsInB_whileTrue, stmtCallsInB_whileTrue, ih.2]⟩

theorem stmtRefines_seqList {cfg : StaticCfg} {B0 : Nat} {xs ys : List FStmt}
    (h : List.Forall₂ (StmtRefines cfg B0) xs ys) :
    StmtRefines cfg B0 (seqList xs) (seqList ys) := by
  induction h with
  | nil => exact .refl _
  | cons h1 h2 ih =>
    cases h2 with
    | nil => exact h1
    | cons _ _ => exact .seq h1 ih

theorem stmtRefines_avlSeqList {cfg : StaticCfg} {B0 : Nat} {xs ys : List FStmt}
    (h : List.Forall₂ (StmtRefines cfg B0) xs ys) :
    StmtRefines cfg B0 (Lib.Avl.seqList xs) (Lib.Avl.seqList ys) := by
  induction h with
  | nil => exact .refl _
  | cons h1 h2 ih =>
    cases h2 with
    | nil => exact h1
    | cons _ _ => exact .seq h1 ih

private theorem stmtRefines_seq_inv {cfg : StaticCfg} {B0 : Nat} {s0a s0b s : FStmt}
    (h : StmtRefines cfg B0 (.seq s0a s0b) s) :
    ∃ sa sb, s = .seq sa sb ∧ StmtRefines cfg B0 s0a sa ∧ StmtRefines cfg B0 s0b sb := by
  cases h with
  | refl => exact ⟨s0a, s0b, rfl, .refl _, .refl _⟩
  | seq h1 h2 => exact ⟨_, _, rfl, h1, h2⟩

private theorem stmtRefines_ifTrue_inv {cfg : StaticCfg} {B0 : Nat} {c : FVar} {s0T s0E s : FStmt}
    (h : StmtRefines cfg B0 (.ifTrue c s0T s0E) s) :
    ∃ sT sE, s = .ifTrue c sT sE ∧ StmtRefines cfg B0 s0T sT ∧ StmtRefines cfg B0 s0E sE := by
  cases h with
  | refl => exact ⟨s0T, s0E, rfl, .refl _, .refl _⟩
  | ifTrue _ h1 h2 => exact ⟨_, _, rfl, h1, h2⟩

private theorem stmtRefines_whileTrue_inv {cfg : StaticCfg} {B0 : Nat} {c : FVar} {b0 s : FStmt}
    (h : StmtRefines cfg B0 (.whileTrue c b0) s) :
    ∃ b, s = .whileTrue c b ∧ StmtRefines cfg B0 b0 b := by
  cases h with
  | refl => exact ⟨b0, rfl, .refl _⟩
  | whileTrue _ hb => exact ⟨_, rfl, hb⟩

-- ============================================================================
-- Section 3: Variable Modification, Loop Cursor, & Accumulator Analysis
-- ============================================================================

/-- True iff `s` syntactically contains a write to variable `v` (`@FStmt.rec`, no `brecOn`). -/
@[expose] noncomputable def stmtWritesVar (v : FVar) (s : FStmt) : Bool :=
  @FStmt.rec (fun _ => Bool) false (fun _ _ a b => a || b)
    (fun d _ => Nat.beq d v) (fun d => Nat.beq d v) (fun d _ => Nat.beq d v) (fun d _ => Nat.beq d v)
    (fun d _ => Nat.beq d v) (fun d _ => Nat.beq d v) (fun d _ _ _ => Nat.beq d v) (fun d _ => Nat.beq d v)
    (fun d _ => Nat.beq d v) (fun d _ _ => Nat.beq d v) (fun d _ _ _ => Nat.beq d v) (fun d _ _ => Nat.beq d v)
    (fun d _ => Nat.beq d v) (fun d _ => Nat.beq d v) (fun d => Nat.beq d v) (fun d _ _ => Nat.beq d v)
    (fun d _ => Nat.beq d v) (fun d _ => Nat.beq d v) (fun d _ => Nat.beq d v) (fun d _ => Nat.beq d v)
    (fun d _ _ => Nat.beq d v) (fun d _ _ => Nat.beq d v) (fun d _ _ => Nat.beq d v) (fun d _ _ _ => Nat.beq d v)
    (fun d _ _ => Nat.beq d v) (fun d _ _ => Nat.beq d v) (fun d _ => Nat.beq d v)
    (fun _ _ _ a b => a || b) (fun _ _ ih => ih)
    (fun d _ _ => Nat.beq d v) (fun d _ => Nat.beq d v) (fun d _ _ _ _ _ => Nat.beq d v) s

private theorem stmtWritesVar_seq (v : FVar) (s1 s2 : FStmt) : stmtWritesVar v (.seq s1 s2) = (stmtWritesVar v s1 || stmtWritesVar v s2) := rfl
private theorem stmtWritesVar_ifTrue (v c : FVar) (sT sE : FStmt) : stmtWritesVar v (.ifTrue c sT sE) = (stmtWritesVar v sT || stmtWritesVar v sE) := rfl
private theorem stmtWritesVar_whileTrue (v c : FVar) (b : FStmt) : stmtWritesVar v (.whileTrue c b) = stmtWritesVar v b := rfl

private theorem evalPureAtom_preserves_unwritten {v : FVar} {s : FStmt} {env e' : FEnv} {c : FCost}
    (hNW : stmtWritesVar v s = false) (h : evalPureAtom s env = some (e', c)) :
    e' v = env v := by
  have hUpd : ∀ d val, Nat.beq d v = false → Function.update env d val v = env v :=
    fun d val hNe => Function.update_of_ne (Ne.symm (beq_eq_false_iff_ne.mp hNe)) _ _
  cases s <;> dsimp only [stmtWritesVar] at hNW <;> simp only [evalPureAtom] at h <;>
    (try split at h) <;> (try split at h) <;>
    first
    | (simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact hUpd _ _ hNW)
    | (simp only [Option.map_eq_some_iff] at h; rcases h with ⟨_, _, hEq⟩;
       simp only [Prod.mk.injEq] at hEq; rw [← hEq.1]; exact hUpd _ _ hNW)
    | cases h

private theorem evalFStmtStep_preserves_unwritten {ι : Type} {W : OracleSpec ι}
    {oh : OracleHandler W} {p : FProg}
    {recEval : FStmt → FEnv → OracleComp (unifSpec + W) (Option (FEnv × FCost))}
    {v : FVar}
    (hRec : ∀ s env e' c, stmtWritesVar v s = false →
      some (e', c) ∈ support (recEval s env) → e' v = env v)
    (s : FStmt) (env e' : FEnv) (c : FCost)
    (hNW : stmtWritesVar v s = false)
    (hMem : some (e', c) ∈ support (evalFStmtStep oh p recEval s env)) :
    e' v = env v := by
  induction s generalizing env e' c with
  | skip =>
    simp only [evalFStmtStep, support_pure, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq] at hMem
    rw [← hMem.1]
  | seq s1 s2 ih1 ih2 =>
    rw [stmtWritesVar_seq, Bool.or_eq_false_iff] at hNW
    simp only [evalFStmtStep] at hMem
    rcases mem_support_fOptBind_some hMem with ⟨⟨e1, c1⟩, h1, h2⟩
    rcases mem_support_fOptMap_some h2 with ⟨⟨e2, c2⟩, h2', hEq⟩
    rcases Prod.mk.inj hEq with ⟨rfl, _⟩
    exact (ih2 e1 e2 c2 hNW.2 h2').trans (ih1 env e1 c1 hNW.1 h1)
  | ifTrue cond sT sE ihT ihE =>
    rw [stmtWritesVar_ifTrue, Bool.or_eq_false_iff] at hNW
    simp only [evalFStmtStep] at hMem
    cases hC : env cond with
    | bool b =>
      cases b with
      | true =>
        simp only [hC] at hMem
        rcases mem_support_fOptMap_some hMem with ⟨⟨e1, c1⟩, h1, hEq⟩
        rcases Prod.mk.inj hEq with ⟨rfl, _⟩
        exact ihT env e1 c1 hNW.1 h1
      | false =>
        simp only [hC] at hMem
        rcases mem_support_fOptMap_some hMem with ⟨⟨e1, c1⟩, h1, hEq⟩
        rcases Prod.mk.inj hEq with ⟨rfl, _⟩
        exact ihE env e1 c1 hNW.2 h1
    | _ => simp [hC] at hMem
  | whileTrue cond body _ =>
    rw [stmtWritesVar_whileTrue] at hNW
    simp only [evalFStmtStep] at hMem
    cases hC : env cond with
    | bool b =>
      cases b with
      | false =>
        simp only [hC, support_pure, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq] at hMem
        rw [← hMem.1]
      | true =>
        simp only [hC] at hMem
        rcases mem_support_fOptBind_some hMem with ⟨⟨e1, c1⟩, h1, h2⟩
        rcases mem_support_fOptMap_some h2 with ⟨⟨e2, c2⟩, h2', hEq⟩
        rcases Prod.mk.inj hEq with ⟨rfl, _⟩
        exact (hRec (.whileTrue cond body) e1 e2 c2 hNW h2').trans (hRec body env e1 c1 hNW h1)
    | _ => simp [hC] at hMem
  | call d fnId args =>
    dsimp only [stmtWritesVar] at hNW
    simp only [evalFStmtStep] at hMem
    cases hAt : p[fnId]? with
    | none => simp [hAt] at hMem
    | some fn =>
      by_cases hAr : args.length = fn.arity
      · simp only [hAt, hAr, ↓reduceIte] at hMem
        rcases mem_support_fOptMap_some hMem with ⟨⟨e1, c1⟩, _, hEq⟩
        rcases Prod.mk.inj hEq with ⟨rfl, _⟩
        exact Function.update_of_ne (Ne.symm (beq_eq_false_iff_ne.mp hNW)) _ _
      · simp [hAt, hAr] at hMem
  | randBytes d nb =>
    dsimp only [stmtWritesVar] at hNW
    simp only [evalFStmtStep, mem_support_bind_iff] at hMem
    rcases hMem with ⟨bs, _, hEq⟩
    simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq] at hEq
    rw [hEq.1]
    exact Function.update_of_ne (Ne.symm (beq_eq_false_iff_ne.mp hNW)) _ _
  | oracle d qS aS qV qcV acV =>
    dsimp only [stmtWritesVar] at hNW
    simp only [evalFStmtStep] at hMem
    cases hQC : env qcV with
    | nat qCap =>
      cases hAC : env acV with
      | nat aCap =>
        simp only [hQC, hAC] at hMem
        rcases mem_support_fOptMap_some hMem with ⟨⟨ans, oc⟩, _, hEq⟩
        rcases Prod.mk.inj hEq with ⟨rfl, _⟩
        exact Function.update_of_ne (Ne.symm (beq_eq_false_iff_ne.mp hNW)) _ _
      | _ => simp [hQC, hAC] at hMem
    | _ => simp [hQC] at hMem
  | _ =>
    simp only [evalFStmtStep, support_pure, Set.mem_singleton_iff] at hMem
    exact evalPureAtom_preserves_unwritten hNW hMem.symm

private theorem evalFStmt_preserves_unwritten {ι : Type} {W : OracleSpec ι}
    {oh : OracleHandler W} {p : FProg} {v : FVar}
    (fuel : Nat) (s : FStmt) (env e' : FEnv) (c : FCost)
    (hNW : stmtWritesVar v s = false)
    (hMem : some (e', c) ∈ support (evalFStmt oh p fuel s env)) :
    e' v = env v := by
  induction fuel generalizing s env e' c with
  | zero => exact evalFStmtStep_preserves_unwritten (fun _ _ _ _ _ h => by simp at h) s env e' c hNW hMem
  | succ f ih => exact evalFStmtStep_preserves_unwritten (fun s' e1 e2 c' h1 h2 => ih s' e1 e2 c' h1 h2) s env e' c hNW hMem

/-- Recognizes a list-traversal loop body that pops variable `cur` via `.head`/`.tail` or `.tail`
    and never writes `cur` again in `rest`. -/
@[expose] noncomputable def extractLoopCursor : FStmt → Option FVar
  | .seq (.head d1 cur) (.seq (.tail cur' cur'') rest) =>
    if d1 != cur && cur' == cur && cur'' == cur && !stmtWritesVar cur rest then some cur else none
  | .seq (.tail cur' cur'') rest =>
    if cur' == cur'' && !stmtWritesVar cur' rest then some cur' else none
  | _ => none

private theorem evalFStmt_extractLoopCursor_nil {ι : Type} {W : OracleSpec ι}
    {oh : OracleHandler W} {p : FProg} {fuel : Nat} {body : FStmt} {cur : FVar} {env : FEnv}
    (hExt : extractLoopCursor body = some cur) (hNil : env cur = .list []) :
    evalFStmt oh p fuel body env = pure none := by
  cases body with
  | seq s1 s2 =>
    cases s1 with
    | head d1 r =>
      cases s2 with
      | seq s2a rest =>
        cases s2a with
        | tail r1 r2 =>
          simp only [extractLoopCursor] at hExt
          split at hExt
          · cases hExt
            rw [evalFStmt_seq, evalFStmt_eq_evalPureStmt oh p fuel (.head d1 cur) env rfl]
            simp [evalPureStmt, evalPureAtom, hNil, fOptBind]
          · cases hExt
        | _ => cases hExt
      | _ => cases hExt
    | tail r1 r2 =>
      simp only [extractLoopCursor] at hExt
      split at hExt
      · rename_i hc
        cases hExt
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        rw [evalFStmt_seq, evalFStmt_eq_evalPureStmt oh p fuel (.tail cur r2) env rfl]
        simp [evalPureStmt, evalPureAtom, ← hc.1, hNil, fOptBind]
      · cases hExt
    | _ => cases hExt
  | _ => cases hExt

private theorem evalFStmt_extractLoopCursor_step {ι : Type} {W : OracleSpec ι}
    {oh : OracleHandler W} {p : FProg} {fuel : Nat} {body : FStmt} {cur : FVar}
    {xs : List FVal} {env e' : FEnv} {c : FCost}
    (hExt : extractLoopCursor body = some cur) (hCur : env cur = .list xs)
    (hSup : some (e', c) ∈ support (evalFStmt oh p fuel body env)) :
    ∃ x xs', xs = x :: xs' ∧ e' cur = .list xs' := by
  cases body with
  | seq s1 s2 =>
    cases s1 with
    | head d1 r =>
      cases s2 with
      | seq s2a rest =>
        cases s2a with
        | tail r1 r2 =>
          simp only [extractLoopCursor] at hExt
          split at hExt
          · rename_i hc
            cases hExt
            simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, Bool.not_eq_true'] at hc
            rcases hc with ⟨⟨⟨hNe, hR1⟩, hR2⟩, hNW⟩
            rw [evalFStmt_seq] at hSup
            rcases mem_support_fOptBind_some hSup with ⟨⟨e1, c1⟩, hS1, hS2⟩
            rw [evalFStmt_eq_evalPureStmt oh p fuel (.head d1 cur) env rfl] at hS1
            simp only [evalPureStmt, evalPureAtom, hCur, support_pure, Set.mem_singleton_iff] at hS1
            cases xs with
            | nil => cases hS1
            | cons x xs' =>
              simp only [Option.some.injEq, Prod.mk.injEq] at hS1
              rcases hS1 with ⟨rfl, _⟩
              rcases mem_support_fOptMap_some hS2 with ⟨⟨e2, c2⟩, hS2', hEq2⟩
              rcases Prod.mk.inj hEq2 with ⟨rfl, _⟩
              rw [evalFStmt_seq] at hS2'
              rcases mem_support_fOptBind_some hS2' with ⟨⟨e3, c3⟩, hS3, hS4⟩
              rw [hR1, hR2, evalFStmt_eq_evalPureStmt oh p fuel (.tail cur cur) _ rfl] at hS3
              simp only [evalPureStmt, evalPureAtom, Function.update_of_ne (Ne.symm hNe), hCur,
                support_pure, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq] at hS3
              rcases hS3 with ⟨rfl, _⟩
              rcases mem_support_fOptMap_some hS4 with ⟨⟨e4, c4⟩, hS4', hEq4⟩
              rcases Prod.mk.inj hEq4 with ⟨rfl, _⟩
              have hPres := evalFStmt_preserves_unwritten fuel rest _ e4 c4 hNW hS4'
              rw [Function.update_self] at hPres
              exact ⟨x, xs', rfl, hPres⟩
          · cases hExt
        | _ => cases hExt
      | _ => cases hExt
    | tail r1 r2 =>
      simp only [extractLoopCursor] at hExt
      split at hExt
      · rename_i hc
        cases hExt
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
        rcases hc with ⟨hEqR, hNW⟩
        rw [evalFStmt_seq] at hSup
        rcases mem_support_fOptBind_some hSup with ⟨⟨e1, c1⟩, hS1, hS2⟩
        rw [evalFStmt_eq_evalPureStmt oh p fuel (.tail cur r2) env rfl] at hS1
        simp only [evalPureStmt, evalPureAtom, ← hEqR, hCur, support_pure, Set.mem_singleton_iff] at hS1
        cases xs with
        | nil => cases hS1
        | cons x xs' =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hS1
          rcases hS1 with ⟨rfl, _⟩
          rcases mem_support_fOptMap_some hS2 with ⟨⟨e2, c2⟩, hS2', hEq2⟩
          rcases Prod.mk.inj hEq2 with ⟨rfl, _⟩
          have hPres := evalFStmt_preserves_unwritten fuel s2 _ e2 c2 hNW hS2'
          rw [Function.update_self] at hPres
          exact ⟨x, xs', rfl, hPres⟩
      · cases hExt
    | _ => cases hExt
  | _ => cases hExt

/-- Upper bound on the number of `mkCons acc _ acc` updates to `acc` in one execution of `s` (`@FStmt.rec`, no `brecOn`). -/
@[expose] noncomputable def checkAccBody (acc : FVar) (s : FStmt) : Option Nat :=
  let chk := fun d => if Nat.beq d acc then none else some 0
  @FStmt.rec (fun _ => Option Nat) (some 0)
    (fun _ _ a b => match a with | none => none | some n1 => match b with | none => none | some n2 => some (n1 + n2))
    (fun d _ => chk d) chk (fun d _ => chk d) (fun d _ => chk d) (fun d _ => chk d) (fun d _ => chk d)
    (fun d _ _ _ => chk d) (fun d _ => chk d) (fun d _ => chk d) (fun d _ _ => chk d) (fun d _ _ _ => chk d) (fun d _ _ => chk d)
    (fun d _ => chk d) (fun d _ => chk d) chk (fun d _ tl => if Nat.beq d acc then (if Nat.beq tl acc then some 1 else none) else some 0)
    (fun d _ => chk d) (fun d _ => chk d) (fun d _ => chk d) (fun d _ => chk d) (fun d _ _ => chk d) (fun d _ _ => chk d)
    (fun d _ _ => chk d) (fun d _ _ _ => chk d) (fun d _ _ => chk d) (fun d _ _ => chk d) (fun d _ => chk d)
    (fun _ _ _ a b => match a with | none => none | some n1 => match b with | none => none | some n2 => some (if Nat.ble n1 n2 then n2 else n1))
    (fun _ body _ => if stmtWritesVar acc body then none else some 0)
    (fun d _ _ => chk d) (fun d _ => chk d) (fun d _ _ _ _ _ => chk d) s

private theorem checkAccBody_seq (acc : FVar) (s1 s2 : FStmt) :
    checkAccBody acc (.seq s1 s2) =
      (match checkAccBody acc s1 with | none => none | some n1 => match checkAccBody acc s2 with | none => none | some n2 => some (n1 + n2)) := rfl

private theorem checkAccBody_ifTrue (acc c : FVar) (sT sE : FStmt) :
    checkAccBody acc (.ifTrue c sT sE) =
      (match checkAccBody acc sT with | none => none | some n1 => match checkAccBody acc sE with | none => none | some n2 => some (if Nat.ble n1 n2 then n2 else n1)) := rfl

private theorem checkAccBody_whileTrue (acc c : FVar) (body : FStmt) :
    checkAccBody acc (.whileTrue c body) = (if stmtWritesVar acc body then none else some 0) := rfl

private theorem checkAccBody_step {ι : Type} {W : OracleSpec ι}
    {oh : OracleHandler W} {p : FProg} (acc : FVar) {fuel : Nat}
    (s : FStmt) (k : Nat) (ys : List FVal) (env e' : FEnv) (c : FCost)
    (hChk : checkAccBody acc s = some k) (hAcc : env acc = .list ys)
    (hSup : some (e', c) ∈ support (evalFStmt oh p fuel s env)) :
    ∃ ys', e' acc = .list ys' ∧ ys'.length ≤ ys.length + k := by
  induction s generalizing k ys env e' c with
  | skip =>
    cases hChk
    have hW : stmtWritesVar acc .skip = false := rfl
    exact ⟨ys, (evalFStmt_preserves_unwritten fuel .skip env e' c hW hSup).trans hAcc, Nat.le_refl _⟩
  | mkCons d hd tl =>
    dsimp only [checkAccBody] at hChk
    by_cases hdAcc : Nat.beq d acc = true
    · simp only [hdAcc, ↓reduceIte] at hChk
      by_cases htlAcc : Nat.beq tl acc = true
      · simp only [htlAcc, ↓reduceIte, Option.some.injEq] at hChk
        cases hChk
        have hdEq : d = acc := Nat.beq_eq.mp hdAcc
        have htlEq : tl = acc := Nat.beq_eq.mp htlAcc
        subst hdEq; subst htlEq
        rw [evalFStmt_eq_evalPureStmt oh p fuel _ env rfl] at hSup
        simp only [evalPureStmt, evalPureAtom, hAcc, support_pure, Set.mem_singleton_iff,
          Option.some.injEq, Prod.mk.injEq] at hSup
        rcases hSup with ⟨rfl, _⟩
        exact ⟨env hd :: ys, Function.update_self _ _ _, Nat.le_refl _⟩
      · simp only [htlAcc] at hChk; cases hChk
    · simp only [hdAcc] at hChk
      cases hChk
      have hNW : stmtWritesVar acc (.mkCons d hd tl) = false := Bool.eq_false_iff.mpr hdAcc
      exact ⟨ys, (evalFStmt_preserves_unwritten fuel _ env e' c hNW hSup).trans hAcc, Nat.le_refl _⟩
  | seq s1 s2 ih1 ih2 =>
    rw [checkAccBody_seq] at hChk
    cases h1 : checkAccBody acc s1 with
    | none => rw [h1] at hChk; cases hChk
    | some n1 =>
      rw [h1] at hChk
      cases h2 : checkAccBody acc s2 with
      | none => rw [h2] at hChk; cases hChk
      | some n2 =>
        rw [h2] at hChk; cases hChk
        rw [evalFStmt_seq] at hSup
        rcases mem_support_fOptBind_some hSup with ⟨⟨e1, c1⟩, hS1, hS2⟩
        rcases mem_support_fOptMap_some hS2 with ⟨⟨e2, c2⟩, hS2', hEq⟩
        rcases Prod.mk.inj hEq with ⟨rfl, _⟩
        rcases ih1 n1 ys env e1 c1 h1 hAcc hS1 with ⟨ys1, hY1, hL1⟩
        rcases ih2 n2 ys1 e1 e2 c2 h2 hY1 hS2' with ⟨ys2, hY2, hL2⟩
        exact ⟨ys2, hY2, Nat.le_trans hL2 (by rw [← Nat.add_assoc]; exact Nat.add_le_add_right hL1 n2)⟩
  | ifTrue cond sT sE ihT ihE =>
    rw [checkAccBody_ifTrue] at hChk
    cases h1 : checkAccBody acc sT with
    | none => rw [h1] at hChk; cases hChk
    | some n1 =>
      rw [h1] at hChk
      cases h2 : checkAccBody acc sE with
      | none => rw [h2] at hChk; cases hChk
      | some n2 =>
        rw [h2] at hChk; cases hChk
        have hM1 : n1 ≤ if Nat.ble n1 n2 then n2 else n1 := by
          cases hB : Nat.ble n1 n2 with
          | true => exact Nat.ble_eq.mp hB
          | false => exact Nat.le_refl n1
        have hM2 : n2 ≤ if Nat.ble n1 n2 then n2 else n1 := by
          cases hB : Nat.ble n1 n2 with
          | true => exact Nat.le_refl n2
          | false => exact Nat.le_of_lt (Nat.not_le.mp fun hLe => by
              have hT : Nat.ble n1 n2 = true := Nat.ble_eq.mpr hLe
              rw [hT] at hB; cases hB)
        cases hC : env cond with
        | bool b =>
          cases b with
          | true =>
            rw [evalFStmt_ifTrue_true (hc := hC)] at hSup
            rcases mem_support_fOptMap_some hSup with ⟨⟨e1, c1⟩, hS1, hEq⟩
            rcases Prod.mk.inj hEq with ⟨rfl, _⟩
            rcases ihT n1 ys env e1 c1 h1 hAcc hS1 with ⟨ys1, hY1, hL1⟩
            exact ⟨ys1, hY1, Nat.le_trans hL1 (Nat.add_le_add_left hM1 _)⟩
          | false =>
            rw [evalFStmt_ifTrue_false (hc := hC)] at hSup
            rcases mem_support_fOptMap_some hSup with ⟨⟨e1, c1⟩, hS1, hEq⟩
            rcases Prod.mk.inj hEq with ⟨rfl, _⟩
            rcases ihE n2 ys env e1 c1 h2 hAcc hS1 with ⟨ys1, hY1, hL1⟩
            exact ⟨ys1, hY1, Nat.le_trans hL1 (Nat.add_le_add_left hM2 _)⟩
        | _ => cases fuel <;> (dsimp only [evalFStmt, evalFStmtStep] at hSup; rw [hC] at hSup; simp at hSup)
  | whileTrue cond body _ =>
    rw [checkAccBody_whileTrue] at hChk
    split at hChk
    · cases hChk
    · rename_i hNW
      cases hChk
      have hW : stmtWritesVar acc (.whileTrue cond body) = false := Bool.eq_false_iff.mpr hNW
      exact ⟨ys, (evalFStmt_preserves_unwritten fuel (.whileTrue cond body) env e' c hW hSup).trans hAcc, Nat.le_refl _⟩
  | _ =>
    dsimp only [checkAccBody] at hChk
    split at hChk
    · cases hChk
    · rename_i hNW
      cases hChk
      exact ⟨ys, (evalFStmt_preserves_unwritten fuel _ env e' c
        (by dsimp only [stmtWritesVar]; exact Bool.eq_false_iff.mpr hNW) hSup).trans hAcc, Nat.le_refl _⟩

private theorem stmtWritesVar_refines {cfg : StaticCfg} {B0 : Nat} {v : FVar} {s0 s : FStmt}
    (hRef : StmtRefines cfg B0 s0 s) : stmtWritesVar v s0 = stmtWritesVar v s := by
  induction hRef with
  | refl _ => rfl
  | constNat _ _ _ _ _ => rfl
  | seq _ _ ih1 ih2 => rw [stmtWritesVar_seq, stmtWritesVar_seq, ih1, ih2]
  | ifTrue _ _ _ ihT ihE => rw [stmtWritesVar_ifTrue, stmtWritesVar_ifTrue, ihT, ihE]
  | whileTrue _ _ ihB => rw [stmtWritesVar_whileTrue, stmtWritesVar_whileTrue, ihB]

private theorem extractLoopCursor_refines {cfg : StaticCfg} {B0 : Nat} {s0 s : FStmt}
    (hRef : StmtRefines cfg B0 s0 s) : extractLoopCursor s0 = extractLoopCursor s := by
  match hRef with
  | .refl _ => rfl
  | .constNat .. => rfl
  | .ifTrue .. => rfl
  | .whileTrue .. => rfl
  | .seq h1 h2 =>
    match h1 with
    | .refl s01 =>
      cases s01 with
      | head d1 cur =>
        match h2 with
        | .refl _ => rfl
        | .constNat .. | .ifTrue .. | .whileTrue .. => rfl
        | .seq h2a h2b =>
          match h2a with
          | .refl s2a =>
            cases s2a with
            | tail r1 r2 =>
              simp only [extractLoopCursor, stmtWritesVar_refines h2b]
            | _ => rfl
          | .constNat .. | .seq .. | .ifTrue .. | .whileTrue .. => rfl
      | tail r1 r2 =>
        simp only [extractLoopCursor, stmtWritesVar_refines h2]
      | _ => rfl
    | .constNat .. | .seq .. | .ifTrue .. | .whileTrue .. => rfl

private theorem checkAccBody_refines {cfg : StaticCfg} {B0 : Nat} {v : FVar} {s0 s : FStmt}
    (hRef : StmtRefines cfg B0 s0 s) : checkAccBody v s0 = checkAccBody v s := by
  induction hRef with
  | refl _ => rfl
  | constNat _ _ _ _ _ => rfl
  | seq _ _ ih1 ih2 => rw [checkAccBody_seq, checkAccBody_seq, ih1, ih2]
  | ifTrue _ _ _ ih1 ih2 => rw [checkAccBody_ifTrue, checkAccBody_ifTrue, ih1, ih2]
  | whileTrue _ hB _ => rw [checkAccBody_whileTrue, checkAccBody_whileTrue, stmtWritesVar_refines hB]

-- ============================================================================
-- Section 4: `FValBytesLe`, `VmLayout`, & Unified `AbsKind` Lattice
-- ============================================================================

mutual
/-- Recursive byte-length bound on every `.bytes` leaf inside an `FVal`. -/
@[expose] def FValBytesLe (M : Nat) : FVal → Prop
  | .unit | .bool _ | .nat _ => True
  | .bytes bs => bs.length ≤ M
  | .tagged _ v => FValBytesLe M v
  | .tuple vs | .list vs => FValBytesLeList M vs

/-- Elementwise `FValBytesLe M` on a list of `FVal`s. -/
@[expose] def FValBytesLeList (M : Nat) : List FVal → Prop
  | [] => True
  | v :: vs => FValBytesLe M v ∧ FValBytesLeList M vs
end

theorem fvalBytesLe_mono {M1 M2 : Nat} (hM : M1 ≤ M2) :
    ∀ (v : FVal), FValBytesLe M1 v → FValBytesLe M2 v
  | .unit, _ | .bool _, _ | .nat _, _ => trivial
  | .bytes _, hv => Nat.le_trans hv hM
  | .tagged _ v, hv => fvalBytesLe_mono hM v hv
  | .tuple vs, hv | .list vs, hv => fvalBytesLeList_mono hM vs hv
where
  fvalBytesLeList_mono {M1 M2 : Nat} (hM : M1 ≤ M2) :
      ∀ (vs : List FVal), FValBytesLeList M1 vs → FValBytesLeList M2 vs
    | [], _ => trivial
    | v :: vs, ⟨hv, hvs⟩ => ⟨fvalBytesLe_mono hM v hv, fvalBytesLeList_mono hM vs hvs⟩

private theorem fvalBytesLeList_mono {M1 M2 : Nat} (hM : M1 ≤ M2) (vs : List FVal)
    (h : FValBytesLeList M1 vs) : FValBytesLeList M2 vs :=
  fvalBytesLe_mono.fvalBytesLeList_mono hM vs h

theorem fvalBytesLeList_iff {M : Nat} :
    ∀ (vs : List FVal), FValBytesLeList M vs ↔ ∀ v ∈ vs, FValBytesLe M v
  | [] => by simp [FValBytesLeList]
  | v :: vs => by simp only [FValBytesLeList, List.mem_cons, forall_eq_or_imp, fvalBytesLeList_iff vs]

private theorem fvalBytesLeList_getElem? {M : Nat} {vs : List FVal} (h : FValBytesLeList M vs)
    {i : Nat} {v : FVal} (hi : vs[i]? = some v) : FValBytesLe M v :=
  (fvalBytesLeList_iff vs).mp h v (List.mem_of_getElem? hi)

theorem fvalBytesLeList_getD {M : Nat} :
    ∀ (vs : List FVal) (i : Nat), FValBytesLeList M vs → FValBytesLe M (vs.getD i (.nat 0))
  | [], _, _ => trivial
  | _ :: _, 0, ⟨hv, _⟩ => hv
  | _ :: vs, i + 1, ⟨_, hvs⟩ => fvalBytesLeList_getD vs i hvs

theorem fvalBytesLeList_set {M : Nat} :
    ∀ {vs : List FVal}, FValBytesLeList M vs → ∀ (i : Nat) {v : FVal}, FValBytesLe M v →
      FValBytesLeList M (vs.set i v)
  | [], _, _, _, _ => trivial
  | _ :: _, ⟨_, hRest⟩, 0, _, hv => ⟨hv, hRest⟩
  | _ :: _, ⟨hHead, hRest⟩, i + 1, _, hv => ⟨hHead, fvalBytesLeList_set hRest i hv⟩

theorem fvalBytesLe_of_fvalSmall {B M : Nat} :
    ∀ (v : FVal), FValSmall B M v → FValBytesLe M v
  | .unit, _ | .bool _, _ | .nat _, _ => trivial
  | .bytes _, h => h
  | .tagged _ v, h => fvalBytesLe_of_fvalSmall v h.2
  | .tuple vs, h | .list vs, h => fvalBytesLeList_of_fvalSmallList vs h
where
  fvalBytesLeList_of_fvalSmallList {B M : Nat} :
      ∀ (vs : List FVal), FValSmallList B M vs → FValBytesLeList M vs
    | [], _ => trivial
    | v :: vs, ⟨h1, h2⟩ => ⟨fvalBytesLe_of_fvalSmall v h1, fvalBytesLeList_of_fvalSmallList vs h2⟩

theorem fvalSmallLike_fvalBytesLe (B M : Nat) : FValSmallLike B M (FValBytesLe M) :=
  { unit := trivial, bool := fun _ => trivial, nat := fun _ _ => trivial,
    bytes := fun _ h => h, tagged := fun _ _ _ h => h,
    tuple := fun vs h => (fvalBytesLeList_iff vs).mpr h,
    list := fun xs h => (fvalBytesLeList_iff xs).mpr h }

theorem fvalSmallLike_fvalSmall (B M : Nat) : FValSmallLike B M (FValSmall B M) where
  unit := trivial
  bool _ := trivial
  nat _ h := h
  bytes _ h := h
  tagged _ _ ht hv := ⟨ht, hv⟩
  tuple vs hv := by
    induction vs with
    | nil => trivial
    | cons x xs ih => exact ⟨hv x (List.mem_cons_self ..), ih fun y hy => hv y (List.mem_cons_of_mem _ hy)⟩
  list vs hv := by
    induction vs with
    | nil => trivial
    | cons x xs ih => exact ⟨hv x (List.mem_cons_self ..), ih fun y hy => hv y (List.mem_cons_of_mem _ hy)⟩

theorem queryBytesLe_of_fvalBytesLe {S : Setup} {M : Nat} {gq : KeyIndQuery S}
    (hQM : FValBytesLe M (keyIndQueryToFVal gq)) : queryBytesLe M gq := by
  cases gq with
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | testSession _
  | revealDhSecrets | revealSessionKey _ | revealSpkSk _ _ => trivial
  | initiateOPK _ _ bd | initiateNoOPK _ _ bd =>
    simp only [keyIndQueryToFVal, FValBytesLe, FValBytesLeList, preKeyBundleToFVal,
      true_and, and_true] at hQM
    rcases hQM with ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨h1, h2, h3, ?_, h5, h6⟩
    intro p hOpk
    rw [hOpk] at h4
    simp only [optToFVal, FValBytesLe, FValBytesLeList, true_and, and_true] at h4
    exact h4
  | acceptOPK _ _ _ hdr | acceptNoOPK _ _ _ hdr =>
    simp only [keyIndQueryToFVal, FValBytesLe, FValBytesLeList, handshakeHdrToFVal,
      true_and, and_true] at hQM
    rcases hQM with ⟨h1, h2, _, h3⟩
    exact ⟨h1, h2, h3⟩
  | roQuery _ => exact hQM
  | registerKey _ => exact hQM

theorem fvalStateFields_getD {isAvl : Nat → Bool} {B M H : Nat} :
    ∀ (base : Nat) (vs : List FVal) (i : Nat),
      FValStateFields isAvl B M H base vs → i < vs.length →
      isAvl (base + i) = false → FValSmall B M (vs.getD i (.nat 0))
  | _, [], i, _, hi, _ => False.elim (Nat.not_lt_zero i hi)
  | base, _ :: _, 0, ⟨hV, _⟩, _, hF => by
    rw [Nat.add_zero] at hF; rw [hF] at hV; simp only [Bool.false_eq_true, ↓reduceIte] at hV; exact hV
  | base, _ :: vs, i + 1, ⟨_, hRest⟩, hi, hF =>
    fvalStateFields_getD (base + 1) vs i hRest (Nat.lt_of_succ_lt_succ hi)
      (by rw [show (base + 1) + i = base + (i + 1) by ac_rfl]; exact hF)

theorem fvalStateFields_bytesLe {isAvl : Nat → Bool} {B M H : Nat}
    {base : Nat} {fs : List FVal} (h : FValStateFields isAvl B M H base fs)
    {i : Nat} (hi : i < fs.length) (hF : isAvl (base + i) = false) :
    FValBytesLe M (fs.getD i (.nat 0)) :=
  fvalBytesLe_of_fvalSmall _ (fvalStateFields_getD base fs i h hi hF)

/-- Tuple layout of a VM state value (parameterizing `Sig`'s 20-tuple and `Gdh`'s 16-tuple). -/
structure VmLayout where
  nFields       : Nat
  avlIdx        : Nat
  isOnField     : Nat → Bool
  isFgField     : Nat → Bool
  isOffField    : Nat → Bool
  isScalarField : Nat → Bool
  usePre        : Bool
  mutPreMin     : Nat
  isKeepPre     : Nat → Bool

/-- Well-formedness invariants on a `VmLayout`. -/
structure VmLayoutWf (L : VmLayout) : Prop where
  on_lt       : ∀ i, L.isOnField i = true → i < L.nFields ∧ i ≠ L.avlIdx
  fg_lt       : ∀ i, L.isFgField i = true → i < L.nFields ∧ i ≠ L.avlIdx
  off_lt      : ∀ i, L.isOffField i = true → i < L.nFields ∧ i ≠ L.avlIdx
  scalar_disj : ∀ i, L.isScalarField i = true →
    i < L.nFields ∧ i ≠ L.avlIdx ∧
    L.isOnField i = false ∧ L.isFgField i = false ∧ L.isOffField i = false
  on_345      : L.isOnField 3 = true ∧ L.isOnField 4 = true ∧ L.isOnField 5 = true
  on_fg_disj  : ∀ i, L.isOnField i = true → L.isFgField i = false ∧ L.isOffField i = false
  fg_off_disj : ∀ i, L.isFgField i = true → L.isOffField i = false
  keepPre_sub : ∀ i, L.isKeepPre i = true → L.isOnField i = true ∧ i < L.mutPreMin
  keepPre_345 : L.usePre = true →
    L.isKeepPre 3 = true ∧ L.isKeepPre 4 = true ∧ L.isKeepPre 5 = true

/-- Unified abstract value kind for FunVM static cost checking. -/
inductive AbsKind where
  | nat32
  | byte1
  | bytes32
  | bytes64
  | nilList
  | onList
  | offList
  | fgList
  | small
  | plus1
  | vmFull
  | vmPre
  | vmMut (k3 k4 k5 : Bool)
  | pairVm
  | any

/-- True iff `k` is a statically bounded list kind usable as a loop cursor. -/
@[expose] def AbsKind.isLoopKind : AbsKind → Bool
  | .nilList | .onList | .offList | .fgList => true
  | _ => false

/-- Lattice order on `AbsKind` (single-dispatch on `b` to avoid quadratic 2-arg match splitters). -/
@[expose] def AbsKind.le (a b : AbsKind) : Bool :=
  match b with
  | .any => true
  | .plus1 =>
    match a with
    | .vmFull | .vmPre | .vmMut _ _ _ | .pairVm | .any => false
    | _ => true
  | .small =>
    match a with
    | .plus1 | .vmFull | .vmPre | .vmMut _ _ _ | .pairVm | .any => false
    | _ => true
  | .nat32 => match a with | .nat32 => true | _ => false
  | .byte1 => match a with | .byte1 => true | _ => false
  | .bytes32 => match a with | .byte1 | .bytes32 => true | _ => false
  | .bytes64 => match a with | .byte1 | .bytes32 | .bytes64 => true | _ => false
  | .nilList => match a with | .nilList => true | _ => false
  | .onList => match a with | .nilList | .onList => true | _ => false
  | .offList => match a with | .nilList | .offList => true | _ => false
  | .fgList => match a with | .nilList | .onList | .offList | .fgList => true | _ => false
  | .vmFull => match a with | .vmFull => true | _ => false
  | .vmPre => match a with | .vmFull | .vmPre => true | _ => false
  | .vmMut b3 b4 b5 =>
    match a with
    | .vmFull | .vmPre => true
    | .vmMut a3 a4 a5 => (!b3 || a3) && (!b4 || a4) && (!b5 || a5)
    | _ => false
  | .pairVm => match a with | .pairVm => true | _ => false

/-- Lattice join on `AbsKind`. -/
@[expose] def AbsKind.join (a b : AbsKind) : AbsKind :=
  if a.le b then b
  else if b.le a then a
  else
    match a with
    | .onList =>
      match b with
      | .offList => .fgList
      | _ => if b.le .small then .small else if b.le .plus1 then .plus1 else .any
    | .offList =>
      match b with
      | .onList => .fgList
      | _ => if b.le .small then .small else if b.le .plus1 then .plus1 else .any
    | .vmMut a3 a4 a5 =>
      match b with
      | .vmMut b3 b4 b5 => .vmMut (a3 && b3) (a4 && b4) (a5 && b5)
      | _ => .any
    | _ =>
      if a.le .small && b.le .small then .small
      else if a.le .plus1 && b.le .plus1 then .plus1
      else .any

private theorem absKind_le_refl (a : AbsKind) : a.le a = true := by
  cases a with
  | vmMut a3 a4 a5 => cases a3 <;> cases a4 <;> cases a5 <;> rfl
  | _ => rfl

private theorem absKind_le_join_left (a b : AbsKind) : a.le (a.join b) = true := by
  unfold AbsKind.join
  cases hab : a.le b
  · cases hba : b.le a
    · cases a <;> cases b <;> first
        | rfl
        | (rename_i a3 a4 a5 b3 b4 b5; cases a3 <;> cases a4 <;> cases a5 <;> cases b3 <;> cases b4 <;> cases b5 <;> rfl)
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact absKind_le_refl a
  · simp only [↓reduceIte]; exact hab

private theorem absKind_le_join_right (a b : AbsKind) : b.le (a.join b) = true := by
  unfold AbsKind.join
  cases hab : a.le b
  · cases hba : b.le a
    · cases a <;> cases b <;> first
        | rfl
        | (rename_i a3 a4 a5 b3 b4 b5; cases a3 <;> cases a4 <;> cases a5 <;> cases b3 <;> cases b4 <;> cases b5 <;> rfl)
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hba
  · simp only [↓reduceIte]; exact absKind_le_refl b

/-- Byte-length bound on all non-AVL fields of a VM state tuple. -/
@[expose] def FValVmBytesLe (L : VmLayout) (M : Nat) (fs : List FVal) : Prop :=
  fs.length = L.nFields ∧ ∀ i < L.nFields, i ≠ L.avlIdx → FValBytesLe M (fs.getD i (.nat 0))

theorem list_getD_set_same {α : Type} (d : α) :
    ∀ (xs : List α) (i : Nat) (v : α), i < xs.length → (xs.set i v).getD i d = v
  | [], _, _, h => False.elim (Nat.not_lt_zero _ h)
  | _ :: _, 0, _, _ => rfl
  | _ :: xs, i + 1, v, h => list_getD_set_same d xs i v (Nat.lt_of_succ_lt_succ h)

theorem list_getD_set_ne {α : Type} (d : α) :
    ∀ (xs : List α) (i j : Nat) (v : α), j ≠ i → (xs.set i v).getD j d = xs.getD j d
  | [], _, _, _, _ => rfl
  | _ :: _, 0, 0, _, h => False.elim (h rfl)
  | _ :: _, 0, _ + 1, _, _ => rfl
  | _ :: _, _ + 1, 0, _, _ => rfl
  | _ :: xs, i + 1, j + 1, v, h => list_getD_set_ne d xs i j v (fun he => h (congrArg Nat.succ he))

theorem list_getD_of_getElem? {α : Type} (d : α) :
    ∀ (xs : List α) (i : Nat) (v : α), xs[i]? = some v → xs.getD i d = v
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; rfl
  | _ :: xs, i + 1, v, h => list_getD_of_getElem? d xs i v h

private theorem fvalVmBytesLe_set {L : VmLayout} {M : Nat} {fs : List FVal} (h : FValVmBytesLe L M fs)
    (idx : Nat) {val : FVal} (hval : idx ≠ L.avlIdx → FValBytesLe M val) :
    FValVmBytesLe L M (fs.set idx val) := by
  refine ⟨by rw [List.length_set, h.1], fun i hi hNe => ?_⟩
  by_cases hEq : i = idx
  · subst hEq
    rw [list_getD_set_same (.nat 0) fs i val (h.1 ▸ hi)]
    exact hval hNe
  · rw [list_getD_set_ne (.nat 0) fs idx i val hEq]
    exact h.2 i hi hNe

/-- Semantic interpretation of `AbsKind` relative to `VmLayout L` and bounds `(mOn, mOff, M)`. -/
@[expose] def AbsKindOk (L : VmLayout) (mOn mOff M : Nat) : AbsKind → FVal → Prop
  | .nat32, v => ∃ k, v = .nat k ∧ k ≤ 32
  | .byte1, v => ∃ bs, v = .bytes bs ∧ bs.length ≤ 1
  | .bytes32, v => ∃ bs, v = .bytes bs ∧ bs.length ≤ 32
  | .bytes64, v => ∃ bs, v = .bytes bs ∧ bs.length ≤ 64
  | .nilList, v => v = .list []
  | .onList, v => ∃ xs, v = .list xs ∧ xs.length ≤ mOn ∧ FValBytesLeList M xs
  | .offList, v => ∃ xs, v = .list xs ∧ xs.length ≤ mOff ∧ FValBytesLeList M xs
  | .fgList, v => ∃ xs, v = .list xs ∧ xs.length ≤ mOff + mOn ∧ FValBytesLeList M xs
  | .small, v => FValBytesLe M v
  | .plus1, v => FValBytesLe (M + 1) v
  | .vmFull, v =>
    ∃ fs, v = .tuple fs ∧ FValVmBytesLe L M fs ∧
      (∀ i, L.isOnField i = true → ∃ xs, fs.getD i (.nat 0) = .list xs ∧ xs.length ≤ mOn) ∧
      (∀ i, L.isFgField i = true → ∃ xs, fs.getD i (.nat 0) = .list xs ∧ xs.length ≤ mOff + mOn) ∧
      (∀ i, L.isOffField i = true → ∃ xs, fs.getD i (.nat 0) = .list xs ∧ xs.length ≤ mOff)
  | .vmPre, v =>
    ∃ fs, v = .tuple fs ∧ FValVmBytesLe L M fs ∧
      (∀ i, L.isKeepPre i = true → ∃ xs, fs.getD i (.nat 0) = .list xs ∧ xs.length ≤ mOn) ∧
      (L.usePre = false →
        (∃ xs, fs.getD 3 (.nat 0) = .list xs ∧ xs.length ≤ mOn) ∧
        (∃ xs, fs.getD 4 (.nat 0) = .list xs ∧ xs.length ≤ mOn) ∧
        (∃ xs, fs.getD 5 (.nat 0) = .list xs ∧ xs.length ≤ mOn))
  | .vmMut k3 k4 k5, v =>
    ∃ fs, v = .tuple fs ∧ FValVmBytesLe L M fs ∧
      (k3 = true → ∃ xs, fs.getD 3 (.nat 0) = .list xs ∧ xs.length ≤ mOn) ∧
      (k4 = true → ∃ xs, fs.getD 4 (.nat 0) = .list xs ∧ xs.length ≤ mOn) ∧
      (k5 = true → ∃ xs, fs.getD 5 (.nat 0) = .list xs ∧ xs.length ≤ mOn)
  | .pairVm, v =>
    ∃ v0 v1 fs, v = .tuple [v0, v1] ∧ v0 = .tuple fs ∧ FValVmBytesLe L M fs ∧ FValBytesLe M v1
  | .any, _ => True

theorem absKindOk_le {L : VmLayout} (hL : VmLayoutWf L) {mOn mOff M : Nat} (hM : 16384 ≤ M)
    {a b : AbsKind} (hle : a.le b = true) {v : FVal} (hv : AbsKindOk L mOn mOff M a v) :
    AbsKindOk L mOn mOff M b v := by
  have h1_32 : 1 ≤ 32 := by decide
  have h32_64 : 32 ≤ 64 := by decide
  have h64 : 64 ≤ M := Nat.le_trans (by decide : 64 ≤ 16384) hM
  have hM1 : M ≤ M + 1 := Nat.le_succ M
  cases a <;> cases b <;> try exact hv
  all_goals try exact trivial
  all_goals try exact False.elim (Bool.noConfusion hle)
  · rcases hv with ⟨k, rfl, _⟩; exact trivial
  · rcases hv with ⟨k, rfl, _⟩; exact trivial
  · rcases hv with ⟨bs, rfl, hl⟩; exact ⟨bs, rfl, Nat.le_trans hl h1_32⟩
  · rcases hv with ⟨bs, rfl, hl⟩; exact ⟨bs, rfl, Nat.le_trans hl (Nat.le_trans h1_32 h32_64)⟩
  · rcases hv with ⟨bs, rfl, hl⟩; exact Nat.le_trans hl (Nat.le_trans h1_32 (Nat.le_trans h32_64 h64))
  · rcases hv with ⟨bs, rfl, hl⟩; exact Nat.le_trans hl (Nat.le_trans h1_32 (Nat.le_trans h32_64 (Nat.le_trans h64 hM1)))
  · rcases hv with ⟨bs, rfl, hl⟩; exact ⟨bs, rfl, Nat.le_trans hl h32_64⟩
  · rcases hv with ⟨bs, rfl, hl⟩; exact Nat.le_trans hl (Nat.le_trans h32_64 h64)
  · rcases hv with ⟨bs, rfl, hl⟩; exact Nat.le_trans hl (Nat.le_trans h32_64 (Nat.le_trans h64 hM1))
  · rcases hv with ⟨bs, rfl, hl⟩; exact Nat.le_trans hl h64
  · rcases hv with ⟨bs, rfl, hl⟩; exact Nat.le_trans hl (Nat.le_trans h64 hM1)
  · subst hv; exact ⟨[], rfl, Nat.zero_le _, trivial⟩
  · subst hv; exact ⟨[], rfl, Nat.zero_le _, trivial⟩
  · subst hv; exact ⟨[], rfl, Nat.zero_le _, trivial⟩
  · subst hv; exact trivial
  · subst hv; exact trivial
  · rcases hv with ⟨xs, rfl, hl, hb⟩; exact ⟨xs, rfl, Nat.le_trans hl (Nat.le_add_left _ _), hb⟩
  · rcases hv with ⟨xs, rfl, _, hb⟩; exact hb
  · rcases hv with ⟨xs, rfl, _, hb⟩; exact fvalBytesLeList_mono hM1 xs hb
  · rcases hv with ⟨xs, rfl, hl, hb⟩; exact ⟨xs, rfl, Nat.le_trans hl (Nat.le_add_right _ _), hb⟩
  · rcases hv with ⟨xs, rfl, _, hb⟩; exact hb
  · rcases hv with ⟨xs, rfl, _, hb⟩; exact fvalBytesLeList_mono hM1 xs hb
  · rcases hv with ⟨xs, rfl, _, hb⟩; exact hb
  · rcases hv with ⟨xs, rfl, _, hb⟩; exact fvalBytesLeList_mono hM1 xs hb
  · exact fvalBytesLe_mono hM1 v hv
  · rcases hv with ⟨fs, rfl, hVm, hOn, _, _⟩
    exact ⟨fs, rfl, hVm, fun i hi => hOn i (hL.keepPre_sub i hi).1,
      fun _ => ⟨hOn 3 hL.on_345.1, hOn 4 hL.on_345.2.1, hOn 5 hL.on_345.2.2⟩⟩
  · rcases hv with ⟨fs, rfl, hVm, hOn, _, _⟩
    exact ⟨fs, rfl, hVm, fun _ => hOn 3 hL.on_345.1, fun _ => hOn 4 hL.on_345.2.1, fun _ => hOn 5 hL.on_345.2.2⟩
  · rcases hv with ⟨fs, rfl, hVm, hKP, hNP⟩
    cases hU : L.usePre with
    | true =>
      have h345 := hL.keepPre_345 hU
      exact ⟨fs, rfl, hVm, fun _ => hKP 3 h345.1, fun _ => hKP 4 h345.2.1, fun _ => hKP 5 h345.2.2⟩
    | false =>
      have h345 := hNP hU
      exact ⟨fs, rfl, hVm, fun _ => h345.1, fun _ => h345.2.1, fun _ => h345.2.2⟩
  · rename_i a3 a4 a5 b3 b4 b5
    dsimp only [AbsKind.le] at hle
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hle
    rcases hv with ⟨fs, rfl, hVm, h3, h4, h5⟩
    exact ⟨fs, rfl, hVm,
      fun hb3 => h3 (Or.elim hle.1.1 (fun h => False.elim (Bool.noConfusion (h.symm.trans hb3))) id),
      fun hb4 => h4 (Or.elim hle.1.2 (fun h => False.elim (Bool.noConfusion (h.symm.trans hb4))) id),
      fun hb5 => h5 (Or.elim hle.2 (fun h => False.elim (Bool.noConfusion (h.symm.trans hb5))) id)⟩

/-- Lookup a variable's abstract kind in a list state (default `.any`, always sound out-of-bounds). -/
@[expose] def getKind : List AbsKind → FVar → AbsKind
  | [], _ => .any
  | k :: _, 0 => k
  | _ :: ks, v + 1 => getKind ks v

theorem getKind_eq_getD : ∀ (st : List AbsKind) (v : FVar), getKind st v = st.getD v .any
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: ks, v + 1 => getKind_eq_getD ks v

/-- Update a variable's abstract kind in a list state. -/
@[expose] def setKind (st : List AbsKind) (v : FVar) (k : AbsKind) : List AbsKind :=
  st.set v k

/-- Pointwise lattice join of two abstract states. -/
@[expose] def joinKinds : List AbsKind → List AbsKind → List AbsKind
  | [], _ => []
  | a :: as, [] => a.join .any :: joinKinds as []
  | a :: as, b :: bs => a.join b :: joinKinds as bs

/-- Pointwise lattice order check on two abstract states. -/
@[expose] def leKinds : List AbsKind → List AbsKind → Bool
  | [], _ => true
  | a :: as, [] => a.le .any && leKinds as []
  | a :: as, b :: bs => a.le b && leKinds as bs

/-- Downgrade every variable written by `body` (except loop cursor `cur`) to `.small` or `.any`.
    Short-circuits `.any` and `.small` without calling `stmtWritesVar`. -/
@[expose] noncomputable def downgradeWrittenAux (body : FStmt) (cur : FVar) : Nat → List AbsKind → List AbsKind
  | _, [] => []
  | i, k :: ks =>
    let k' :=
      match k with
      | .any => .any
      | .small => .small
      | _ =>
        if Nat.beq i cur then k
        else if !stmtWritesVar i body then k
        else if k.le .small then .small
        else .any
    k' :: downgradeWrittenAux body cur (i + 1) ks

/-- Find all `.nilList` accumulator variables written in `body` with at most 1 `mkCons` per iteration.
    Matches `.nilList` first to skip `stmtWritesVar`/`checkAccBody` on non-nil locals. -/
@[expose] noncomputable def findAccsAux (cur : FVar) (body : FStmt) : Nat → List AbsKind → List FVar
  | _, [] => []
  | i, k :: ks =>
    let rest := findAccsAux cur body (i + 1) ks
    match k with
    | .nilList =>
      if !Nat.beq i cur && stmtWritesVar i body &&
          (match checkAccBody i body with | some n => Nat.ble n 1 | none => false)
      then i :: rest
      else rest
    | _ => rest

/-- Set every variable in `vs` to `k`. -/
@[expose] def setAccs : List FVar → AbsKind → List AbsKind → List AbsKind
  | [], _, st => st
  | v :: vs, k, st => setAccs vs k (setKind st v k)

/-- Upgrade every variable in `vs` to `k` only if its invariant kind already satisfies `≤ .small`. -/
@[expose] def setAccsIfSmall : List FVar → AbsKind → List AbsKind → List AbsKind
  | [], _, st => st
  | v :: vs, k, st =>
    let st' := if (getKind st v).le .small then setKind st v k else st
    setAccsIfSmall vs k st'

/-- Environment typing invariant for `AbsKind`. -/
@[expose] def EnvOk (L : VmLayout) (mOn mOff M : Nat) (st : List AbsKind) (env : FEnv) : Prop :=
  ∀ v : FVar, AbsKindOk L mOn mOff M (getKind st v) (env v)

private theorem envOk_set {L : VmLayout} {mOn mOff M : Nat} {st : List AbsKind} {env : FEnv}
    (hEnv : EnvOk L mOn mOff M st env) (d : FVar) {k : AbsKind} {val : FVal}
    (hVal : AbsKindOk L mOn mOff M k val) :
    EnvOk L mOn mOff M (setKind st d k) (Function.update env d val) := by
  intro v
  by_cases hv : v = d
  · subst hv; rw [Function.update_self]
    by_cases hLt : v < st.length
    · rw [setKind, getKind_eq_getD, list_getD_set_same .any st v k hLt]; exact hVal
    · have hGe : (st.set v k).length ≤ v := by rw [List.length_set]; exact Nat.le_of_not_lt hLt
      rw [setKind, getKind_eq_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_none hGe]; trivial
  · rw [Function.update_of_ne hv, setKind, getKind_eq_getD, list_getD_set_ne .any st d v k hv, ← getKind_eq_getD]
    exact hEnv v

private theorem joinKinds_length : ∀ (a b : List AbsKind), (joinKinds a b).length = a.length
  | [], _ => rfl
  | _ :: as, [] => congrArg Nat.succ (joinKinds_length as [])
  | _ :: as, _ :: bs => congrArg Nat.succ (joinKinds_length as bs)

private theorem joinKinds_get : ∀ {a b : List AbsKind}, a.length = b.length →
    ∀ v : FVar, getKind (joinKinds a b) v = (getKind a v).join (getKind b v)
  | [], [], _, _ => rfl
  | _ :: _, [], h, _ | [], _ :: _, h, _ => by cases h
  | a :: as, b :: bs, h, 0 => rfl
  | _ :: as, _ :: bs, h, v + 1 => joinKinds_get (Nat.succ.inj h) v

private theorem envOk_join_left {L : VmLayout} (hL : VmLayoutWf L) {mOn mOff M : Nat} (hM : 16384 ≤ M)
    {a b : List AbsKind} (hLen : a.length = b.length) {env : FEnv}
    (hEnv : EnvOk L mOn mOff M a env) : EnvOk L mOn mOff M (joinKinds a b) env := by
  intro v; rw [joinKinds_get hLen v]
  exact absKindOk_le hL hM (absKind_le_join_left _ _) (hEnv v)

private theorem envOk_join_right {L : VmLayout} (hL : VmLayoutWf L) {mOn mOff M : Nat} (hM : 16384 ≤ M)
    {a b : List AbsKind} (hLen : a.length = b.length) {env : FEnv}
    (hEnv : EnvOk L mOn mOff M b env) : EnvOk L mOn mOff M (joinKinds a b) env := by
  intro v; rw [joinKinds_get hLen v]
  exact absKindOk_le hL hM (absKind_le_join_right _ _) (hEnv v)

private theorem leKinds_get : ∀ {a b : List AbsKind}, b.length ≤ a.length → leKinds a b = true →
    ∀ v : FVar, (getKind a v).le (getKind b v) = true
  | _, [], _, _, _ => by simp [getKind, AbsKind.le]
  | [], _ :: _, hLen, _, _ => absurd hLen (Nat.not_le_of_gt (Nat.zero_lt_succ _))
  | _ :: _, _ :: _, _, hLe, 0 => (Bool.and_eq_true _ _ |>.mp hLe).1
  | _ :: as, _ :: bs, hLen, hLe, v + 1 =>
    leKinds_get (Nat.le_of_succ_le_succ hLen) (Bool.and_eq_true _ _ |>.mp hLe).2 v

private theorem envOk_of_le {L : VmLayout} (hL : VmLayoutWf L) {mOn mOff M : Nat} (hM : 16384 ≤ M)
    {a b : List AbsKind} (hLen : b.length ≤ a.length) (hLe : leKinds a b = true)
    {env : FEnv} (hEnv : EnvOk L mOn mOff M a env) : EnvOk L mOn mOff M b env :=
  fun v => absKindOk_le hL hM (leKinds_get hLen hLe v) (hEnv v)

private theorem downgradeWrittenAux_length (body : FStmt) (cur : FVar) :
    ∀ (i : Nat) (st : List AbsKind), (downgradeWrittenAux body cur i st).length = st.length
  | _, [] => rfl
  | i, _ :: ks => congrArg Nat.succ (downgradeWrittenAux_length body cur (i + 1) ks)

private theorem downgradeWrittenAux_le (body : FStmt) (cur : FVar) :
    ∀ (i : Nat) (st : List AbsKind) (v : FVar),
      (getKind st v).le (getKind (downgradeWrittenAux body cur i st) v) = true
  | _, [], _ => rfl
  | i, k :: ks, 0 => by
    dsimp only [downgradeWrittenAux, getKind]
    cases k <;> dsimp only <;> first
      | rfl
      | (split
         · exact absKind_le_refl _
         · split
           · exact absKind_le_refl _
           · split
             · rename_i hS; exact hS
             · rfl)
  | i, _ :: ks, v + 1 => downgradeWrittenAux_le body cur (i + 1) ks v

private theorem envOk_downgrade {L : VmLayout} (hL : VmLayoutWf L) {mOn mOff M : Nat} (hM : 16384 ≤ M)
    (body : FStmt) (cur : FVar) {st : List AbsKind} {env : FEnv}
    (hEnv : EnvOk L mOn mOff M st env) :
    EnvOk L mOn mOff M (downgradeWrittenAux body cur 0 st) env :=
  fun v => absKindOk_le hL hM (downgradeWrittenAux_le body cur 0 st v) (hEnv v)

private theorem setAccs_length : ∀ (vs : List FVar) (k : AbsKind) (st : List AbsKind),
    (setAccs vs k st).length = st.length
  | [], _, _ => rfl
  | v :: vs, k, st => by rw [setAccs, setAccs_length, setKind, List.length_set]

private theorem setAccsIfSmall_length : ∀ (vs : List FVar) (k : AbsKind) (st : List AbsKind),
    (setAccsIfSmall vs k st).length = st.length
  | [], _, _ => rfl
  | v :: vs, k, st => by
    dsimp only [setAccsIfSmall]
    split
    · rw [setAccsIfSmall_length, setKind, List.length_set]
    · exact setAccsIfSmall_length vs k st

private theorem envOk_setAccs {L : VmLayout} {mOn mOff M : Nat} (k : AbsKind) :
    ∀ (vs : List FVar) (st : List AbsKind) (env : FEnv),
      (∀ v ∈ vs, AbsKindOk L mOn mOff M k (env v)) →
      EnvOk L mOn mOff M st env → EnvOk L mOn mOff M (setAccs vs k st) env
  | [], _, _, _, hEnv => hEnv
  | v :: vs, st, env, hSpec, hEnv => by
    dsimp only [setAccs]
    have hV : AbsKindOk L mOn mOff M k (env v) := hSpec v (List.mem_cons_self ..)
    have hSt1 : EnvOk L mOn mOff M (setKind st v k) env := by
      rw [← Function.update_eq_self v env]; exact envOk_set hEnv v hV
    exact envOk_setAccs k vs (setKind st v k) env (fun u hu => hSpec u (List.mem_cons_of_mem _ hu)) hSt1

private theorem envOk_setAccsIfSmall {L : VmLayout} (hL : VmLayoutWf L) {mOn mOff M : Nat} (hM : 16384 ≤ M)
    (k : AbsKind) :
    ∀ (vs : List FVar) (st : List AbsKind) (env : FEnv),
      (∀ v ∈ vs, FValBytesLe M (env v) → AbsKindOk L mOn mOff M k (env v)) →
      EnvOk L mOn mOff M st env → EnvOk L mOn mOff M (setAccsIfSmall vs k st) env
  | [], _, _, _, hEnv => hEnv
  | v :: vs, st, env, hSpec, hEnv => by
    dsimp only [setAccsIfSmall]
    split
    · rename_i hSm
      have hB : FValBytesLe M (env v) := absKindOk_le hL hM hSm (hEnv v)
      have hV : AbsKindOk L mOn mOff M k (env v) := hSpec v (List.mem_cons_self ..) hB
      have hSt1 : EnvOk L mOn mOff M (setKind st v k) env := by
        rw [← Function.update_eq_self v env]; exact envOk_set hEnv v hV
      exact envOk_setAccsIfSmall hL hM k vs (setKind st v k) env
        (fun u hu => hSpec u (List.mem_cons_of_mem _ hu)) hSt1
    · exact envOk_setAccsIfSmall hL hM k vs st env
        (fun u hu => hSpec u (List.mem_cons_of_mem _ hu)) hEnv

private theorem findAccsAux_spec (cur : FVar) (body : FStmt) :
    ∀ (base : Nat) (st : List AbsKind) (v : FVar),
      v ∈ findAccsAux cur body base st →
      base ≤ v ∧ getKind st (v - base) = .nilList ∧
      ∃ n, checkAccBody v body = some n ∧ n ≤ 1
  | _, [], _, hMem => by simp [findAccsAux] at hMem
  | base, k :: ks, v, hMem => by
    dsimp only [findAccsAux] at hMem
    have hFromTail : v ∈ findAccsAux cur body (base + 1) ks →
        base ≤ v ∧ getKind (k :: ks) (v - base) = .nilList ∧
        ∃ n, checkAccBody v body = some n ∧ n ≤ 1 := fun hTail => by
      rcases findAccsAux_spec cur body (base + 1) ks v hTail with ⟨hGe, hNil, hCB⟩
      have hSub : v - base = (v - (base + 1)) + 1 := by
        have h2 : (v - (base + 1)) + (base + 1) = v := Nat.sub_add_cancel hGe
        have h3 : ((v - (base + 1)) + 1) + base = v := by
          rw [Nat.add_assoc, Nat.add_comm 1 base]; exact h2
        exact (Nat.eq_sub_of_add_eq h3).symm
      refine ⟨Nat.le_trans (Nat.le_succ base) hGe, ?_, hCB⟩
      rw [hSub]; exact hNil
    cases k with
    | nilList =>
      dsimp only at hMem
      by_cases hc : (!Nat.beq base cur && stmtWritesVar base body &&
          (match checkAccBody base body with | some n => Nat.ble n 1 | none => false)) = true
      · rw [hc] at hMem; simp only [↓reduceIte] at hMem
        simp only [Bool.and_eq_true] at hc
        rcases List.mem_cons.mp hMem with rfl | hTail
        · refine ⟨Nat.le_refl _, by rw [Nat.sub_self]; rfl, ?_⟩
          cases hCB : checkAccBody v body with
          | none => rw [hCB] at hc; cases hc.2
          | some n => rw [hCB] at hc; exact ⟨n, rfl, Nat.ble_eq.mp hc.2⟩
        · exact hFromTail hTail
      · have hcF : (!Nat.beq base cur && stmtWritesVar base body &&
            (match checkAccBody base body with | some n => Nat.ble n 1 | none => false)) = false :=
          Bool.eq_false_iff.mpr hc
        rw [hcF] at hMem; simp only [Bool.false_eq_true, ↓reduceIte] at hMem
        exact hFromTail hMem
    | _ => exact hFromTail hMem

-- ============================================================================
-- Section 5: Generic `CostAlg`, `stepPureAtom`, `stepStmt`, & Soundness
-- ============================================================================

/-- Iteration-count upper bound for each loop-cursor `AbsKind`. -/
@[expose] def loopCap (k : AbsKind) (mOn mOff : Nat) : Nat :=
  match k with
  | .nilList => 0
  | .onList => mOn
  | .offList => mOff
  | .fgList => mOff + mOn
  | _ => 0

/-- Computable cost-domain algebra plugged into `stepPureAtom` / `stepStmt`. -/
structure CostAlg (Cost : Type) where
  zero      : Cost
  ofSt      : Nat → Cost
  add       : Cost → Cost → Cost
  max       : Cost → Cost → Cost
  xorMCost? : Option Cost
  mulLoop   : AbsKind → Cost → Option Cost

/-- Exact symbolic cost of `k` loop iterations of body cost `cB` plus `(k + 1)` condition checks. -/
@[expose] def repeatCost {Cost : Type} (alg : CostAlg Cost) (cB : Cost) : Nat → Cost
  | 0 => alg.ofSt 1
  | k + 1 => alg.add (alg.add (alg.ofSt 1) cB) (repeatCost alg cB k)

/-- Semantic soundness laws for a `CostAlg` under a relational cost predicate `R`. -/
structure CostRelSpec {Cost : Type} (alg : CostAlg Cost)
    (mOn mOff M : Nat) (R : Cost → FCost → FCost → Prop) : Prop where
  pure_le     : ∀ {s : Nat} {d : FCost}, d.steps ≤ s → R (alg.ofSt s) d d
  zero_le     : R alg.zero {} {}
  add_compat  : ∀ {B1 B2 c0a c1a c0b c1b},
    R B1 c0a c1a → R B2 c0b c1b → R (alg.add B1 B2) (c0a + c0b) (c1a + c1b)
  max_left    : ∀ {B1 B2 c0 c1}, R B1 c0 c1 → R (alg.max B1 B2) c0 c1
  max_right   : ∀ {B1 B2 c0 c1}, R B2 c0 c1 → R (alg.max B1 B2) c0 c1
  xorM_le     : ∀ {cm : Cost} {d : FCost},
    alg.xorMCost? = some cm → d.steps ≤ M + 1 → R cm d d
  ofSt1_le_repeat : ∀ (cB : Cost) (k : Nat) {c0 c1 : FCost},
    R (alg.ofSt 1) c0 c1 → R (repeatCost alg cB k) c0 c1
  mulLoop_ok  : ∀ {kCur : AbsKind} {cB lp : Cost} {k : Nat} {c0 c1 : FCost},
    kCur.isLoopKind = true →
    k ≤ loopCap kCur mOn mOff →
    alg.mulLoop kCur (alg.add cB (alg.ofSt 1)) = some lp →
    R (repeatCost alg cB k) c0 c1 →
    R lp c0 c1

@[expose] def bytesLitKind (len : Nat) : AbsKind :=
  if Nat.ble len 1 then .byte1 else if Nat.ble len 32 then .bytes32
  else if Nat.ble len 64 then .bytes64 else if Nat.ble len 16384 then .small else .any

@[expose] def mkTupleKind (st : List AbsKind) (args : List FVar) : AbsKind :=
  if args.all (fun a => (getKind st a).le .small) then .small
  else match args with
    | [a0, a1] => if (getKind st a0).le (.vmMut false false false) && (getKind st a1).le .small then .pairVm else .any
    | _ => .any

@[expose] def getFieldKind (L : VmLayout) (ks : AbsKind) (idx : Nat) : AbsKind :=
  match ks with
  | .vmFull =>
    if L.isOnField idx then .onList else if L.isFgField idx then .fgList else if L.isOffField idx then .offList
    else if Nat.beq idx L.avlIdx then .any else if Nat.blt idx L.nFields then .small else .any
  | .vmPre =>
    if L.isKeepPre idx then .onList else if Nat.beq idx L.avlIdx then .any else if Nat.blt idx L.nFields then .small else .any
  | .vmMut k3 k4 k5 =>
    if (Nat.beq idx 3 && k3) || (Nat.beq idx 4 && k4) || (Nat.beq idx 5 && k5) then .onList
    else if Nat.beq idx L.avlIdx then .any else if Nat.blt idx L.nFields then .small else .any
  | .pairVm => if Nat.beq idx 0 then .vmMut false false false else if Nat.beq idx 1 then .small else .any
  | _ => if ks.le .small then .small else .any

@[expose] def setFieldKind (L : VmLayout) (ks kv : AbsKind) (idx : Nat) : AbsKind :=
  match ks with
  | .vmFull =>
    if Nat.blt idx L.nFields && (Nat.beq idx L.avlIdx || kv.le .small) then
      if Nat.beq idx L.avlIdx || L.isScalarField idx then .vmFull
      else if L.isOnField idx && kv.le .onList then .vmFull
      else if L.isFgField idx && kv.le .fgList then .vmFull
      else if L.isOffField idx && kv.le .offList then .vmFull
      else if L.usePre && Nat.ble L.mutPreMin idx then .vmPre
      else .vmMut (!Nat.beq idx 3) (!Nat.beq idx 4) (!Nat.beq idx 5)
    else .any
  | .vmPre =>
    if Nat.blt idx L.nFields && (Nat.beq idx L.avlIdx || kv.le .small) then
      if Nat.beq idx L.avlIdx then .vmPre else if L.usePre && Nat.ble L.mutPreMin idx then .vmPre
      else .vmMut (!Nat.beq idx 3) (!Nat.beq idx 4) (!Nat.beq idx 5)
    else .any
  | .vmMut k3 k4 k5 =>
    if Nat.blt idx L.nFields && (Nat.beq idx L.avlIdx || kv.le .small) then
      if Nat.beq idx L.avlIdx then .vmMut k3 k4 k5
      else .vmMut (k3 && (!Nat.beq idx 3 || kv.le .onList)) (k4 && (!Nat.beq idx 4 || kv.le .onList)) (k5 && (!Nat.beq idx 5 || kv.le .onList))
    else .any
  | _ => if ks.le .small && kv.le .small then .small else .any

@[expose] def tailKind : AbsKind → AbsKind
  | .nilList => .nilList | .onList => .onList | .offList => .offList | .fgList => .fgList
  | ks => if ks.le .small then .small else .any

@[expose] def bytesConcatKind (ka kb : AbsKind) : AbsKind :=
  if ka.le .bytes64 && kb.le .bytes64 then .small else if ka.le .byte1 && kb.le .small then .plus1 else .any

@[expose] def bytesSliceKind (ks kl : AbsKind) : AbsKind :=
  if kl.le .nat32 then .bytes32 else if ks.le .small then .small else .any

/-- Pure-atom abstract transfer for `stepStmt` (non-recursive). -/
@[expose] def stepPureAtom {Cost : Type} (L : VmLayout) (alg : CostAlg Cost)
    (s : FStmt) (st : List AbsKind) : Option (Cost × List AbsKind) :=
  match s with
  | .mov d src => some (alg.ofSt 1, setKind st d (getKind st src))
  | .constUnit d | .constBool d _ | .natOp d _ _ _ | .boolNot d _ | .getTag d _ | .isNil d _
  | .bytesLen d _ | .bytesEq d _ _ | .bytesLt d _ _ | .bytesAt d _ _ => some (alg.ofSt 1, setKind st d .small)
  | .constNat d k => some (alg.ofSt 1, setKind st d (if Nat.ble k 32 then .nat32 else .small))
  | .constZeroBytes d lv => if (getKind st lv).le .nat32 then some (alg.ofSt 33, setKind st d .bytes32) else none
  | .constBytesLit d bs => some (alg.ofSt (bs.length + 1), setKind st d (bytesLitKind bs.length))
  | .bytesOfByte d _ => some (alg.ofSt 1, setKind st d .byte1)
  | .mkTuple d args => some (alg.ofSt (args.length + 1), setKind st d (mkTupleKind st args))
  | .getField d src idx => some (alg.ofSt 1, setKind st d (getFieldKind L (getKind st src) idx))
  | .setField d src idx val => some (alg.ofSt 1, setKind st d (setFieldKind L (getKind st src) (getKind st val) idx))
  | .mkTag d _ p => some (alg.ofSt 1, setKind st d (if (getKind st p).le .small then .small else .any))
  | .getPay d src | .head d src => some (alg.ofSt 1, setKind st d (if (getKind st src).le .small then .small else .any))
  | .mkNil d => some (alg.ofSt 1, setKind st d .nilList)
  | .mkCons d h t => some (alg.ofSt 1, setKind st d (if (getKind st h).le .small && (getKind st t).le .small then .small else .any))
  | .tail d src => some (alg.ofSt 1, setKind st d (tailKind (getKind st src)))
  | .bytesConcat d a b => some (alg.ofSt 1, setKind st d (bytesConcatKind (getKind st a) (getKind st b)))
  | .bytesSlice d src _ l => some (alg.ofSt 1, setKind st d (bytesSliceKind (getKind st src) (getKind st l)))
  | .bytesXor d a b =>
    let ka := getKind st a; let kb := getKind st b
    if ka.le .bytes64 && kb.le .small then some (alg.ofSt 65, setKind st d .small)
    else if ka.le .small && kb.le .small then match alg.xorMCost? with | some cm => some (cm, setKind st d .small) | none => none
    else none
  | _ => none

@[expose] def stepWhileInv {Cost : Type}
    (runBody : List AbsKind → Option (Cost × List AbsKind)) (stInit : List AbsKind) : Option (Cost × List AbsKind) :=
  match runBody stInit with
  | none => none
  | some (c1, st1) =>
    if leKinds st1 stInit then some (c1, stInit)
    else let inv2 := joinKinds stInit st1
      match runBody inv2 with
      | none => none
      | some (c2, st2) =>
        if leKinds st2 inv2 then some (c2, inv2)
        else let inv3 := joinKinds inv2 st2
          match runBody inv3 with | none => none | some (c3, st3) => if leKinds st3 inv3 then some (c3, inv3) else none

/-- Generic structural static cost analyzer for `FStmt` using `@FStmt.rec` (no `brecOn`). -/
@[expose] noncomputable def stepStmt {Cost : Type} (L : VmLayout) (alg : CostAlg Cost)
    (dw : Bool) (lc : Nat → List AbsKind → Option (Cost × AbsKind))
    (s : FStmt) : List AbsKind → Option (Cost × List AbsKind) :=
  @FStmt.rec (fun _ => List AbsKind → Option (Cost × List AbsKind))
    (fun st => some (alg.zero, st))
    (fun _ _ ih1 ih2 st => match ih1 st with | none => none | some (c1, st1) => match ih2 st1 with | none => none | some (c2, st2) => some (alg.add c1 c2, st2))
    (fun d src => stepPureAtom L alg (.mov d src)) (fun d => stepPureAtom L alg (.constUnit d))
    (fun d b => stepPureAtom L alg (.constBool d b)) (fun d k => stepPureAtom L alg (.constNat d k))
    (fun d lv => stepPureAtom L alg (.constZeroBytes d lv)) (fun d bs => stepPureAtom L alg (.constBytesLit d bs))
    (fun d op a b => stepPureAtom L alg (.natOp d op a b)) (fun d src => stepPureAtom L alg (.boolNot d src))
    (fun d args => stepPureAtom L alg (.mkTuple d args)) (fun d src idx => stepPureAtom L alg (.getField d src idx))
    (fun d src idx val => stepPureAtom L alg (.setField d src idx val)) (fun d t p => stepPureAtom L alg (.mkTag d t p))
    (fun d src => stepPureAtom L alg (.getTag d src)) (fun d src => stepPureAtom L alg (.getPay d src))
    (fun d => stepPureAtom L alg (.mkNil d)) (fun d h t => stepPureAtom L alg (.mkCons d h t))
    (fun d src => stepPureAtom L alg (.isNil d src)) (fun d src => stepPureAtom L alg (.head d src))
    (fun d src => stepPureAtom L alg (.tail d src)) (fun d src => stepPureAtom L alg (.bytesLen d src))
    (fun d a b => stepPureAtom L alg (.bytesEq d a b)) (fun d a b => stepPureAtom L alg (.bytesLt d a b))
    (fun d a b => stepPureAtom L alg (.bytesConcat d a b)) (fun d src off l => stepPureAtom L alg (.bytesSlice d src off l))
    (fun d a b => stepPureAtom L alg (.bytesXor d a b)) (fun d src idx => stepPureAtom L alg (.bytesAt d src idx))
    (fun d bv => stepPureAtom L alg (.bytesOfByte d bv))
    (fun _ _ _ ihT ihE st => match ihT st, ihE st with | some (cT, stT), some (cE, stE) => some (alg.add (alg.ofSt 1) (alg.max cT cE), joinKinds stT stE) | _, _ => none)
    (fun _ body ihB st =>
      match extractLoopCursor body with
      | none => none
      | some cur =>
        let kCur := getKind st cur
        if !kCur.isLoopKind then none
        else
          let accs := findAccsAux cur body 0 st
          let stInit := if dw then downgradeWrittenAux body cur 0 st else setAccs accs .small st
          match stepWhileInv ihB stInit with
          | none => none
          | some (cB, stInv) =>
            match alg.mulLoop kCur (alg.add cB (alg.ofSt 1)) with
            | none => none
            | some lp => some (lp, setAccsIfSmall accs kCur stInv))
    (fun d fnId args st =>
      match lc fnId (args.map (getKind st)) with
      | none => none
      | some (cf, retK) => some (alg.add (alg.ofSt (args.length + 2)) cf, setKind st d retK))
    (fun d nb st => some (alg.ofSt (nb + 1), setKind st d (bytesLitKind nb)))
    (fun _ _ _ _ _ _ _ => none) s

private theorem stepStmt_seq {Cost : Type} (L : VmLayout) (alg : CostAlg Cost) (dw : Bool)
    (lc : Nat → List AbsKind → Option (Cost × AbsKind)) (s1 s2 : FStmt) (st : List AbsKind) :
    stepStmt L alg dw lc (.seq s1 s2) st =
      match stepStmt L alg dw lc s1 st with | none => none | some (c1, st1) => match stepStmt L alg dw lc s2 st1 with | none => none | some (c2, st2) => some (alg.add c1 c2, st2) := rfl

private theorem stepStmt_ifTrue {Cost : Type} (L : VmLayout) (alg : CostAlg Cost) (dw : Bool)
    (lc : Nat → List AbsKind → Option (Cost × AbsKind)) (c : FVar) (sT sE : FStmt) (st : List AbsKind) :
    stepStmt L alg dw lc (.ifTrue c sT sE) st =
      match stepStmt L alg dw lc sT st, stepStmt L alg dw lc sE st with | some (cT, stT), some (cE, stE) => some (alg.add (alg.ofSt 1) (alg.max cT cE), joinKinds stT stE) | _, _ => none := rfl

private theorem stepStmt_whileTrue {Cost : Type} (L : VmLayout) (alg : CostAlg Cost) (dw : Bool)
    (lc : Nat → List AbsKind → Option (Cost × AbsKind)) (c : FVar) (body : FStmt) (st : List AbsKind) :
    stepStmt L alg dw lc (.whileTrue c body) st =
      (match extractLoopCursor body with
      | none => none
      | some cur =>
        let kCur := getKind st cur
        if !kCur.isLoopKind then none
        else let accs := findAccsAux cur body 0 st; let stInit := if dw then downgradeWrittenAux body cur 0 st else setAccs accs .small st
          match stepWhileInv (stepStmt L alg dw lc body) stInit with
          | none => none
          | some (cB, stInv) => match alg.mulLoop kCur (alg.add cB (alg.ofSt 1)) with | none => none | some lp => some (lp, setAccsIfSmall accs kCur stInv)) := rfl

private theorem stepStmt_call {Cost : Type} (L : VmLayout) (alg : CostAlg Cost) (dw : Bool)
    (lc : Nat → List AbsKind → Option (Cost × AbsKind)) (d : FVar) (fnId : Nat) (args : List FVar) (st : List AbsKind) :
    stepStmt L alg dw lc (.call d fnId args) st =
      match lc fnId (args.map (getKind st)) with | none => none | some (cf, retK) => some (alg.add (alg.ofSt (args.length + 2)) cf, setKind st d retK) := rfl

private theorem stepWhileInv_length {Cost : Type}
    {runBody : List AbsKind → Option (Cost × List AbsKind)} {stInit stInv : List AbsKind} {cB : Cost}
    (hInv : stepWhileInv runBody stInit = some (cB, stInv)) : stInv.length = stInit.length := by
  dsimp only [stepWhileInv] at hInv
  cases h1 : runBody stInit with
  | none => rw [h1] at hInv; cases hInv
  | some p1 =>
    rw [h1] at hInv; dsimp only at hInv; split at hInv
    · cases hInv; rfl
    · cases h2 : runBody (joinKinds stInit p1.2) with
      | none => rw [h2] at hInv; cases hInv
      | some p2 =>
        rw [h2] at hInv; dsimp only at hInv; split at hInv
        · cases hInv; exact joinKinds_length _ _
        · cases h3 : runBody (joinKinds (joinKinds stInit p1.2) p2.2) with
          | none => rw [h3] at hInv; cases hInv
          | some p3 => rw [h3] at hInv; dsimp only at hInv; split at hInv; { cases hInv; exact (joinKinds_length _ _).trans (joinKinds_length _ _) }; { cases hInv }

private theorem stepPureAtom_length {Cost : Type} {L : VmLayout} {alg : CostAlg Cost}
    {s : FStmt} {st st' : List AbsKind} {c : Cost}
    (h : stepPureAtom L alg s st = some (c, st')) : st'.length = st.length := by
  cases s <;> dsimp only [stepPureAtom] at h <;> (try split at h) <;> (try split at h) <;>
    first | (cases h; exact List.length_set) | cases h | (cases hX : alg.xorMCost? <;> rw [hX] at h <;> cases h; exact List.length_set)

private theorem stepStmt_length {Cost : Type} {L : VmLayout} {alg : CostAlg Cost}
    {dw : Bool} {lc : Nat → List AbsKind → Option (Cost × AbsKind)}
    (s : FStmt) (st st' : List AbsKind) (c : Cost)
    (h : stepStmt L alg dw lc s st = some (c, st')) : st'.length = st.length := by
  induction s generalizing st st' c with
  | skip => cases h; rfl
  | seq s1 s2 ih1 ih2 =>
    rw [stepStmt_seq] at h
    cases h1 : stepStmt L alg dw lc s1 st with
    | none => rw [h1] at h; cases h
    | some p1 =>
      rw [h1] at h; dsimp only at h
      cases h2 : stepStmt L alg dw lc s2 p1.2 with
      | none => rw [h2] at h; cases h
      | some p2 => rw [h2] at h; cases h; exact (ih2 _ _ _ h2).trans (ih1 _ _ _ h1)
  | ifTrue _ sT sE ihT _ =>
    rw [stepStmt_ifTrue] at h
    cases hT : stepStmt L alg dw lc sT st with
    | none => rw [hT] at h; cases h
    | some pT =>
      cases hE : stepStmt L alg dw lc sE st with
      | none => rw [hT, hE] at h; cases h
      | some pE => rw [hT, hE] at h; cases h; exact (joinKinds_length _ _).trans (ihT _ _ _ hT)
  | whileTrue _ body _ =>
    rw [stepStmt_whileTrue] at h
    cases hExt : extractLoopCursor body with
    | none => rw [hExt] at h; cases h
    | some cur =>
      rw [hExt] at h; dsimp only at h; split at h; · cases h
      set accs := findAccsAux cur body 0 st
      set stInit := if dw then downgradeWrittenAux body cur 0 st else setAccs accs .small st
      have hInitLen : stInit.length = st.length := by
        dsimp only [stInit]; cases dw
        · exact setAccs_length accs .small st
        · exact downgradeWrittenAux_length body cur 0 st
      cases hIR : stepWhileInv (stepStmt L alg dw lc body) stInit with
      | none => rw [hIR] at h; cases h
      | some p =>
        rw [hIR] at h; dsimp only at h; split at h
        · cases h
        · cases h; exact (setAccsIfSmall_length _ _ _).trans ((stepWhileInv_length hIR).trans hInitLen)
  | call _ _ _ =>
    rw [stepStmt_call] at h; split at h
    · cases h
    · cases h; exact List.length_set
  | randBytes _ _ => cases h; exact List.length_set
  | oracle _ _ _ _ _ _ => cases h
  | _ => dsimp only [stepStmt] at h; exact stepPureAtom_length h

private theorem stepPureAtom_sound {Cost : Type} {L : VmLayout} (hL : VmLayoutWf L)
    {alg : CostAlg Cost} {mOn mOff M : Nat} (hM : 16384 ≤ M)
    {R : Cost → FCost → FCost → Prop} (hR : CostRelSpec alg mOn mOff M R)
    {scfg : StaticCfg} {B0 : Nat}
    (hPh : ∀ k0, scfg.isPlaceholderConst k0 = true → Nat.ble k0 32 = false)
    {s0 s : FStmt} {st st' : List AbsKind} {c : Cost} {env e' : FEnv} {c0 : FCost}
    (hRef : StmtRefines scfg B0 s0 s)
    (hStep : stepPureAtom L alg s0 st = some (c, st'))
    (hEnv : EnvOk L mOn mOff M st env)
    (hEval : evalPureAtom s env = some (e', c0)) :
    EnvOk L mOn mOff M st' e' ∧ R c c0 c0 := by
  cases hRef with
  | constNat d k0 k _ hLarge =>
    dsimp only [stepPureAtom] at hStep
    rw [hPh k0 hLarge] at hStep; simp only [Bool.false_eq_true, ↓reduceIte] at hStep
    cases hStep; cases hEval
    exact ⟨envOk_set hEnv d trivial, hR.pure_le (Nat.le_refl 1)⟩
  | seq _ _ | ifTrue _ _ _ | whileTrue _ _ => cases hEval
  | refl =>
    cases s0 with
    | skip | seq _ _ | ifTrue _ _ _ | whileTrue _ _ | call _ _ _ | randBytes _ _ | oracle _ _ _ _ _ _ =>
      cases hEval
    | mov d src =>
      cases hStep; cases hEval
      exact ⟨envOk_set hEnv d (hEnv src), hR.pure_le (Nat.le_refl 1)⟩
    | constUnit d | constBool d _ =>
      cases hStep; cases hEval
      exact ⟨envOk_set hEnv d trivial, hR.pure_le (Nat.le_refl 1)⟩
    | constNat d k =>
      cases hStep; cases hEval
      refine ⟨envOk_set hEnv d ?_, hR.pure_le (Nat.le_refl 1)⟩
      cases hb : Nat.ble k 32 with
      | true => exact ⟨k, rfl, Nat.ble_eq.mp hb⟩
      | false => exact trivial
    | constZeroBytes d lv =>
      dsimp only [stepPureAtom] at hStep
      cases hLe : (getKind st lv).le .nat32 with
      | false => rw [hLe] at hStep; cases hStep
      | true =>
        rw [hLe] at hStep; simp only [↓reduceIte] at hStep; cases hStep
        rcases absKindOk_le hL hM hLe (hEnv lv) with ⟨k, hK, hk32⟩
        dsimp only [evalPureAtom] at hEval; rw [hK] at hEval; cases hEval
        exact ⟨envOk_set hEnv d ⟨List.replicate k 0, rfl, by simpa using hk32⟩,
          hR.pure_le (Nat.add_le_add_right hk32 1)⟩
    | constBytesLit d bs =>
      cases hStep; cases hEval
      refine ⟨envOk_set hEnv d ?_, hR.pure_le (Nat.le_refl _)⟩
      dsimp only [bytesLitKind]
      split
      · exact ⟨bs, rfl, Nat.ble_eq.mp ‹_›⟩
      · split
        · exact ⟨bs, rfl, Nat.ble_eq.mp ‹_›⟩
        · split
          · exact ⟨bs, rfl, Nat.ble_eq.mp ‹_›⟩
          · split
            · exact Nat.le_trans (Nat.ble_eq.mp ‹_›) hM
            · exact trivial
    | natOp d op _ _ =>
      cases hStep; dsimp only [evalPureAtom] at hEval
      split at hEval <;> cases hEval
      exact ⟨envOk_set hEnv d (by cases op <;> trivial), hR.pure_le (Nat.le_refl 1)⟩
    | boolNot d _ | getTag d _ | isNil d _ | bytesLen d _ | bytesEq d _ _ | bytesLt d _ _ =>
      cases hStep; dsimp only [evalPureAtom] at hEval
      split at hEval <;> cases hEval
      exact ⟨envOk_set hEnv d trivial, hR.pure_le (Nat.le_refl 1)⟩
    | bytesAt d _ _ =>
      cases hStep; dsimp only [evalPureAtom] at hEval
      split at hEval <;> (try cases hEval)
      simp only [Option.map_eq_some_iff] at hEval
      rcases hEval with ⟨_, _, hEq⟩; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      exact ⟨envOk_set hEnv d trivial, hR.pure_le (Nat.le_refl 1)⟩
    | bytesOfByte d _ =>
      cases hStep; dsimp only [evalPureAtom] at hEval
      split at hEval <;> (try cases hEval)
      split at hEval <;> cases hEval
      exact ⟨envOk_set hEnv d ⟨_, rfl, Nat.le_refl 1⟩, hR.pure_le (Nat.le_refl 1)⟩
    | mkTuple d args =>
      cases hStep; cases hEval
      refine ⟨envOk_set hEnv d ?_, hR.pure_le (Nat.le_refl _)⟩
      dsimp only [mkTupleKind]
      split
      · rename_i hAll
        simp only [AbsKindOk, FValBytesLe, fvalBytesLeList_iff]
        intro v hv; rw [List.mem_map] at hv; rcases hv with ⟨a, ha, rfl⟩
        exact absKindOk_le hL hM (List.all_eq_true.mp hAll a ha) (hEnv a)
      · rcases args with _ | ⟨a0, _ | ⟨a1, _ | _⟩⟩ <;> try exact trivial
        dsimp only
        split
        · have hPA := Bool.and_eq_true _ _ |>.mp ‹_›
          rcases absKindOk_le hL hM hPA.1 (hEnv a0) with ⟨fs, hF0, hVm, _, _, _⟩
          exact ⟨env a0, env a1, fs, rfl, hF0, hVm, absKindOk_le hL hM hPA.2 (hEnv a1)⟩
        · exact trivial
    | getField d src idx =>
      cases hStep; dsimp only [evalPureAtom] at hEval
      dsimp only [getFieldKind]
      cases hSrc : env src with
      | tuple fs =>
        simp only [hSrc, Option.map_eq_some_iff] at hEval
        rcases hEval with ⟨v, hAt, hEq⟩; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        have hGD : fs.getD idx (.nat 0) = v := list_getD_of_getElem? (.nat 0) fs idx v hAt
        have hEnvS := hEnv src; rw [hSrc] at hEnvS
        have hVmTail : ∀ (hVm : FValVmBytesLe L M fs),
            AbsKindOk L mOn mOff M
              (if idx == L.avlIdx then .any else if Nat.blt idx L.nFields then .small else .any) v := fun hVm => by
          split
          · exact trivial
          · split
            · rename_i hAv hLt
              have hB := hVm.2 idx (Nat.blt_eq.mp hLt) (beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr hAv))
              rwa [hGD] at hB
            · exact trivial
        have hListF : ∀ {B : Nat} (hVm : FValVmBytesLe L M fs) (hLt : idx < L.nFields) (hNe : idx ≠ L.avlIdx),
            (∃ xs, fs.getD idx (.nat 0) = .list xs ∧ xs.length ≤ B) →
            ∃ xs, v = .list xs ∧ xs.length ≤ B ∧ FValBytesLeList M xs := by
          intro B hVm hLt hNe ⟨xs, hXs, hLen⟩
          have hB := hVm.2 idx hLt hNe; rw [hGD] at hXs hB; rw [hXs] at hB
          exact ⟨xs, hXs, hLen, hB⟩
        refine ⟨envOk_set hEnv d ?_, hR.pure_le (Nat.le_refl 1)⟩
        cases hK : getKind st src with
        | vmFull =>
          rw [hK] at hEnvS; rcases hEnvS with ⟨_, hEqF, hVm, hOn, hFg, hOff⟩; cases hEqF; dsimp only
          split
          · rename_i h1; exact hListF hVm (hL.on_lt idx h1).1 (hL.on_lt idx h1).2 (hOn idx h1)
          · split
            · rename_i _ h2; exact hListF hVm (hL.fg_lt idx h2).1 (hL.fg_lt idx h2).2 (hFg idx h2)
            · split
              · rename_i _ _ h3; exact hListF hVm (hL.off_lt idx h3).1 (hL.off_lt idx h3).2 (hOff idx h3)
              · exact hVmTail hVm
        | vmPre =>
          rw [hK] at hEnvS; rcases hEnvS with ⟨_, hEqF, hVm, hKP, _⟩; cases hEqF; dsimp only
          split
          · rename_i h1; have hOn1 := (hL.keepPre_sub idx h1).1
            exact hListF hVm (hL.on_lt idx hOn1).1 (hL.on_lt idx hOn1).2 (hKP idx h1)
          · exact hVmTail hVm
        | vmMut k3 k4 k5 =>
          rw [hK] at hEnvS; rcases hEnvS with ⟨_, hEqF, hVm, h3, h4, h5⟩; cases hEqF; dsimp only
          split
          · rename_i hM345
            simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at hM345
            rcases hM345 with (⟨rfl, hk⟩ | ⟨rfl, hk⟩) | ⟨rfl, hk⟩
            · exact hListF hVm (hL.on_lt 3 hL.on_345.1).1 (hL.on_lt 3 hL.on_345.1).2 (h3 hk)
            · exact hListF hVm (hL.on_lt 4 hL.on_345.2.1).1 (hL.on_lt 4 hL.on_345.2.1).2 (h4 hk)
            · exact hListF hVm (hL.on_lt 5 hL.on_345.2.2).1 (hL.on_lt 5 hL.on_345.2.2).2 (h5 hk)
          · exact hVmTail hVm
        | pairVm =>
          rw [hK] at hEnvS; rcases hEnvS with ⟨v0, v1, fs0, hEqP, hV0, hVm, hV1⟩; cases hEqP; dsimp only
          split
          · rename_i h0; have := Nat.beq_eq.mp h0; subst this; cases hAt
            exact ⟨fs0, hV0, hVm, fun h => Bool.noConfusion h, fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
          · split
            · rename_i _ h1; have := Nat.beq_eq.mp h1; subst this; cases hAt; exact hV1
            · exact trivial
        | _ =>
          dsimp only; rw [hK] at hEnvS
          split
          · rename_i hSm
            have hBs : FValBytesLe M (.tuple fs) := absKindOk_le hL hM hSm hEnvS
            exact fvalBytesLeList_getElem? hBs hAt
          · exact trivial
      | _ => simp [hSrc] at hEval
    | setField d src idx val =>
      cases hStep; dsimp only [evalPureAtom] at hEval
      dsimp only [setFieldKind]
      cases hSrc : env src with
      | tuple fs =>
        simp only [hSrc] at hEval
        by_cases hLt : idx < fs.length
        · simp only [hLt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hEval
          rcases hEval with ⟨rfl, rfl⟩
          have hEnvS := hEnv src; rw [hSrc] at hEnvS
          have hEnvV := hEnv val
          refine ⟨envOk_set hEnv d ?_, hR.pure_le (Nat.le_refl 1)⟩
          have hSetOther : ∀ (j : Nat), j ≠ idx → (fs.set idx (env val)).getD j (.nat 0) = fs.getD j (.nat 0) :=
            fun j hNe => list_getD_set_ne (.nat 0) fs idx j (env val) hNe
          have hMkVm : ∀ (hVm : FValVmBytesLe L M fs)
              (hG : (Nat.blt idx L.nFields && (idx == L.avlIdx || (getKind st val).le .small)) = true),
              FValVmBytesLe L M (fs.set idx (env val)) := fun hVm hG =>
            fvalVmBytesLe_set hVm idx fun hNe => by
              have hSm : (getKind st val).le .small = true := by
                simpa [beq_false_of_ne hNe] using (Bool.and_eq_true _ _ |>.mp hG).2
              exact absKindOk_le hL hM hSm hEnvV
          have hPres : ∀ {P : Nat → Prop} {B : Nat},
              (∀ i, P i → ∃ xs, fs.getD i (.nat 0) = .list xs ∧ xs.length ≤ B) → ¬P idx →
              ∀ i, P i → ∃ xs, (fs.set idx (env val)).getD i (.nat 0) = .list xs ∧ xs.length ≤ B :=
            fun hOld hDisj i hi => by rw [hSetOther i fun h => by subst h; exact hDisj hi]; exact hOld i hi
          have hUpd : ∀ {P : Nat → Prop} {B : Nat},
              (∀ i, P i → ∃ xs, fs.getD i (.nat 0) = .list xs ∧ xs.length ≤ B) →
              (∃ xs, env val = .list xs ∧ xs.length ≤ B) →
              ∀ i, P i → ∃ xs, (fs.set idx (env val)).getD i (.nat 0) = .list xs ∧ xs.length ≤ B :=
            fun hOld hNew i hi => by
              by_cases hEq : i = idx
              · subst hEq; rwa [list_getD_set_same (.nat 0) fs i _ hLt]
              · rw [hSetOther i hEq]; exact hOld i hi
          cases hK : getKind st src with
          | vmFull =>
            rw [hK] at hEnvS; rcases hEnvS with ⟨_, hEqF, hVm, hOn, hFg, hOff⟩; cases hEqF; dsimp only
            split
            · rename_i hG; have hVm' := hMkVm hVm hG
              split
              · rename_i hSc
                have hNotList : L.isOnField idx = false ∧ L.isFgField idx = false ∧ L.isOffField idx = false := by
                  rcases Bool.or_eq_true _ _ |>.mp hSc with hAv | hS
                  · have := Nat.beq_eq.mp hAv; subst this
                    exact ⟨Bool.eq_false_iff.mpr fun h => (hL.on_lt _ h).2 rfl,
                           Bool.eq_false_iff.mpr fun h => (hL.fg_lt _ h).2 rfl,
                           Bool.eq_false_iff.mpr fun h => (hL.off_lt _ h).2 rfl⟩
                  · exact (hL.scalar_disj idx hS).2.2
                exact ⟨fs.set idx (env val), rfl, hVm',
                  hPres hOn (by simp [hNotList.1]),
                  hPres hFg (by simp [hNotList.2.1]),
                  hPres hOff (by simp [hNotList.2.2])⟩
              · split
                · rename_i _ hOnC; have hA := Bool.and_eq_true _ _ |>.mp hOnC
                  rcases absKindOk_le hL hM hA.2 hEnvV with ⟨xsV, hXsV, hLenV, _⟩
                  exact ⟨fs.set idx (env val), rfl, hVm',
                    hUpd hOn ⟨xsV, hXsV, hLenV⟩,
                    hPres hFg (by simp [(hL.on_fg_disj idx hA.1).1]),
                    hPres hOff (by simp [(hL.on_fg_disj idx hA.1).2])⟩
                · split
                  · rename_i _ _ hFgC; have hA := Bool.and_eq_true _ _ |>.mp hFgC
                    rcases absKindOk_le hL hM hA.2 hEnvV with ⟨xsV, hXsV, hLenV, _⟩
                    exact ⟨fs.set idx (env val), rfl, hVm',
                      hPres hOn (fun h => by rw [(hL.on_fg_disj idx h).1] at hA; cases hA.1),
                      hUpd hFg ⟨xsV, hXsV, hLenV⟩,
                      hPres hOff (by simp [hL.fg_off_disj idx hA.1])⟩
                  · split
                    · rename_i _ _ _ hOffC; have hA := Bool.and_eq_true _ _ |>.mp hOffC
                      rcases absKindOk_le hL hM hA.2 hEnvV with ⟨xsV, hXsV, hLenV, _⟩
                      exact ⟨fs.set idx (env val), rfl, hVm',
                        hPres hOn (fun h => by rw [(hL.on_fg_disj idx h).2] at hA; cases hA.1),
                        hPres hFg (fun h => by rw [hL.fg_off_disj idx h] at hA; cases hA.1),
                        hUpd hOff ⟨xsV, hXsV, hLenV⟩⟩
                    · split
                      · rename_i _ _ _ _ hPreC; have hA := Bool.and_eq_true _ _ |>.mp hPreC
                        exact ⟨fs.set idx (env val), rfl, hVm',
                          hPres (fun i hi => hOn i (hL.keepPre_sub i hi).1)
                            (fun hi => Nat.not_lt_of_ge (Nat.ble_eq.mp hA.2) (hL.keepPre_sub idx hi).2),
                          fun hF => by rw [hA.1] at hF; cases hF⟩
                      · exact ⟨fs.set idx (env val), rfl, hVm',
                          fun h3 => by rw [hSetOther 3 (fun hEq => by subst hEq; cases h3)]; exact hOn 3 hL.on_345.1,
                          fun h4 => by rw [hSetOther 4 (fun hEq => by subst hEq; cases h4)]; exact hOn 4 hL.on_345.2.1,
                          fun h5 => by rw [hSetOther 5 (fun hEq => by subst hEq; cases h5)]; exact hOn 5 hL.on_345.2.2⟩
            · exact trivial
          | vmPre =>
            rw [hK] at hEnvS; rcases hEnvS with ⟨_, hEqF, hVm, hKP, hNP⟩; cases hEqF; dsimp only
            split
            · rename_i hG; have hVm' := hMkVm hVm hG
              split
              · rename_i hAv; have := Nat.beq_eq.mp hAv; subst this
                refine ⟨fs.set L.avlIdx (env val), rfl, hVm',
                  hPres hKP (fun hi => (hL.on_lt L.avlIdx (hL.keepPre_sub L.avlIdx hi).1).2 rfl),
                  fun hU => ?_⟩
                have h345 := hNP hU
                exact ⟨by rw [hSetOther 3 (hL.on_lt 3 hL.on_345.1).2]; exact h345.1,
                       by rw [hSetOther 4 (hL.on_lt 4 hL.on_345.2.1).2]; exact h345.2.1,
                       by rw [hSetOther 5 (hL.on_lt 5 hL.on_345.2.2).2]; exact h345.2.2⟩
              · split
                · rename_i _ hPreC; have hA := Bool.and_eq_true _ _ |>.mp hPreC
                  exact ⟨fs.set idx (env val), rfl, hVm',
                    hPres hKP (fun hi => Nat.not_lt_of_ge (Nat.ble_eq.mp hA.2) (hL.keepPre_sub idx hi).2),
                    fun hF => by rw [hA.1] at hF; cases hF⟩
                · have h345 : (∃ xs, fs.getD 3 (.nat 0) = .list xs ∧ xs.length ≤ mOn) ∧
                              (∃ xs, fs.getD 4 (.nat 0) = .list xs ∧ xs.length ≤ mOn) ∧
                              (∃ xs, fs.getD 5 (.nat 0) = .list xs ∧ xs.length ≤ mOn) := by
                    cases hU : L.usePre with
                    | true => have hK345 := hL.keepPre_345 hU; exact ⟨hKP 3 hK345.1, hKP 4 hK345.2.1, hKP 5 hK345.2.2⟩
                    | false => exact hNP hU
                  exact ⟨fs.set idx (env val), rfl, hVm',
                    fun h3 => by rw [hSetOther 3 (fun hEq => by subst hEq; cases h3)]; exact h345.1,
                    fun h4 => by rw [hSetOther 4 (fun hEq => by subst hEq; cases h4)]; exact h345.2.1,
                    fun h5 => by rw [hSetOther 5 (fun hEq => by subst hEq; cases h5)]; exact h345.2.2⟩
            · exact trivial
          | vmMut k3 k4 k5 =>
            rw [hK] at hEnvS; rcases hEnvS with ⟨_, hEqF, hVm, h3, h4, h5⟩; cases hEqF; dsimp only
            split
            · rename_i hG; have hVm' := hMkVm hVm hG
              split
              · rename_i hAv; have := Nat.beq_eq.mp hAv; subst this
                exact ⟨fs.set L.avlIdx (env val), rfl, hVm',
                  fun hk => by rw [hSetOther 3 (hL.on_lt 3 hL.on_345.1).2]; exact h3 hk,
                  fun hk => by rw [hSetOther 4 (hL.on_lt 4 hL.on_345.2.1).2]; exact h4 hk,
                  fun hk => by rw [hSetOther 5 (hL.on_lt 5 hL.on_345.2.2).2]; exact h5 hk⟩
              · have hMutF : ∀ (j : Nat) (kj : Bool),
                    (kj = true → ∃ xs, fs.getD j (.nat 0) = .list xs ∧ xs.length ≤ mOn) →
                    (kj && (!Nat.beq idx j || (getKind st val).le .onList)) = true →
                    ∃ xs, (fs.set idx (env val)).getD j (.nat 0) = .list xs ∧ xs.length ≤ mOn := by
                  intro j kj hj hk
                  rcases Bool.and_eq_true _ _ |>.mp hk with ⟨hkj, hOr⟩
                  by_cases hEq : idx = j
                  · subst hEq; simp only [Nat.beq_refl, Bool.not_true, Bool.false_or] at hOr
                    rcases absKindOk_le hL hM hOr hEnvV with ⟨xsV, hXsV, hLenV, _⟩
                    rw [list_getD_set_same (.nat 0) fs idx _ hLt]; exact ⟨xsV, hXsV, hLenV⟩
                  · rw [hSetOther j (Ne.symm hEq)]; exact hj hkj
                exact ⟨fs.set idx (env val), rfl, hVm', hMutF 3 k3 h3, hMutF 4 k4 h4, hMutF 5 k5 h5⟩
            · exact trivial
          | _ =>
            dsimp only; rw [hK] at hEnvS
            split
            · rename_i hC; have hCA := Bool.and_eq_true _ _ |>.mp hC
              have hS : FValBytesLe M (.tuple fs) := absKindOk_le hL hM hCA.1 hEnvS
              exact fvalBytesLeList_set hS idx (absKindOk_le hL hM hCA.2 hEnvV)
            · exact trivial
        · simp only [hLt, ↓reduceIte] at hEval; cases hEval
      | _ => simp [hSrc] at hEval
    | mkTag d _ p =>
      cases hStep; cases hEval
      refine ⟨envOk_set hEnv d ?_, hR.pure_le (Nat.le_refl 1)⟩
      split
      · rename_i hSm; have hB : FValBytesLe M (env p) := absKindOk_le hL hM hSm (hEnv p); exact hB
      · exact trivial
    | getPay d src =>
      cases hStep; dsimp only [evalPureAtom] at hEval
      cases hSrc : env src with
      | tagged t v =>
        simp only [hSrc, Option.some.injEq, Prod.mk.injEq] at hEval; rcases hEval with ⟨rfl, rfl⟩
        refine ⟨envOk_set hEnv d ?_, hR.pure_le (Nat.le_refl 1)⟩
        split
        · rename_i hSm; have hOk := hEnv src; rw [hSrc] at hOk
          have hB := absKindOk_le hL hM hSm hOk; exact hB
        · exact trivial
      | _ => simp [hSrc] at hEval
    | head d src =>
      cases hStep; dsimp only [evalPureAtom] at hEval
      cases hSrc : env src with
      | list xs =>
        cases xs with
        | nil => simp [hSrc] at hEval
        | cons x xs' =>
          simp only [hSrc, Option.some.injEq, Prod.mk.injEq] at hEval; rcases hEval with ⟨rfl, rfl⟩
          refine ⟨envOk_set hEnv d ?_, hR.pure_le (Nat.le_refl 1)⟩
          split
          · rename_i hSm; have hOk := hEnv src; rw [hSrc] at hOk
            exact (absKindOk_le hL hM hSm hOk).1
          · exact trivial
      | _ => simp [hSrc] at hEval
    | mkNil d =>
      cases hStep; cases hEval
      exact ⟨envOk_set hEnv d rfl, hR.pure_le (Nat.le_refl 1)⟩
    | mkCons d hd tl =>
      cases hStep; dsimp only [evalPureAtom] at hEval
      cases hTl : env tl with
      | list _ =>
        simp only [hTl, Option.some.injEq, Prod.mk.injEq] at hEval; rcases hEval with ⟨rfl, rfl⟩
        refine ⟨envOk_set hEnv d ?_, hR.pure_le (Nat.le_refl 1)⟩
        split
        · have hA := Bool.and_eq_true _ _ |>.mp ‹_›
          have hTlOk := hEnv tl; rw [hTl] at hTlOk
          exact ⟨absKindOk_le hL hM hA.1 (hEnv hd), absKindOk_le hL hM hA.2 hTlOk⟩
        · exact trivial
      | _ => simp [hTl] at hEval
    | tail d src =>
      cases hStep; dsimp only [evalPureAtom] at hEval
      dsimp only [tailKind]
      cases hSrc : env src with
      | list xs =>
        cases xs with
        | nil => simp [hSrc] at hEval
        | cons x xs' =>
          simp only [hSrc, Option.some.injEq, Prod.mk.injEq] at hEval; rcases hEval with ⟨rfl, rfl⟩
          refine ⟨envOk_set hEnv d ?_, hR.pure_le (Nat.le_refl 1)⟩
          have hOk := hEnv src; rw [hSrc] at hOk
          cases hK : getKind st src with
          | nilList => rw [hK] at hOk; cases hOk
          | onList | offList | fgList =>
            rw [hK] at hOk; rcases hOk with ⟨_, hE, hLen, hB⟩; cases hE
            exact ⟨xs', rfl, Nat.le_trans (Nat.le_succ _) hLen, hB.2⟩
          | _ =>
            dsimp only; rw [hK] at hOk
            split
            · rename_i hSm
              have hA : FValBytesLe M (.list (x :: xs')) := absKindOk_le hL hM hSm hOk
              exact hA.2
            · exact trivial
      | _ => simp [hSrc] at hEval
    | bytesConcat d a b =>
      cases hStep; dsimp only [evalPureAtom] at hEval
      dsimp only [bytesConcatKind]
      cases ha : env a with
      | bytes ba =>
        cases hb : env b with
        | bytes bb =>
          simp only [ha, hb, Option.some.injEq, Prod.mk.injEq] at hEval; rcases hEval with ⟨rfl, rfl⟩
          refine ⟨envOk_set hEnv d ?_, hR.pure_le (Nat.le_refl 1)⟩
          have hEa := hEnv a; rw [ha] at hEa; have hEb := hEnv b; rw [hb] at hEb
          split
          · have hA := Bool.and_eq_true _ _ |>.mp ‹_›
            rcases absKindOk_le hL hM hA.1 hEa with ⟨_, hE1, hL1⟩; cases hE1
            rcases absKindOk_le hL hM hA.2 hEb with ⟨_, hE2, hL2⟩; cases hE2
            show (ba ++ bb).length ≤ M; rw [List.length_append]
            exact Nat.le_trans (Nat.add_le_add hL1 hL2) (Nat.le_trans (by decide : 64 + 64 ≤ 16384) hM)
          · split
            · have hA := Bool.and_eq_true _ _ |>.mp ‹_›
              rcases absKindOk_le hL hM hA.1 hEa with ⟨_, hE1, hL1⟩; cases hE1
              have hL2 : bb.length ≤ M := absKindOk_le hL hM hA.2 hEb
              show (ba ++ bb).length ≤ M + 1; rw [List.length_append, Nat.add_comm]
              exact Nat.add_le_add hL2 hL1
            · exact trivial
        | _ => simp [ha, hb] at hEval
      | _ => simp [ha] at hEval
    | bytesSlice d src off len =>
      cases hStep; dsimp only [evalPureAtom] at hEval
      dsimp only [bytesSliceKind]
      cases hSrc : env src with
      | bytes bs =>
        cases hOff : env off with
        | nat o =>
          cases hLen : env len with
          | nat l =>
            simp only [hSrc, hOff, hLen] at hEval
            by_cases hIn : o + l ≤ bs.length
            · simp only [hIn, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hEval; rcases hEval with ⟨rfl, rfl⟩
              refine ⟨envOk_set hEnv d ?_, hR.pure_le (Nat.le_refl 1)⟩
              split
              · rename_i hL32
                have hLOk := hEnv len; rw [hLen] at hLOk
                rcases absKindOk_le hL hM hL32 hLOk with ⟨_, hEq, hLe⟩; cases hEq
                exact ⟨(bs.drop o).take l, rfl, Nat.le_trans (List.length_take_le _ _) hLe⟩
              · split
                · rename_i _ hSm
                  have hSOk := hEnv src; rw [hSrc] at hSOk
                  have hBsLe : bs.length ≤ M := absKindOk_le hL hM hSm hSOk
                  exact Nat.le_trans (List.length_take_le _ _) (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans hIn hBsLe))
                · exact trivial
            · simp only [hIn, ↓reduceIte] at hEval; cases hEval
          | _ => simp [hSrc, hOff, hLen] at hEval
        | _ => simp [hSrc, hOff] at hEval
      | _ => simp [hSrc] at hEval
    | bytesXor d a b =>
      dsimp only [stepPureAtom, evalPureAtom] at hStep hEval
      cases ha : env a with
      | bytes ba =>
        cases hb : env b with
        | bytes bb =>
          simp only [ha, hb] at hEval
          by_cases hEqLen : ba.length = bb.length
          · simp only [hEqLen, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hEval; rcases hEval with ⟨rfl, rfl⟩
            have hEa := hEnv a; rw [ha] at hEa
            have hZipLen : (List.zipWith (· ^^^ ·) ba bb).length ≤ ba.length := by
              rw [List.length_zipWith, hEqLen]; exact Nat.min_le_left _ _
            split at hStep
            · cases hStep; have hA := Bool.and_eq_true _ _ |>.mp ‹_›
              rcases absKindOk_le hL hM hA.1 hEa with ⟨_, hE1, hL1⟩; cases hE1
              exact ⟨envOk_set hEnv d (Nat.le_trans hZipLen (Nat.le_trans hL1 (Nat.le_trans (by decide : 64 ≤ 16384) hM))),
                hR.pure_le (by show bb.length + 1 ≤ 65; rw [← hEqLen]; exact Nat.add_le_add_right hL1 1)⟩
            · split at hStep
              · cases hX : alg.xorMCost? with
                | none => rw [hX] at hStep; cases hStep
                | some cm =>
                  rw [hX] at hStep; cases hStep; have hA := Bool.and_eq_true _ _ |>.mp ‹_›
                  have hL1 : ba.length ≤ M := absKindOk_le hL hM hA.1 hEa
                  exact ⟨envOk_set hEnv d (Nat.le_trans hZipLen hL1),
                    hR.xorM_le hX (by show bb.length + 1 ≤ M + 1; rw [← hEqLen]; exact Nat.add_le_add_right hL1 1)⟩
              · cases hStep
          · simp only [hEqLen, ↓reduceIte] at hEval; cases hEval
        | _ => simp [ha, hb] at hEval
      | _ => simp [ha] at hEval

/-- Generic soundness theorem for `stepStmt`: handles both 2-handler relational cost lifting
    (`oh0 ≠ oh1`, e.g. `SigWitnessDriver`) and 1-handler cost bounding (`oh0 = oh1`, e.g.
    `GdhWitnessDriver` via `SameTree.diag_of_support` / `SameTree.support_of_diag`). -/
theorem stepStmt_sound {ι : Type} {W : OracleSpec ι} {Cost : Type}
    {L : VmLayout} (hL : VmLayoutWf L)
    {alg : CostAlg Cost} {dw : Bool}
    {lc : Nat → List AbsKind → Option (Cost × AbsKind)}
    {mOn mOff M : Nat} (hM : 16384 ≤ M)
    {R : Cost → FCost → FCost → Prop} (hR : CostRelSpec alg mOn mOff M R)
    {scfg : StaticCfg} {B0 : Nat}
    (hPh : ∀ k0, scfg.isPlaceholderConst k0 = true → Nat.ble k0 32 = false)
    {oh0 oh1 : OracleHandler W} {p : FProg}
    (hCall : ∀ (f' : Nat),
      (∀ (s0 s : FStmt) (st st' : List AbsKind) (c : Cost) (env : FEnv),
        StmtRefines scfg B0 s0 s →
        stepStmt L alg dw lc s0 st = some (c, st') →
        EnvOk L mOn mOff M st env →
        SameTree (OptRel (fun e c0 c1 => EnvOk L mOn mOff M st' e ∧ R c c0 c1))
          (evalFStmt oh0 p f' s env) (evalFStmt oh1 p f' s env)) →
      ∀ (fnId : Nat) (fn : FFunc) (argKs : List AbsKind) (cf : Cost) (retK : AbsKind)
        (argVals : List FVal),
        p[fnId]? = some fn →
        lc fnId argKs = some (cf, retK) →
        argVals.length = fn.arity →
        argVals.length = argKs.length →
        (∀ i (hi : i < argVals.length), AbsKindOk L mOn mOff M (argKs.getD i .any) argVals[i]) →
        SameTree (OptRel (fun e c0 c1 => AbsKindOk L mOn mOff M retK (e 0) ∧ R cf c0 c1))
          (evalFStmt oh0 p f' fn.body (mkCalleeEnv argVals))
          (evalFStmt oh1 p f' fn.body (mkCalleeEnv argVals))) :
    ∀ (fuel : Nat) (s0 s : FStmt) (st st' : List AbsKind) (c : Cost) (env : FEnv),
      StmtRefines scfg B0 s0 s →
      stepStmt L alg dw lc s0 st = some (c, st') →
      EnvOk L mOn mOff M st env →
      SameTree (OptRel (fun e c0 c1 => EnvOk L mOn mOff M st' e ∧ R c c0 c1))
        (evalFStmt oh0 p fuel s env) (evalFStmt oh1 p fuel s env) := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | _ fuel hFuelRec =>
    intro s0
    induction s0 with
    | skip =>
      intro s st st' c env hRef hStep hEnv
      cases hRef; cases hStep; rw [evalFStmt_skip, evalFStmt_skip]; exact .pure ⟨rfl, hEnv, hR.zero_le⟩
    | seq s0a s0b iha ihb =>
      intro s st st' c env hRef hStep hEnv
      rcases stmtRefines_seq_inv hRef with ⟨sa, sb, rfl, h1R, h2R⟩
      rw [stepStmt_seq] at hStep
      cases h1 : stepStmt L alg dw lc s0a st with
      | none => rw [h1] at hStep; cases hStep
      | some p1 =>
        rcases p1 with ⟨c1, st1⟩; rw [h1] at hStep; dsimp only at hStep
        cases h2 : stepStmt L alg dw lc s0b st1 with
        | none => rw [h2] at hStep; cases hStep
        | some p2 =>
          rcases p2 with ⟨c2, st2⟩; rw [h2] at hStep; cases hStep; rw [evalFStmt_seq, evalFStmt_seq]
          refine SameTree.fOptBind (iha sa st st1 c1 env h1R h1 hEnv) fun e1 c0a c1a ⟨hEnv1, hCost1⟩ => ?_
          refine SameTree.fOptMap (ihb sb st1 st' c2 e1 h2R h2 hEnv1) fun e2 c0b c1b ⟨hEnv2, hCost2⟩ => ?_
          exact ⟨rfl, hEnv2, hR.add_compat hCost1 hCost2⟩
    | ifTrue cond s0T s0E ihT ihE =>
      intro s st st' c env hRef hStep hEnv
      rcases stmtRefines_ifTrue_inv hRef with ⟨sT, sE, rfl, hTR, hER⟩
      rw [stepStmt_ifTrue] at hStep
      cases hT : stepStmt L alg dw lc s0T st with
      | none => rw [hT] at hStep; cases hStep
      | some pT =>
        cases hE : stepStmt L alg dw lc s0E st with
        | none => rw [hT, hE] at hStep; cases hStep
        | some pE =>
          rw [hT, hE] at hStep; cases hStep
          have hLenTE : pT.2.length = pE.2.length :=
            (stepStmt_length s0T st pT.2 pT.1 hT).trans (stepStmt_length s0E st pE.2 pE.1 hE).symm
          cases hC : env cond with
          | bool b =>
            cases b with
            | true =>
              rw [evalFStmt_ifTrue_true _ _ _ _ _ _ _ hC, evalFStmt_ifTrue_true _ _ _ _ _ _ _ hC]
              refine SameTree.fOptMap (ihT sT st pT.2 pT.1 env hTR hT hEnv) fun e1 c0 c1 ⟨hEnv1, hCost1⟩ => ?_
              exact ⟨rfl, envOk_join_left hL hM hLenTE hEnv1, hR.add_compat (hR.pure_le (Nat.le_refl 1)) (hR.max_left hCost1)⟩
            | false =>
              rw [evalFStmt_ifTrue_false _ _ _ _ _ _ _ hC, evalFStmt_ifTrue_false _ _ _ _ _ _ _ hC]
              refine SameTree.fOptMap (ihE sE st pE.2 pE.1 env hER hE hEnv) fun e1 c0 c1 ⟨hEnv1, hCost1⟩ => ?_
              exact ⟨rfl, envOk_join_right hL hM hLenTE hEnv1, hR.add_compat (hR.pure_le (Nat.le_refl 1)) (hR.max_right hCost1)⟩
          | _ => cases fuel <;> simp [evalFStmt, evalFStmtStep, hC] <;> exact .pure trivial
    | whileTrue cond body0 _ =>
      intro s st st' c env hRef hStep hEnv
      rcases stmtRefines_whileTrue_inv hRef with ⟨body, rfl, hBodyR⟩
      rw [stepStmt_whileTrue] at hStep
      cases hExt0 : extractLoopCursor body0 with
      | none => rw [hExt0] at hStep; cases hStep
      | some cur =>
        rw [hExt0] at hStep; dsimp only at hStep
        have hExt : extractLoopCursor body = some cur := (extractLoopCursor_refines hBodyR).symm.trans hExt0
        cases hLK : (getKind st cur).isLoopKind with
        | false => rw [hLK] at hStep; cases hStep
        | true =>
          rw [hLK] at hStep; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hStep
          set accs := findAccsAux cur body0 0 st
          set stInit := if dw then downgradeWrittenAux body0 cur 0 st else setAccs accs .small st
          have hInitLen : stInit.length = st.length := by
            dsimp only [stInit]; cases dw
            · exact setAccs_length accs .small st
            · exact downgradeWrittenAux_length body0 cur 0 st
          have hEnvInit : EnvOk L mOn mOff M stInit env := by
            dsimp only [stInit]; cases dw
            · refine envOk_setAccs .small accs st env ?_ hEnv
              intro v hv; rcases findAccsAux_spec cur body0 0 st v hv with ⟨_, hNil, _⟩
              rw [Nat.sub_zero] at hNil; have hEv := hEnv v; rw [hNil] at hEv; rw [hEv]; exact trivial
            · exact envOk_downgrade hL hM body0 cur hEnv
          have hExtractInv : ∀ cB stInv, stepWhileInv (stepStmt L alg dw lc body0) stInit = some (cB, stInv) →
              stInv.length = st.length ∧ EnvOk L mOn mOff M stInv env ∧
              ∃ stOut, stepStmt L alg dw lc body0 stInv = some (cB, stOut) ∧ leKinds stOut stInv = true := by
            intro cB stInv hIR; dsimp only [stepWhileInv] at hIR
            cases hb1 : stepStmt L alg dw lc body0 stInit with
            | none => rw [hb1] at hIR; cases hIR
            | some p1 =>
              rw [hb1] at hIR; dsimp only at hIR; split at hIR
              · rename_i hLe1; cases hIR; exact ⟨hInitLen, hEnvInit, p1.2, hb1, hLe1⟩
              · have hL1 : stInit.length = p1.2.length := (stepStmt_length body0 stInit p1.2 p1.1 hb1).symm
                let inv2 := joinKinds stInit p1.2
                have hLJ1 : inv2.length = st.length := (joinKinds_length _ _).trans hInitLen
                have hEnv2 : EnvOk L mOn mOff M inv2 env := envOk_join_left hL hM hL1 hEnvInit
                cases hb2 : stepStmt L alg dw lc body0 inv2 with
                | none => rw [hb2] at hIR; cases hIR
                | some p2 =>
                  rw [hb2] at hIR; dsimp only at hIR; split at hIR
                  · rename_i hLe2; cases hIR; exact ⟨hLJ1, hEnv2, p2.2, hb2, hLe2⟩
                  · have hL2 : inv2.length = p2.2.length := (stepStmt_length body0 inv2 p2.2 p2.1 hb2).symm
                    let inv3 := joinKinds inv2 p2.2
                    have hLJ2 : inv3.length = st.length := (joinKinds_length _ _).trans hLJ1
                    have hEnv3 : EnvOk L mOn mOff M inv3 env := envOk_join_left hL hM hL2 hEnv2
                    cases hb3 : stepStmt L alg dw lc body0 inv3 with
                    | none => rw [hb3] at hIR; cases hIR
                    | some p3 =>
                      rw [hb3] at hIR; dsimp only at hIR; split at hIR
                      · rename_i hLe3; cases hIR; exact ⟨hLJ2, hEnv3, p3.2, hb3, hLe3⟩
                      · cases hIR
          cases hIR : stepWhileInv (stepStmt L alg dw lc body0) stInit with
          | none => rw [hIR] at hStep; cases hStep
          | some pIR =>
            rw [hIR] at hStep; rcases pIR with ⟨cB, stInv⟩; dsimp only at hStep
            rcases hExtractInv cB stInv hIR with ⟨_, hEnvInv, stOut, hStepB, hLeOut⟩
            split at hStep; · cases hStep
            rename_i lp hMul; cases hStep
            have hLOut : stOut.length = stInv.length := stepStmt_length body0 stInv stOut cB hStepB
            have hInitCur : ∃ xs0 : List FVal, env cur = .list xs0 ∧ xs0.length ≤ loopCap (getKind st cur) mOn mOff := by
              have hC := hEnv cur
              cases hK : getKind st cur <;> rw [hK] at hLK hC <;> cases hLK
              · exact ⟨[], hC, Nat.le_refl 0⟩
              · rcases hC with ⟨xs, hX, hLen, _⟩; exact ⟨xs, hX, hLen⟩
              · rcases hC with ⟨xs, hX, hLen, _⟩; exact ⟨xs, hX, hLen⟩
              · rcases hC with ⟨xs, hX, hLen, _⟩; exact ⟨xs, hX, hLen⟩
            rcases hInitCur with ⟨xs0, hCur0, hXsCap⟩
            let accOk : FEnv → Nat → Prop := fun e rem =>
              ∀ v ∈ accs, ∃ ys : List FVal, e v = .list ys ∧ ys.length + rem ≤ loopCap (getKind st cur) mOn mOff
            have hOutOfInv : ∀ (e : FEnv) (rem : Nat),
                EnvOk L mOn mOff M stInv e → accOk e rem → EnvOk L mOn mOff M (setAccsIfSmall accs (getKind st cur) stInv) e := by
              intro e rem hEI hAcc
              refine envOk_setAccsIfSmall hL hM (getKind st cur) accs stInv e ?_ hEI
              intro v hv hBytes; rcases hAcc v hv with ⟨ys, hEv, hLen⟩
              have hLen' : ys.length ≤ loopCap (getKind st cur) mOn mOff := Nat.le_trans (Nat.le_add_right _ _) hLen
              rw [hEv] at hBytes ⊢
              cases hK : getKind st cur <;> rw [hK] at hLK hLen' <;> cases hLK
              · cases ys with | nil => rfl | cons _ _ => exact False.elim (Nat.not_succ_le_zero _ hLen')
              · exact ⟨ys, rfl, hLen', hBytes⟩
              · exact ⟨ys, rfl, hLen', hBytes⟩
              · exact ⟨ys, rfl, hLen', hBytes⟩
            have hLoop : ∀ (xs : List FVal) (f : Nat), f ≤ fuel → ∀ (e : FEnv),
                EnvOk L mOn mOff M stInv e → e cur = .list xs → accOk e xs.length →
                SameTree (OptRel (fun eOut c0 c1 =>
                    EnvOk L mOn mOff M (setAccsIfSmall accs (getKind st cur) stInv) eOut ∧
                    R (repeatCost alg cB xs.length) c0 c1))
                  (evalFStmt oh0 p f (.whileTrue cond body) e)
                  (evalFStmt oh1 p f (.whileTrue cond body) e) := by
              intro xs; induction xs with
              | nil =>
                intro f _ e hEI hER hAcc
                cases hCond : e cond with
                | bool b =>
                  cases b with
                  | false =>
                    rw [evalFStmt_whileTrue_false _ _ _ _ _ _ hCond, evalFStmt_whileTrue_false _ _ _ _ _ _ hCond]
                    exact .pure ⟨rfl, hOutOfInv e 0 hEI hAcc, hR.pure_le (Nat.le_refl 1)⟩
                  | true =>
                    cases f with
                    | zero => simp [evalFStmt, evalFStmtStep, hCond, fOptBind]; exact .pure trivial
                    | succ f' =>
                      rw [evalFStmt_whileTrue_true _ _ _ _ _ _ hCond, evalFStmt_whileTrue_true _ _ _ _ _ _ hCond,
                        evalFStmt_extractLoopCursor_nil hExt hER, evalFStmt_extractLoopCursor_nil hExt hER]
                      simp [fOptBind]; exact .pure trivial
                | _ => cases f <;> simp [evalFStmt, evalFStmtStep, hCond] <;> exact .pure trivial
              | cons x xs' ihXs =>
                intro f hf e hEI hER hAcc
                cases hCond : e cond with
                | bool b =>
                  cases b with
                  | false =>
                    rw [evalFStmt_whileTrue_false _ _ _ _ _ _ hCond, evalFStmt_whileTrue_false _ _ _ _ _ _ hCond]
                    exact .pure ⟨rfl, hOutOfInv e (xs'.length + 1) hEI hAcc,
                      hR.ofSt1_le_repeat cB (xs'.length + 1) (hR.pure_le (Nat.le_refl 1))⟩
                  | true =>
                    cases f with
                    | zero => simp [evalFStmt, evalFStmtStep, hCond, fOptBind]; exact .pure trivial
                    | succ f' =>
                      have hf'Lt : f' < fuel := Nat.lt_of_lt_of_le (Nat.lt_succ_self f') hf
                      rw [evalFStmt_whileTrue_true _ _ _ _ _ _ hCond, evalFStmt_whileTrue_true _ _ _ _ _ _ hCond]
                      have hBodyST := SameTree.add_support_left (hFuelRec f' hf'Lt body0 body stInv stOut cB e hBodyR hStepB hEI)
                      have hBodyST' : SameTree (OptRel (fun e1 c0a c1a =>
                          some (e1, c0a) ∈ support (evalFStmt oh0 p f' body e) ∧
                          EnvOk L mOn mOff M stOut e1 ∧ R cB c0a c1a))
                          (evalFStmt oh0 p f' body e) (evalFStmt oh1 p f' body e) := by
                        refine hBodyST.mono fun o0 o1 ⟨hMem, hO⟩ => ?_
                        cases o0 <;> cases o1 <;> first | exact False.elim hO | exact trivial | exact ⟨hO.1, hMem, hO.2.1, hO.2.2⟩
                      refine SameTree.fOptBind hBodyST' fun e1 c0a c1a ⟨hMem1, hEnvOut1, hCostA⟩ => ?_
                      have hEnv1 : EnvOk L mOn mOff M stInv e1 := envOk_of_le hL hM (Nat.le_of_eq hLOut.symm) hLeOut hEnvOut1
                      rcases evalFStmt_extractLoopCursor_step hExt hER hMem1 with ⟨_, xs1, hConsEq, hE1R⟩
                      have hXsEq : xs1 = xs' := (List.cons.inj hConsEq).2.symm; rw [hXsEq] at hE1R
                      have hAcc1 : accOk e1 xs'.length := by
                        intro v hv; rcases hAcc v hv with ⟨ys, hAv, hLen⟩
                        rcases findAccsAux_spec cur body0 0 st v hv with ⟨_, _, nA, hCB0, hnLe1⟩
                        have hCB : checkAccBody v body = some nA := (checkAccBody_refines hBodyR).symm.trans hCB0
                        rcases checkAccBody_step v body nA ys e e1 c0a hCB hAv hMem1 with ⟨ys', hAv', hLen'⟩
                        refine ⟨ys', hAv', ?_⟩
                        have h1 : ys'.length + xs'.length ≤ (ys.length + 1) + xs'.length :=
                          Nat.add_le_add_right (Nat.le_trans hLen' (Nat.add_le_add_left hnLe1 _)) _
                        have h2 : (ys.length + 1) + xs'.length = ys.length + (xs'.length + 1) := by
                          rw [Nat.add_assoc, Nat.add_comm 1 xs'.length]
                        exact Nat.le_trans h1 (by rw [h2]; exact hLen)
                      refine SameTree.fOptMap (ihXs f' (Nat.le_of_lt hf'Lt) e1 hEnv1 hE1R hAcc1) fun e2 c0b c1b ⟨hEnvOut2, hCostB⟩ => ?_
                      exact ⟨rfl, hEnvOut2, hR.add_compat (hR.add_compat (hR.pure_le (Nat.le_refl 1)) hCostA) hCostB⟩
                | _ => cases f <;> simp [evalFStmt, evalFStmtStep, hCond] <;> exact .pure trivial
            have hAcc0 : accOk env xs0.length := by
              intro v hv; rcases findAccsAux_spec cur body0 0 st v hv with ⟨_, hNil, _⟩
              rw [Nat.sub_zero] at hNil; have hEv := hEnv v; rw [hNil] at hEv
              exact ⟨[], hEv, by simpa using hXsCap⟩
            refine (hLoop xs0 fuel (Nat.le_refl fuel) env hEnvInv hCur0 hAcc0).mono fun o0 o1 hO => ?_
            cases o0 <;> cases o1 <;> first | exact False.elim hO | exact trivial | exact ⟨hO.1, hO.2.1, hR.mulLoop_ok hLK hXsCap hMul hO.2.2⟩
    | call d fnId args =>
      intro s st st' c env hRef hStep hEnv
      cases hRef
      cases fuel with
      | zero =>
        simp only [evalFStmt, evalFStmtStep]
        cases p[fnId]? with | none => exact .pure trivial | some _ => split <;> (try simp [fOptMap]) <;> exact .pure trivial
      | succ fuel' =>
        cases hAt : p[fnId]? with
        | none => simp [evalFStmt, evalFStmtStep, hAt]; exact .pure trivial
        | some fn =>
          by_cases hAr : args.length = fn.arity
          · rw [evalFStmt_call _ _ _ _ _ _ _ hAt hAr, evalFStmt_call _ _ _ _ _ _ _ hAt hAr]
            rw [stepStmt_call] at hStep
            cases hLC : lc fnId (args.map (getKind st)) with
            | none => rw [hLC] at hStep; cases hStep
            | some cfRet =>
              rw [hLC] at hStep; cases hStep
              have hCallRes := hCall fuel' (hFuelRec fuel' (Nat.lt_succ_self fuel'))
                fnId fn (args.map (getKind st)) cfRet.1 cfRet.2 (args.map env) hAt hLC
                (by simpa using hAr) (by simp)
                (fun i hi => by
                  simp only [List.length_map] at hi
                  rw [List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]
                  exact hEnv args[i])
              refine SameTree.fOptMap hCallRes fun e1 c0 c1 ⟨hRet, hCost⟩ => ?_
              exact ⟨rfl, envOk_set hEnv d hRet, hR.add_compat (hR.pure_le (Nat.le_refl _)) hCost⟩
          · simp [evalFStmt, evalFStmtStep, hAt, hAr]; exact .pure trivial
    | randBytes d nb =>
      intro s st st' c env hRef hStep hEnv
      cases hRef; cases hStep
      have hRw : ∀ oh : OracleHandler W,
          evalFStmt oh p fuel (.randBytes d nb) env =
          sampleBytes nb >>= fun bs => pure (some (Function.update env d (.bytes bs), { steps := nb + 1, heap := 2 + nb })) := by
        intro oh; cases fuel <;> rfl
      rw [hRw, hRw]
      refine SameTree.bind (SameTree.add_support_left (SameTree.refl (fun _ => rfl) _)) fun bs1 bs2 ⟨hMem, hEq⟩ => ?_
      subst hEq; have hLen : bs1.length = nb := sampleBytes_length nb hMem
      refine .pure ⟨rfl, envOk_set hEnv d ?_, hR.pure_le (Nat.le_refl _)⟩
      dsimp only [bytesLitKind]
      cases h1 : Nat.ble nb 1 with
      | true => simp only [↓reduceIte]; exact ⟨bs1, rfl, hLen ▸ Nat.ble_eq.mp h1⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases h2 : Nat.ble nb 32 with
        | true => simp only [↓reduceIte]; exact ⟨bs1, rfl, hLen ▸ Nat.ble_eq.mp h2⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases h3 : Nat.ble nb 64 with
          | true => simp only [↓reduceIte]; exact ⟨bs1, rfl, hLen ▸ Nat.ble_eq.mp h3⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases h4 : Nat.ble nb 16384 with
            | true => simp only [↓reduceIte]; exact Nat.le_trans (hLen ▸ Nat.ble_eq.mp h4) hM
            | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact trivial
    | oracle _ _ _ _ _ _ => intro _ _ _ _ _ _ hStep _; cases hStep
    | _ =>
      intro s st st' c env hRef hStep hEnv
      have hPure : isPureSeq s = true := by cases hRef <;> rfl
      rw [evalFStmt_eq_evalPureStmt oh0 p fuel s env hPure, evalFStmt_eq_evalPureStmt oh1 p fuel s env hPure]
      have hEqAtom : evalPureStmt s env = evalPureAtom s env := by cases hRef <;> rfl
      rw [hEqAtom]
      cases hEv : evalPureAtom s env with
      | none => exact .pure trivial
      | some ec =>
        rcases stepPureAtom_sound hL hM hR hPh hRef hStep hEnv hEv with ⟨hEnv', hCost⟩
        exact .pure ⟨rfl, hEnv', hCost⟩

/-- Check argument abstract kinds against `fnArg fid i`. -/
@[expose] def argsLeAux (fnArg : Nat → Nat → AbsKind) (fid : Nat) :
    Nat → List AbsKind → Bool
  | _, [] => true
  | i, k :: ks => k.le (fnArg fid i) && argsLeAux fnArg fid (i + 1) ks

theorem argsLeAux_sound (fnArg : Nat → Nat → AbsKind) (fid : Nat) :
    ∀ (base : Nat) (ks : List AbsKind), argsLeAux fnArg fid base ks = true →
      ∀ i (hi : i < ks.length), ks[i].le (fnArg fid (base + i)) = true
  | _, [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | base, _ :: _, h, 0, _ => by
    simp only [argsLeAux, Bool.and_eq_true] at h; simpa [Nat.add_zero] using h.1
  | base, _ :: ks, h, i + 1, hi => by
    simp only [argsLeAux, Bool.and_eq_true] at h
    have hEq : base + (i + 1) = (base + 1) + i := by rw [Nat.add_assoc, Nat.add_comm 1 i]
    rw [hEq]; exact argsLeAux_sound fnArg fid (base + 1) ks h.2 i (Nat.lt_of_succ_lt_succ hi)

/-- Initial abstract environment for a function of given `arity` and `nLocals`. -/
@[expose] def initKindsAux (fnArg : Nat → Nat → AbsKind) (nonArgKind : AbsKind)
    (fid arity : Nat) : Nat → Nat → List AbsKind
  | _, 0 => []
  | i, n + 1 =>
    (if Nat.blt i arity then fnArg fid i else nonArgKind) ::
      initKindsAux fnArg nonArgKind fid arity (i + 1) n

@[expose] def initKinds (fnArg : Nat → Nat → AbsKind) (nonArgKind : AbsKind)
    (fid arity nLocals : Nat) : List AbsKind :=
  initKindsAux fnArg nonArgKind fid arity 0 nLocals

private theorem initKindsAux_get (fnArg : Nat → Nat → AbsKind) (nonArgKind : AbsKind) (fid arity : Nat) :
    ∀ (base len i : Nat), getKind (initKindsAux fnArg nonArgKind fid arity base len) i =
      if i < len then (if Nat.blt (base + i) arity then fnArg fid (base + i) else nonArgKind) else .any
  | _, 0, _ | _, _ + 1, 0 => by simp [initKindsAux, getKind]
  | base, len + 1, i + 1 => by
    have hEq : base + (i + 1) = (base + 1) + i := by rw [Nat.add_assoc, Nat.add_comm 1 i]
    have hIff : i + 1 < len + 1 ↔ i < len := Nat.succ_lt_succ_iff
    simp only [initKindsAux, getKind, hIff, hEq]; exact initKindsAux_get fnArg nonArgKind fid arity (base + 1) len i

theorem envOk_initKinds {L : VmLayout} {mOn mOff M : Nat} (fnArg : Nat → Nat → AbsKind) {nonArgKind : AbsKind}
    (hNonArg : AbsKindOk L mOn mOff M nonArgKind .unit) (fid arity nLocals : Nat) (argVals : List FVal)
    (hAr : argVals.length = arity)
    (hArgs : ∀ i (hi : i < argVals.length), AbsKindOk L mOn mOff M (fnArg fid i) argVals[i]) :
    EnvOk L mOn mOff M (initKinds fnArg nonArgKind fid arity nLocals) (mkCalleeEnv argVals) := by
  intro v; rw [initKinds, initKindsAux_get]
  by_cases hLen : v < nLocals
  · simp only [hLen, ↓reduceIte, Nat.zero_add]
    by_cases hLt : v < arity
    · have hBlt : Nat.blt v arity = true := Nat.blt_eq.mpr hLt; simp only [hBlt, ↓reduceIte]
      have hLtA : v < argVals.length := hAr.symm ▸ hLt
      have hGet : mkCalleeEnv argVals v = argVals[v] := by simp [mkCalleeEnv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hLtA]
      rw [hGet]; exact hArgs v hLtA
    · have hBlt : Nat.blt v arity = false := by cases h : Nat.blt v arity with | false => rfl | true => exact absurd (Nat.blt_eq.mp h) hLt
      simp only [hBlt, Bool.false_eq_true, ↓reduceIte]
      have hGeA : argVals.length ≤ v := hAr ▸ Nat.le_of_not_lt hLt
      have hGet : mkCalleeEnv argVals v = .unit := by simp [mkCalleeEnv, List.getD_eq_getElem?_getD, List.getElem?_eq_none hGeA]
      rw [hGet]; exact hNonArg
  · simp only [hLen, ↓reduceIte]; trivial

/-- Low-bit-first binary lookup tree indexed by dense `Nat` keys (depth 7 covers 0..127 in 7 steps). -/
inductive IdTree (α : Type) where
  | empty : IdTree α | leaf : Nat → α → IdTree α | branch : IdTree α → IdTree α → IdTree α

@[expose] def idTreeGet {α : Type} : Nat → IdTree α → Nat → Nat → Option α
  | _, .empty, _, _ => none
  | _, .leaf k0 v, kOrig, _ => if Nat.beq k0 kOrig then some v else none
  | 0, .branch _ _, _, _ => none
  | d + 1, .branch lo hi, kO, kS => if Nat.beq (kS % 2) 0 then idTreeGet d lo kO (kS / 2) else idTreeGet d hi kO (kS / 2)

@[expose] def idTreeSet {α : Type} : Nat → IdTree α → Nat → Nat → α → IdTree α
  | 0, _, kO, _, v => .leaf kO v
  | d + 1, .empty, kO, kS, v | d + 1, .leaf _ _, kO, kS, v =>
    if Nat.beq (kS % 2) 0 then .branch (idTreeSet d .empty kO (kS / 2) v) .empty else .branch .empty (idTreeSet d .empty kO (kS / 2) v)
  | d + 1, .branch lo hi, kO, kS, v =>
    if Nat.beq (kS % 2) 0 then .branch (idTreeSet d lo kO (kS / 2) v) hi else .branch lo (idTreeSet d hi kO (kS / 2) v)

@[expose] def idTreeOfListAux {α : Type} (d : Nat) : List α → Nat → IdTree α → IdTree α
  | [], _, tr => tr
  | x :: xs, i, tr => idTreeOfListAux d xs (i + 1) (idTreeSet d tr i i x)

private theorem idTreeGet_set_cases {α : Type} :
    ∀ (d : Nat) (tr : IdTree α) (kO kS qO qS : Nat) (v w : α),
      idTreeGet d (idTreeSet d tr kO kS v) qO qS = some w → (qO = kO ∧ w = v) ∨ idTreeGet d tr qO qS = some w
  | 0, _, _, _, _, _, _, _, h => by
    simp only [idTreeSet, idTreeGet] at h; split at h
    · rename_i hEq; cases h; exact Or.inl ⟨(Nat.beq_eq.mp hEq).symm, rfl⟩
    · cases h
  | d + 1, .empty, kO, kS, qO, qS, v, w, h | d + 1, .leaf _ _, kO, kS, qO, qS, v, w, h => by
    simp only [idTreeSet] at h; split at h <;> simp only [idTreeGet] at h <;> split at h <;> first
      | cases h | exact (idTreeGet_set_cases d .empty kO (kS / 2) qO (qS / 2) v w h).elim Or.inl (fun hE => by simp [idTreeGet] at hE)
  | d + 1, .branch lo hi, kO, kS, qO, qS, v, w, h => by
    simp only [idTreeSet] at h; split at h <;> simp only [idTreeGet] at h <;> split at h <;> rename_i _ hQ
    · exact (idTreeGet_set_cases d lo kO (kS / 2) qO (qS / 2) v w h).elim Or.inl (fun hOld => Or.inr (by simp only [idTreeGet, hQ]; exact hOld))
    · exact Or.inr (by simp only [idTreeGet, hQ]; exact h)
    · exact Or.inr (by simp only [idTreeGet, hQ]; exact h)
    · exact (idTreeGet_set_cases d hi kO (kS / 2) qO (qS / 2) v w h).elim Or.inl (fun hOld => Or.inr (by simp only [idTreeGet, hQ]; exact hOld))

private theorem idTreeOfListAux_sound {α : Type} (d : Nat) (prog : List α) :
    ∀ (xs : List α) (base : Nat) (tr : IdTree α),
      (∀ i v, xs[i]? = some v → prog[base + i]? = some v) →
      (∀ k v, idTreeGet d tr k k = some v → prog[k]? = some v) →
      ∀ k v, idTreeGet d (idTreeOfListAux d xs base tr) k k = some v → prog[k]? = some v
  | [], _, tr, _, hTr, k, v, hGet => hTr k v hGet
  | x :: xs, base, tr, hSlice, hTr, k, v, hGet =>
    idTreeOfListAux_sound d prog xs (base + 1) (idTreeSet d tr base base x)
      (fun i w hAt => by rw [show (base + 1) + i = base + (i + 1) by rw [Nat.add_assoc, Nat.add_comm 1 i]]; exact hSlice (i + 1) w hAt)
      (fun q w hQ => (idTreeGet_set_cases d tr base base q q x w hQ).elim
        (fun ⟨hEq, hW⟩ => by rw [hEq, hW]; simpa [Nat.add_zero] using hSlice 0 x rfl) (hTr q w)) k v hGet

/-- Binary-tree lookup for bottom-up function cost summaries (depth 7 covers 0..127 in 7 steps). -/
@[expose] def tblLookup {Cost : Type} (fnId : Nat) (tbl : IdTree (Cost × AbsKind)) : Option (Cost × AbsKind) :=
  idTreeGet 7 tbl fnId fnId

/-- Bottom-up table builder over a topological order of function IDs using depth-7 `IdTree`s. -/
@[expose] noncomputable def buildTblAux {Cost : Type} (L : VmLayout) (alg : CostAlg Cost)
    (dw : Bool) (fnArg : Nat → Nat → AbsKind) (nonArgKind : AbsKind)
    (wrapperCall : Nat → List AbsKind → Option (Cost × AbsKind)) (progTr : IdTree FFunc) :
    List Nat → IdTree (Cost × AbsKind) → Option (IdTree (Cost × AbsKind))
  | [], tbl => some tbl
  | fnId :: rest, tbl =>
    match idTreeGet 7 progTr fnId fnId with
    | none => none
    | some fn =>
      let st0 := initKinds fnArg nonArgKind fnId fn.arity fn.nLocals
      let lc := fun fid argKs => match wrapperCall fid argKs with
        | some r => some r
        | none => match tblLookup fid tbl with
          | none => none | some (cf, retK) => if argsLeAux fnArg fid 0 argKs then some (cf, retK) else none
      match stepStmt L alg dw lc fn.body st0 with
      | none => none
      | some (c, st') => buildTblAux L alg dw fnArg nonArgKind wrapperCall progTr rest (idTreeSet 7 tbl fnId fnId (c, getKind st' 0))

@[expose] noncomputable def buildTbl {Cost : Type} (L : VmLayout) (alg : CostAlg Cost)
    (dw : Bool) (fnArg : Nat → Nat → AbsKind) (nonArgKind : AbsKind)
    (wrapperCall : Nat → List AbsKind → Option (Cost × AbsKind)) (prog : List FFunc) (order : List Nat) :
    Option (IdTree (Cost × AbsKind)) :=
  buildTblAux L alg dw fnArg nonArgKind wrapperCall (idTreeOfListAux 7 prog 0 .empty) order .empty

/-- Soundness invariant for a bottom-up cost table `tbl`. -/
@[expose] def TblSound {ι : Type} {W : OracleSpec ι} {Cost : Type}
    (L : VmLayout) (mOn mOff M : Nat) (R : Cost → FCost → FCost → Prop)
    (fnArg : Nat → Nat → AbsKind) (oh0 oh1 : OracleHandler W) (p : FProg)
    (tbl : IdTree (Cost × AbsKind)) : Prop :=
  ∀ fnId cf retK, tblLookup fnId tbl = some (cf, retK) →
    ∃ fn : FFunc, p[fnId]? = some fn ∧
      ∀ (fuel : Nat) (argVals : List FVal),
        argVals.length = fn.arity →
        (∀ i (hi : i < argVals.length), AbsKindOk L mOn mOff M (fnArg fnId i) argVals[i]) →
        SameTree (OptRel (fun e c0 c1 => AbsKindOk L mOn mOff M retK (e 0) ∧ R cf c0 c1))
          (evalFStmt oh0 p fuel fn.body (mkCalleeEnv argVals))
          (evalFStmt oh1 p fuel fn.body (mkCalleeEnv argVals))

theorem buildTblAux_sound {ι : Type} {W : OracleSpec ι} {Cost : Type}
    {L : VmLayout} (hL : VmLayoutWf L)
    {alg : CostAlg Cost} {dw : Bool}
    {fnArg : Nat → Nat → AbsKind} {nonArgKind : AbsKind}
    {wrapperCall : Nat → List AbsKind → Option (Cost × AbsKind)}
    {mOn mOff M : Nat} (hM : 16384 ≤ M)
    (hNonArg : AbsKindOk L mOn mOff M nonArgKind .unit)
    {R : Cost → FCost → FCost → Prop} (hR : CostRelSpec alg mOn mOff M R)
    {scfg : StaticCfg} {B0 : Nat}
    (hPh : ∀ k0, scfg.isPlaceholderConst k0 = true → Nat.ble k0 32 = false)
    {oh0 oh1 : OracleHandler W} {p : FProg} {progTr : IdTree FFunc}
    (hRefProg : ∀ (fnId : Nat) (fn0 : FFunc), idTreeGet 7 progTr fnId fnId = some fn0 →
      ∃ fn : FFunc, p[fnId]? = some fn ∧ fn.arity = fn0.arity ∧ StmtRefines scfg B0 fn0.body fn.body)
    (hWrap : ∀ fnId fn argKs cw retK fuel argVals,
      p[fnId]? = some fn →
      wrapperCall fnId argKs = some (cw, retK) →
      argVals.length = fn.arity →
      argVals.length = argKs.length →
      (∀ i (hi : i < argVals.length), AbsKindOk L mOn mOff M (argKs.getD i .any) argVals[i]) →
      SameTree (OptRel (fun e c0 c1 => AbsKindOk L mOn mOff M retK (e 0) ∧ R cw c0 c1))
        (evalFStmt oh0 p fuel fn.body (mkCalleeEnv argVals))
        (evalFStmt oh1 p fuel fn.body (mkCalleeEnv argVals))) :
    ∀ (order : List Nat) (tbl0 tbl : IdTree (Cost × AbsKind)),
      TblSound L mOn mOff M R fnArg oh0 oh1 p tbl0 →
      buildTblAux L alg dw fnArg nonArgKind wrapperCall progTr order tbl0 = some tbl →
      TblSound L mOn mOff M R fnArg oh0 oh1 p tbl := by
  intro order
  induction order with
  | nil => intro tbl0 tbl hTbl0 hBuild; cases hBuild; exact hTbl0
  | cons fnId rest ih =>
    intro tbl0 tbl hTbl0 hBuild
    dsimp only [buildTblAux] at hBuild
    cases hAt0 : idTreeGet 7 progTr fnId fnId with
    | none => rw [hAt0] at hBuild; cases hBuild
    | some fn0 =>
      rw [hAt0] at hBuild; dsimp only at hBuild
      let lc := fun fid argKs =>
        match wrapperCall fid argKs with
        | some r => some r
        | none =>
          match tblLookup fid tbl0 with
          | none => none
          | some (cf, retK) => if argsLeAux fnArg fid 0 argKs then some (cf, retK) else none
      cases hStep : stepStmt L alg dw lc fn0.body (initKinds fnArg nonArgKind fnId fn0.arity fn0.nLocals) with
      | none => rw [hStep] at hBuild; cases hBuild
      | some pRes =>
        rw [hStep] at hBuild
        rcases hRefProg fnId fn0 hAt0 with ⟨fn, hAt, hArEq, hBodyRef⟩
        have hNew : TblSound L mOn mOff M R fnArg oh0 oh1 p
            (idTreeSet 7 tbl0 fnId fnId (pRes.1, getKind pRes.2 0)) := by
          intro fid cf retK hLk
          rcases idTreeGet_set_cases 7 tbl0 fnId fnId fid fid (pRes.1, getKind pRes.2 0) (cf, retK) hLk with
            ⟨hFidEq, hEqV⟩ | hOld
          · subst fid; rcases Prod.mk.inj hEqV with ⟨rfl, rfl⟩
            refine ⟨fn, hAt, fun fuel argVals hAr hArgs => ?_⟩
            have hEnv0 := envOk_initKinds fnArg hNonArg fnId fn0.arity fn0.nLocals argVals
              (hAr.trans hArEq) hArgs
            have hCallStep : ∀ (f' : Nat),
                (∀ (s0 s : FStmt) (st st' : List AbsKind) (c : Cost) (env : FEnv),
                  StmtRefines scfg B0 s0 s → stepStmt L alg dw lc s0 st = some (c, st') → EnvOk L mOn mOff M st env →
                  SameTree (OptRel (fun e c0 c1 => EnvOk L mOn mOff M st' e ∧ R c c0 c1)) (evalFStmt oh0 p f' s env) (evalFStmt oh1 p f' s env)) →
                ∀ (cid : Nat) (cfn : FFunc) (argKs : List AbsKind) (ccf : Cost) (cretK : AbsKind) (cArgs : List FVal),
                  p[cid]? = some cfn → lc cid argKs = some (ccf, cretK) → cArgs.length = cfn.arity → cArgs.length = argKs.length →
                  (∀ i (hi : i < cArgs.length), AbsKindOk L mOn mOff M (argKs.getD i .any) cArgs[i]) →
                  SameTree (OptRel (fun e c0 c1 => AbsKindOk L mOn mOff M cretK (e 0) ∧ R ccf c0 c1))
                    (evalFStmt oh0 p f' cfn.body (mkCalleeEnv cArgs)) (evalFStmt oh1 p f' cfn.body (mkCalleeEnv cArgs)) := by
              intro f' _ cid cfn argKs ccf cretK cArgs hcAt hcLC hcAr hcLen hcArgs; dsimp only [lc] at hcLC
              cases hW : wrapperCall cid argKs with
              | some wr => rw [hW] at hcLC; cases hcLC; exact hWrap cid cfn argKs ccf cretK f' cArgs hcAt hW hcAr hcLen hcArgs
              | none =>
                rw [hW] at hcLC
                cases hT : tblLookup cid tbl0 with
                | none => rw [hT] at hcLC; cases hcLC
                | some tf =>
                  rw [hT] at hcLC
                  cases hAL : argsLeAux fnArg cid 0 argKs with
                  | false => rw [hAL] at hcLC; cases hcLC
                  | true =>
                    rw [hAL] at hcLC; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hcLC; rcases hcLC with ⟨rfl, rfl⟩
                    rcases hTbl0 cid tf.1 tf.2 hT with ⟨cfn', hcAt', hFnST⟩; rw [hcAt] at hcAt'; cases hcAt'
                    refine hFnST f' cArgs hcAr fun i hi => ?_
                    have hLe := argsLeAux_sound fnArg cid 0 argKs hAL i (hcLen ▸ hi); rw [Nat.zero_add] at hLe
                    have hG : argKs.getD i .any = argKs[i]'(hcLen ▸ hi) := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hcLen ▸ hi)]; rfl
                    exact absKindOk_le hL hM hLe (hG ▸ hcArgs i hi)
            have hST := stepStmt_sound hL hM hR hPh hCallStep fuel fn0.body fn.body _ _ _ _ hBodyRef hStep hEnv0
            refine hST.mono fun o0 o1 hO => ?_
            cases o0 <;> cases o1 <;> first | exact False.elim hO | exact trivial | exact ⟨hO.1, hO.2.1 0, hO.2.2⟩
          · exact hTbl0 fid cf retK hOld
        exact ih _ tbl hNew hBuild

theorem buildTbl_sound {ι : Type} {W : OracleSpec ι} {Cost : Type}
    {L : VmLayout} (hL : VmLayoutWf L) {alg : CostAlg Cost} {dw : Bool}
    {fnArg : Nat → Nat → AbsKind} {nonArgKind : AbsKind}
    {wrapperCall : Nat → List AbsKind → Option (Cost × AbsKind)}
    {mOn mOff M : Nat} (hM : 16384 ≤ M) (hNonArg : AbsKindOk L mOn mOff M nonArgKind .unit)
    {R : Cost → FCost → FCost → Prop} (hR : CostRelSpec alg mOn mOff M R)
    {scfg : StaticCfg} {B0 : Nat} (hPh : ∀ k0, scfg.isPlaceholderConst k0 = true → Nat.ble k0 32 = false)
    {oh0 oh1 : OracleHandler W} {p : FProg} {prog0 : List FFunc}
    (hRefProg : ∀ (fnId : Nat) (fn0 : FFunc), prog0[fnId]? = some fn0 →
      ∃ fn : FFunc, p[fnId]? = some fn ∧ fn.arity = fn0.arity ∧ StmtRefines scfg B0 fn0.body fn.body)
    (hWrap : ∀ fnId fn argKs cw retK fuel argVals, p[fnId]? = some fn → wrapperCall fnId argKs = some (cw, retK) →
      argVals.length = fn.arity → argVals.length = argKs.length →
      (∀ i (hi : i < argVals.length), AbsKindOk L mOn mOff M (argKs.getD i .any) argVals[i]) →
      SameTree (OptRel (fun e c0 c1 => AbsKindOk L mOn mOff M retK (e 0) ∧ R cw c0 c1))
        (evalFStmt oh0 p fuel fn.body (mkCalleeEnv argVals)) (evalFStmt oh1 p fuel fn.body (mkCalleeEnv argVals)))
    {order : List Nat} {tbl : IdTree (Cost × AbsKind)}
    (hBuild : buildTbl L alg dw fnArg nonArgKind wrapperCall prog0 order = some tbl) :
    TblSound L mOn mOff M R fnArg oh0 oh1 p tbl :=
  buildTblAux_sound hL hM hNonArg hR hPh
    (fun fnId fn0 hGet => hRefProg fnId fn0 (idTreeOfListAux_sound 7 prog0 prog0 0 .empty
      (fun i v h => by simpa [Nat.zero_add] using h) (fun _ _ h => by cases h) fnId fn0 hGet))
    hWrap order .empty tbl (fun _ _ _ h => by cases h) hBuild

/-- Generic pre-declared-cost function checker (`checkFn` / `checkFnList`, used by `GdhWitnessDriver`). -/
@[expose] noncomputable def checkFn {Cost : Type} (L : VmLayout) (alg : CostAlg Cost) (dw : Bool)
    (costLeB : Cost → Cost → Bool) (fnArg : Nat → Nat → AbsKind) (fnRet : Nat → AbsKind) (fnCost : Nat → Cost)
    (nonArgKind : AbsKind) (lc : Nat → List AbsKind → Option (Cost × AbsKind)) (fid : Nat) (fn : FFunc) : Bool :=
  match stepStmt L alg dw lc fn.body (initKinds fnArg nonArgKind fid fn.arity fn.nLocals) with
  | some (c, eOut) => (getKind eOut 0).le (fnRet fid) && costLeB c (fnCost fid) | none => false

@[expose] noncomputable def checkFnList (isChecked : Nat → Bool) (chk : Nat → FFunc → Bool) : Nat → List FFunc → Bool
  | _, [] => true
  | i, fn :: fns => if isChecked i then if chk i fn then checkFnList isChecked chk (i + 1) fns else false else checkFnList isChecked chk (i + 1) fns

theorem checkFnList_sound (isChecked : Nat → Bool) (chk : Nat → FFunc → Bool) :
    ∀ (base : Nat) (fs : List FFunc) (j : Nat) (g : FFunc),
      checkFnList isChecked chk base fs = true → fs[j]? = some g → isChecked (base + j) = true → chk (base + j) g = true
  | _, [], _, _, _, hM, _ => by cases hM
  | base, fn :: _, 0, _, hOk, hM, hOn => by
    cases hM; rw [Nat.add_zero] at hOn ⊢; dsimp only [checkFnList] at hOk; rw [hOn] at hOk; simp only [↓reduceIte] at hOk
    cases hC : chk base fn with | true => rfl | false => rw [hC] at hOk; cases hOk
  | base, fn :: fs, j + 1, g, hOk, hM, hOn => by
    dsimp only [checkFnList] at hOk
    have hEq : base + (j + 1) = (base + 1) + j := by rw [Nat.add_assoc, Nat.add_comm 1 j]
    have hSub : checkFnList isChecked chk (base + 1) fs = true := by
      cases hI : isChecked base with
      | false => rw [hI] at hOk; exact hOk
      | true => rw [hI] at hOk; simp only [↓reduceIte] at hOk; cases hC : chk base fn with | false => rw [hC] at hOk; cases hOk | true => rw [hC] at hOk; exact hOk
    exact hEq ▸ checkFnList_sound isChecked chk (base + 1) fs j g hSub hM (hEq ▸ hOn)

theorem checkFnList_append (isChecked : Nat → Bool) (chk : Nat → FFunc → Bool) :
    ∀ (base : Nat) (xs ys : List FFunc),
      checkFnList isChecked chk base xs = true →
      checkFnList isChecked chk (base + xs.length) ys = true →
      checkFnList isChecked chk base (xs ++ ys) = true
  | base, [], ys, _, hy => by simpa [Nat.add_zero] using hy
  | base, fn :: xs, ys, hx, hy => by
    dsimp only [List.cons_append, checkFnList]
    dsimp only [checkFnList] at hx
    have hEq : base + (fn :: xs).length = (base + 1) + xs.length := by
      simp only [List.length_cons]; rw [Nat.add_assoc, Nat.add_comm 1 xs.length]
    cases hI : isChecked base with
    | false =>
      simp only [hI, Bool.false_eq_true, ↓reduceIte] at hx ⊢
      exact checkFnList_append isChecked chk (base + 1) xs ys hx (hEq ▸ hy)
    | true =>
      simp only [hI, ↓reduceIte] at hx ⊢
      cases hC : chk base fn with
      | false => rw [hC] at hx; cases hx
      | true =>
        rw [hC] at hx; simp only [↓reduceIte] at hx ⊢
        exact checkFnList_append isChecked chk (base + 1) xs ys hx (hEq ▸ hy)

-- ============================================================================
-- Section 6: Shared `SigDdhW` Oracle-Handler Glue & Arithmetic/Tree Helpers
-- ============================================================================

/-- Exact wire-codec step/heap bounds for `primSigDdhQuerySchema` / `primSigDdhRespSchema`. -/
theorem primSigDdh_codec_bounds :
    encStepBase primSigDdhQuerySchema = 201 ∧
    encStepPerBit primSigDdhQuerySchema = 16 ∧
    decStepBase primSigDdhRespSchema = 535 ∧
    decStepPerBit primSigDdhRespSchema = 14 ∧
    decHeapBase primSigDdhRespSchema = 42 ∧
    decHeapPerBit primSigDdhRespSchema = 1 ∧
    ∀ aCap, decHeapBound primSigDdhRespSchema aCap = 42 + aCap := by
  have h1 : encStepBase primSigDdhQuerySchema = 201 := by decide
  have h2 : encStepPerBit primSigDdhQuerySchema = 16 := by decide
  have h3 : decStepBase primSigDdhRespSchema = 535 := by decide
  have h4 : decStepPerBit primSigDdhRespSchema = 14 := by decide
  have h5 : decHeapBase primSigDdhRespSchema = 42 := by decide
  have h6 : decHeapPerBit primSigDdhRespSchema = 1 := by decide
  refine ⟨h1, h2, h3, h4, h5, h6, fun aCap => ?_⟩
  unfold decHeapBound; rw [h5, h6, Nat.one_mul]

private theorem none_ne_some {α : Type} {a : α} (h : (none : Option α) = some a) : False := by
  cases h

/-- Splitter-free inversion of `fvalToOpt fvalToBytes`. -/
private theorem fvalToOpt_bytes_eq {v : FVal} {o : Option Bytes}
    (h : fvalToOpt fvalToBytes v = some o) : v = optToFVal FVal.bytes o := by
  cases v with
  | tagged t p =>
    cases t with
    | zero =>
      cases p with
      | unit => cases h; rfl
      | _ => exact (none_ne_some h).elim
    | succ t' =>
      cases t' with
      | zero =>
        cases p with
        | bytes b => cases h; rfl
        | _ => exact (none_ne_some h).elim
      | succ _ => exact (none_ne_some h).elim
  | _ => exact (none_ne_some h).elim

/-- Splitter-free inversion of `fvalToMessageKeys` (avoids generating `.match_1.splitter`). -/
private theorem fvalToMessageKeys_eq {v : FVal} {mk : _root_.SignalPqxdh.MessageKeys}
    (h : fvalToMessageKeys v = some mk) : v = messageKeysToFVal mk := by
  cases v with
  | tuple xs =>
    cases xs with
    | cons v1 r1 =>
      cases v1 with
      | bytes ck =>
        cases r1 with
        | cons v2 r2 =>
          cases v2 with
          | tuple ys =>
            cases ys with
            | cons y1 r3 =>
              cases y1 with
              | bytes mk' =>
                cases r3 with
                | cons y2 r4 =>
                  cases y2 with
                  | bytes iv =>
                    cases r4 with
                    | nil =>
                      cases r2 with
                      | nil => cases h; rfl
                      | cons _ _ => exact (none_ne_some h).elim
                    | cons _ _ => exact (none_ne_some h).elim
                  | _ => exact (none_ne_some h).elim
                | nil => exact (none_ne_some h).elim
              | _ => exact (none_ne_some h).elim
            | nil => exact (none_ne_some h).elim
          | _ => exact (none_ne_some h).elim
        | nil => exact (none_ne_some h).elim
      | _ => exact (none_ne_some h).elim
    | nil => exact (none_ne_some h).elim
  | _ => exact (none_ne_some h).elim

/-- Splitter-free inversion of `fvalToDdhQuery` (avoids generating `.match_1.splitter`). -/
private theorem fvalToDdhQuery_eq {v : FVal} {dq : DdhQuery}
    (h : fvalToDdhQuery v = some dq) :
    v = .tuple [.bytes dq.1, .tuple [.bytes dq.2.1, .bytes dq.2.2]] := by
  cases v with
  | tuple xs =>
    cases xs with
    | cons v1 r1 =>
      cases v1 with
      | bytes x =>
        cases r1 with
        | cons v2 r2 =>
          cases v2 with
          | tuple ys =>
            cases ys with
            | cons y1 r3 =>
              cases y1 with
              | bytes y =>
                cases r3 with
                | cons y2 r4 =>
                  cases y2 with
                  | bytes z =>
                    cases r4 with
                    | nil =>
                      cases r2 with
                      | nil => cases h; rfl
                      | cons _ _ => exact (none_ne_some h).elim
                    | cons _ _ => exact (none_ne_some h).elim
                  | _ => exact (none_ne_some h).elim
                | nil => exact (none_ne_some h).elim
              | _ => exact (none_ne_some h).elim
            | nil => exact (none_ne_some h).elim
          | _ => exact (none_ne_some h).elim
        | nil => exact (none_ne_some h).elim
      | _ => exact (none_ne_some h).elim
    | nil => exact (none_ne_some h).elim
  | _ => exact (none_ne_some h).elim

/-- Splitter-free inversion of `fvalToPrimQuery` (zero `match_1.splitter` generated in `.olean`!). -/
private theorem fvalToPrimQuery_eq {v : FVal} {q : PrimQuery}
    (h : fvalToPrimQuery v = some q) : v = primQueryToFVal q := by
  cases v with
  | tagged t p =>
    match t with
    | 1 | 2 | 3 | 4 | 7 | 10 | 12 | 13 =>
      cases p with | bytes _ => cases h; rfl | _ => exact (none_ne_some h).elim
    | 0 | 8 | 9 | 11 | 14 | 15 =>
      cases p with
      | tuple xs =>
        cases xs with
        | cons v1 r1 =>
          cases v1 with
          | bytes _ =>
            cases r1 with
            | cons v2 r2 =>
              cases v2 with
              | bytes _ => cases r2 with | nil => cases h; rfl | cons _ _ => exact (none_ne_some h).elim
              | _ => exact (none_ne_some h).elim
            | nil => exact (none_ne_some h).elim
          | _ => exact (none_ne_some h).elim
        | nil => exact (none_ne_some h).elim
      | _ => exact (none_ne_some h).elim
    | 5 | 6 =>
      cases p with
      | tuple xs =>
        cases xs with
        | cons v1 r1 =>
          cases v1 with
          | bytes _ =>
            cases r1 with
            | cons v2 r2 =>
              cases v2 with
              | tuple ys =>
                cases ys with
                | cons y1 r3 =>
                  cases y1 with
                  | bytes _ =>
                    cases r3 with
                    | cons y2 r4 =>
                      cases y2 with
                      | bytes _ =>
                        cases r4 with
                        | nil => cases r2 with | nil => cases h; rfl | cons _ _ => exact (none_ne_some h).elim
                        | cons _ _ => exact (none_ne_some h).elim
                      | _ => exact (none_ne_some h).elim
                    | nil => exact (none_ne_some h).elim
                  | _ => exact (none_ne_some h).elim
                | nil => exact (none_ne_some h).elim
              | _ => exact (none_ne_some h).elim
            | nil => exact (none_ne_some h).elim
          | _ => exact (none_ne_some h).elim
        | nil => exact (none_ne_some h).elim
      | _ => exact (none_ne_some h).elim
    | 16 =>
      cases p with
      | tuple xs =>
        cases xs with
        | cons v1 r1 =>
          cases v1 with
          | bytes s =>
            cases r1 with
            | cons v2 r2 =>
              cases r2 with
              | nil =>
                change Option.map (PrimQuery.deriveMsgKeys s) (fvalToOpt fvalToBytes v2) = some q at h
                rw [Option.map_eq_some_iff] at h; rcases h with ⟨o, ho, rfl⟩; rw [fvalToOpt_bytes_eq ho]; rfl
              | cons _ _ => exact (none_ne_some h).elim
            | nil => exact (none_ne_some h).elim
          | _ => exact (none_ne_some h).elim
        | nil => exact (none_ne_some h).elim
      | _ => exact (none_ne_some h).elim
    | 17 | 18 =>
      cases p with
      | tuple xs =>
        cases xs with
        | cons v1 r1 =>
          cases r1 with
          | cons v2 r2 =>
            cases v2 with
            | tuple ys =>
              cases ys with
              | cons y1 r3 =>
                cases y1 with
                | bytes _ =>
                  cases r3 with
                  | cons y2 r4 =>
                    cases y2 with
                    | bytes _ =>
                      cases r4 with
                      | nil =>
                        cases r2 with
                        | nil =>
                          change Option.map _ (fvalToMessageKeys v1) = some q at h
                          rw [Option.map_eq_some_iff] at h; rcases h with ⟨mk, hmk, rfl⟩; rw [fvalToMessageKeys_eq hmk]; rfl
                        | cons _ _ => exact (none_ne_some h).elim
                      | cons _ _ => exact (none_ne_some h).elim
                    | _ => exact (none_ne_some h).elim
                  | nil => exact (none_ne_some h).elim
                | _ => exact (none_ne_some h).elim
              | nil => exact (none_ne_some h).elim
            | _ => exact (none_ne_some h).elim
          | nil => exact (none_ne_some h).elim
        | nil => exact (none_ne_some h).elim
      | _ => exact (none_ne_some h).elim
    | _ + 19 => exact (none_ne_some h).elim
  | _ => exact (none_ne_some h).elim

/-- Splitter-free inversion of `fvalToPrimSigDdhQuery`. -/
theorem fvalToPrimSigDdhQuery_eq {v : FVal} {q : SigDdhW.Domain}
    (h : fvalToPrimSigDdhQuery v = some q) : v = primSigDdhQueryToFVal q := by
  cases v with
  | tagged t p =>
    match t with
    | 0 =>
      simp only [fvalToPrimSigDdhQuery, Option.map_eq_some_iff] at h
      rcases h with ⟨pq, hpq, rfl⟩
      exact congrArg (FVal.tagged 0) (fvalToPrimQuery_eq hpq)
    | 1 =>
      simp only [fvalToPrimSigDdhQuery, Option.map_eq_some_iff] at h
      rcases h with ⟨sdq, hsdq, rfl⟩
      cases p with
      | tagged u r =>
        match u with
        | 0 =>
          simp only [fvalToSigAndDdhQuery, Option.map_eq_some_iff] at hsdq
          rcases hsdq with ⟨sq, hsq, rfl⟩
          cases r with | bytes bs => cases hsq; rfl | _ => cases hsq
        | 1 =>
          simp only [fvalToSigAndDdhQuery, Option.map_eq_some_iff] at hsdq
          rcases hsdq with ⟨dq, hdq, rfl⟩
          rw [fvalToDdhQuery_eq hdq]; rfl
        | _ + 2 => cases hsdq
      | _ => cases hsdq
    | _ + 2 => cases h
  | _ => cases h

/-- Fixed-size-answer predicate for `PrimQuery` (excludes SPQR and AEAD). -/
@[expose] def isFixedAnsPrimSC : PrimQuery → Bool
  | .spqrInitSend _ _ | .spqrInitRecv _ _ | .aeadEnc _ _ _ | .aeadDec _ _ _ => false
  | _ => true

/-- Fixed-size-answer predicate for `SigDdhW.Domain`. -/
@[expose] def isFixedAnsSigDdhSC : SigDdhW.Domain → Bool
  | .inl pq => isFixedAnsPrimSC pq
  | .inr _ => true

@[expose] def primAnsSchemaOk : WireSchema → Bool
  | .bytes | .bool => true
  | .opt s => primAnsSchemaOk s
  | .pair s1 s2 => primAnsSchemaOk s1 && primAnsSchemaOk s2
  | _ => false

private theorem fvalSmall_of_encode_primAns {B M : Nat} (hB : 1 ≤ B) (hM : 2 ^ 14 ≤ M) :
    ∀ {s : WireSchema} {v : FVal} {bs : List Bool},
      primAnsSchemaOk s = true →
      encode s v = some bs → bs.length ≤ 2 ^ 17 →
      FValSmall B M v
  | .bytes, v, bs, _, hEnc, hLen => by
    cases v with
    | bytes xs =>
      simp only [encode, Option.some.injEq] at hEnc
      rw [← hEnc] at hLen
      exact Nat.le_trans (shortAns_bytes_len hLen) hM
    | _ => simp [encode] at hEnc
  | .bool, v, bs, _, hEnc, _ => by
    cases v with
    | bool _ => exact trivial
    | _ => simp [encode] at hEnc
  | .opt s, v, bs, hOk, hEnc, hLen => by
    cases v with
    | tagged t u =>
      match t with
      | 0 =>
        cases u with
        | unit => exact ⟨Nat.zero_le B, trivial⟩
        | _ => simp [encode] at hEnc
      | 1 =>
        simp only [primAnsSchemaOk] at hOk
        simp only [encode, Option.map_eq_some_iff] at hEnc
        rcases hEnc with ⟨b1, hb1, rfl⟩
        exact ⟨hB, fvalSmall_of_encode_primAns hB hM hOk hb1 (Nat.le_of_succ_le hLen)⟩
      | _ + 2 => simp [encode] at hEnc
    | _ => simp [encode] at hEnc
  | .pair s1 s2, v, bs, hOk, hEnc, hLen => by
    simp only [primAnsSchemaOk, Bool.and_eq_true] at hOk
    cases v with
    | tuple xs =>
      cases xs with
      | cons v1 r1 =>
        cases r1 with
        | cons v2 r2 =>
          cases r2 with
          | nil =>
            simp only [encode] at hEnc
            cases hb1 : encode s1 v1 with
            | none => rw [hb1] at hEnc; cases hEnc
            | some b1 =>
              rw [hb1] at hEnc; simp only [Option.map_eq_some_iff] at hEnc
              rcases hEnc with ⟨b2, hb2, rfl⟩
              rw [List.length_append] at hLen
              exact ⟨fvalSmall_of_encode_primAns hB hM hOk.1 hb1 (Nat.le_trans (Nat.le_add_right _ _) hLen),
                fvalSmall_of_encode_primAns hB hM hOk.2 hb2 (Nat.le_trans (Nat.le_add_left _ _) hLen), trivial⟩
          | cons _ _ => simp [encode] at hEnc
        | nil => simp [encode] at hEnc
      | nil => simp [encode] at hEnc
    | _ => simp [encode] at hEnc
  | .unit, _, _, hOk, _, _ | .nat, _, _, hOk, _, _ | .fin _, _, _, hOk, _, _
  | .uint8, _, _, hOk, _, _ | .uint32, _, _, hOk, _, _ | .fixedBytes _, _, _, hOk, _, _
  | .list _, _, _, hOk, _, _ | .sum _ _, _, _, hOk, _, _ | .natTagged _, _, _, hOk, _, _ => by
    cases hOk

private theorem primAnsBranches_allOk :
    ∀ t < 19, ∃ qs as,
      primQueryBranches[t]? = some qs ∧
      primAnsBranches[t]? = some as ∧
      (List.zipWith WireSchema.pair primQueryBranches primAnsBranches)[t]? = some (.pair qs as) ∧
      primAnsSchemaOk as = true := by
  intro t ht
  match t with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 =>
    exact ⟨_, _, rfl, rfl, rfl, rfl⟩
  | k + 19 => exact absurd ht (Nat.not_lt_of_ge (Nat.le_add_left 19 k))

private theorem primQueryTag_le_18 (pq : PrimQuery) : primQueryTag pq ≤ 18 := by
  cases pq <;> dsimp only [primQueryTag] <;> decide

theorem fvalSmall_of_shortAns_prim {B M : Nat} (hB : 1 ≤ B) (hM : 16384 ≤ M)
    (q : PrimQuery) (hFix : isFixedAnsPrimSC q = true) (a : primSpec.Range q)
    (hS : ShortAnsAt primSpec primAnsBudget q a) :
    FValSmall B M (primAnsToFVal q a) := by
  have h14 : 2 ^ 14 ≤ M := by rw [show (2 ^ 14 : Nat) = 16384 from rfl]; exact hM
  have hLt : primQueryTag q < 19 := Nat.lt_succ_of_le (primQueryTag_le_18 q)
  rcases primAnsBranches_allOk (primQueryTag q) hLt with ⟨qs, as, hQBr, _, hRBr, hOk⟩
  have hEncQ := encode_primQuery_eq q
  have hEncR := encode_primResp_eq q a
  simp only [primQuerySchema, primQueryToFVal, encode, encodeBranch_eq, hQBr, Option.map_eq_some_iff] at hEncQ
  rcases hEncQ with ⟨pb, hPb, hQEq⟩
  simp only [primRespSchema, primRespToFVal, encode, encodeBranch_eq, hRBr, Option.map_eq_some_iff] at hEncR
  rcases hEncR with ⟨pab, hPab, hREq⟩
  simp only [hPb, Option.map_eq_some_iff] at hPab
  rcases hPab with ⟨ab, hAb, rfl⟩
  have hLenEq : (BitCodec.encode (⟨q, a⟩ : Σ q' : primSpec.Domain, primSpec.Range q')).length =
      (BitCodec.encode q).length + ab.length := by
    rw [← hREq, ← hQEq, List.length_append, List.length_append, List.length_append, Nat.add_assoc]
  have hBudEq : primAnsBudget q = 2 ^ 17 := by
    cases q <;> first | exact rfl | cases hFix
  have hAbLen : ab.length ≤ 2 ^ 17 := by
    have hLe : (BitCodec.encode q).length + ab.length ≤ (BitCodec.encode q).length + 2 ^ 17 := by
      rw [← hLenEq, ← hBudEq]; exact hS
    exact Nat.le_of_add_le_add_left hLe
  exact fvalSmall_of_encode_primAns hB h14 hOk hAb hAbLen

theorem isFixedAnsPrimSC_of_tag_le_13 (pq : PrimQuery) (hTag : primQueryTag pq ≤ 13) :
    isFixedAnsPrimSC pq = true := by
  cases pq <;> first | rfl | (simp [primQueryTag] at hTag)

theorem fvalNatOnly_primQueryPay {B : Nat} (hB : 1 ≤ B) (pq : PrimQuery) :
    FValNatOnly B (primQueryPayToFVal pq) := by
  cases pq with
  | deriveMsgKeys _ sv =>
    cases sv with
    | none => simp [primQueryPayToFVal, optToFVal, FValNatOnly, FValNatOnlyList]
    | some _ =>
      simp only [primQueryPayToFVal, optToFVal, FValNatOnly, FValNatOnlyList]
      exact ⟨trivial, ⟨hB, trivial⟩, trivial⟩
  | aeadEnc _ _ _ | aeadDec _ _ _ =>
    simp [primQueryPayToFVal, messageKeysToFVal, FValNatOnly, FValNatOnlyList]
  | _ => simp [primQueryPayToFVal, FValNatOnly, FValNatOnlyList]

theorem fvalOracleResp2_primSigDdh {B M : Nat} (hB : 18 ≤ B) (hM : 16384 ≤ M)
    (q : SigDdhW.Domain) (hFix : isFixedAnsSigDdhSC q = true) (a : SigDdhW.Range q)
    (hS : ShortAnsAt SigDdhW sigDdhAnsBudget q a) :
    FValOracleResp2 B M (primSigDdhRespToFVal q a) := by
  have hB1 : 1 ≤ B := Nat.le_trans (by decide) hB
  cases q with
  | inl pq =>
    refine ⟨0, primRespToFVal pq a, Nat.zero_le B, rfl,
      primQueryTag pq, .tuple [primQueryPayToFVal pq, primAnsToFVal pq a],
      Nat.le_trans (primQueryTag_le_18 pq) hB, rfl,
      primQueryPayToFVal pq, primAnsToFVal pq a, rfl,
      fvalNatOnly_primQueryPay hB1 pq,
      fvalSmall_of_shortAns_prim hB1 hM pq hFix a ((shortAns_sigDdh_prim_iff pq a).mp hS)⟩
  | inr sdq =>
    cases sdq with
    | inl sq =>
      cases sq with
      | sign msg =>
        have haLen : a.length ≤ M := Nat.le_trans (shortAns_sigDdh_sig_len hS) hM
        exact ⟨1, _, hB1, rfl, 0, _, Nat.zero_le B, rfl, .bytes msg, .bytes a, rfl, trivial, haLen⟩
    | inr dq =>
      rcases dq with ⟨X, Y, Z⟩
      exact ⟨1, _, hB1, rfl, 1, _, hB1, rfl,
        .tuple [.bytes X, .tuple [.bytes Y, .bytes Z]], .bool a, rfl,
        ⟨trivial, ⟨trivial, trivial, trivial⟩, trivial⟩, trivial⟩

theorem sigDdhRangeNE :
    ∀ q : (unifSpec + specAnsAt SigDdhW sigDdhAnsBudget).Domain,
      Nonempty ((unifSpec + specAnsAt SigDdhW sigDdhAnsBudget).Range q)
  | .inl _ => ⟨⟨0, Nat.zero_lt_succ _⟩⟩
  | .inr q =>
    let ⟨a, ha⟩ := primSigDdhSpec_shortAnsAt_nonempty q
    ⟨⟨a, ha⟩⟩

theorem sigDdhOracleHandlerZero_q_pos :
    ∀ qS aS qV qC aC v c,
      some (v, c) ∈ support
        (restrictOracleHandler sigDdhAnsBudget sigDdhOracleHandlerZero qS aS qV qC aC) →
      1 ≤ c.q := by
  intro qS aS qV qC aC v c hMem
  simp only [restrictOracleHandler, sigDdhOracleHandlerZero,
    Pqxdh.Common.SigDdhLib.sigDdhOracleHandlerWith] at hMem
  split at hMem
  · cases hQ : fvalToPrimSigDdhQuery qV with
    | none => simp [hQ] at hMem
    | some q =>
      simp only [hQ] at hMem
      cases q with
      | inl pq =>
        simp only [simulateQ_bind, mem_support_bind_iff] at hMem
        rcases hMem with ⟨_, _, hRes⟩
        simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff,
          Option.some.injEq, Prod.mk.injEq] at hRes
        rw [hRes.2]
      | inr sdq =>
        cases sdq with
        | inl sq =>
          simp only [simulateQ_bind, mem_support_bind_iff] at hMem
          rcases hMem with ⟨_, _, hRes⟩
          simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff,
            Option.some.injEq, Prod.mk.injEq] at hRes
          rw [hRes.2]
        | inr dq =>
          simp only [simulateQ_bind, mem_support_bind_iff] at hMem
          rcases hMem with ⟨_, _, hRes⟩
          simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff,
            Option.some.injEq, Prod.mk.injEq] at hRes
          rw [hRes.2]
  · simp at hMem

theorem sigDdh_caps_sum_ge_11 (q : SigDdhW.Domain) :
    11 ≤ sigDdhQueryCap q + sigDdhAnsCap q := by
  rcases q with pq | (sq | dq)
  · have h1 : 11 ≤ Lib.Crypto.primAnsCap pq := by
      cases pq <;> dsimp only [Lib.Crypto.primAnsCap]
      all_goals exact Nat.le_trans (by decide) (Nat.le_add_left _ _)
    exact Nat.le_trans h1 (Nat.le_add_left _ _)
  · exact Nat.le_trans (by decide : 11 ≤ 131072) (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _))
  · dsimp only [sigDdhQueryCap, sigDdhAnsCap, ddhAnsCap, ddhQueryCap]
    have h5 : 5 ≤ 9 * (dq.1.length + dq.2.1.length + dq.2.2.length) + 5 := Nat.le_add_left _ _
    exact Nat.add_le_add h5 (Nat.add_le_add_right h5 1)

theorem emitShort_primSigDdhShort : EmitShort emitPrimSigDdhShort := by
  intro pq a ha
  unfold emitPrimSigDdhShort at ha
  rw [mem_support_map_iff'] at ha
  rcases ha with ⟨⟨a', hSh⟩, _, rfl⟩
  exact (shortAns_sigDdh_prim_iff pq a').mp hSh

theorem liftPrimOracleStmt_pure (tmp : FVar) (s : FStmt) (h : isPureSeq s = true) :
    liftPrimOracleStmt tmp s = s := by
  induction s with
  | seq s1 s2 ih1 ih2 =>
    simp only [isPureSeq, Bool.and_eq_true] at h
    simp only [liftPrimOracleStmt, ih1 h.1, ih2 h.2]
  | ifTrue _ _ _ _ _ | whileTrue _ _ _ | call _ _ _ | randBytes _ _ | oracle _ _ _ _ _ _ => cases h
  | _ => rfl

-- Shared Nat, AvlTree, & FValNatOnly helpers

@[expose] def natMax (a b : Nat) : Nat := if Nat.ble a b then b else a

theorem natMax_le_left (a b : Nat) : a ≤ natMax a b := by
  unfold natMax
  cases h : Nat.ble a b
  · exact Nat.le_refl a
  · exact Nat.ble_eq.mp h

theorem natMax_le_right (a b : Nat) : b ≤ natMax a b := by
  unfold natMax
  cases h : Nat.ble a b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact Nat.le_of_lt (Nat.not_le.mp (fun hLe => by rw [Nat.ble_eq.mpr hLe] at h; cases h))
  · exact Nat.le_refl b

theorem nat_log2_mono {a b : Nat} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
  exact Nat.log_mono_right h

theorem nat_le_pow2_sub1 : ∀ d : Nat, d + 1 ≤ 2 ^ d
  | 0 => Nat.le_refl 1
  | d + 1 => by
    have ih := nat_le_pow2_sub1 d
    rw [Nat.pow_succ, Nat.mul_two]
    exact Nat.add_le_add ih (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le d)) ih)

theorem nat_log2_succ_le (k : Nat) : Nat.log2 (k + 1) ≤ k := by
  rw [Nat.log2_eq_log_two]
  exact Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (Nat.succ_ne_zero k)).mpr
    (Nat.lt_of_le_of_lt (Nat.le_refl _) (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (nat_le_pow2_sub1 (k + 1)))))

theorem two_mul_add_one_le_pow2 : ∀ d : Nat, 3 ≤ d → 2 * d + 1 ≤ 2 ^ d
  | 0, h | 1, h | 2, h => False.elim (Nat.not_le.mpr (by decide) h)
  | 3, _ => by decide
  | d + 4, _ => by
    have ih := two_mul_add_one_le_pow2 (d + 3) (Nat.le_add_left 3 d)
    have hGe : 2 ≤ 2 * (d + 3) + 1 := Nat.le_trans (by decide : 2 ≤ 7) (Nat.le_add_left 7 (2 * d))
    rw [Nat.pow_succ, Nat.mul_two]
    have hL : 2 * (d + 4) + 1 = (2 * (d + 3) + 1) + 2 := by
      rw [Nat.mul_add, Nat.mul_add, Nat.add_assoc]
    rw [hL]
    exact Nat.add_le_add ih (Nat.le_trans hGe ih)

theorem add_div_le_div_add (a b d : Nat) (hd : 0 < d) :
    (a + b) / d ≤ a / d + b / d + 1 := by
  have ha := Nat.div_add_mod a d
  have hb := Nat.div_add_mod b d
  have hma : a % d < d := Nat.mod_lt a hd
  have hmb : b % d < d := Nat.mod_lt b hd
  have hSum : a + b < d * (a / d + b / d + 2) := by
    have h1 : a + b = d * (a / d + b / d) + (a % d + b % d) := by
      rw [Nat.mul_add]
      conv_lhs => rw [← ha, ← hb]
      rw [Nat.add_assoc, Nat.add_assoc]
      congr 1
      rw [← Nat.add_assoc, Nat.add_comm (a % d), Nat.add_assoc]
    have h2 : a % d + b % d < d + d := Nat.add_lt_add hma hmb
    have h3 : d * (a / d + b / d + 2) = d * (a / d + b / d) + (d + d) := by
      rw [Nat.mul_add, Nat.mul_two]
    rw [h1, h3]; exact Nat.add_lt_add_left h2 _
  exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hd).mpr (by rw [Nat.mul_comm]; exact hSum))

theorem div64_mul_le (k x : Nat) (hk : k ≤ 64) : k * (x / 64) ≤ x :=
  Nat.le_trans (Nat.mul_le_mul_right _ hk) (Nat.mul_div_le x 64)

theorem nat_div64_mul_le {k c x : Nat} (hkc : k * c ≤ 64) : k * (c * x / 64) ≤ x := by
  have h1 : k * (c * x / 64) ≤ (k * (c * x)) / 64 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 64)]
    have h2 : k * (c * x / 64) * 64 = k * (64 * (c * x / 64)) := by ac_rfl
    rw [h2]; exact Nat.mul_le_mul_left k (Nat.mul_div_le (c * x) 64)
  have h3 : k * (c * x) ≤ 64 * x := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right x hkc
  exact Nat.le_trans h1 (Nat.le_trans (Nat.div_le_div_right h3) (by rw [Nat.mul_div_right x (by decide)]))

theorem wordsFor_le_add_sub_one {w k : Nat} (hw : 1 ≤ w) : wordsFor w k ≤ k + (w - 1) := by
  dsimp only [wordsFor]
  split
  · exact Nat.zero_le _
  · rw [Nat.add_sub_assoc hw]; exact Nat.div_le_self _ _

theorem nine_mul_shcrMaxB_le (n : Nat) : 9 * shcrMaxB n ≤ n + 2 ^ 18 := by
  unfold shcrMaxB
  by_cases h : 16384 ≤ n / 9
  · rw [Nat.max_eq_right h]
    exact Nat.le_trans (Nat.mul_div_le n 9) (Nat.le_add_right n (2 ^ 18))
  · rw [Nat.max_eq_left (Nat.le_of_not_ge h)]
    exact Nat.le_trans (by decide : 9 * 16384 ≤ 2 ^ 18) (Nat.le_add_left _ n)

theorem shcrQMax_le_five_nIO (n : Nat) : shcrQMax n ≤ 5 * (n + 2 ^ 18) := by
  unfold shcrQMax
  have h9 := nine_mul_shcrMaxB_le n
  have h45 : 45 * shcrMaxB n ≤ 5 * (n + 2 ^ 18) := by
    have h := Nat.mul_le_mul_left 5 h9
    rwa [← Nat.mul_assoc] at h
  have h365 : 45 * (shcrMaxB n + 1) + 320 = 45 * shcrMaxB n + 365 := by
    rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc]
  rw [h365]
  by_cases h : 16384 ≤ n / 9
  · have hn : 9 * 16384 ≤ n := Nat.le_trans (Nat.mul_le_mul_left 9 h) (Nat.mul_div_le n 9)
    have h45' : 45 * shcrMaxB n ≤ 5 * n := by
      have h1 : 9 * shcrMaxB n ≤ n := by
        unfold shcrMaxB; rw [Nat.max_eq_right h]; exact Nat.mul_div_le n 9
      have h2 := Nat.mul_le_mul_left 5 h1
      rwa [← Nat.mul_assoc] at h2
    rw [Nat.mul_add]
    exact Nat.add_le_add h45' (by decide)
  · have hEq : shcrMaxB n = 16384 := by unfold shcrMaxB; exact Nat.max_eq_left (Nat.le_of_not_ge h)
    rw [hEq, Nat.mul_add]
    exact Nat.le_trans (by decide : 45 * 16384 + 365 ≤ 5 * 2 ^ 18) (Nat.le_add_left _ _)

theorem shcrAMax_le_five_nIO (n : Nat) : shcrAMax n ≤ 5 * (n + 2 ^ 18) := by
  unfold shcrAMax shcrQMax
  have h365 : 45 * (shcrMaxB n + 1) + 320 + 2 ^ 17 = 45 * shcrMaxB n + (365 + 2 ^ 17) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc, Nat.add_assoc, ← Nat.add_assoc 45]
  rw [h365]
  by_cases h : 16384 ≤ n / 9
  · have h1 : 9 * shcrMaxB n ≤ n := by
      unfold shcrMaxB; rw [Nat.max_eq_right h]; exact Nat.mul_div_le n 9
    have h45' : 45 * shcrMaxB n ≤ 5 * n := by
      have h2 := Nat.mul_le_mul_left 5 h1; rwa [← Nat.mul_assoc] at h2
    rw [Nat.mul_add]
    exact Nat.add_le_add h45' (by decide)
  · have hEq : shcrMaxB n = 16384 := by unfold shcrMaxB; exact Nat.max_eq_left (Nat.le_of_not_ge h)
    rw [hEq, Nat.mul_add]
    exact Nat.le_trans (by decide : 45 * 16384 + (365 + 2 ^ 17) ≤ 5 * 2 ^ 18) (Nat.le_add_left _ _)

theorem fvalNatOnlyList_iff {B : Nat} :
    ∀ (vs : List FVal), FValNatOnlyList B vs ↔ ∀ v ∈ vs, FValNatOnly B v
  | [] => ⟨(fun _ _ h => nomatch h), fun _ => trivial⟩
  | v0 :: vs => by
    simp only [FValNatOnlyList, fvalNatOnlyList_iff vs, List.mem_cons]
    exact ⟨fun ⟨h0, hR⟩ v hv => hv.elim (· ▸ h0) (hR v),
      fun h => ⟨h v0 (Or.inl rfl), fun v hv => h v (Or.inr hv)⟩⟩

theorem fvalNatOnlyList_map {α : Type} {B : Nat} {f : α → FVal} :
    ∀ {xs : List α}, (∀ x ∈ xs, FValNatOnly B (f x)) → FValNatOnlyList B (xs.map f)
  | [], _ => trivial
  | x :: _, h => ⟨h x (List.mem_cons_self ..), fvalNatOnlyList_map (fun y hy => h y (List.mem_cons_of_mem _ hy))⟩

theorem fvalSmallList_map_mem {α : Type} {B M : Nat} {f : α → FVal} :
    ∀ {xs : List α}, FValSmallList B M (xs.map f) → ∀ x ∈ xs, FValSmall B M (f x)
  | [], _, _, h => nomatch h
  | _ :: _, ⟨h1, h2⟩, y, hy => by
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact h1
    · exact fvalSmallList_map_mem h2 y hy'

theorem drKeyToFVal_natOnly {B : Nat} (dk : _root_.SignalPqxdh.DRKey) :
    FValNatOnly B (drKeyToFVal dk) :=
  ⟨trivial, ⟨trivial, trivial, trivial⟩, trivial⟩

theorem optToFVal_natOnly {α : Type} {B : Nat} (hB1 : 1 ≤ B) {f : α → FVal} {o : Option α}
    (h : ∀ a, o = some a → FValNatOnly B (f a)) : FValNatOnly B (optToFVal f o) := by
  cases o with
  | none => exact ⟨Nat.zero_le B, trivial⟩
  | some a => exact ⟨hB1, h a rfl⟩

theorem avlTree_allKV_and {t : AvlTree} {P Q : Bytes → FVal → Prop}
    (hP : t.AllKV P) (hQ : t.AllKV Q) : t.AllKV (fun k v => P k v ∧ Q k v) := by
  induction t with
  | empty => trivial
  | node _ _ _ _ _ ihL ihR => exact ⟨⟨hP.1, hQ.1⟩, ihL hP.2.1 hQ.2.1, ihR hP.2.2 hQ.2.2⟩

theorem avlTree_allKV_mono {t : AvlTree} {P Q : Bytes → FVal → Prop}
    (hImp : ∀ k v, P k v → Q k v) (hP : t.AllKV P) : t.AllKV Q := by
  induction t with
  | empty => trivial
  | node k v _ _ _ ihL ihR => exact ⟨hImp k v hP.1, ihL hP.2.1, ihR hP.2.2⟩

theorem avlTree_toFVal_natOnly {B : Nat} (hB1 : 1 ≤ B) :
    ∀ {t : AvlTree}, t.wf → t.height ≤ B →
      t.AllKV (fun _ v => FValNatOnly B v) → FValNatOnly B t.toFVal
  | .empty, _, _, _ => ⟨Nat.zero_le B, trivial⟩
  | .node k v h l r, hWf, hH, hKV => by
    have hL : l.wf := hWf.1
    have hR : r.wf := hWf.2.1
    have hHNode : h = 1 + max l.height r.height := hWf.2.2.2.2.1
    have hHLe : h ≤ B := hH
    have hLle : l.height ≤ B := by
      have h1 : l.height ≤ 1 + max l.height r.height :=
        Nat.le_trans (Nat.le_max_left _ _) (Nat.le_add_left _ 1)
      exact Nat.le_trans (hHNode ▸ h1) hHLe
    have hRle : r.height ≤ B := by
      have h1 : r.height ≤ 1 + max l.height r.height :=
        Nat.le_trans (Nat.le_max_right _ _) (Nat.le_add_left _ 1)
      exact Nat.le_trans (hHNode ▸ h1) hHLe
    exact ⟨hB1, trivial, hKV.1, hHLe,
      avlTree_toFVal_natOnly hB1 hL hLle hKV.2.1,
      avlTree_toFVal_natOnly hB1 hR hRle hKV.2.2, trivial⟩

theorem fvalNatOnly_sessionId {S : Setup} {B : Nat} (hS : SetupFits32 S) (hB32 : 2 ^ 32 ≤ B)
    (sid : _root_.SignalPqxdh.SessionId S) : FValNatOnly B (sessionIdToFVal sid) := by
  have hB3 : 3 ≤ B := Nat.le_trans (by decide : 3 ≤ 2 ^ 32) hB32
  cases sid with
  | sendOPK u i =>
    exact ⟨Nat.zero_le B,
      Nat.le_trans (Nat.le_trans (Nat.le_of_lt u.isLt) hS.1) hB32,
      Nat.le_trans (Nat.le_trans (Nat.le_of_lt i.isLt) hS.2.2.2.2.1) hB32, trivial⟩
  | sendNoOPK u i =>
    exact ⟨Nat.le_trans (by decide : 1 ≤ 3) hB3,
      Nat.le_trans (Nat.le_trans (Nat.le_of_lt u.isLt) hS.1) hB32,
      Nat.le_trans (Nat.le_trans (Nat.le_of_lt i.isLt) hS.2.2.2.2.2) hB32, trivial⟩
  | recvOPK k j o =>
    exact ⟨Nat.le_trans (by decide : 2 ≤ 3) hB3,
      Nat.le_trans (Nat.le_trans (Nat.le_of_lt k.isLt) hS.1) hB32,
      ⟨Nat.le_trans (Nat.le_trans (Nat.le_of_lt j.isLt) hS.2.1) hB32,
       Nat.le_trans (Nat.le_trans (Nat.le_of_lt o.isLt) hS.2.2.1) hB32, trivial⟩, trivial⟩
  | recvNoOPK k j l =>
    exact ⟨hB3,
      Nat.le_trans (Nat.le_trans (Nat.le_of_lt k.isLt) hS.1) hB32,
      ⟨Nat.le_trans (Nat.le_trans (Nat.le_of_lt j.isLt) hS.2.1) hB32,
       Nat.le_trans (Nat.le_trans (Nat.le_of_lt l.isLt) hS.2.2.2.1) hB32, trivial⟩, trivial⟩

theorem keyIndQueryToFVal_tag {S : Setup} (gq : KeyIndQuery S) :
    ∃ t pay, keyIndQueryToFVal gq = .tagged t pay ∧ (t == 9) = isRoQuery gq := by
  cases gq <;> exact ⟨_, _, rfl, rfl⟩

-- ============================================================================
-- Section 6: Unified `PrimSigDdh` Oracle-Wrapper `SameTree` Engine
-- ============================================================================

private theorem SameTree.eq_of_eq {ι : Type} {spec : OracleSpec ι} {α : Type} :
    ∀ {m1 m2 : OracleComp spec α}, SameTree Eq m1 m2 → m1 = m2
  | _, _, .pure h => h ▸ rfl
  | _, _, .liftBind h => congrArg (PFunctor.FreeM.liftBind _) (funext fun r => SameTree.eq_of_eq (h r))

theorem SameTree.eq_of_optRel_eq {ι : Type} {W : OracleSpec ι}
    {m1 m2 : OracleComp (unifSpec + W) (Option (FEnv × FCost))}
    (h : SameTree (OptRel (fun _ c0 c1 => c0 = c1)) m1 m2) : m1 = m2 :=
  SameTree.eq_of_eq (h.mono fun o0 o1 ho => by
    cases o0 with
    | none => cases o1 with | none => rfl | some _ => exact False.elim ho
    | some p0 =>
      cases o1 with
      | none => exact False.elim ho
      | some p1 => rcases p0 with ⟨e0, c0⟩; rcases p1 with ⟨e1, c1⟩; rcases ho with ⟨rfl, rfl⟩; rfl)

private theorem fcost_add_assoc (a b c : FCost) : (a + b) + c = a + (b + c) := by
  cases a; cases b; cases c
  change FCost.mk (_ + _ + _) (_ + _ + _) (_ + _ + _) (_ + _ + _) =
    FCost.mk (_ + (_ + _)) (_ + (_ + _)) (_ + (_ + _)) (_ + (_ + _))
  simp only [Nat.add_assoc]

/-- Lockstep `SameTree` coupling between two restricted `SigDdhW` oracle handlers on a single query. -/
@[expose] def SigDdhOracleOk (oh0 oh1 : OracleHandler (specAnsAt SigDdhW sigDdhAnsBudget))
    (q : SigDdhW.Domain) (qCap aCap : Nat) (C : FCost → FCost → Prop) : Prop :=
  SameTree (fun o0 o1 => match o0, o1 with
    | none, none => True
    | some (v0, c0), some (v1, c1) =>
        v1 = v0 ∧ (∃ a : SigDdhW.Range q, ShortAnsAt SigDdhW sigDdhAnsBudget q a ∧
          v0 = primSigDdhRespToFVal q a) ∧ C c0 c1
    | _, _ => False)
    (oh0 primSigDdhQuerySchema primSigDdhRespSchema (primSigDdhQueryToFVal q) qCap aCap)
    (oh1 primSigDdhQuerySchema primSigDdhRespSchema (primSigDdhQueryToFVal q) qCap aCap)

theorem SigDdhOracleOk.mono {oh0 oh1 : OracleHandler (specAnsAt SigDdhW sigDdhAnsBudget)}
    {q : SigDdhW.Domain} {qCap aCap : Nat} {C C' : FCost → FCost → Prop}
    (h : SigDdhOracleOk oh0 oh1 q qCap aCap C) (hImp : ∀ c0 c1, C c0 c1 → C' c0 c1) :
    SigDdhOracleOk oh0 oh1 q qCap aCap C' :=
  SameTree.mono (fun o0 o1 hO => by
    cases o0 with
    | none => cases o1 with | none => trivial | some _ => exact hO
    | some p0 =>
      cases o1 with
      | none => exact hO
      | some p1 => exact ⟨hO.1, hO.2.1, hImp p0.2 p1.2 hO.2.2⟩) h

private theorem evalFStmt_primSigDdh_wrap_sameTree
    {oh0 oh1 : OracleHandler (specAnsAt SigDdhW sigDdhAnsBudget)}
    {p : FProg} {fuel : Nat} {sPre sPost : FStmt} {dst qV qcV acV : FVar} {env : FEnv}
    {ePre : FEnv} {cPre : FCost} {q : SigDdhW.Domain} {qCap aCap : Nat}
    {R : FEnv → FCost → FCost → Prop} {C : FCost → FCost → Prop}
    (hPreP : isPureSeq sPre = true) (hPostP : isPureSeq sPost = true)
    (hPre : evalPureStmt sPre env = some (ePre, cPre))
    (hQ : ePre qV = primSigDdhQueryToFVal q)
    (hQC : ePre qcV = .nat qCap) (hAC : ePre acV = .nat aCap)
    (hOr : SigDdhOracleOk oh0 oh1 q qCap aCap C)
    (hPost : ∀ (a : SigDdhW.Range q) (c0 c1 : FCost),
      ShortAnsAt SigDdhW sigDdhAnsBudget q a → C c0 c1 →
      ∀ eF cPost, evalPureStmt sPost (Function.update ePre dst (primSigDdhRespToFVal q a)) = some (eF, cPost) →
        R eF (cPre + (c0 + cPost)) (cPre + (c1 + cPost))) :
    SameTree (OptRel R)
      (evalFStmt oh0 p fuel (.seq sPre (.seq (.oracle dst primSigDdhQuerySchema primSigDdhRespSchema qV qcV acV) sPost)) env)
      (evalFStmt oh1 p fuel (.seq sPre (.seq (.oracle dst primSigDdhQuerySchema primSigDdhRespSchema qV qcV acV) sPost)) env) := by
  have hRw : ∀ oh : OracleHandler (specAnsAt SigDdhW sigDdhAnsBudget),
      evalFStmt oh p fuel
        (.seq sPre (.seq (.oracle dst primSigDdhQuerySchema primSigDdhRespSchema qV qcV acV) sPost)) env =
      (oh primSigDdhQuerySchema primSigDdhRespSchema (primSigDdhQueryToFVal q) qCap aCap) >>= fun o =>
        match o with
        | none => pure none
        | some (ansVal, cOr) =>
          match evalPureStmt sPost (Function.update ePre dst ansVal) with
          | none => pure none
          | some (eF, cPost) => pure (some (eF, cPre + (cOr + cPost))) := by
    intro oh
    rw [evalFStmt_seq, evalFStmt_eq_evalPureStmt oh p fuel sPre env hPreP, hPre]
    simp only [fOptBind, pure_bind]
    rw [evalFStmt_seq]
    have hOrEval : evalFStmt oh p fuel
        (.oracle dst primSigDdhQuerySchema primSigDdhRespSchema qV qcV acV) ePre =
        fOptMap (fun vc => (Function.update ePre dst vc.1, vc.2))
          (oh primSigDdhQuerySchema primSigDdhRespSchema (primSigDdhQueryToFVal q) qCap aCap) := by
      cases fuel <;> simp [evalFStmt, evalFStmtStep, hQ, hQC, hAC]
    rw [hOrEval]
    simp only [fOptBind, fOptMap, bind_assoc]
    congr 1; funext o
    cases o with
    | none => simp
    | some vc =>
      simp only [pure_bind]
      rw [evalFStmt_eq_evalPureStmt oh p fuel sPost _ hPostP]
      cases evalPureStmt sPost (Function.update ePre dst vc.1) with
      | none => simp
      | some pf => simp
  rw [hRw, hRw]
  refine SameTree.bind hOr fun o0 o1 hO => ?_
  cases o0 with
  | none => cases o1 with | none => exact .pure trivial | some _ => exact False.elim hO
  | some vc0 =>
    cases o1 with
    | none => exact False.elim hO
    | some vc1 =>
      rcases vc0 with ⟨v0, c0⟩; rcases vc1 with ⟨v1, c1⟩
      rcases hO with ⟨rfl, ⟨a, hSh, rfl⟩, hC⟩
      dsimp only
      cases hP : evalPureStmt sPost (Function.update ePre dst (primSigDdhRespToFVal q a)) with
      | none => exact .pure trivial
      | some pf => exact .pure ⟨rfl, hPost a c0 c1 hSh hC pf.1 pf.2 hP⟩

theorem evalFStmt_liftPrim1_sameTree
    {oh0 oh1 : OracleHandler (specAnsAt SigDdhW sigDdhAnsBudget)}
    {p : FProg} {fuel : Nat} (tag : Nat) (ctor : Bytes → PrimQuery)
    (hTag : ∀ bs, primQueryToFVal (ctor bs) = .tagged tag (.bytes bs))
    (v0 : FVal) {R : FVal → FCost → FCost → Prop}
    (hBytes : ∀ (b0 : Bytes) (cPre : FCost), v0 = .bytes b0 → cPre.steps = 9 →
      SigDdhOracleOk oh0 oh1 (.inl (ctor b0)) (9 * b0.length + 16) (9 * b0.length + 16 + 131072)
        (fun c0 c1 => ∀ a, ShortAnsAt SigDdhW sigDdhAnsBudget (.inl (ctor b0)) a →
          R (primAnsToFVal (ctor b0) a) (cPre + (c0 + { steps := 3 })) (cPre + (c1 + { steps := 3 })))) :
    SameTree (OptRel (fun e c0 c1 => R (e 0) c0 c1))
      (evalFStmt oh0 p fuel (Pqxdh.Common.SigDdhLib.liftPrimOracleFn (Lib.Crypto.mkPrim1Fn tag)).body (mkCalleeEnv [v0]))
      (evalFStmt oh1 p fuel (Pqxdh.Common.SigDdhLib.liftPrimOracleFn (Lib.Crypto.mkPrim1Fn tag)).body (mkCalleeEnv [v0])) := by
  let s0 := seqList [.mkTag 1 tag 0, .bytesLen 2 0, .constNat 3 9, .natOp 2 .mul 3 2,
    .constNat 4 16, .natOp 2 .add 2 4, .constNat 5 131072, .natOp 3 .add 2 5]
  have hB : ∀ oh : OracleHandler (specAnsAt SigDdhW sigDdhAnsBudget), evalFStmt oh p fuel (Pqxdh.Common.SigDdhLib.liftPrimOracleFn (Lib.Crypto.mkPrim1Fn tag)).body (mkCalleeEnv [v0]) =
      evalFStmt oh p fuel (.seq (.seq s0 (.mkTag 7 0 1)) (.seq (.oracle 6 primSigDdhQuerySchema primSigDdhRespSchema 7 2 3)
        (.seq (.getPay 6 6) (.seq (.getPay 6 6) (.getField 0 6 1))))) (mkCalleeEnv [v0]) := fun oh => by
    simp only [Pqxdh.Common.SigDdhLib.liftPrimOracleFn, Lib.Crypto.mkPrim1Fn, Lib.Crypto.mkOracleWrap,
      liftPrimOracleStmt, liftPrimOracleStmt_pure 7 (s := s0) rfl, s0]
    exact evalFStmt_reassoc_oracle oh p fuel _ _ _ _ _ _
  rw [hB, hB]
  cases v0 with
  | bytes b0 =>
    refine evalFStmt_primSigDdh_wrap_sameTree rfl rfl (ePre := _) (cPre := _) rfl
      (by change FVal.tagged 0 (.tagged tag (.bytes b0)) = _; rw [primSigDdhQueryToFVal, hTag b0]) rfl rfl
      (hBytes b0 _ rfl rfl) (fun a _ _ hSh hC _ _ hP => by cases hP; exact hC a hSh)
  | _ =>
    rw [evalFStmt_seq, evalFStmt_eq_evalPureStmt _ _ _ _ _ rfl,
      evalFStmt_seq, evalFStmt_eq_evalPureStmt _ _ _ _ _ rfl]
    exact .pure trivial

theorem evalFStmt_liftPrim2_sameTree
    {oh0 oh1 : OracleHandler (specAnsAt SigDdhW sigDdhAnsBudget)}
    {p : FProg} {fuel : Nat} (tag : Nat) (ctor : Bytes → Bytes → PrimQuery)
    (hTag : ∀ b0 b1, primQueryToFVal (ctor b0 b1) = .tagged tag (.tuple [.bytes b0, .bytes b1]))
    (v0 v1 : FVal) {R : FVal → FCost → FCost → Prop}
    (hBytes : ∀ (b0 b1 : Bytes) (cPre : FCost), v0 = .bytes b0 → v1 = .bytes b1 → cPre.steps = 14 →
      SigDdhOracleOk oh0 oh1 (.inl (ctor b0 b1)) (9 * (b0.length + b1.length) + 16)
        (9 * (b0.length + b1.length) + 16 + 131072)
        (fun c0 c1 => ∀ a, ShortAnsAt SigDdhW sigDdhAnsBudget (.inl (ctor b0 b1)) a →
          R (primAnsToFVal (ctor b0 b1) a) (cPre + (c0 + { steps := 3 })) (cPre + (c1 + { steps := 3 })))) :
    SameTree (OptRel (fun e c0 c1 => R (e 0) c0 c1))
      (evalFStmt oh0 p fuel (Pqxdh.Common.SigDdhLib.liftPrimOracleFn (Lib.Crypto.mkPrim2Fn tag false)).body (mkCalleeEnv [v0, v1]))
      (evalFStmt oh1 p fuel (Pqxdh.Common.SigDdhLib.liftPrimOracleFn (Lib.Crypto.mkPrim2Fn tag false)).body (mkCalleeEnv [v0, v1])) := by
  let s0 := seqList [.mkTuple 2 [0, 1], .mkTag 2 tag 2, .bytesLen 3 0, .bytesLen 4 1,
    .natOp 3 .add 3 4, .constNat 5 9, .natOp 3 .mul 5 3,
    .constNat 5 16, .natOp 3 .add 3 5, .constNat 5 131072, .natOp 4 .add 3 5]
  have hB : ∀ oh : OracleHandler (specAnsAt SigDdhW sigDdhAnsBudget), evalFStmt oh p fuel (Pqxdh.Common.SigDdhLib.liftPrimOracleFn (Lib.Crypto.mkPrim2Fn tag false)).body (mkCalleeEnv [v0, v1]) =
      evalFStmt oh p fuel (.seq (.seq s0 (.mkTag 8 0 2)) (.seq (.oracle 7 primSigDdhQuerySchema primSigDdhRespSchema 8 3 4)
        (.seq (.getPay 7 7) (.seq (.getPay 7 7) (.getField 0 7 1))))) (mkCalleeEnv [v0, v1]) := fun oh => by
    simp only [Pqxdh.Common.SigDdhLib.liftPrimOracleFn, Lib.Crypto.mkPrim2Fn, Lib.Crypto.mkOracleWrap,
      liftPrimOracleStmt, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
      liftPrimOracleStmt_pure 8 (s := s0) rfl, s0]
    exact evalFStmt_reassoc_oracle oh p fuel _ _ _ _ _ _
  rw [hB, hB]
  cases v0 with
  | bytes b0 =>
    cases v1 with
    | bytes b1 =>
      refine evalFStmt_primSigDdh_wrap_sameTree rfl rfl (ePre := _) (cPre := _) rfl
        (by change FVal.tagged 0 (.tagged tag (.tuple [.bytes b0, .bytes b1])) = _; rw [primSigDdhQueryToFVal, hTag b0 b1]) rfl rfl
        (hBytes b0 b1 _ rfl rfl rfl) (fun a _ _ hSh hC _ _ hP => by cases hP; exact hC a hSh)
    | _ =>
      rw [evalFStmt_seq, evalFStmt_eq_evalPureStmt _ _ _ _ _ rfl,
        evalFStmt_seq, evalFStmt_eq_evalPureStmt _ _ _ _ _ rfl]; exact .pure trivial
  | _ =>
    rw [evalFStmt_seq, evalFStmt_eq_evalPureStmt _ _ _ _ _ rfl,
      evalFStmt_seq, evalFStmt_eq_evalPureStmt _ _ _ _ _ rfl]; exact .pure trivial

theorem evalFStmt_liftPrim3_sameTree
    {oh0 oh1 : OracleHandler (specAnsAt SigDdhW sigDdhAnsBudget)}
    {p : FProg} {fuel : Nat} (tag : Nat) (ctor : Bytes → Bytes → Bytes → PrimQuery)
    (hTag : ∀ b0 b1 b2, primQueryToFVal (ctor b0 b1 b2) = .tagged tag (.tuple [.bytes b0, .tuple [.bytes b1, .bytes b2]]))
    (v0 v1 v2 : FVal) {R : FVal → FCost → FCost → Prop}
    (hBytes : ∀ (b0 b1 b2 : Bytes) (cPre : FCost), v0 = .bytes b0 → v1 = .bytes b1 → v2 = .bytes b2 → cPre.steps = 19 →
      SigDdhOracleOk oh0 oh1 (.inl (ctor b0 b1 b2)) (9 * (b0.length + b1.length + b2.length) + 16)
        (9 * (b0.length + b1.length + b2.length) + 16 + 131072)
        (fun c0 c1 => ∀ a, ShortAnsAt SigDdhW sigDdhAnsBudget (.inl (ctor b0 b1 b2)) a →
          R (primAnsToFVal (ctor b0 b1 b2) a) (cPre + (c0 + { steps := 3 })) (cPre + (c1 + { steps := 3 })))) :
    SameTree (OptRel (fun e c0 c1 => R (e 0) c0 c1))
      (evalFStmt oh0 p fuel (Pqxdh.Common.SigDdhLib.liftPrimOracleFn (Lib.Crypto.mkPrim3Fn tag)).body (mkCalleeEnv [v0, v1, v2]))
      (evalFStmt oh1 p fuel (Pqxdh.Common.SigDdhLib.liftPrimOracleFn (Lib.Crypto.mkPrim3Fn tag)).body (mkCalleeEnv [v0, v1, v2])) := by
  let s0 := seqList [.mkTuple 3 [1, 2], .mkTuple 3 [0, 3], .mkTag 3 tag 3,
    .bytesLen 4 0, .bytesLen 5 1, .natOp 4 .add 4 5,
    .bytesLen 5 2, .natOp 4 .add 4 5, .constNat 5 9, .natOp 4 .mul 5 4,
    .constNat 5 16, .natOp 4 .add 4 5, .constNat 6 131072, .natOp 5 .add 4 6]
  have hB : ∀ oh : OracleHandler (specAnsAt SigDdhW sigDdhAnsBudget), evalFStmt oh p fuel (Pqxdh.Common.SigDdhLib.liftPrimOracleFn (Lib.Crypto.mkPrim3Fn tag)).body (mkCalleeEnv [v0, v1, v2]) =
      evalFStmt oh p fuel (.seq (.seq s0 (.mkTag 8 0 3)) (.seq (.oracle 7 primSigDdhQuerySchema primSigDdhRespSchema 8 4 5)
        (.seq (.getPay 7 7) (.seq (.getPay 7 7) (.getField 0 7 1))))) (mkCalleeEnv [v0, v1, v2]) := fun oh => by
    simp only [Pqxdh.Common.SigDdhLib.liftPrimOracleFn, Lib.Crypto.mkPrim3Fn, Lib.Crypto.mkOracleWrap,
      liftPrimOracleStmt, liftPrimOracleStmt_pure 8 (s := s0) rfl, s0]
    exact evalFStmt_reassoc_oracle oh p fuel _ _ _ _ _ _
  rw [hB, hB]
  cases v0 with
  | bytes b0 =>
    cases v1 with
    | bytes b1 =>
      cases v2 with
      | bytes b2 =>
        refine evalFStmt_primSigDdh_wrap_sameTree rfl rfl (ePre := _) (cPre := _) rfl
          (by change FVal.tagged 0 (.tagged tag (.tuple [.bytes b0, .tuple [.bytes b1, .bytes b2]])) = _; rw [primSigDdhQueryToFVal, hTag b0 b1 b2]) rfl rfl
          (hBytes b0 b1 b2 _ rfl rfl rfl rfl) (fun a _ _ hSh hC _ _ hP => by cases hP; exact hC a hSh)
      | _ =>
        rw [evalFStmt_seq, evalFStmt_eq_evalPureStmt _ _ _ _ _ rfl,
          evalFStmt_seq, evalFStmt_eq_evalPureStmt _ _ _ _ _ rfl]; exact .pure trivial
    | _ =>
      rw [evalFStmt_seq, evalFStmt_eq_evalPureStmt _ _ _ _ _ rfl,
        evalFStmt_seq, evalFStmt_eq_evalPureStmt _ _ _ _ _ rfl]; exact .pure trivial
  | _ =>
    rw [evalFStmt_seq, evalFStmt_eq_evalPureStmt _ _ _ _ _ rfl,
      evalFStmt_seq, evalFStmt_eq_evalPureStmt _ _ _ _ _ rfl]; exact .pure trivial

theorem evalFStmt_sigSignOracle_sameTree
    {oh0 oh1 : OracleHandler (specAnsAt SigDdhW sigDdhAnsBudget)}
    {p : FProg} {fuel : Nat} (v0 : FVal) {R : FVal → FCost → FCost → Prop}
    (hBytes : ∀ (msg : Bytes) (cPre : FCost), v0 = .bytes msg → cPre.steps = 9 →
      SigDdhOracleOk oh0 oh1 (.inr (.inl (.sign msg))) (9 * msg.length + 3) (9 * msg.length + 3 + 131072)
        (fun c0 c1 => ∀ sig : Bytes, ShortAnsAt SigDdhW sigDdhAnsBudget (.inr (.inl (.sign msg))) sig →
          R (.bytes sig) (cPre + (c0 + { steps := 3 })) (cPre + (c1 + { steps := 3 })))) :
    SameTree (OptRel (fun e c0 c1 => R (e 0) c0 c1))
      (evalFStmt oh0 p fuel Pqxdh.Common.SigDdhLib.sigSignOracleFn.body (mkCalleeEnv [v0]))
      (evalFStmt oh1 p fuel Pqxdh.Common.SigDdhLib.sigSignOracleFn.body (mkCalleeEnv [v0])) := by
  unfold Pqxdh.Common.SigDdhLib.sigSignOracleFn
  cases v0 with
  | bytes msg =>
    refine evalFStmt_primSigDdh_wrap_sameTree rfl rfl (ePre := _) (cPre := { steps := 9, heap := 20 }) rfl rfl rfl rfl
      (hBytes msg { steps := 9, heap := 20 } rfl rfl) fun sig _ _ hSh hC _ _ hP => by
        cases hP
        rw [Function.update_self, show ({ steps := 1 } + ({ steps := 1 } + { steps := 1 }) : FCost) = { steps := 3 } from rfl]
        exact hC sig hSh
  | _ =>
    rw [evalFStmt_seq, evalFStmt_eq_evalPureStmt _ _ _ _ _ rfl,
      evalFStmt_seq, evalFStmt_eq_evalPureStmt _ _ _ _ _ rfl]; exact .pure trivial

theorem evalFStmt_guardDdhOracle_sameTree
    {oh0 oh1 : OracleHandler (specAnsAt SigDdhW sigDdhAnsBudget)}
    {p : FProg} {fuel : Nat} (v0 v1 v2 : FVal) {R : FVal → FCost → FCost → Prop}
    (hFalse : ∀ c : FCost, c.steps ≤ 11 → R (.bool false) c c)
    (hDdh : ∀ (x y z : Bytes) (cPre : FCost), v0 = .bytes x → v1 = .bytes y → v2 = .bytes z →
      x.length < 33 → y.length < 33 → z.length < 33 → cPre.steps = 29 →
      SigDdhOracleOk oh0 oh1 (.inr (.inr (x, y, z)))
        (9 * (x.length + y.length + z.length) + 5) (9 * (x.length + y.length + z.length) + 5 + 1)
        (fun c0 c1 => ∀ b : Bool, R (.bool b) (cPre + (c0 + { steps := 3 })) (cPre + (c1 + { steps := 3 })))) :
    SameTree (OptRel (fun e c0 c1 => R (e 0) c0 c1))
      (evalFStmt oh0 p fuel Pqxdh.Common.SigDdhLib.guardDdhOracleFn.body (mkCalleeEnv [v0, v1, v2]))
      (evalFStmt oh1 p fuel Pqxdh.Common.SigDdhLib.guardDdhOracleFn.body (mkCalleeEnv [v0, v1, v2])) := by
  have hLift : ∀ {d : FCost} {P : FEnv → FCost → FCost → Prop}
      {m1 m2 : OracleComp (unifSpec + specAnsAt SigDdhW sigDdhAnsBudget) (Option (FEnv × FCost))},
      SameTree (OptRel (fun e c0 c1 => P e (d + c0) (d + c1))) m1 m2 →
      SameTree (OptRel P) (fOptMap (fun p2 => (p2.1, d + p2.2)) m1) (fOptMap (fun p2 => (p2.1, d + p2.2)) m2) :=
    fun h => SameTree.fOptMap h fun _ _ _ hp => ⟨rfl, hp⟩
  have hGuardStep : ∀ (idx : FVar) (v : FVal) (e : FEnv) (sThen : FStmt) (cAcc : FCost),
      e idx = v → e 8 = .nat 33 → cAcc.steps ≤ 7 →
      (∀ b : Bytes, v = .bytes b → b.length < 33 →
        SameTree (OptRel (fun e' c0 c1 =>
            R (e' 0) (cAcc + ({ steps := 2, heap := 4 } + ({ steps := 1 } + c0)))
              (cAcc + ({ steps := 2, heap := 4 } + ({ steps := 1 } + c1)))))
          (evalFStmt oh0 p fuel sThen (Function.update (Function.update e 9 (.nat b.length)) 9 (.bool true)))
          (evalFStmt oh1 p fuel sThen (Function.update (Function.update e 9 (.nat b.length)) 9 (.bool true)))) →
      SameTree (OptRel (fun e' c0 c1 => R (e' 0) (cAcc + c0) (cAcc + c1)))
        (evalFStmt oh0 p fuel (.seq (.bytesLen 9 idx) (.seq (.natOp 9 .lt 9 8) (.ifTrue 9 sThen (.constBool 0 false)))) e)
        (evalFStmt oh1 p fuel (.seq (.bytesLen 9 idx) (.seq (.natOp 9 .lt 9 8) (.ifTrue 9 sThen (.constBool 0 false)))) e) := by
    intro idx v e sThen cAcc hIdx h8 hAcc hCont
    rw [← evalFStmt_seq_assoc, ← evalFStmt_seq_assoc]
    cases v with
    | bytes b =>
      have hPre : evalPureStmt (.seq (.bytesLen 9 idx) (.natOp 9 .lt 9 8)) e =
          some (Function.update (Function.update e 9 (.nat b.length)) 9 (.bool (decide (b.length < 33))), { steps := 2, heap := 4 }) := by
        simp only [evalPureStmt, evalPureAtom, hIdx, h8, Function.update_self,
          Function.update_of_ne (by decide : (8 : FVar) ≠ 9)]; rfl
      rw [evalFStmt_seq, evalFStmt_eq_evalPureStmt _ _ _ _ _ rfl, hPre,
          evalFStmt_seq, evalFStmt_eq_evalPureStmt _ _ _ _ _ rfl, hPre]
      refine hLift ?_
      by_cases hb : b.length < 33
      · simp only [hb, decide_true]
        rw [evalFStmt_ifTrue_true _ _ _ _ _ _ _ (Function.update_self _ _ _),
            evalFStmt_ifTrue_true _ _ _ _ _ _ _ (Function.update_self _ _ _)]
        exact hLift (hCont b rfl hb)
      · simp only [hb, decide_false]
        rw [evalFStmt_ifTrue_false _ _ _ _ _ _ _ (Function.update_self _ _ _),
            evalFStmt_ifTrue_false _ _ _ _ _ _ _ (Function.update_self _ _ _),
            evalFStmt_eq_evalPureStmt _ _ _ _ _ rfl, evalFStmt_eq_evalPureStmt _ _ _ _ _ rfl]
        exact .pure ⟨rfl, hFalse _ (Nat.le_trans (Nat.add_le_add_right hAcc 4) (by decide))⟩
    | _ =>
      have hNone : evalPureStmt (.seq (.bytesLen 9 idx) (.natOp 9 .lt 9 8)) e = none := by
        simp only [evalPureStmt, evalPureAtom, hIdx]
      rw [evalFStmt_seq, evalFStmt_eq_evalPureStmt _ _ _ _ _ rfl, hNone,
          evalFStmt_seq, evalFStmt_eq_evalPureStmt _ _ _ _ _ rfl, hNone]
      exact .pure trivial
  simp only [Pqxdh.Common.SigDdhLib.guardDdhOracleFn, seqList]
  rw [evalFStmt_seq, evalFStmt_eq_evalPureStmt _ _ _ _ _ rfl,
      evalFStmt_seq, evalFStmt_eq_evalPureStmt _ _ _ _ _ rfl]
  refine hLift (hGuardStep 0 v0 _ _ { steps := 1, heap := 2 } rfl rfl (by decide) fun x hVx hx => ?_)
  subst hVx
  refine (hGuardStep 1 v1 _ _ ({ steps := 1, heap := 2 } + ({ steps := 2, heap := 4 } + { steps := 1 }))
      rfl rfl (by decide) fun y hVy hy => ?_).mono (by intro a b h; simpa only [fcost_add_assoc] using h)
  subst hVy
  refine (hGuardStep 2 v2 _ _ (({ steps := 1, heap := 2 } + ({ steps := 2, heap := 4 } + { steps := 1 })) +
      ({ steps := 2, heap := 4 } + { steps := 1 })) rfl rfl (by decide) fun z hVz hz => ?_).mono
      (by intro a b h; simpa only [fcost_add_assoc] using h)
  subst hVz
  unfold Pqxdh.Common.SigDdhLib.ddhOracleFn
  let cG : FCost := (({ steps := 1, heap := 2 } + ({ steps := 2, heap := 4 } + { steps := 1 })) +
    ({ steps := 2, heap := 4 } + { steps := 1 })) + ({ steps := 2, heap := 4 } + { steps := 1 })
  have hPreDdh : ∃ ePre cPre,
      evalPureStmt Pqxdh.Common.SigDdhLib.ddhOraclePre
        (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update
          (Function.update (mkCalleeEnv [.bytes x, .bytes y, .bytes z]) 8 (.nat 33))
          9 (.nat x.length)) 9 (.bool true)) 9 (.nat y.length)) 9 (.bool true))
          9 (.nat z.length)) 9 (.bool true)) = some (ePre, cPre) ∧
      cPre.steps = 19 ∧ ePre 3 = primSigDdhQueryToFVal (.inr (.inr (x, y, z))) ∧
      ePre 4 = .nat (9 * (x.length + y.length + z.length) + 5) ∧
      ePre 5 = .nat (9 * (x.length + y.length + z.length) + 5 + 1) :=
    ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩
  rcases hPreDdh with ⟨ePre, cPre, hPre, hStPre, h3, h4, h5⟩
  refine (evalFStmt_primSigDdh_wrap_sameTree (R := fun e' c0 c1 => R (e' 0) (cG + c0) (cG + c1))
    rfl rfl hPre h3 h4 h5
    (hDdh x y z (cG + cPre) rfl rfl rfl hx hy hz (by show 10 + cPre.steps = 29; rw [hStPre]))
    (fun b _ _ _ hC _ _ hP => by
      cases hP
      rw [Function.update_self, show ({ steps := 1 } + ({ steps := 1 } + { steps := 1 }) : FCost) = { steps := 3 } from rfl]
      simpa only [cG, fcost_add_assoc] using hC b)).mono
    (by intro a b h; rcases a with _ | ⟨e0, c0⟩ <;> rcases b with _ | ⟨e1, c1⟩ <;> first | exact h | (rcases h with ⟨rfl, hR⟩; exact ⟨rfl, by simpa only [cG, fcost_add_assoc] using hR⟩))

theorem evalFStmt_primCryptoFn_sameTree
    {oh0 oh1 : OracleHandler (specAnsAt SigDdhW sigDdhAnsBudget)}
    {p : FProg} {fuel : Nat} {fid : Nat} {fn : FFunc} {argVals : List FVal}
    {R : FVal → FCost → FCost → Prop}
    (hPrim : Pqxdh.Common.SigDdhLib.PrimSigDdhInstalled Pqxdh.KeyInd.ShcrProg.cryptoBaseId p)
    (h5 : 5 ≤ fid) (h18 : fid ≤ 18)
    (hAt : p[fid]? = some fn) (hAr : argVals.length = fn.arity)
    (hQ : ∀ (q : PrimQuery), primQueryTag q = fid - 5 → argVals = Lib.Crypto.primQueryArgs q →
      ∀ (cPre : FCost), cPre.steps ≤ 19 →
      SigDdhOracleOk oh0 oh1 (.inl q) (Lib.Crypto.primQueryCap q) (Lib.Crypto.primAnsCap q)
        (fun c0 c1 => ∀ a, ShortAnsAt SigDdhW sigDdhAnsBudget (.inl q) a →
          R (primAnsToFVal q a) (cPre + (c0 + { steps := 3 })) (cPre + (c1 + { steps := 3 })))) :
    SameTree (OptRel (fun e c0 c1 => R (e 0) c0 c1))
      (evalFStmt oh0 p fuel fn.body (mkCalleeEnv argVals))
      (evalFStmt oh1 p fuel fn.body (mkCalleeEnv argVals)) := by
  have hL : ∀ k (hk : k < 14), fid - 5 = k →
      fn = (Pqxdh.Common.SigDdhLib.primSigDdhCryptoFns 5)[k]'(by
        simp [Pqxdh.Common.SigDdhLib.primSigDdhCryptoFns_size]; exact Nat.lt_trans hk (by decide)) := by
    intro k hk hEq
    have hLook := Pqxdh.Common.SigDdhLib.primSigDdhInstalled_lookup hPrim (i := k) (Nat.lt_trans hk (by decide))
    dsimp only [Pqxdh.KeyInd.ShcrProg.cryptoBaseId] at hLook
    rw [show 5 + k = fid by rw [← hEq]; exact Nat.add_sub_of_le h5, hAt] at hLook
    exact Option.some.inj hLook
  let Goal := SameTree (OptRel (fun e c0 c1 => R (e 0) c0 c1))
    (evalFStmt oh0 p fuel fn.body (mkCalleeEnv argVals))
    (evalFStmt oh1 p fuel fn.body (mkCalleeEnv argVals))
  have h1 : ∀ k (hk : k < 14) (_ : fid - 5 = k) (ctor : Bytes → PrimQuery),
      (Pqxdh.Common.SigDdhLib.primSigDdhCryptoFns 5)[k]'(by simp [Pqxdh.Common.SigDdhLib.primSigDdhCryptoFns_size]; exact Nat.lt_trans hk (by decide)) =
        Pqxdh.Common.SigDdhLib.liftPrimOracleFn (Lib.Crypto.mkPrim1Fn k) →
      (∀ a, primQueryToFVal (ctor a) = .tagged k (.bytes a)) → (∀ a, primQueryTag (ctor a) = k) →
      (∀ a, Lib.Crypto.primQueryArgs (ctor a) = [.bytes a]) →
      (∀ a, Lib.Crypto.primQueryCap (ctor a) = 9 * a.length + 16) →
      (∀ a, Lib.Crypto.primAnsCap (ctor a) = 9 * a.length + 16 + 131072) → Goal := by
    intro k hk hEq ctor hFnE hTag hQT hQA hQC hAC
    have hFn := (hL k hk hEq).trans hFnE; subst hFn
    rcases argVals with _ | ⟨v0, _ | _⟩ <;> cases hAr
    exact evalFStmt_liftPrim1_sameTree k ctor hTag v0 fun b0 cPre hV hSt => by
      subst hV; rw [← hAC b0, ← hQC b0]
      exact hQ (ctor b0) ((hQT b0).trans hEq.symm) (hQA b0).symm cPre (by rw [hSt]; decide)
  have h2 : ∀ k (hk : k < 14) (_ : fid - 5 = k) (ctor : Bytes → Bytes → PrimQuery),
      (Pqxdh.Common.SigDdhLib.primSigDdhCryptoFns 5)[k]'(by simp [Pqxdh.Common.SigDdhLib.primSigDdhCryptoFns_size]; exact Nat.lt_trans hk (by decide)) =
        Pqxdh.Common.SigDdhLib.liftPrimOracleFn (Lib.Crypto.mkPrim2Fn k false) →
      (∀ a b, primQueryToFVal (ctor a b) = .tagged k (.tuple [.bytes a, .bytes b])) → (∀ a b, primQueryTag (ctor a b) = k) →
      (∀ a b, Lib.Crypto.primQueryArgs (ctor a b) = [.bytes a, .bytes b]) →
      (∀ a b, Lib.Crypto.primQueryCap (ctor a b) = 9 * (a.length + b.length) + 16) →
      (∀ a b, Lib.Crypto.primAnsCap (ctor a b) = 9 * (a.length + b.length) + 16 + 131072) → Goal := by
    intro k hk hEq ctor hFnE hTag hQT hQA hQC hAC
    have hFn := (hL k hk hEq).trans hFnE; subst hFn
    rcases argVals with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩ <;> cases hAr
    exact evalFStmt_liftPrim2_sameTree k ctor hTag v0 v1 fun b0 b1 cPre hV0 hV1 hSt => by
      subst hV0; subst hV1; rw [← hAC b0 b1, ← hQC b0 b1]
      exact hQ (ctor b0 b1) ((hQT b0 b1).trans hEq.symm) (hQA b0 b1).symm cPre (by rw [hSt]; decide)
  have h3 : ∀ k (hk : k < 14) (_ : fid - 5 = k) (ctor : Bytes → Bytes → Bytes → PrimQuery),
      (Pqxdh.Common.SigDdhLib.primSigDdhCryptoFns 5)[k]'(by simp [Pqxdh.Common.SigDdhLib.primSigDdhCryptoFns_size]; exact Nat.lt_trans hk (by decide)) =
        Pqxdh.Common.SigDdhLib.liftPrimOracleFn (Lib.Crypto.mkPrim3Fn k) →
      (∀ a b c, primQueryToFVal (ctor a b c) = .tagged k (.tuple [.bytes a, .tuple [.bytes b, .bytes c]])) → (∀ a b c, primQueryTag (ctor a b c) = k) →
      (∀ a b c, Lib.Crypto.primQueryArgs (ctor a b c) = [.bytes a, .bytes b, .bytes c]) →
      (∀ a b c, Lib.Crypto.primQueryCap (ctor a b c) = 9 * (a.length + b.length + c.length) + 16) →
      (∀ a b c, Lib.Crypto.primAnsCap (ctor a b c) = 9 * (a.length + b.length + c.length) + 16 + 131072) → Goal := by
    intro k hk hEq ctor hFnE hTag hQT hQA hQC hAC
    have hFn := (hL k hk hEq).trans hFnE; subst hFn
    rcases argVals with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | _⟩⟩⟩ <;> cases hAr
    exact evalFStmt_liftPrim3_sameTree k ctor hTag v0 v1 v2 fun b0 b1 b2 cPre hV0 hV1 hV2 hSt => by
      subst hV0; subst hV1; subst hV2; rw [← hAC b0 b1 b2, ← hQC b0 b1 b2]
      exact hQ (ctor b0 b1 b2) ((hQT b0 b1 b2).trans hEq.symm) (hQA b0 b1 b2).symm cPre (Nat.le_of_eq hSt)
  match hF : fid - 5 with
  | 0 => exact h2 0 (by decide) hF .x25519 rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  | 1 => exact h1 1 (by decide) hF .x25519Base rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  | 2 => exact h1 2 (by decide) hF .isCanonical rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  | 3 => exact h1 3 (by decide) hF .pow8 rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  | 4 => exact h1 4 (by decide) hF .sigPkGen rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  | 5 => exact h3 5 (by decide) hF .sigSign rfl (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  | 6 => exact h3 6 (by decide) hF .sigVerify rfl (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  | 7 => exact h1 7 (by decide) hF .kemKeyGen rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  | 8 => exact h2 8 (by decide) hF .kemEncaps rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  | 9 => exact h2 9 (by decide) hF .kemDecaps rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  | 10 => exact h1 10 (by decide) hF .hkdfDerive96 rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  | 11 => exact h2 11 (by decide) hF .rootCreateChain rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  | 12 => exact h1 12 (by decide) hF .chainKdfSeed rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  | 13 => exact h1 13 (by decide) hF .chainKdfNext rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  | k + 14 =>
    have hLt : fid - 5 < 14 := Nat.sub_lt_left_of_lt_add h5 (Nat.lt_succ_of_le h18)
    rw [hF] at hLt; exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 14 k) hLt)

end

end Computational.Proofs.WordRAMVM.FunVM.StaticCost

