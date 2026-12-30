/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow -- proof-setup: allow-public-import
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import VCVio.OracleComp.EvalDist.Sum

/-!
# Evaluation Base, Sampling Coupling, and Runtime Invariant for SH-CR `FunVM`

Core pure-functional verification base for `shcrFProg`:
* Compositional `EvalOk` monadic triple, symbolic straight-line evaluators `evalPureBlock` and
  `evalPurePrefix`, `PrimCostBounded`, and `ShortAnsAt` byte-length helpers.
* `EvalDistEq` coupling between `FunVM.Syntax.sampleBytes` and `SignalPqxdh` uniform samplers
  (`$ᵗ Bool`, `sampleBytes32`, `sampleRandom64`, `sampleDRKey96`).
* Runtime `FVal` state mirror `ShcrVMState S`, encoder `shcrVMStateToFVal`, invariant
  `ShcrVMInv S mOn mOff maxB vs`, capacity bounds (`≤ S.N_dh`, `≤ S.N_sess_tot`), and `FVal.fitsW`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase

open scoped ENNReal
open OracleComp OracleSpec
open MainSecurity (BitCodec Fits ShortAnsAt)
open _root_.SignalPqxdh (Bytes DRKey HandshakeHdr KeyIndInitiatorEntry KeyIndQuery KeyIndRespEntry
  KeyIndResponse KeyIndState OpkEntry PreKeyBundleInput PrimBaseSpec PrimQuery Primitives
  PrincipalEntry QueryBudget SessionId Setup SpkBundleEntry primBaseImpl primSpec sampleBytes32
  sampleDRKey96 sampleRandom64 word256ToBytes)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32 primAnsBudget)
open _root_.SignalPqxdh.Security.RoKem (KeyIndShCrState RecvKemRecord)
open Computational.Proofs.WordRAMVM.FunVM.Syntax (FCost FEnv FFunc FProg FStmt FVal FVar
  OracleHandler evalFStmt evalPureAtom fOptBind fOptMap mkCalleeEnv sampleBytes sampleBytes_length)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Avl (AvlTree)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto (PrimWrapSpec drKeyToFVal primAnsCap
  primAnsToFVal primOracleDefaultCost primQueryCap qCostAt sampleBytes_add sampleDRKey96VM)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg (handshakeHdrToFVal
  preKeyBundleToFVal sessionIdToFVal)

/-! ## 1. `EvalOk` Compositional Semantics & Pure Prefix Evaluator -/

theorem bind_congr_support {ι : Type} {spec : OracleSpec.{0, 0} ι} {α β : Type}
    {m : OracleComp spec α} {f g : α → OracleComp spec β}
    (h : ∀ x ∈ support m, f x = g x) : (m >>= f) = (m >>= g) := by
  induction m using OracleComp.induction with
  | pure a => simp only [pure_bind]; exact h a (by simp)
  | query_bind q k ih =>
      simp only [bind_assoc]; congr 1; funext u
      exact ih u fun x hx => h x (by simp only [mem_support_bind_iff]; exact ⟨u, by simp, hx⟩)

theorem map_congr_support {ι : Type} {spec : OracleSpec.{0, 0} ι} {α β : Type}
    {m : OracleComp spec α} {f g : α → β}
    (h : ∀ x ∈ support m, f x = g x) : (f <$> m) = (g <$> m) := by
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  exact bind_congr_support fun x hx => congrArg pure (h x hx)

private theorem fOptMap_pure_some {ι : Type} {W : OracleSpec ι} {α β : Type}
    (f : α → β) (a : α) :
    fOptMap (W := W) f (pure (some a)) = pure (some (f a)) := by
  simp only [fOptMap, pure_bind]

private theorem fOptMap_map_some {ι : Type} {W : OracleSpec ι} {γ α β : Type}
    (f : α → β) (g : γ → α) (m : OracleComp (unifSpec + W) γ) :
    fOptMap f ((fun t => some (g t)) <$> m) = (fun t => some (f (g t))) <$> m := by
  simp only [fOptMap, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]

private theorem fOptBind_map_some {ι : Type} {W : OracleSpec ι} {γ α β : Type}
    (g : γ → α) (m : OracleComp (unifSpec + W) γ) (k : α → OracleComp (unifSpec + W) (Option β)) :
    fOptBind ((fun t => some (g t)) <$> m) k = m >>= fun t => k (g t) := by
  simp only [fOptBind, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]

/-- Compositional `evalFStmt` specification: `s` evaluates with exact oracle trace matching `comp`
and every reachable `(a, env', c)` satisfies `post a env' c`. -/
@[expose] def EvalOk {ι : Type} {W : OracleSpec ι} (oracleSem : OracleHandler W) (p : FProg)
    (fuel : Nat) (s : FStmt) (env : FEnv) {α : Type}
    (comp : OracleComp (unifSpec + W) α) (post : α → FEnv → FCost → Prop) : Prop :=
  ∃ m : OracleComp (unifSpec + W) (α × FEnv × FCost),
    (Prod.fst <$> m) = comp ∧
    (∀ t ∈ support m, post t.1 t.2.1 t.2.2) ∧
    evalFStmt oracleSem p fuel s env = (fun t => some (t.2.1, t.2.2)) <$> m

/-- Pure evaluator for straight-line blocks (`.skip`, `.seq`, `.ifTrue`, and pure atoms). -/
@[expose] def evalPureBlock : FStmt → FEnv → Option (FEnv × FCost)
  | .skip, env => some (env, {})
  | .seq s1 s2, env =>
      match evalPureBlock s1 env with
      | some (env1, c1) =>
          match evalPureBlock s2 env1 with
          | some (env2, c2) => some (env2, c1 + c2)
          | none => none
      | none => none
  | .ifTrue cond sT sE, env =>
      match env cond with
      | .bool true =>
          match evalPureBlock sT env with
          | some (env', c) => some (env', { steps := 1 } + c)
          | none => none
      | .bool false =>
          match evalPureBlock sE env with
          | some (env', c) => some (env', { steps := 1 } + c)
          | none => none
      | _ => none
  | s, env => evalPureAtom s env

/-- Peels `n` right-nested pure `.seq` statements with exact accumulated `FCost`. -/
@[expose] def evalPurePrefix : Nat → FStmt → FEnv → FCost → Option (FStmt × FEnv × FCost)
  | 0, s, env, c => some (s, env, c)
  | n + 1, .seq s1 s2, env, c =>
      match evalPureBlock s1 env with
      | some (env1, c1) => evalPurePrefix n s2 env1 (c + c1)
      | none => none
  | _ + 1, _, _, _ => none

theorem evalFStmt_of_evalPureAtom {ι : Type} {W : OracleSpec ι}
    {oracleSem : OracleHandler W} {p : FProg} (fuel : Nat)
    {s : FStmt} {env env' : FEnv} {c : FCost}
    (h : evalPureAtom s env = some (env', c)) :
    evalFStmt oracleSem p fuel s env = pure (some (env', c)) := by
  cases s with
  | skip | seq _ _ | ifTrue _ _ _ | whileTrue _ _ | call _ _ _ | randBytes _ _ | oracle _ _ _ _ _ _ =>
      simp [evalPureAtom] at h
  | _ => cases fuel <;> simp [evalFStmt, FunVM.Syntax.evalFStmtStep, h]

theorem evalFStmt_of_evalPureBlock {ι : Type} {W : OracleSpec ι}
    {oracleSem : OracleHandler W} {p : FProg} (fuel : Nat)
    {s : FStmt} {env env' : FEnv} {c : FCost}
    (h : evalPureBlock s env = some (env', c)) :
    evalFStmt oracleSem p fuel s env = pure (some (env', c)) := by
  induction s generalizing env env' c with
  | skip =>
      simp only [evalPureBlock, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; exact FunVM.Syntax.evalFStmt_skip (oracleSem := oracleSem) (p := p) fuel env
  | seq s1 s2 ih1 ih2 =>
      simp only [evalPureBlock] at h
      cases h1 : evalPureBlock s1 env with
      | none => simp [h1] at h
      | some p1 =>
          rcases p1 with ⟨env1, c1⟩; simp only [h1] at h
          cases h2 : evalPureBlock s2 env1 with
          | none => simp [h2] at h
          | some p2 =>
              rcases p2 with ⟨env2, c2⟩
              simp only [h2, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              rw [FunVM.Syntax.evalFStmt_seq, ih1 h1, fOptBind, pure_bind]
              dsimp only; rw [ih2 h2, fOptMap_pure_some]
  | ifTrue cond sT sE ihT ihE =>
      simp only [evalPureBlock] at h
      cases hc : env cond with
      | bool b =>
          cases b
          · simp only [hc] at h
            cases hE : evalPureBlock sE env with
            | none => simp [hE] at h
            | some pE =>
                rcases pE with ⟨eE, cE⟩
                simp only [hE, Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                rw [FunVM.Syntax.evalFStmt_ifTrue_false (oracleSem := oracleSem) (p := p) fuel cond sT sE env hc,
                  ihE hE, fOptMap_pure_some]
          · simp only [hc] at h
            cases hT : evalPureBlock sT env with
            | none => simp [hT] at h
            | some pT =>
                rcases pT with ⟨eT, cT⟩
                simp only [hT, Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                rw [FunVM.Syntax.evalFStmt_ifTrue_true (oracleSem := oracleSem) (p := p) fuel cond sT sE env hc,
                  ihT hT, fOptMap_pure_some]
      | _ => simp [hc] at h
  | whileTrue _ _ _ | call _ _ _ | randBytes _ _ | oracle _ _ _ _ _ _ =>
      simp [evalPureBlock, evalPureAtom] at h
  | _ => exact evalFStmt_of_evalPureAtom fuel h

theorem EvalOk.conseq {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W} {p : FProg}
    {fuel : Nat} {s : FStmt} {env : FEnv} {α : Type}
    {comp comp' : OracleComp (unifSpec + W) α} {post post' : α → FEnv → FCost → Prop}
    (h : EvalOk oracleSem p fuel s env comp post) (hc : comp = comp')
    (hp : ∀ a e c, post a e c → post' a e c) :
    EvalOk oracleSem p fuel s env comp' post' := by
  rcases h with ⟨m, hm1, hm2, hm3⟩
  exact ⟨m, hm1.trans hc, fun t ht => hp _ _ _ (hm2 t ht), hm3⟩

theorem EvalOk.map_comp {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W} {p : FProg}
    {fuel : Nat} {s : FStmt} {env : FEnv} {α β : Type}
    {comp : OracleComp (unifSpec + W) α} {post : α → FEnv → FCost → Prop}
    (f : α → β) {post' : β → FEnv → FCost → Prop}
    (h : EvalOk oracleSem p fuel s env comp post)
    (hp : ∀ a e c, post a e c → post' (f a) e c) :
    EvalOk oracleSem p fuel s env (f <$> comp) post' := by
  rcases h with ⟨m, hm1, hm2, hm3⟩
  refine ⟨(fun t => (f t.1, t.2)) <$> m, by simp [Functor.map_map, ← hm1], ?_, ?_⟩
  · intro t ht
    rcases OracleComp.mem_support_map_peel _ m ht with ⟨t0, ht0, rfl⟩
    exact hp _ _ _ (hm2 t0 ht0)
  · simp [hm3, Functor.map_map]

theorem EvalOk.of_evalFStmt_pure {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    {p : FProg} {fuel : Nat} {s : FStmt} {env env' : FEnv} {c : FCost} {α : Type} {a : α}
    {post : α → FEnv → FCost → Prop}
    (he : evalFStmt oracleSem p fuel s env = pure (some (env', c)))
    (hp : post a env' c) :
    EvalOk oracleSem p fuel s env (pure a) post :=
  ⟨pure (a, env', c), by simp, by intro t ht; simp at ht; subst ht; exact hp, by simp [he]⟩

theorem EvalOk.of_evalPureBlock {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    {p : FProg} {fuel : Nat} {s : FStmt} {env env' : FEnv} {c : FCost} {α : Type} {a : α}
    {post : α → FEnv → FCost → Prop}
    (h : evalPureBlock s env = some (env', c)) (hp : post a env' c) :
    EvalOk oracleSem p fuel s env (pure a) post :=
  EvalOk.of_evalFStmt_pure (evalFStmt_of_evalPureBlock fuel h) hp

theorem EvalOk.seq {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W} {p : FProg}
    {fuel : Nat} {s1 s2 : FStmt} {env : FEnv} {α β : Type}
    {comp1 : OracleComp (unifSpec + W) α} {post1 : α → FEnv → FCost → Prop}
    {comp2 : α → OracleComp (unifSpec + W) β} {post2 : α → FEnv → FCost → β → FEnv → FCost → Prop}
    (h1 : EvalOk oracleSem p fuel s1 env comp1 post1)
    (h2 : ∀ a e1 c1, post1 a e1 c1 → EvalOk oracleSem p fuel s2 e1 (comp2 a) (post2 a e1 c1)) :
    EvalOk oracleSem p fuel (.seq s1 s2) env (comp1 >>= comp2)
      (fun b e2 c => ∃ a e1 c1 c2, post1 a e1 c1 ∧ post2 a e1 c1 b e2 c2 ∧ c = c1 + c2) := by
  classical
  rcases h1 with ⟨m1, hm1, hp1, he1⟩
  let next : α × FEnv × FCost → OracleComp (unifSpec + W) (β × FEnv × FCost) := fun t =>
    if ht : post1 t.1 t.2.1 t.2.2 then
      (fun u => (u.1, u.2.1, t.2.2 + u.2.2)) <$> Classical.choose (h2 t.1 t.2.1 t.2.2 ht)
    else
      comp2 t.1 >>= fun b => pure (b, t.2.1, t.2.2)
  refine ⟨m1 >>= next, ?_, ?_, ?_⟩
  · rw [← hm1, map_bind, map_eq_bind_pure_comp, bind_assoc]
    apply bind_congr_support; intro t ht
    have hpt := hp1 t ht
    have hSpec := Classical.choose_spec (h2 t.1 t.2.1 t.2.2 hpt)
    simp only [next, hpt, ↓reduceDIte, Functor.map_map]; exact hSpec.1
  · intro u hu
    simp only [mem_support_bind_iff] at hu
    rcases hu with ⟨t, ht, hu⟩
    have hpt := hp1 t ht
    have hSpec := Classical.choose_spec (h2 t.1 t.2.1 t.2.2 hpt)
    simp only [next, hpt, ↓reduceDIte] at hu
    rcases OracleComp.mem_support_map_peel _ _ hu with ⟨u0, hu0, rfl⟩
    exact ⟨t.1, t.2.1, t.2.2, u0.2.2, hpt, hSpec.2.1 u0 hu0, rfl⟩
  · rw [FunVM.Syntax.evalFStmt_seq, he1, fOptBind_map_some, map_bind]
    apply bind_congr_support; intro t ht
    have hpt := hp1 t ht
    have hSpec := Classical.choose_spec (h2 t.1 t.2.1 t.2.2 hpt)
    simp only [next, hpt, ↓reduceDIte]
    conv_lhs => rw [hSpec.2.2]
    rw [fOptMap_map_some, Functor.map_map]

theorem EvalOk.seq_pureBlock {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    {p : FProg} {fuel : Nat} {s1 s2 : FStmt} {env env1 : FEnv} {c1 : FCost} {α : Type}
    {comp : OracleComp (unifSpec + W) α} {post : α → FEnv → FCost → Prop}
    (h1 : evalPureBlock s1 env = some (env1, c1))
    (h2 : EvalOk oracleSem p fuel s2 env1 comp (fun a e c2 => post a e (c1 + c2))) :
    EvalOk oracleSem p fuel (.seq s1 s2) env comp post := by
  have hs := EvalOk.seq (comp2 := fun _ => comp) (post2 := fun _ _ _ a e c2 => post a e (c1 + c2))
    (EvalOk.of_evalPureBlock h1 (a := ()) (post := fun _ e c => e = env1 ∧ c = c1) ⟨rfl, rfl⟩)
    (fun _ _ _ ⟨he, _⟩ => by subst he; exact h2)
  exact hs.conseq (by simp) fun a e c ⟨_, _, _, c2, ⟨_, hc1⟩, hp2, hc⟩ => by subst hc1; subst hc; exact hp2

theorem EvalOk.peel_prefix_aux {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    {p : FProg} {fuel : Nat} {α : Type} {comp : OracleComp (unifSpec + W) α} :
    ∀ (n : Nat) {s sRest : FStmt} {env env' : FEnv} {c0 cPre : FCost}
      {post : α → FEnv → FCost → Prop},
      evalPurePrefix n s env c0 = some (sRest, env', cPre) →
      EvalOk oracleSem p fuel sRest env' comp (fun a e c2 => post a e (cPre + c2)) →
      EvalOk oracleSem p fuel s env comp (fun a e c => post a e (c0 + c))
  | 0, s, sRest, env, env', c0, cPre, post, hPre, hRest => by
      simp only [evalPurePrefix, Option.some.injEq, Prod.mk.injEq] at hPre
      rcases hPre with ⟨rfl, rfl, rfl⟩; exact hRest
  | n + 1, s, sRest, env, env', c0, cPre, post, hPre, hRest => by
      cases s with
      | seq s1 s2 =>
          simp only [evalPurePrefix] at hPre
          cases h1 : evalPureBlock s1 env with
          | none => simp [h1] at hPre
          | some p1 =>
              rcases p1 with ⟨env1, c1⟩; simp only [h1] at hPre
              have h2 := EvalOk.peel_prefix_aux n hPre hRest
              exact EvalOk.seq_pureBlock h1 (h2.conseq rfl fun a e c2 hp => by rwa [← FCost.add_assoc])
      | _ => simp [evalPurePrefix] at hPre

theorem EvalOk.peel_prefix {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    {p : FProg} {fuel n : Nat} {s sRest : FStmt} {env env' : FEnv} {cPre : FCost}
    {α : Type} {comp : OracleComp (unifSpec + W) α} {post : α → FEnv → FCost → Prop}
    (hPre : evalPurePrefix n s env {} = some (sRest, env', cPre))
    (hRest : EvalOk oracleSem p fuel sRest env' comp (fun a e c2 => post a e (cPre + c2))) :
    EvalOk oracleSem p fuel s env comp post :=
  (EvalOk.peel_prefix_aux n hPre hRest).conseq rfl fun _ _ _ hp => by rwa [FCost.add_zero_left] at hp

theorem EvalOk.ifTrue_true {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    {p : FProg} {fuel : Nat} {cond : FVar} {sT sE : FStmt} {env : FEnv}
    {α : Type} {comp : OracleComp (unifSpec + W) α} {post : α → FEnv → FCost → Prop}
    (hc : env cond = .bool true)
    (hT : EvalOk oracleSem p fuel sT env comp (fun a e c => post a e ({ steps := 1 } + c))) :
    EvalOk oracleSem p fuel (.ifTrue cond sT sE) env comp post := by
  rcases hT with ⟨m, hm1, hm2, hm3⟩
  refine ⟨(fun t => (t.1, t.2.1, { steps := 1 } + t.2.2)) <$> m, by simp [Functor.map_map, hm1], ?_, ?_⟩
  · intro t ht; rcases OracleComp.mem_support_map_peel _ m ht with ⟨t0, ht0, rfl⟩; exact hm2 t0 ht0
  · rw [FunVM.Syntax.evalFStmt_ifTrue_true (oracleSem := oracleSem) (p := p) fuel cond sT sE env hc,
      hm3, fOptMap_map_some, Functor.map_map]

theorem EvalOk.ifTrue_false {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    {p : FProg} {fuel : Nat} {cond : FVar} {sT sE : FStmt} {env : FEnv}
    {α : Type} {comp : OracleComp (unifSpec + W) α} {post : α → FEnv → FCost → Prop}
    (hc : env cond = .bool false)
    (hE : EvalOk oracleSem p fuel sE env comp (fun a e c => post a e ({ steps := 1 } + c))) :
    EvalOk oracleSem p fuel (.ifTrue cond sT sE) env comp post := by
  rcases hE with ⟨m, hm1, hm2, hm3⟩
  refine ⟨(fun t => (t.1, t.2.1, { steps := 1 } + t.2.2)) <$> m, by simp [Functor.map_map, hm1], ?_, ?_⟩
  · intro t ht; rcases OracleComp.mem_support_map_peel _ m ht with ⟨t0, ht0, rfl⟩; exact hm2 t0 ht0
  · rw [FunVM.Syntax.evalFStmt_ifTrue_false (oracleSem := oracleSem) (p := p) fuel cond sT sE env hc,
      hm3, fOptMap_map_some, Functor.map_map]

theorem EvalOk.call {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    {p : FProg} {fuel : Nat} {dst fnId : Nat} {args : List FVar} {env : FEnv} {fn : FFunc}
    {α : Type} {comp : OracleComp (unifSpec + W) α} {post : α → FEnv → FCost → Prop}
    (hfn : p[fnId]? = some fn) (harity : args.length = fn.arity)
    (hBody : EvalOk oracleSem p fuel fn.body (mkCalleeEnv (args.map env)) comp
      (fun a e0 c0 => post a (Function.update env dst (e0 0)) ({ steps := args.length + 2 } + c0))) :
    EvalOk oracleSem p (fuel + 1) (.call dst fnId args) env comp post := by
  rcases hBody with ⟨m, hm1, hm2, hm3⟩
  refine ⟨(fun t => (t.1, Function.update env dst (t.2.1 0), { steps := args.length + 2 } + t.2.2)) <$> m,
    by simp [Functor.map_map, hm1], ?_, ?_⟩
  · intro t ht; rcases OracleComp.mem_support_map_peel _ m ht with ⟨t0, ht0, rfl⟩; exact hm2 t0 ht0
  · rw [FunVM.Syntax.evalFStmt_call (oracleSem := oracleSem) (p := p) fuel dst fnId args env hfn harity,
      hm3, fOptMap_map_some, Functor.map_map]

theorem EvalOk.randBytes {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    {p : FProg} {fuel : Nat} {dst nBytes : Nat} {env : FEnv}
    {post : Bytes → FEnv → FCost → Prop}
    (hp : ∀ bs : Bytes, bs.length = nBytes →
      post bs (Function.update env dst (.bytes bs))
        { steps := nBytes + 1, heap := 2 + nBytes }) :
    EvalOk oracleSem p fuel (.randBytes dst nBytes) env (sampleBytes nBytes) post := by
  refine ⟨(fun bs => (bs, Function.update env dst (.bytes bs),
      { steps := nBytes + 1, heap := 2 + nBytes })) <$> sampleBytes nBytes,
    by simp [Functor.map_map], ?_, ?_⟩
  · intro t ht; rcases OracleComp.mem_support_map_peel _ _ ht with ⟨bs, hbs, rfl⟩
    exact hp bs (sampleBytes_length nBytes hbs)
  · cases fuel <;> simp [evalFStmt, FunVM.Syntax.evalFStmtStep, map_eq_bind_pure_comp]

theorem EvalOk.whileTrue_false {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    {p : FProg} {fuel : Nat} {cond : FVar} {body : FStmt} {env : FEnv}
    {α : Type} {a : α} {post : α → FEnv → FCost → Prop}
    (hc : env cond = .bool false) (hp : post a env { steps := 1 }) :
    EvalOk oracleSem p fuel (.whileTrue cond body) env (pure a) post :=
  EvalOk.of_evalFStmt_pure (FunVM.Syntax.evalFStmt_whileTrue_false (oracleSem := oracleSem) (p := p) fuel cond body env hc) hp

theorem EvalOk.whileTrue_step {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    {p : FProg} {fuel : Nat} {cond : FVar} {body : FStmt} {env : FEnv}
    {α β : Type} {comp1 : OracleComp (unifSpec + W) α} {post1 : α → FEnv → FCost → Prop}
    {comp2 : α → OracleComp (unifSpec + W) β} {post2 : α → FEnv → FCost → β → FEnv → FCost → Prop}
    (hc : env cond = .bool true)
    (h1 : EvalOk oracleSem p fuel body env comp1 post1)
    (h2 : ∀ a e1 c1, post1 a e1 c1 →
      EvalOk oracleSem p fuel (.whileTrue cond body) e1 (comp2 a) (post2 a e1 c1)) :
    EvalOk oracleSem p (fuel + 1) (.whileTrue cond body) env (comp1 >>= comp2)
      (fun b e2 c => ∃ a e1 c1 c2, post1 a e1 c1 ∧ post2 a e1 c1 b e2 c2 ∧
        c = { steps := 1 } + c1 + c2) := by
  classical
  rcases h1 with ⟨m1, hm1, hp1, he1⟩
  let next : α × FEnv × FCost → OracleComp (unifSpec + W) (β × FEnv × FCost) := fun t =>
    if ht : post1 t.1 t.2.1 t.2.2 then
      (fun u => (u.1, u.2.1, { steps := 1 } + t.2.2 + u.2.2)) <$> Classical.choose (h2 t.1 t.2.1 t.2.2 ht)
    else
      comp2 t.1 >>= fun b => pure (b, t.2.1, t.2.2)
  refine ⟨m1 >>= next, ?_, ?_, ?_⟩
  · rw [← hm1, map_bind, map_eq_bind_pure_comp, bind_assoc]
    apply bind_congr_support; intro t ht
    have hpt := hp1 t ht
    have hSpec := Classical.choose_spec (h2 t.1 t.2.1 t.2.2 hpt)
    simp only [next, hpt, ↓reduceDIte, Functor.map_map]; exact hSpec.1
  · intro u hu; simp only [mem_support_bind_iff] at hu
    rcases hu with ⟨t, ht, hu⟩
    have hpt := hp1 t ht
    have hSpec := Classical.choose_spec (h2 t.1 t.2.1 t.2.2 hpt)
    simp only [next, hpt, ↓reduceDIte] at hu
    rcases OracleComp.mem_support_map_peel _ _ hu with ⟨u0, hu0, rfl⟩
    exact ⟨t.1, t.2.1, t.2.2, u0.2.2, hpt, hSpec.2.1 u0 hu0, rfl⟩
  · rw [FunVM.Syntax.evalFStmt_whileTrue_true (oracleSem := oracleSem) (p := p) fuel cond body env hc,
      he1, fOptBind_map_some, map_bind]
    apply bind_congr_support; intro t ht
    have hpt := hp1 t ht
    have hSpec := Classical.choose_spec (h2 t.1 t.2.1 t.2.2 hpt)
    simp only [next, hpt, ↓reduceDIte]
    conv_lhs => rw [hSpec.2.2]
    rw [fOptMap_map_some, Functor.map_map]

theorem EvalOk.of_primWrapSpec {ι : Type} {W : OracleSpec ι}
    {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
    {oracleSem : OracleHandler W}
    {qCost : (q : PrimQuery) → primSpec.Range q → Nat → Nat → FCost}
    {p : FProg} {fuel : Nat} {fn : FFunc} {args : List FVal} {q : PrimQuery} {over : FCost}
    {post : primSpec.Range q → FEnv → FCost → Prop}
    (hSpec : PrimWrapSpec emitPrim oracleSem qCost p fuel fn args q over)
    (hp : ∀ a e, a ∈ support (emitPrim q) → e 0 = primAnsToFVal q a →
      post a e (over + qCostAt qCost q a)) :
    EvalOk oracleSem p fuel fn.body (mkCalleeEnv args) (emitPrim q) post := by
  rcases hSpec with ⟨envK, hRet, hEval⟩
  refine ⟨(fun a => (a, envK a, over + qCostAt qCost q a)) <$> emitPrim q,
    by simp [Functor.map_map], ?_, ?_⟩
  · intro t ht; rcases OracleComp.mem_support_map_peel _ _ ht with ⟨a, ha, rfl⟩
    exact hp a (envK a) ha (hRet a)
  · simp [hEval, map_eq_bind_pure_comp]

theorem EvalOk.map_ret0 {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    {p : FProg} {fuel : Nat} {s : FStmt} {env : FEnv} {α : Type}
    {comp : OracleComp (unifSpec + W) α} {post : α → FEnv → FCost → Prop}
    {retOf : α → FVal}
    (h : EvalOk oracleSem p fuel s env comp post)
    (hRet : ∀ a e c, post a e c → e 0 = retOf a) :
    (Option.map (fun r => r.1 0) <$> evalFStmt oracleSem p fuel s env) =
      (fun a => some (retOf a)) <$> comp := by
  rcases h with ⟨m, hm1, hm2, hm3⟩
  rw [hm3, Functor.map_map, ← hm1, Functor.map_map]
  exact map_congr_support fun t ht => congrArg some (hRet t.1 t.2.1 t.2.2 (hm2 t ht))

theorem EvalOk.support_post {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    {p : FProg} {fuel : Nat} {s : FStmt} {env : FEnv} {α : Type}
    {comp : OracleComp (unifSpec + W) α} {post : α → FEnv → FCost → Prop}
    (h : EvalOk oracleSem p fuel s env comp post) :
    ∀ r ∈ support (evalFStmt oracleSem p fuel s env),
      ∃ a e c, r = some (e, c) ∧ a ∈ support comp ∧ post a e c := by
  rcases h with ⟨m, hm1, hm2, hm3⟩
  intro r hr; rw [hm3] at hr
  rcases OracleComp.mem_support_map_peel _ m hr with ⟨t, ht, rfl⟩
  refine ⟨t.1, t.2.1, t.2.2, rfl, ?_, hm2 t ht⟩
  rw [← hm1]; rw [map_eq_bind_pure_comp, mem_support_bind_iff]; exact ⟨t, ht, by simp⟩

theorem EvalOk.none_not_mem_support {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    {p : FProg} {fuel : Nat} {s : FStmt} {env : FEnv} {α : Type}
    {comp : OracleComp (unifSpec + W) α} {post : α → FEnv → FCost → Prop}
    (h : EvalOk oracleSem p fuel s env comp post) :
    none ∉ support (evalFStmt oracleSem p fuel s env) := by
  intro hmem
  rcases h.support_post none hmem with ⟨_, _, _, hEq, _, _⟩
  cases hEq

/-- Linear per-query `FCost` bound on an oracle cost function `qCost`. -/
@[expose] def PrimCostBounded
    (qCost : (q : PrimQuery) → primSpec.Range q → Nat → Nat → FCost)
    (cS cB cH : Nat) : Prop :=
  ∀ q a qCap aCap,
    (qCost q a qCap aCap).steps ≤ cS * (qCap + aCap + 1) ∧
    (qCost q a qCap aCap).bulk  ≤ cB * (qCap + aCap + 1) ∧
    (qCost q a qCap aCap).q     ≤ 1 ∧
    (qCost q a qCap aCap).heap  ≤ cH * (qCap + aCap + 1)

theorem primCostBounded_default :
    PrimCostBounded (fun _ _ qCap aCap => primOracleDefaultCost qCap aCap) 1 1 1 := by
  intro _ _ qCap aCap
  simp only [primOracleDefaultCost, Nat.one_mul]
  exact ⟨Nat.succ_le_succ (Nat.zero_le _), Nat.le_succ _, Nat.le_refl _, Nat.le_succ _⟩

/-- Uniform `qCap + aCap + 1` upper bound for fixed-size `PrimQuery`s whose inputs have length `≤ B`. -/
@[expose] def primCapBound (B : Nat) : Nat := 55 * B + 131105

private theorem primCap_linear_le {x B : Nat} (hx : x ≤ 3 * B) :
    (9 * x + 16) + (9 * x + 16 + 131072) + 1 ≤ primCapBound B := by
  have h1 : (9 * x + 16) + (9 * x + 16 + 131072) + 1 = 18 * x + 131105 := by
    simp only [Nat.add_assoc]
    rw [Nat.add_left_comm 16 (9 * x), ← Nat.add_assoc (9 * x), ← Nat.add_mul]
  rw [h1, primCapBound]
  refine Nat.add_le_add_right (Nat.le_trans (Nat.mul_le_mul_left 18 hx) ?_) 131105
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right B (Nat.le_of_ble_eq_true (rfl))

theorem primCap_le_of_inputs1 {q : PrimQuery} {a : Bytes} {B : Nat}
    (hQ : primQueryCap q = 9 * a.length + 16)
    (hA : primAnsCap q = 9 * a.length + 16 + 131072) (ha : a.length ≤ B) :
    primQueryCap q + primAnsCap q + 1 ≤ primCapBound B := by
  rw [hQ, hA]
  exact primCap_linear_le (Nat.le_trans ha (Nat.le_mul_of_pos_left B (Nat.succ_pos 2)))

theorem primCap_le_of_inputs2 {q : PrimQuery} {a b : Bytes} {B : Nat}
    (hQ : primQueryCap q = 9 * (a.length + b.length) + 16)
    (hA : primAnsCap q = 9 * (a.length + b.length) + 16 + 131072)
    (ha : a.length ≤ B) (hb : b.length ≤ B) :
    primQueryCap q + primAnsCap q + 1 ≤ primCapBound B := by
  rw [hQ, hA]
  refine primCap_linear_le (Nat.le_trans (Nat.add_le_add ha hb) ?_)
  rw [← Nat.two_mul]
  exact Nat.mul_le_mul_right B (Nat.le_of_ble_eq_true (rfl))

theorem primCap_le_of_inputs3 {q : PrimQuery} {a b c : Bytes} {B : Nat}
    (hQ : primQueryCap q = 9 * (a.length + b.length + c.length) + 16)
    (hA : primAnsCap q = 9 * (a.length + b.length + c.length) + 16 + 131072)
    (ha : a.length ≤ B) (hb : b.length ≤ B) (hc : c.length ≤ B) :
    primQueryCap q + primAnsCap q + 1 ≤ primCapBound B := by
  rw [hQ, hA]
  refine primCap_linear_le (Nat.le_trans (Nat.add_le_add (Nat.add_le_add ha hb) hc) ?_)
  rw [show B + B + B = 3 * B by rw [Nat.succ_mul, Nat.two_mul]]

theorem bytesLen_le_encode_length (bs : Bytes) : 9 * bs.length + 1 ≤ (BitCodec.encode bs).length := by
  induction bs with
  | nil => decide
  | cons b tl ih =>
      have hStep : (BitCodec.encode (b :: tl)).length = 9 + (BitCodec.encode tl).length := by
        change (true :: (BitCodec.encode b ++ BitCodec.encode tl)).length = _
        have hB : (BitCodec.encode b).length = 8 := by
          change (List.ofFn fun i : Fin 8 => b.toBitVec.getLsbD i.val).length = 8; simp
        rw [List.length_cons, List.length_append, hB, Nat.add_comm _ 1, ← Nat.add_assoc]
      rw [hStep, List.length_cons, Nat.mul_succ, Nat.add_comm (9 * tl.length) 9, Nat.add_assoc]
      exact Nat.add_le_add_left ih 9

theorem shortAns_bytes_len {a : Bytes} (h : (BitCodec.encode a).length ≤ 2 ^ 17) : a.length ≤ 2 ^ 14 := by
  have h1 : 9 * a.length < 9 * (2 ^ 14 + 1) :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_succ _) (Nat.le_trans (bytesLen_le_encode_length a) h))
      (Nat.le_of_ble_eq_true (rfl))
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left h1)

private theorem shortAns_prim_encode_le {q : PrimQuery} {a : primSpec.Range q} [BitCodec (primSpec.Range q)]
    (hEnc : (BitCodec.encode (⟨q, a⟩ : Σ q', primSpec.Range q')).length =
      (BitCodec.encode q).length + (BitCodec.encode a).length)
    (hS : ShortAnsAt primSpec primAnsBudget q a) :
    (BitCodec.encode a).length ≤ primAnsBudget q := by
  unfold ShortAnsAt at hS
  rw [hEnc] at hS
  exact Nat.le_of_add_le_add_left hS

theorem shortAns_pow8_len {x a : Bytes} (hS : ShortAnsAt primSpec primAnsBudget (.pow8 x) a) :
    a.length ≤ 2 ^ 14 :=
  shortAns_bytes_len (shortAns_prim_encode_le (List.length_append (as := BitCodec.encode (PrimQuery.pow8 x))) hS)

theorem shortAns_x25519_len {x y a : Bytes} (hS : ShortAnsAt primSpec primAnsBudget (.x25519 x y) a) :
    a.length ≤ 2 ^ 14 :=
  shortAns_bytes_len (shortAns_prim_encode_le (List.length_append (as := BitCodec.encode (PrimQuery.x25519 x y))) hS)

theorem shortAns_x25519Base_len {x a : Bytes} (hS : ShortAnsAt primSpec primAnsBudget (.x25519Base x) a) :
    a.length ≤ 2 ^ 14 :=
  shortAns_bytes_len (shortAns_prim_encode_le (List.length_append (as := BitCodec.encode (PrimQuery.x25519Base x))) hS)

theorem shortAns_sigSign_len {sk m r a : Bytes} (hS : ShortAnsAt primSpec primAnsBudget (.sigSign sk m r) a) :
    a.length ≤ 2 ^ 14 :=
  shortAns_bytes_len (shortAns_prim_encode_le (List.length_append (as := BitCodec.encode (PrimQuery.sigSign sk m r))) hS)

theorem shortAns_kemKeyGen_len {seed : Bytes} {kp : Bytes × Bytes}
    (hS : ShortAnsAt primSpec primAnsBudget (.kemKeyGen seed) kp) :
    kp.1.length ≤ 2 ^ 14 ∧ kp.2.length ≤ 2 ^ 14 := by
  have hEnc : (BitCodec.encode (⟨PrimQuery.kemKeyGen seed, kp⟩ : Σ q', primSpec.Range q')).length =
      (BitCodec.encode (PrimQuery.kemKeyGen seed)).length + (BitCodec.encode kp).length := by
    change (BitCodec.encode (PrimQuery.kemKeyGen seed) ++ BitCodec.encode kp).length = _; simp
  have hLe : (BitCodec.encode kp).length ≤ 2 ^ 17 := shortAns_prim_encode_le hEnc hS
  have hPair : (BitCodec.encode kp).length = (BitCodec.encode kp.1).length + (BitCodec.encode kp.2).length := by
    change (BitCodec.encode kp.1 ++ BitCodec.encode kp.2).length = _; simp
  rw [hPair] at hLe
  exact ⟨shortAns_bytes_len (Nat.le_trans (Nat.le_add_right _ _) hLe),
    shortAns_bytes_len (Nat.le_trans (Nat.le_add_left _ _) hLe)⟩

theorem shortAns_kemEncaps_len {pk c ss ct : Bytes}
    (hS : ShortAnsAt primSpec primAnsBudget (.kemEncaps pk c) (some (ss, ct))) :
    ss.length ≤ 2 ^ 14 ∧ ct.length ≤ 2 ^ 14 := by
  have hEnc : (BitCodec.encode (⟨PrimQuery.kemEncaps pk c, some (ss, ct)⟩ : Σ q', primSpec.Range q')).length =
      (BitCodec.encode (PrimQuery.kemEncaps pk c)).length +
        (BitCodec.encode (some (ss, ct) : Option (Bytes × Bytes))).length := by
    change (BitCodec.encode (PrimQuery.kemEncaps pk c) ++
      BitCodec.encode (some (ss, ct) : Option (Bytes × Bytes))).length = _; simp
  have hLe : (BitCodec.encode (some (ss, ct) : Option (Bytes × Bytes))).length ≤ 2 ^ 17 :=
    shortAns_prim_encode_le hEnc hS
  have hOpt : (BitCodec.encode (some (ss, ct) : Option (Bytes × Bytes))).length =
      1 + (BitCodec.encode ss).length + (BitCodec.encode ct).length := by
    change (true :: (BitCodec.encode ss ++ BitCodec.encode ct)).length = _
    rw [List.length_cons, List.length_append, Nat.add_comm _ 1, ← Nat.add_assoc]
  rw [hOpt] at hLe
  exact ⟨shortAns_bytes_len (Nat.le_trans (Nat.le_add_left _ 1) (Nat.le_trans (Nat.le_add_right _ _) hLe)),
    shortAns_bytes_len (Nat.le_trans (Nat.le_add_left _ _) hLe)⟩

theorem shortAns_kemDecaps_len {sk ct ss : Bytes}
    (hS : ShortAnsAt primSpec primAnsBudget (.kemDecaps sk ct) (some ss)) :
    ss.length ≤ 2 ^ 14 := by
  have hEnc : (BitCodec.encode (⟨PrimQuery.kemDecaps sk ct, some ss⟩ : Σ q', primSpec.Range q')).length =
      (BitCodec.encode (PrimQuery.kemDecaps sk ct)).length +
        (BitCodec.encode (some ss : Option Bytes)).length := by
    change (BitCodec.encode (PrimQuery.kemDecaps sk ct) ++
      BitCodec.encode (some ss : Option Bytes)).length = _; simp
  have hLe : (BitCodec.encode (some ss : Option Bytes)).length ≤ 2 ^ 17 :=
    shortAns_prim_encode_le hEnc hS
  have hOpt : (BitCodec.encode (some ss : Option Bytes)).length = 1 + (BitCodec.encode ss).length := by
    change (true :: BitCodec.encode ss).length = _
    rw [List.length_cons, Nat.add_comm]
  rw [hOpt] at hLe
  exact shortAns_bytes_len (Nat.le_trans (Nat.le_add_left _ 1) hLe)

/-! ## 2. `EvalDistEq` Sampling Coupling -/

/-- VM random boolean matching `initFn` (`(randBytes 1)[0] % 2 == 1`). -/
@[expose] def sampleBoolVM {ι : Type} {W : OracleSpec ι} : OracleComp (unifSpec + W) Bool :=
  (fun bs => decide ((bs.getD 0 0).toNat % 2 = 1)) <$> sampleBytes (W := W) 1

private def bytesToNatLE : Bytes → Nat
  | [] => 0
  | b :: tl => b.toNat + 256 * bytesToNatLE tl

private theorem bytesToNatLE_lt (bs : Bytes) : bytesToNatLE bs < 256 ^ bs.length := by
  induction bs with
  | nil => simp [bytesToNatLE]
  | cons b tl ih =>
      simp only [bytesToNatLE, List.length_cons, pow_succ']
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right b.toFin.isLt _)
        (by rw [Nat.add_comm 256, ← Nat.mul_succ]; exact Nat.mul_le_mul_left 256 ih)

private theorem div_256_pow_bytesToNatLE :
    ∀ (bs : Bytes) (i : Nat) (hi : i < bs.length),
      (bytesToNatLE bs >>> (8 * i)) % 256 = (bs[i]'hi).toNat
  | b :: tl, 0, _ => by
      simp only [Nat.mul_zero, Nat.shiftRight_zero, bytesToNatLE, List.getElem_cons_zero]
      rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt b.toFin.isLt
  | b :: tl, i + 1, hi => by
      have hShift : ∀ n, (b.toNat + 256 * n) >>> (8 * (i + 1)) = n >>> (8 * i) := by
        intro n; have hb : b.toNat < 256 := b.toFin.isLt
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
          Nat.mul_add, Nat.mul_one, Nat.add_comm (8 * i) 8, pow_add, ← Nat.div_div_eq_div_mul]
        have h8 : (b.toNat + 256 * n) / 2 ^ 8 = n := by
          rw [show (2 ^ 8 : Nat) = 256 from rfl, Nat.add_mul_div_left _ _ (by decide),
            Nat.div_eq_of_lt hb, Nat.zero_add]
        rw [h8]
      simp only [bytesToNatLE, hShift, List.getElem_cons_succ]
      exact div_256_pow_bytesToNatLE tl i (Nat.lt_of_succ_lt_succ hi)

private theorem word256ToBytes_bytesToNatLE {bs : Bytes} (hlen : bs.length = 32) :
    word256ToBytes (BitVec.ofNat 256 (bytesToNatLE bs)) = bs := by
  have hLt : bytesToNatLE bs < 2 ^ 256 := by
    have h1 := bytesToNatLE_lt bs; rw [hlen] at h1
    exact Nat.lt_of_lt_of_eq h1 (by decide)
  apply List.ext_getElem
  · simp [word256ToBytes, hlen]
  · intro i hi1 hi2
    simp only [word256ToBytes, List.getElem_ofFn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt]
    rw [div_256_pow_bytesToNatLE bs i hi2]; exact UInt8.ofNat_toNat

private theorem bytesToNatLE_word256ToBytes (w : BitVec 256) :
    bytesToNatLE (word256ToBytes w) = w.toNat := by
  have hRec : ∀ k (n : Nat), n < 256 ^ k →
      bytesToNatLE (List.ofFn (fun i : Fin k => UInt8.ofNat ((n >>> (8 * i.val)) % 256))) = n := by
    intro k; induction k with
    | zero => intro n hn; simp only [pow_zero] at hn; simp only [List.ofFn_zero, bytesToNatLE]; exact (Nat.lt_one_iff.mp hn).symm
    | succ k ih =>
        intro n hn
        simp only [List.ofFn_succ, bytesToNatLE, Fin.val_zero, Nat.mul_zero, Nat.shiftRight_zero]
        have h0 : (UInt8.ofNat (n % 256)).toNat = n % 256 := by
          simp only [UInt8.ofNat, UInt8.toNat, BitVec.toNat_ofNat]
          exact Nat.mod_eq_of_lt (Nat.mod_lt n (by decide))
        rw [h0]
        have hShift : ∀ (i : Fin k), (n >>> (8 * (i.val + 1))) % 256 = ((n / 256) >>> (8 * i.val)) % 256 := by
          intro i
          rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
            Nat.mul_add, Nat.mul_one, Nat.add_comm (8 * i.val) 8, pow_add, ← Nat.div_div_eq_div_mul]
          rfl
        simp_rw [Fin.val_succ, hShift]
        have hDiv : n / 256 < 256 ^ k := by
          rw [pow_succ'] at hn; exact Nat.div_lt_of_lt_mul hn
        rw [ih (n / 256) hDiv]; exact Nat.mod_add_div n 256
  exact hRec 32 w.toNat (Nat.lt_of_lt_of_eq w.isLt (by decide))

theorem word256ToBytes_injective : Function.Injective word256ToBytes := by
  intro w1 w2 h; apply BitVec.eq_of_toNat_eq
  rw [← bytesToNatLE_word256ToBytes w1, ← bytesToNatLE_word256ToBytes w2, h]

private theorem simulateQ_primBaseImpl_unif (P : Primitives) (n : Nat) :
    simulateQ (primBaseImpl P) (query (spec := unifSpec + primSpec) (.inl n)) = query (spec := unifSpec) n := by
  rw [simulateQ_HasQuery_query]
  simp only [primBaseImpl, QueryImpl.add_apply_inl, QueryImpl.ofLift_eq_id', QueryImpl.id'_apply]
  rfl

private theorem prEvent_simulateQ_sampleBytes (P : Primitives) :
    ∀ (n : Nat) (bs : Bytes),
      prEvent ((fun y => y = bs) <$> simulateQ (primBaseImpl P) (sampleBytes n)) =
        if bs.length = n then (256 ^ n : ℝ≥0∞)⁻¹ else 0
  | 0, bs => by
      simp only [sampleBytes, simulateQ_pure, map_pure, pow_zero, inv_one]
      cases bs <;> simp
  | n + 1, bs => by
      have hSim : simulateQ (primBaseImpl P) (sampleBytes (n + 1)) =
          (query (spec := unifSpec) 255) >>= fun v =>
            (fun tl => UInt8.ofNat v.val :: tl) <$> simulateQ (primBaseImpl P) (sampleBytes n) := by
        simp only [sampleBytes, simulateQ_bind, simulateQ_primBaseImpl_unif,
          simulateQ_pure, map_eq_bind_pure_comp, Function.comp_def]
        rfl
      rw [hSim, map_bind, OracleComp.prEvent_bind_eq_tsum_prEvent]
      have hQ : ∀ x : Fin 256, Pr{let z ← (query (spec := unifSpec) 255 : ProbComp (Fin 256))}[z = x] =
          (256 : ℝ≥0∞)⁻¹ := by
        intro x
        rw [OracleComp.prEvent_query_eq_card_div]
        simp only [Finset.filter_eq', Finset.mem_univ, ↓reduceIte, Finset.card_singleton, Nat.cast_one,
          Fintype.card_fin, one_div]; rfl
      cases bs with
      | nil =>
          simp only [List.length_nil, Nat.zero_ne_add_one, ↓reduceIte]
          refine tsum_eq_zero_iff.mpr fun x => ?_
          have h0 : Pr{let y ← (fun tl => UInt8.ofNat x.val :: tl) <$>
              simulateQ (primBaseImpl P) (sampleBytes n)}[y = []] = 0 := by
            rw [prEvent_map]; simp
          simp only [h0, mul_zero]
      | cons b tl =>
          simp only [List.length_cons, Nat.add_right_cancel_iff, pow_succ']
          have hTerm : ∀ x : Fin 256,
              Pr{let z ← (query (spec := unifSpec) 255 : ProbComp (Fin 256))}[z = x] *
                Pr{let y ← (fun t => UInt8.ofNat x.val :: t) <$>
                  simulateQ (primBaseImpl P) (sampleBytes n)}[y = b :: tl] =
                if x = b.toFin then (256 : ℝ≥0∞)⁻¹ *
                  (if tl.length = n then (256 ^ n : ℝ≥0∞)⁻¹ else 0) else 0 := by
            intro x; rw [hQ x]
            by_cases hx : x = b.toFin
            · subst hx
              have hEq : (fun t : Bytes => UInt8.ofNat b.toFin.val :: t = b :: tl) = (fun t : Bytes => t = tl) := by
                funext t; simp [UInt8.ofNat_toNat]
              simp only [↓reduceIte, prEvent_map, hEq]
              rw [← prEvent_simulateQ_sampleBytes P n tl]
            · have hNe : UInt8.ofNat x.val ≠ b := by
                intro hEq; apply hx; apply Fin.ext
                have h1 := congrArg UInt8.toNat hEq
                simp only [UInt8.ofNat, UInt8.toNat, BitVec.toNat_ofNat] at h1
                change x.val % 256 = b.toFin.val at h1
                rw [Nat.mod_eq_of_lt x.isLt] at h1; exact h1
              simp only [hx, ↓reduceIte, prEvent_map]
              have hFalse : (fun t : Bytes => UInt8.ofNat x.val :: t = b :: tl) = fun _ => False := by
                funext t; exact propext ⟨fun h => hNe (List.cons.inj h).1, False.elim⟩
              rw [hFalse]; simp
          simp_rw [hTerm]; rw [tsum_ite_eq]
          by_cases htl : tl.length = n
          · simp only [htl, ↓reduceIte]
            rw [ENNReal.mul_inv (Or.inl (by norm_num : (256 : ℝ≥0∞) ≠ 0))
              (Or.inl ENNReal.ofNat_ne_top)]
          · simp [htl]

theorem evalDistEq_simulateQ_sampleBytes_32 (P : Primitives) :
    EvalDistEq (simulateQ (primBaseImpl P) (sampleBytes 32)) sampleBytes32 := by
  rw [evalDistEq_iff_forall_prEvent_eq_output]; intro bs
  rw [prEvent_simulateQ_sampleBytes P 32 bs]; unfold sampleBytes32
  by_cases hlen : bs.length = 32
  · simp only [hlen, ↓reduceIte, prEvent_map]
    symm
    have hPre : (fun w : BitVec 256 => word256ToBytes w = bs) =
        (fun w : BitVec 256 => w = BitVec.ofNat 256 (bytesToNatLE bs)) := by
      funext w
      exact propext ⟨fun h => word256ToBytes_injective (h.trans (word256ToBytes_bytesToNatLE hlen).symm),
        fun h => h ▸ word256ToBytes_bytesToNatLE hlen⟩
    change Pr{let w ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))}[word256ToBytes w = bs] = _
    rw [hPre, SampleableType.prEvent_uniformSample]
    simp only [Finset.filter_eq', Finset.mem_univ, ↓reduceIte, Finset.card_singleton, Nat.cast_one,
      one_div]
    rw [show (Fintype.card (BitVec 256) : ℝ≥0∞) = (256 : ℝ≥0∞) ^ 32 by
      have hC : Fintype.card (BitVec 256) = 2 ^ 256 := Fintype.card_bitVec 256
      rw [hC, Nat.cast_pow, Nat.cast_ofNat]
      rw [show (256 : ℝ≥0∞) = 2 ^ 8 by norm_num, ← pow_mul]]
  · simp only [hlen, ↓reduceIte, prEvent_map]
    symm
    have hFalse : (fun w : BitVec 256 => word256ToBytes w = bs) = fun _ => False := by
      funext w; refine propext ⟨fun h => hlen ?_, False.elim⟩
      rw [← h]; simp [word256ToBytes]
    change Pr{let w ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))}[word256ToBytes w = bs] = _
    simp [hFalse]

theorem evalDistEq_simulateQ_sampleBytes_64 (P : Primitives) :
    EvalDistEq (simulateQ (primBaseImpl P) (sampleBytes 64)) sampleRandom64 := by
  have h64 : sampleBytes (W := primSpec) 64 =
      sampleBytes 32 >>= fun a => sampleBytes 32 >>= fun b => pure (a ++ b) := by
    have hAdd := sampleBytes_add (W := primSpec) 32 32
    change sampleBytes 64 = _
    rw [show (64 : Nat) = 32 + 32 from rfl, ← hAdd]
  rw [h64, simulateQ_bind]; simp only [simulateQ_bind, simulateQ_pure]
  exact EvalDistEq.bind (evalDistEq_simulateQ_sampleBytes_32 P) fun _ =>
    EvalDistEq.bind (evalDistEq_simulateQ_sampleBytes_32 P) fun _ => EvalDistEq.refl _

theorem evalDistEq_simulateQ_sampleDRKey96VM (P : Primitives) :
    EvalDistEq (simulateQ (primBaseImpl P) sampleDRKey96VM) sampleDRKey96 := by
  unfold sampleDRKey96VM sampleDRKey96; simp only [simulateQ_bind, simulateQ_pure]
  exact EvalDistEq.bind (evalDistEq_simulateQ_sampleBytes_32 P) fun _ =>
    EvalDistEq.bind (evalDistEq_simulateQ_sampleBytes_32 P) fun _ =>
      EvalDistEq.bind (evalDistEq_simulateQ_sampleBytes_32 P) fun _ => EvalDistEq.refl _

theorem evalDistEq_simulateQ_sampleBoolVM (P : Primitives) :
    EvalDistEq (simulateQ (primBaseImpl P) sampleBoolVM) ($ᵗ Bool) := by
  rw [evalDistEq_iff_forall_prEvent_eq_output]; intro b
  have hSim : simulateQ (primBaseImpl P) sampleBoolVM =
      (fun v : Fin 256 => decide (v.val % 2 = 1)) <$> (query (spec := unifSpec) 255 : ProbComp (Fin 256)) := by
    unfold sampleBoolVM
    have h1 : sampleBytes (W := primSpec) 1 =
        (query (spec := unifSpec + primSpec) (.inl 255)) >>= fun v => pure [UInt8.ofNat v.val] := by
      simp [sampleBytes]
    rw [h1, map_eq_bind_pure_comp, bind_assoc, simulateQ_bind, simulateQ_primBaseImpl_unif]
    simp only [pure_bind, simulateQ_pure, Function.comp_def, List.getD_cons_zero,
      map_eq_bind_pure_comp]
    apply bind_congr_support; intro v _
    have hv : (UInt8.ofNat v.val).toNat = v.val := by
      simp only [UInt8.ofNat, UInt8.toNat, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt v.isLt
    rw [hv]
  rw [hSim, prEvent_map]
  have hL : Pr{let v ← (query (spec := unifSpec) 255 : ProbComp (Fin 256))}[decide (v.val % 2 = 1) = b] =
      (2 : ℝ≥0∞)⁻¹ := by
    rw [OracleComp.prEvent_query_eq_card_div]
    have hCard : (Finset.univ.filter fun v : Fin 256 => decide (v.val % 2 = 1) = b).card = 128 := by
      have hImg : (Finset.univ.filter fun v : Fin 256 => decide (v.val % 2 = 1) = b) =
          Finset.univ.image (fun i : Fin 128 =>
            (⟨2 * i.val + if b then 1 else 0, by
              cases b
              · simpa only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] using
                  Nat.mul_lt_mul_of_pos_left i.isLt (by decide : 0 < 2)
              · simp only [↓reduceIte]
                exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
                  (by rw [show (2 * i.val + 1).succ = 2 * (i.val + 1) by rw [Nat.mul_succ]]
                      exact Nat.mul_le_mul_left 2 i.isLt)⟩ : Fin 256)) := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hv
          refine ⟨⟨v.val / 2, Nat.div_lt_of_lt_mul v.isLt⟩, Fin.ext ?_⟩
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, decide_eq_false_iff_not] at hv ⊢
            have h0 : v.val % 2 = 0 := (Nat.mod_two_eq_zero_or_one v.val).resolve_right hv
            have hdiv := Nat.div_add_mod v.val 2
            rw [h0, Nat.add_zero] at hdiv; exact hdiv
          · simp only [↓reduceIte, decide_eq_true_eq] at hv ⊢
            rw [← hv]; exact Nat.div_add_mod v.val 2
        · rintro ⟨i, rfl⟩; cases b <;> simp
      rw [hImg, Finset.card_image_of_injective _ (fun i j h => by
        have hVal := congrArg Fin.val h; dsimp at hVal
        exact Fin.ext (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (Nat.add_right_cancel hVal)))]
      simp
    simp only [hCard, Fintype.card_fin]
    change (128 : ℝ≥0∞) / (256 : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹
    rw [ENNReal.div_eq_inv_mul, show (256 : ℝ≥0∞) = 2 * 128 by norm_num,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
  have hR : Pr{let y ← ($ᵗ Bool : ProbComp Bool)}[y = b] = (2 : ℝ≥0∞)⁻¹ := by
    rw [SampleableType.prEvent_uniformSample]
    simp only [Finset.filter_eq', Finset.mem_univ, ↓reduceIte, Finset.card_singleton, Nat.cast_one,
      Fintype.card_bool, Nat.cast_ofNat, one_div]
  exact hL.trans hR.symm

/-! ## 3. Runtime `FVal` Encoders, `ShcrVMState S`, `ShcrVMInv`, and Capacity Bounds -/

@[expose] def prinEntryToFVal (idx : Nat) (e : PrincipalEntry) : FVal :=
  .tuple [.nat idx, .bytes e.secIKA0, .bytes e.ikAPk, .bool e.corrupted]

@[expose] def spkEntryToFVal (k : Nat × Nat) (b : SpkBundleEntry) : FVal :=
  .tuple [.nat k.1, .nat k.2, .bytes b.spkSk, .bytes b.spkPk, .bytes b.pqspkSk, .bytes b.pqspkPk]

@[expose] def opkEntryToFVal (k : Nat × Nat × Nat) (o : OpkEntry) : FVal :=
  .tuple [.nat k.1, .nat k.2.1, .nat k.2.2, .bytes o.opkSk, .bytes o.opkPk, .bool o.consumed]

@[expose] def initSessToFVal {S : Setup} (s : KeyIndInitiatorEntry S) : FVal :=
  .tuple [sessionIdToFVal s.sid, .bytes s.peerIkPk, .bytes s.peerSpkPk,
    FunVM.Lib.Crypto.optToFVal .bytes s.peerOpkPk?, .bytes s.peerPqspkPk,
    .bytes s.hdr.ikAPk, .bytes s.hdr.ekAPk, .bytes s.hdr.kemCt, .bool s.fresh,
    drKeyToFVal s.drKeyReal, drKeyToFVal s.drKeyRand, .bool s.tested, .bool s.revealed]

@[expose] def respSessToFVal {S : Setup} (r : KeyIndRespEntry S) : FVal :=
  .tuple [sessionIdToFVal r.sid, .bytes r.respIkPk, .bytes r.spkPk,
    FunVM.Lib.Crypto.optToFVal .bytes r.opkPk?, .bytes r.pqspkPk,
    .bytes r.hdr.ikAPk, .bytes r.hdr.ekAPk, .bytes r.hdr.kemCt, .bool r.senderHonest,
    drKeyToFVal r.drKeyReal, drKeyToFVal r.drKeyRand, .bool r.tested, .bool r.revealed]

@[expose] def tripleToFVal (t : Nat × Nat × Nat) : FVal :=
  .tuple [.nat t.1, .nat t.2.1, .nat t.2.2]

@[expose] def seenKyberToFVal (t : Nat × UInt32 × UInt32 × Bytes) : FVal :=
  .tuple [.nat t.1, .nat t.2.1.toNat, .nat t.2.2.1.toNat, .bytes t.2.2.2]

@[expose] def pausedToFVal {S : Setup}
    (p : SessionId S × PreKeyBundleInput × (Nat × PrincipalEntry)) : FVal :=
  .tuple [sessionIdToFVal p.1, preKeyBundleToFVal p.2.1, prinEntryToFVal p.2.2.1 p.2.2.2]

/-- Pure runtime state corresponding 1-to-1 to the 15-field `FVal` state in `shcrFProg`. -/
structure ShcrVMState (S : Setup) where
  hst      : KeyIndShCrState S
  roTree   : AvlTree
  chosenPk : Bytes
  paused?  : Option (SessionId S × PreKeyBundleInput × (Nat × PrincipalEntry))
  chalSs   : Bytes
  chalCt   : Bytes

/-- Exact 15-field runtime `FVal` representation of `ShcrVMState S`. -/
@[expose] def shcrVMStateToFVal {S : Setup} (vs : ShcrVMState S) : FVal :=
  .tuple [
    .bool vs.hst.base.secb,
    .list (vs.hst.base.principals.map fun p => prinEntryToFVal p.1 p.2),
    .list (vs.hst.base.spkBundles.map fun p => spkEntryToFVal p.1 p.2),
    .list (vs.hst.base.opkEntries.map fun p => opkEntryToFVal p.1 p.2),
    .list (vs.hst.base.sessions.map initSessToFVal),
    .list (vs.hst.base.respSessions.map respSessToFVal),
    .list (vs.hst.base.usedRecvOPK.map tripleToFVal),
    .list (vs.hst.base.usedRecvNoOPK.map tripleToFVal),
    .list (vs.hst.base.seenKyberBaseKeys.map seenKyberToFVal),
    vs.roTree.toFVal,
    .list (vs.hst.base.advKeys.map fun p => .bytes p.1),
    .nat vs.hst.base.spkBundles.length,
    .nat vs.hst.sendCount,
    .list (vs.hst.recvKemRecs.map fun r => .bytes r.kemCt),
    .tuple [.bytes vs.hst.targetPk, .bytes vs.hst.targetSk, .bytes vs.chosenPk,
      FunVM.Lib.Crypto.optToFVal pausedToFVal vs.paused?, .bytes vs.chalSs, .bytes vs.chalCt] ]

/-- Byte-length bound across all byte strings in a `PreKeyBundleInput`. -/
@[expose] def bundleBytesLe (B : Nat) (b : PreKeyBundleInput) : Prop :=
  b.ikB.length ≤ B ∧ b.spkB.length ≤ B ∧ b.spkSig.length ≤ B ∧
  (∀ p, b.opkB? = some p → p.2.length ≤ B) ∧ b.pqspkB.length ≤ B ∧ b.pqspkSig.length ≤ B

/-- Byte-length bound across all byte strings in a `HandshakeHdr`. -/
@[expose] def hdrBytesLe (B : Nat) (h : HandshakeHdr) : Prop :=
  h.ikAPk.length ≤ B ∧ h.ekAPk.length ≤ B ∧ h.kemCt.length ≤ B

/-- Coupling & resource invariant preserved across all `shcrFProg` transitions. -/
structure ShcrVMInv (S : Setup) (mOn mOff maxB : Nat) (vs : ShcrVMState S) : Prop where
  maxBGe     : 2 ^ 17 ≤ maxB
  roWf       : vs.roTree.wf
  roSync     : ∀ k, vs.roTree.lookup k =
    (vs.hst.base.roCache.find? fun p => p.1 == k).map fun p => drKeyToFVal p.2
  roSize     : vs.roTree.size ≤ mOff + mOn
  roAllKV    : vs.roTree.AllKV fun k v => k.length ≤ maxB ∧
    ∃ dk, v = drKeyToFVal dk ∧ dk.rootKey.length = 32 ∧ dk.chainKey.length = 32 ∧ dk.pqrKey.length = 32
  oneKey     : ∀ p ∈ vs.hst.base.principals, p.2.secIKAsign = p.2.secIKA0 ∧ p.2.ikSignPk = p.2.ikAPk
  prinKeys   : (vs.hst.base.principals.map Prod.fst).Nodup ∧ ∀ p ∈ vs.hst.base.principals, p.1 < S.N_id
  spkKeys    : (vs.hst.base.spkBundles.map Prod.fst).Nodup ∧
    ∀ p ∈ vs.hst.base.spkBundles, p.1.1 < S.N_id ∧ p.1.2 < S.N_recv
  opkKeys    : (vs.hst.base.opkEntries.map Prod.fst).Nodup ∧
    ∀ p ∈ vs.hst.base.opkEntries, p.1.1 < S.N_id ∧ p.1.2.1 < S.N_recv ∧ p.1.2.2 < S.N_opk
  sessKeys   : (vs.hst.base.sessions.map (·.sid)).Nodup ∧
    ∀ s ∈ vs.hst.base.sessions, match s.sid with | .sendOPK _ _ | .sendNoOPK _ _ => True | _ => False
  respKeys   : (vs.hst.base.respSessions.map (·.sid)).Nodup ∧
    ∀ r ∈ vs.hst.base.respSessions, match r.sid with | .recvOPK _ _ _ | .recvNoOPK _ _ _ => True | _ => False
  prinLen    : vs.hst.base.principals.length ≤ mOn
  spkLen     : vs.hst.base.spkBundles.length ≤ mOn
  opkLen     : vs.hst.base.opkEntries.length ≤ mOn
  sessLen    : vs.hst.base.sessions.length ≤ mOn
  respLen    : vs.hst.base.respSessions.length ≤ mOn
  usedOpkLen : vs.hst.base.usedRecvOPK.length ≤ mOn
  usedNoLen  : vs.hst.base.usedRecvNoOPK.length ≤ mOn
  seenLen    : vs.hst.base.seenKyberBaseKeys.length ≤ mOn
  advLen     : vs.hst.base.advKeys.length ≤ mOn
  recvLen    : vs.hst.recvKemRecs.length ≤ mOn
  sendLe     : vs.hst.sendCount ≤ mOn
  prinBytes  : ∀ p ∈ vs.hst.base.principals, p.2.secIKA0.length ≤ maxB ∧ p.2.ikAPk.length ≤ maxB
  spkBytes   : ∀ p ∈ vs.hst.base.spkBundles,
    p.2.spkSk.length ≤ maxB ∧ p.2.spkPk.length ≤ maxB ∧
    p.2.pqspkSk.length ≤ maxB ∧ p.2.pqspkPk.length ≤ maxB
  opkBytes   : ∀ p ∈ vs.hst.base.opkEntries, p.2.opkSk.length ≤ maxB ∧ p.2.opkPk.length ≤ maxB
  sessBytes  : ∀ s ∈ vs.hst.base.sessions,
    s.peerIkPk.length ≤ maxB ∧ s.peerSpkPk.length ≤ maxB ∧
    (∀ pk, s.peerOpkPk? = some pk → pk.length ≤ maxB) ∧ s.peerPqspkPk.length ≤ maxB ∧
    s.hdr.ikAPk.length ≤ maxB ∧ s.hdr.ekAPk.length ≤ maxB ∧ s.hdr.kemCt.length ≤ maxB ∧
    s.drKeyReal.rootKey.length ≤ maxB ∧ s.drKeyReal.chainKey.length ≤ maxB ∧ s.drKeyReal.pqrKey.length ≤ maxB ∧
    s.drKeyRand.rootKey.length ≤ maxB ∧ s.drKeyRand.chainKey.length ≤ maxB ∧ s.drKeyRand.pqrKey.length ≤ maxB
  respBytes  : ∀ r ∈ vs.hst.base.respSessions,
    r.respIkPk.length ≤ maxB ∧ r.spkPk.length ≤ maxB ∧
    (∀ pk, r.opkPk? = some pk → pk.length ≤ maxB) ∧ r.pqspkPk.length ≤ maxB ∧
    r.hdr.ikAPk.length ≤ maxB ∧ r.hdr.ekAPk.length ≤ maxB ∧ r.hdr.kemCt.length ≤ maxB ∧
    r.drKeyReal.rootKey.length ≤ maxB ∧ r.drKeyReal.chainKey.length ≤ maxB ∧ r.drKeyReal.pqrKey.length ≤ maxB ∧
    r.drKeyRand.rootKey.length ≤ maxB ∧ r.drKeyRand.chainKey.length ≤ maxB ∧ r.drKeyRand.pqrKey.length ≤ maxB
  usedOpkKeys : ∀ t ∈ vs.hst.base.usedRecvOPK, t.1 < S.N_id ∧ t.2.1 < S.N_recv ∧ t.2.2 < S.N_opk
  usedNoKeys  : ∀ t ∈ vs.hst.base.usedRecvNoOPK, t.1 < S.N_id ∧ t.2.1 < S.N_recv ∧ t.2.2 < S.N_no_opk
  seenKeys    : ∀ t ∈ vs.hst.base.seenKyberBaseKeys, t.1 < S.N_id
  seenBytes  : ∀ t ∈ vs.hst.base.seenKyberBaseKeys, t.2.2.2.length ≤ maxB
  advBytes   : ∀ p ∈ vs.hst.base.advKeys, p.1.length ≤ maxB
  recvBytes  : ∀ r ∈ vs.hst.recvKemRecs, r.kemCt.length ≤ maxB
  metaBytes  : vs.hst.targetPk.length ≤ maxB ∧ vs.hst.targetSk.length ≤ maxB ∧
    vs.chosenPk.length ≤ maxB ∧ vs.chalSs.length ≤ maxB ∧ vs.chalCt.length ≤ maxB
  pausedOk   : ∀ p, vs.paused? = some p →
    bundleBytesLe maxB p.2.1 ∧ p.2.2.1 < S.N_id ∧
    p.2.2.2.secIKA0.length ≤ maxB ∧ p.2.2.2.ikAPk.length ≤ maxB ∧
    p.2.2.2.secIKAsign = p.2.2.2.secIKA0 ∧ p.2.2.2.ikSignPk = p.2.2.2.ikAPk

private theorem nodup_le_card_finset {α : Type} [DecidableEq α] {l : List α} {s : Finset α}
    (hnd : l.Nodup) (hsub : ∀ x ∈ l, x ∈ s) : l.length ≤ s.card := by
  have hCard : l.toFinset.card = l.length := List.toFinset_card_of_nodup hnd
  rw [← hCard]
  exact Finset.card_le_card fun x hx => hsub x (List.mem_toFinset.mp hx)

theorem ShcrVMInv.prin_len_le_N_id {S : Setup} {mOn mOff maxB : Nat} {vs : ShcrVMState S}
    (h : ShcrVMInv S mOn mOff maxB vs) : vs.hst.base.principals.length ≤ S.N_id := by
  have h1 := nodup_le_card_finset h.prinKeys.1 (s := Finset.range S.N_id) (by
    intro x hx; simp only [List.mem_map] at hx
    rcases hx with ⟨p, hp, rfl⟩; exact Finset.mem_range.mpr (h.prinKeys.2 p hp))
  simpa using h1

theorem ShcrVMInv.spk_len_le_N_spk_tot {S : Setup} {mOn mOff maxB : Nat} {vs : ShcrVMState S}
    (h : ShcrVMInv S mOn mOff maxB vs) : vs.hst.base.spkBundles.length ≤ S.N_spk_tot := by
  have h1 := nodup_le_card_finset h.spkKeys.1 (s := Finset.range S.N_id ×ˢ Finset.range S.N_recv) (by
    intro x hx; simp only [List.mem_map] at hx
    rcases hx with ⟨p, hp, rfl⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (h.spkKeys.2 p hp).1,
      Finset.mem_range.mpr (h.spkKeys.2 p hp).2⟩)
  simpa [Setup.N_spk_tot] using h1

theorem ShcrVMInv.opk_len_le_N_opk_tot {S : Setup} {mOn mOff maxB : Nat} {vs : ShcrVMState S}
    (h : ShcrVMInv S mOn mOff maxB vs) : vs.hst.base.opkEntries.length ≤ S.N_opk_tot := by
  have h1 := nodup_le_card_finset h.opkKeys.1
    (s := Finset.range S.N_id ×ˢ (Finset.range S.N_recv ×ˢ Finset.range S.N_opk)) (by
    intro x hx; simp only [List.mem_map] at hx
    rcases hx with ⟨p, hp, rfl⟩; have hP := h.opkKeys.2 p hp
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hP.1,
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr hP.2.1, Finset.mem_range.mpr hP.2.2⟩⟩)
  simp only [List.length_map, Finset.card_product, Finset.card_range] at h1
  unfold Setup.N_opk_tot Setup.N_spk_tot; rw [Nat.mul_assoc]; exact h1

private theorem mul_add_inj {a1 b1 a2 b2 M : Nat} (hb1 : b1 < M) (hb2 : b2 < M)
    (h : a1 * M + b1 = a2 * M + b2) : a1 = a2 ∧ b1 = b2 := by
  have hM : 0 < M := Nat.zero_lt_of_lt hb1
  rw [Nat.mul_comm a1 M, Nat.mul_comm a2 M] at h
  have ha := congrArg (· / M) h
  simp only [Nat.mul_add_div hM, Nat.div_eq_of_lt hb1, Nat.div_eq_of_lt hb2, Nat.add_zero] at ha
  have hb := congrArg (· % M) h
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt hb2] at hb
  exact ⟨ha, hb⟩

private theorem mul_add_lt_mul {a b A B : Nat} (ha : a < A) (hb : b < B) :
    a * B + b < A * B :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hb (a * B))
    (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right B ha)

theorem ShcrVMInv.sess_len_le_N_send_tot {S : Setup} {mOn mOff maxB : Nat} {vs : ShcrVMState S}
    (h : ShcrVMInv S mOn mOff maxB vs) : vs.hst.base.sessions.length ≤ S.N_send_tot := by
  let enc : SessionId S → Nat := fun
    | .sendOPK u i => u.val * S.N_send_opk + i.val
    | .sendNoOPK u i => S.N_send_opk_tot + (u.val * S.N_send_no_opk + i.val)
    | .recvOPK _ _ _ | .recvNoOPK _ _ _ => 0
  have hInj : ∀ s1 ∈ vs.hst.base.sessions, ∀ s2 ∈ vs.hst.base.sessions,
      enc s1.sid = enc s2.sid → s1.sid = s2.sid := by
    intro s1 hs1 s2 hs2 hEq
    have hk1 := h.sessKeys.2 s1 hs1; have hk2 := h.sessKeys.2 s2 hs2
    cases h1 : s1.sid with
    | recvOPK => rw [h1] at hk1; exact False.elim hk1
    | recvNoOPK => rw [h1] at hk1; exact False.elim hk1
    | sendOPK u1 i1 =>
        cases h2 : s2.sid with
        | recvOPK => rw [h2] at hk2; exact False.elim hk2
        | recvNoOPK => rw [h2] at hk2; exact False.elim hk2
        | sendOPK u2 i2 =>
            simp only [h1, h2, enc] at hEq
            rcases mul_add_inj i1.isLt i2.isLt hEq with ⟨hu, hi⟩
            rw [Fin.ext hu, Fin.ext hi]
        | sendNoOPK u2 i2 =>
            simp only [h1, h2, enc, Setup.N_send_opk_tot] at hEq
            exact absurd hEq (Nat.ne_of_lt
              (Nat.lt_of_lt_of_le (mul_add_lt_mul u1.isLt i1.isLt) (Nat.le_add_right _ _)))
    | sendNoOPK u1 i1 =>
        cases h2 : s2.sid with
        | recvOPK => rw [h2] at hk2; exact False.elim hk2
        | recvNoOPK => rw [h2] at hk2; exact False.elim hk2
        | sendOPK u2 i2 =>
            simp only [h1, h2, enc, Setup.N_send_opk_tot] at hEq
            exact absurd hEq.symm (Nat.ne_of_lt
              (Nat.lt_of_lt_of_le (mul_add_lt_mul u2.isLt i2.isLt) (Nat.le_add_right _ _)))
        | sendNoOPK u2 i2 =>
            simp only [h1, h2, enc] at hEq
            rcases mul_add_inj i1.isLt i2.isLt (Nat.add_left_cancel hEq) with ⟨hu, hi⟩
            rw [Fin.ext hu, Fin.ext hi]
  have hNd : (vs.hst.base.sessions.map fun s => enc s.sid).Nodup := by
    have hEq : (vs.hst.base.sessions.map fun s => enc s.sid) =
        (vs.hst.base.sessions.map fun s => s.sid).map enc := by simp [List.map_map, Function.comp_def]
    rw [hEq, List.nodup_map_iff_inj_on h.sessKeys.1]
    intro x hx y hy hE
    simp only [List.mem_map] at hx hy
    rcases hx with ⟨s1, hs1, rfl⟩; rcases hy with ⟨s2, hs2, rfl⟩
    exact hInj s1 hs1 s2 hs2 hE
  have hSub := nodup_le_card_finset hNd (s := Finset.range S.N_send_tot) (by
    intro x hx; simp only [List.mem_map] at hx; rcases hx with ⟨s, hs, rfl⟩
    have hk := h.sessKeys.2 s hs; apply Finset.mem_range.mpr
    cases hsid : s.sid with
    | recvOPK => rw [hsid] at hk; exact False.elim hk
    | recvNoOPK => rw [hsid] at hk; exact False.elim hk
    | sendOPK u i =>
        simp only [enc, Setup.N_send_tot, Setup.N_send_opk_tot]
        exact Nat.lt_of_lt_of_le (mul_add_lt_mul u.isLt i.isLt) (Nat.le_add_right _ _)
    | sendNoOPK u i =>
        simp only [enc, Setup.N_send_tot, Setup.N_send_opk_tot, Setup.N_send_no_opk_tot]
        exact Nat.add_lt_add_left (mul_add_lt_mul u.isLt i.isLt) _)
  simpa using hSub

theorem ShcrVMInv.resp_len_le_N_recv_tot {S : Setup} {mOn mOff maxB : Nat} {vs : ShcrVMState S}
    (h : ShcrVMInv S mOn mOff maxB vs) : vs.hst.base.respSessions.length ≤ S.N_recv_tot := by
  let enc : SessionId S → Nat := fun
    | .recvOPK k j o => (k.val * S.N_recv + j.val) * S.N_opk + o.val
    | .recvNoOPK k j l => S.N_opk_tot + ((k.val * S.N_recv + j.val) * S.N_no_opk + l.val)
    | .sendOPK _ _ | .sendNoOPK _ _ => 0
  have hInj : ∀ r1 ∈ vs.hst.base.respSessions, ∀ r2 ∈ vs.hst.base.respSessions,
      enc r1.sid = enc r2.sid → r1.sid = r2.sid := by
    intro r1 hr1 r2 hr2 hEq
    have hk1 := h.respKeys.2 r1 hr1; have hk2 := h.respKeys.2 r2 hr2
    cases h1 : r1.sid with
    | sendOPK => rw [h1] at hk1; exact False.elim hk1
    | sendNoOPK => rw [h1] at hk1; exact False.elim hk1
    | recvOPK k1 j1 o1 =>
        cases h2 : r2.sid with
        | sendOPK => rw [h2] at hk2; exact False.elim hk2
        | sendNoOPK => rw [h2] at hk2; exact False.elim hk2
        | recvOPK k2 j2 o2 =>
            simp only [h1, h2, enc] at hEq
            rcases mul_add_inj o1.isLt o2.isLt hEq with ⟨hkj, ho⟩
            rcases mul_add_inj j1.isLt j2.isLt hkj with ⟨hk, hj⟩
            rw [Fin.ext hk, Fin.ext hj, Fin.ext ho]
        | recvNoOPK k2 j2 l2 =>
            simp only [h1, h2, enc, Setup.N_opk_tot, Setup.N_spk_tot] at hEq
            exact absurd hEq (Nat.ne_of_lt (Nat.lt_of_lt_of_le
              (mul_add_lt_mul (mul_add_lt_mul k1.isLt j1.isLt) o1.isLt) (Nat.le_add_right _ _)))
    | recvNoOPK k1 j1 l1 =>
        cases h2 : r2.sid with
        | sendOPK => rw [h2] at hk2; exact False.elim hk2
        | sendNoOPK => rw [h2] at hk2; exact False.elim hk2
        | recvOPK k2 j2 o2 =>
            simp only [h1, h2, enc, Setup.N_opk_tot, Setup.N_spk_tot] at hEq
            exact absurd hEq.symm (Nat.ne_of_lt (Nat.lt_of_lt_of_le
              (mul_add_lt_mul (mul_add_lt_mul k2.isLt j2.isLt) o2.isLt) (Nat.le_add_right _ _)))
        | recvNoOPK k2 j2 l2 =>
            simp only [h1, h2, enc] at hEq
            rcases mul_add_inj l1.isLt l2.isLt (Nat.add_left_cancel hEq) with ⟨hkj, hl⟩
            rcases mul_add_inj j1.isLt j2.isLt hkj with ⟨hk, hj⟩
            rw [Fin.ext hk, Fin.ext hj, Fin.ext hl]
  have hNd : (vs.hst.base.respSessions.map fun r => enc r.sid).Nodup := by
    have hEq : (vs.hst.base.respSessions.map fun r => enc r.sid) =
        (vs.hst.base.respSessions.map fun r => r.sid).map enc := by simp [List.map_map, Function.comp_def]
    rw [hEq, List.nodup_map_iff_inj_on h.respKeys.1]
    intro x hx y hy hE
    simp only [List.mem_map] at hx hy
    rcases hx with ⟨r1, hr1, rfl⟩; rcases hy with ⟨r2, hr2, rfl⟩
    exact hInj r1 hr1 r2 hr2 hE
  have hSub := nodup_le_card_finset hNd (s := Finset.range S.N_recv_tot) (by
    intro x hx; simp only [List.mem_map] at hx; rcases hx with ⟨r, hr, rfl⟩
    have hk := h.respKeys.2 r hr; apply Finset.mem_range.mpr
    cases hsid : r.sid with
    | sendOPK => rw [hsid] at hk; exact False.elim hk
    | sendNoOPK => rw [hsid] at hk; exact False.elim hk
    | recvOPK k j o =>
        simp only [enc, Setup.N_recv_tot, Setup.N_opk_tot, Setup.N_spk_tot]
        exact Nat.lt_of_lt_of_le
          (mul_add_lt_mul (mul_add_lt_mul k.isLt j.isLt) o.isLt) (Nat.le_add_right _ _)
    | recvNoOPK k j l =>
        simp only [enc, Setup.N_recv_tot, Setup.N_opk_tot, Setup.N_no_opk_tot, Setup.N_spk_tot]
        exact Nat.add_lt_add_left (mul_add_lt_mul (mul_add_lt_mul k.isLt j.isLt) l.isLt) _)
  simpa using hSub

theorem ShcrVMInv.prin_len_le_N_dh {S : Setup} {mOn mOff maxB : Nat} {vs : ShcrVMState S}
    (h : ShcrVMInv S mOn mOff maxB vs) : vs.hst.base.principals.length ≤ S.N_dh :=
  Nat.le_trans h.prin_len_le_N_id
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))

theorem ShcrVMInv.spk_len_le_N_dh {S : Setup} {mOn mOff maxB : Nat} {vs : ShcrVMState S}
    (h : ShcrVMInv S mOn mOff maxB vs) : vs.hst.base.spkBundles.length ≤ S.N_dh :=
  Nat.le_trans h.spk_len_le_N_spk_tot
    (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))

theorem ShcrVMInv.opk_len_le_N_dh {S : Setup} {mOn mOff maxB : Nat} {vs : ShcrVMState S}
    (h : ShcrVMInv S mOn mOff maxB vs) : vs.hst.base.opkEntries.length ≤ S.N_dh :=
  Nat.le_trans h.opk_len_le_N_opk_tot (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))

theorem ShcrVMInv.sess_len_le_N_dh {S : Setup} {mOn mOff maxB : Nat} {vs : ShcrVMState S}
    (h : ShcrVMInv S mOn mOff maxB vs) : vs.hst.base.sessions.length ≤ S.N_dh :=
  Nat.le_trans h.sess_len_le_N_send_tot (Nat.le_add_left _ _)

theorem ShcrVMInv.resp_len_le_N_sess_tot {S : Setup} {mOn mOff maxB : Nat} {vs : ShcrVMState S}
    (h : ShcrVMInv S mOn mOff maxB vs) : vs.hst.base.respSessions.length ≤ S.N_sess_tot :=
  Nat.le_trans h.resp_len_le_N_recv_tot (Nat.le_add_left _ _)

theorem ShcrVMInv.roHeight_le {S : Setup} {mOn mOff maxB : Nat} {vs : ShcrVMState S}
    (h : ShcrVMInv S mOn mOff maxB vs) :
    vs.roTree.height ≤ 2 * Nat.log2 (mOff + mOn + 1) + 1 := by
  have hb := AvlTree.height_bound h.roWf
  have hlog : Nat.log2 (vs.roTree.size + 1) ≤ Nat.log2 (mOff + mOn + 1) := by
    rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
    exact Nat.log_mono_right (Nat.add_le_add_right h.roSize 1)
  exact Nat.le_trans hb (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hlog) 1)

theorem ShcrVMInv.mono {S : Setup} {mOn mOn' mOff mOff' maxB : Nat} {vs : ShcrVMState S}
    (h : ShcrVMInv S mOn mOff maxB vs) (hOn : mOn ≤ mOn') (hOff : mOff ≤ mOff') :
    ShcrVMInv S mOn' mOff' maxB vs :=
  { h with
    roSize := Nat.le_trans h.roSize (Nat.add_le_add hOff hOn)
    prinLen := Nat.le_trans h.prinLen hOn
    spkLen := Nat.le_trans h.spkLen hOn
    opkLen := Nat.le_trans h.opkLen hOn
    sessLen := Nat.le_trans h.sessLen hOn
    respLen := Nat.le_trans h.respLen hOn
    usedOpkLen := Nat.le_trans h.usedOpkLen hOn
    usedNoLen := Nat.le_trans h.usedNoLen hOn
    seenLen := Nat.le_trans h.seenLen hOn
    advLen := Nat.le_trans h.advLen hOn
    recvLen := Nat.le_trans h.recvLen hOn
    sendLe := Nat.le_trans h.sendLe hOn }

private theorem fits_of_le_pow32 {w n : Nat} (hw : 64 ≤ w) (hn : n ≤ 2 ^ 32) : Fits w n :=
  Nat.lt_of_le_of_lt hn (Nat.lt_of_lt_of_le (by decide : 2 ^ 32 < 2 ^ 64)
    (Nat.pow_le_pow_right (by decide) hw))

theorem drKeyToFVal_fitsW {w maxB : Nat} (hw : 64 ≤ w) (hB : Fits w maxB) {dk : DRKey}
    (h1 : dk.rootKey.length ≤ maxB) (h2 : dk.chainKey.length ≤ maxB) (h3 : dk.pqrKey.length ≤ maxB) :
    (drKeyToFVal dk).fitsW w := by
  have f2 := fits_of_le_pow32 hw (by decide : 2 ≤ 2 ^ 32)
  exact ⟨f2, Nat.lt_of_le_of_lt h1 hB, ⟨f2, Nat.lt_of_le_of_lt h2 hB, Nat.lt_of_le_of_lt h3 hB, trivial⟩, trivial⟩

theorem sessionIdToFVal_fitsW {S : Setup} {w : Nat} (hw : 64 ≤ w) (hS : SetupFits32 S)
    (sid : SessionId S) : (sessionIdToFVal sid).fitsW w := by
  have f3 := fits_of_le_pow32 hw (by decide : 3 ≤ 2 ^ 32)
  have f2 := fits_of_le_pow32 hw (by decide : 2 ≤ 2 ^ 32)
  cases sid with
  | sendOPK u i =>
      exact ⟨fits_of_le_pow32 hw (by decide : 0 ≤ 2 ^ 32), f2,
        fits_of_le_pow32 hw (Nat.le_of_lt (Nat.lt_of_lt_of_le u.isLt hS.1)),
        fits_of_le_pow32 hw (Nat.le_of_lt (Nat.lt_of_lt_of_le i.isLt hS.2.2.2.2.1)), trivial⟩
  | sendNoOPK u i =>
      exact ⟨fits_of_le_pow32 hw (by decide : 1 ≤ 2 ^ 32), f2,
        fits_of_le_pow32 hw (Nat.le_of_lt (Nat.lt_of_lt_of_le u.isLt hS.1)),
        fits_of_le_pow32 hw (Nat.le_of_lt (Nat.lt_of_lt_of_le i.isLt hS.2.2.2.2.2)), trivial⟩
  | recvOPK k j o =>
      exact ⟨f2, f2, fits_of_le_pow32 hw (Nat.le_of_lt (Nat.lt_of_lt_of_le k.isLt hS.1)),
        ⟨f2, fits_of_le_pow32 hw (Nat.le_of_lt (Nat.lt_of_lt_of_le j.isLt hS.2.1)),
          fits_of_le_pow32 hw (Nat.le_of_lt (Nat.lt_of_lt_of_le o.isLt hS.2.2.1)), trivial⟩, trivial⟩
  | recvNoOPK k j l =>
      exact ⟨f3, f2, fits_of_le_pow32 hw (Nat.le_of_lt (Nat.lt_of_lt_of_le k.isLt hS.1)),
        ⟨f2, fits_of_le_pow32 hw (Nat.le_of_lt (Nat.lt_of_lt_of_le j.isLt hS.2.1)),
          fits_of_le_pow32 hw (Nat.le_of_lt (Nat.lt_of_lt_of_le l.isLt hS.2.2.2.1)), trivial⟩, trivial⟩

theorem preKeyBundleToFVal_fitsW {w maxB : Nat} (hw : 64 ≤ w) (hB : Fits w maxB)
    {b : PreKeyBundleInput} (hb : bundleBytesLe maxB b) : (preKeyBundleToFVal b).fitsW w := by
  have f2 := fits_of_le_pow32 hw (by decide : 2 ≤ 2 ^ 32)
  have fU : ∀ u : UInt32, Fits w u.toNat := fun u => fits_of_le_pow32 hw (Nat.le_of_lt u.toBitVec.isLt)
  have hOpt : (FunVM.Lib.Crypto.optToFVal (fun p : UInt32 × Bytes => FVal.tuple [.nat p.1.toNat, .bytes p.2]) b.opkB?).fitsW w := by
    cases hO : b.opkB? with
    | none => exact ⟨fits_of_le_pow32 hw (by decide : 0 ≤ 2 ^ 32), trivial⟩
    | some p => exact ⟨fits_of_le_pow32 hw (by decide : 1 ≤ 2 ^ 32), f2, fU p.1, Nat.lt_of_le_of_lt (hb.2.2.2.1 p hO) hB, trivial⟩
  exact ⟨f2, Nat.lt_of_le_of_lt hb.1 hB, ⟨f2, fU b.spkId, ⟨f2, Nat.lt_of_le_of_lt hb.2.1 hB,
    ⟨f2, Nat.lt_of_le_of_lt hb.2.2.1 hB, ⟨f2, hOpt, ⟨f2, fU b.pqspkId,
      ⟨f2, Nat.lt_of_le_of_lt hb.2.2.2.2.1 hB, Nat.lt_of_le_of_lt hb.2.2.2.2.2 hB, trivial⟩,
      trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩

private theorem avl_height_le_size : ∀ (t : AvlTree), t.wf → t.height ≤ t.size
  | .empty, _ => Nat.le_refl 0
  | .node _ _ _ l r, hwf => by
      have hl := avl_height_le_size l hwf.1
      have hr := avl_height_le_size r hwf.2.1
      have hh := hwf.2.2.2.2.1
      simp only [AvlTree.height, AvlTree.size] at hl hr hh ⊢
      rw [hh, Nat.add_assoc]
      exact Nat.add_le_add_left
        (Nat.max_le.mpr ⟨Nat.le_trans hl (Nat.le_add_right _ _), Nat.le_trans hr (Nat.le_add_left _ _)⟩) 1

theorem shcrVMStateToFVal_fitsW {S : Setup} {mOn mOff maxB w : Nat} {vs : ShcrVMState S}
    (hw : 64 ≤ w) (hS : SetupFits32 S) (hB : Fits w maxB) (hM : Fits w (mOn + mOff + 1))
    (hInv : ShcrVMInv S mOn mOff maxB vs) : (shcrVMStateToFVal vs).fitsW w := by
  have f15 := fits_of_le_pow32 hw (by decide : 15 ≤ 2 ^ 32)
  have f13 := fits_of_le_pow32 hw (by decide : 13 ≤ 2 ^ 32)
  have f6 := fits_of_le_pow32 hw (by decide : 6 ≤ 2 ^ 32)
  have f5 := fits_of_le_pow32 hw (by decide : 5 ≤ 2 ^ 32)
  have f4 := fits_of_le_pow32 hw (by decide : 4 ≤ 2 ^ 32)
  have f3 := fits_of_le_pow32 hw (by decide : 3 ≤ 2 ^ 32)
  have f1 := fits_of_le_pow32 hw (by decide : 1 ≤ 2 ^ 32)
  have f0 := fits_of_le_pow32 hw (by decide : 0 ≤ 2 ^ 32)
  have fU : ∀ u : UInt32, Fits w u.toNat := fun u => fits_of_le_pow32 hw (Nat.le_of_lt u.toBitVec.isLt)
  have h32B : 32 ≤ maxB := Nat.le_trans (Nat.le_of_ble_eq_true (rfl)) hInv.maxBGe
  have hOnM : mOn ≤ mOn + mOff + 1 := Nat.le_trans (Nat.le_add_right mOn mOff) (Nat.le_succ _)
  have hRoH : Fits w vs.roTree.height :=
    Nat.lt_of_le_of_lt (Nat.le_trans (avl_height_le_size vs.roTree hInv.roWf)
      (Nat.le_trans hInv.roSize (Nat.add_comm mOff mOn ▸ Nat.le_succ (mOn + mOff)))) hM
  have hRoFits : vs.roTree.toFVal.fitsW w :=
    AvlTree.toFVal_fitsW f5 hInv.roWf hRoH (hInv.roAllKV.mono fun k v ⟨hk, dk, hdk, h1, h2, h3⟩ =>
      ⟨Nat.lt_of_le_of_lt hk hB, hdk ▸ drKeyToFVal_fitsW hw hB
        (h1 ▸ h32B) (h2 ▸ h32B) (h3 ▸ h32B)⟩)
  refine ⟨f15, trivial, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hRoFits, ?_,
    Nat.lt_of_le_of_lt (Nat.le_trans hInv.spkLen hOnM) hM,
    Nat.lt_of_le_of_lt (Nat.le_trans hInv.sendLe hOnM) hM, ?_, ?_, trivial⟩
  · change FVal.fitsWList w _; rw [FVal.fitsWList_iff]; intro v hv; simp only [List.mem_map] at hv; rcases hv with ⟨p, hp, rfl⟩
    have hb := hInv.prinBytes p hp
    exact ⟨f4, fits_of_le_pow32 hw (Nat.le_of_lt (Nat.lt_of_lt_of_le (hInv.prinKeys.2 p hp) hS.1)),
      Nat.lt_of_le_of_lt hb.1 hB, Nat.lt_of_le_of_lt hb.2 hB, trivial, trivial⟩
  · change FVal.fitsWList w _; rw [FVal.fitsWList_iff]; intro v hv; simp only [List.mem_map] at hv; rcases hv with ⟨p, hp, rfl⟩
    have hb := hInv.spkBytes p hp; have hk := hInv.spkKeys.2 p hp
    exact ⟨f6, fits_of_le_pow32 hw (Nat.le_of_lt (Nat.lt_of_lt_of_le hk.1 hS.1)),
      fits_of_le_pow32 hw (Nat.le_of_lt (Nat.lt_of_lt_of_le hk.2 hS.2.1)),
      Nat.lt_of_le_of_lt hb.1 hB, Nat.lt_of_le_of_lt hb.2.1 hB,
      Nat.lt_of_le_of_lt hb.2.2.1 hB, Nat.lt_of_le_of_lt hb.2.2.2 hB, trivial⟩
  · change FVal.fitsWList w _; rw [FVal.fitsWList_iff]; intro v hv; simp only [List.mem_map] at hv; rcases hv with ⟨p, hp, rfl⟩
    have hb := hInv.opkBytes p hp; have hk := hInv.opkKeys.2 p hp
    exact ⟨f6, fits_of_le_pow32 hw (Nat.le_of_lt (Nat.lt_of_lt_of_le hk.1 hS.1)),
      fits_of_le_pow32 hw (Nat.le_of_lt (Nat.lt_of_lt_of_le hk.2.1 hS.2.1)),
      fits_of_le_pow32 hw (Nat.le_of_lt (Nat.lt_of_lt_of_le hk.2.2 hS.2.2.1)),
      Nat.lt_of_le_of_lt hb.1 hB, Nat.lt_of_le_of_lt hb.2 hB, trivial, trivial⟩
  · change FVal.fitsWList w _; rw [FVal.fitsWList_iff]; intro v hv; simp only [List.mem_map] at hv; rcases hv with ⟨s, hs, rfl⟩
    have hb := hInv.sessBytes s hs
    have hOpk : (FunVM.Lib.Crypto.optToFVal FVal.bytes s.peerOpkPk?).fitsW w := by
      cases hO : s.peerOpkPk? with | none => exact ⟨f0, trivial⟩ | some pk => exact ⟨f1, Nat.lt_of_le_of_lt (hb.2.2.1 pk hO) hB⟩
    exact ⟨f13, sessionIdToFVal_fitsW hw hS s.sid, Nat.lt_of_le_of_lt hb.1 hB, Nat.lt_of_le_of_lt hb.2.1 hB,
      hOpk, Nat.lt_of_le_of_lt hb.2.2.2.1 hB, Nat.lt_of_le_of_lt hb.2.2.2.2.1 hB,
      Nat.lt_of_le_of_lt hb.2.2.2.2.2.1 hB, Nat.lt_of_le_of_lt hb.2.2.2.2.2.2.1 hB, trivial,
      drKeyToFVal_fitsW hw hB hb.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.2.1,
      drKeyToFVal_fitsW hw hB hb.2.2.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.2.2.2.2,
      trivial, trivial, trivial⟩
  · change FVal.fitsWList w _; rw [FVal.fitsWList_iff]; intro v hv; simp only [List.mem_map] at hv; rcases hv with ⟨r, hr, rfl⟩
    have hb := hInv.respBytes r hr
    have hOpk : (FunVM.Lib.Crypto.optToFVal FVal.bytes r.opkPk?).fitsW w := by
      cases hO : r.opkPk? with | none => exact ⟨f0, trivial⟩ | some pk => exact ⟨f1, Nat.lt_of_le_of_lt (hb.2.2.1 pk hO) hB⟩
    exact ⟨f13, sessionIdToFVal_fitsW hw hS r.sid, Nat.lt_of_le_of_lt hb.1 hB, Nat.lt_of_le_of_lt hb.2.1 hB,
      hOpk, Nat.lt_of_le_of_lt hb.2.2.2.1 hB, Nat.lt_of_le_of_lt hb.2.2.2.2.1 hB,
      Nat.lt_of_le_of_lt hb.2.2.2.2.2.1 hB, Nat.lt_of_le_of_lt hb.2.2.2.2.2.2.1 hB, trivial,
      drKeyToFVal_fitsW hw hB hb.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.2.1,
      drKeyToFVal_fitsW hw hB hb.2.2.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.2.2.2.2,
      trivial, trivial, trivial⟩
  · change FVal.fitsWList w _; rw [FVal.fitsWList_iff]; intro v hv; simp only [List.mem_map] at hv; rcases hv with ⟨t, ht, rfl⟩
    have hk := hInv.usedOpkKeys t ht
    exact ⟨f3, fits_of_le_pow32 hw (Nat.le_of_lt (Nat.lt_of_lt_of_le hk.1 hS.1)),
      fits_of_le_pow32 hw (Nat.le_of_lt (Nat.lt_of_lt_of_le hk.2.1 hS.2.1)),
      fits_of_le_pow32 hw (Nat.le_of_lt (Nat.lt_of_lt_of_le hk.2.2 hS.2.2.1)), trivial⟩
  · change FVal.fitsWList w _; rw [FVal.fitsWList_iff]; intro v hv; simp only [List.mem_map] at hv; rcases hv with ⟨t, ht, rfl⟩
    have hk := hInv.usedNoKeys t ht
    exact ⟨f3, fits_of_le_pow32 hw (Nat.le_of_lt (Nat.lt_of_lt_of_le hk.1 hS.1)),
      fits_of_le_pow32 hw (Nat.le_of_lt (Nat.lt_of_lt_of_le hk.2.1 hS.2.1)),
      fits_of_le_pow32 hw (Nat.le_of_lt (Nat.lt_of_lt_of_le hk.2.2 hS.2.2.2.1)), trivial⟩
  · change FVal.fitsWList w _; rw [FVal.fitsWList_iff]; intro v hv; simp only [List.mem_map] at hv; rcases hv with ⟨t, ht, rfl⟩
    exact ⟨f4, fits_of_le_pow32 hw (Nat.le_of_lt (Nat.lt_of_lt_of_le (hInv.seenKeys t ht) hS.1)),
      fU t.2.1, fU t.2.2.1, Nat.lt_of_le_of_lt (hInv.seenBytes t ht) hB, trivial⟩
  · change FVal.fitsWList w _; rw [FVal.fitsWList_iff]; intro v hv; simp only [List.mem_map] at hv; rcases hv with ⟨p, hp, rfl⟩
    exact Nat.lt_of_le_of_lt (hInv.advBytes p hp) hB
  · change FVal.fitsWList w _; rw [FVal.fitsWList_iff]; intro v hv; simp only [List.mem_map] at hv; rcases hv with ⟨r, hr, rfl⟩
    exact Nat.lt_of_le_of_lt (hInv.recvBytes r hr) hB
  · have hm := hInv.metaBytes
    have hP : (FunVM.Lib.Crypto.optToFVal pausedToFVal vs.paused?).fitsW w := by
      cases hOp : vs.paused? with
      | none => exact ⟨f0, trivial⟩
      | some p =>
          have hp := hInv.pausedOk p hOp
          exact ⟨f1, f3, sessionIdToFVal_fitsW hw hS p.1, preKeyBundleToFVal_fitsW hw hB hp.1,
            ⟨f4, fits_of_le_pow32 hw (Nat.le_of_lt (Nat.lt_of_lt_of_le hp.2.1 hS.1)),
              Nat.lt_of_le_of_lt hp.2.2.1 hB, Nat.lt_of_le_of_lt hp.2.2.2.1 hB, trivial, trivial⟩, trivial⟩
    exact ⟨f6, Nat.lt_of_le_of_lt hm.1 hB, Nat.lt_of_le_of_lt hm.2.1 hB,
      Nat.lt_of_le_of_lt hm.2.2.1 hB, hP, Nat.lt_of_le_of_lt hm.2.2.2.1 hB,
      Nat.lt_of_le_of_lt hm.2.2.2.2 hB, trivial⟩

/-! ## 4. Algebraic `Nat` & `FCost` Bound Combinators -/

theorem nat_le_ble {a b : Nat} (h : Nat.ble a b = true) : a ≤ b := Nat.le_of_ble_eq_true h

theorem nat_add_le_ble {a b A B C : Nat} (ha : a ≤ A) (hb : b ≤ B)
    (h : Nat.ble (A + B) C = true) : a + b ≤ C :=
  Nat.le_trans (Nat.add_le_add ha hb) (Nat.le_of_ble_eq_true h)

theorem nat_add3_le_ble {a b c A B C D : Nat} (ha : a ≤ A) (hb : b ≤ B) (hc : c ≤ C)
    (h : Nat.ble (A + B + C) D = true) : a + b + c ≤ D :=
  Nat.le_trans (Nat.add_le_add (Nat.add_le_add ha hb) hc) (Nat.le_of_ble_eq_true h)

theorem nat_zero_add_eq {a b : Nat} (ha : a = 0) (hb : b = 0) : a + b = 0 := by
  rw [ha, hb]

theorem nat_lin_mono {x a b a' b' n m : Nat} (hx : x ≤ a * n + b) (hnm : n ≤ m)
    (ha : Nat.ble a a' = true) (hb : Nat.ble b b' = true) : x ≤ a' * m + b' :=
  Nat.le_trans hx (Nat.add_le_add
    (Nat.mul_le_mul (Nat.le_of_ble_eq_true ha) hnm) (Nat.le_of_ble_eq_true hb))

theorem nat_const_le_lin {x k a b m : Nat} (hx : x ≤ k) (hb : Nat.ble k b = true) :
    x ≤ a * m + b :=
  Nat.le_trans hx (Nat.le_trans (Nat.le_of_ble_eq_true hb) (Nat.le_add_left b (a * m)))

theorem nat_const_add_lin {k x a b b' m : Nat} (hx : x ≤ a * m + b)
    (hb : Nat.ble (k + b) b' = true) : k + x ≤ a * m + b' :=
  Nat.le_trans (Nat.add_le_add_left hx k)
    (by rw [Nat.add_left_comm]; exact Nat.add_le_add_left (Nat.le_of_ble_eq_true hb) _)

theorem nat_lin_add_const {x k a b b' m : Nat} (hx : x ≤ a * m + b)
    (hb : Nat.ble (b + k) b' = true) : x + k ≤ a * m + b' :=
  Nat.le_trans (Nat.add_le_add_right hx k)
    (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (Nat.le_of_ble_eq_true hb) _)

theorem nat_lin_add {x y a1 b1 a2 b2 a' b' m : Nat}
    (hx : x ≤ a1 * m + b1) (hy : y ≤ a2 * m + b2)
    (ha : Nat.ble (a1 + a2) a' = true) (hb : Nat.ble (b1 + b2) b' = true) :
    x + y ≤ a' * m + b' := by
  have h1 := Nat.add_le_add hx hy
  rw [Nat.add_assoc, Nat.add_left_comm b1 (a2 * m), ← Nat.add_assoc, ← Nat.add_mul] at h1
  exact Nat.le_trans h1 (Nat.add_le_add
    (Nat.mul_le_mul_right m (Nat.le_of_ble_eq_true ha)) (Nat.le_of_ble_eq_true hb))

theorem nat_lin_step {x y k a b n : Nat} (hx : x ≤ k) (hy : y ≤ a * n + b)
    (hk : Nat.ble k a = true) : x + y ≤ a * (n + 1) + b := by
  have h := Nat.add_le_add (Nat.le_trans hx (Nat.le_of_ble_eq_true hk)) hy
  rw [Nat.mul_succ, Nat.add_right_comm, Nat.add_comm (a * n + b) a]
  exact h

theorem nat_lin2_add {x y p1 a1 b1 p2 a2 b2 p' a' b' U m : Nat}
    (hx : x ≤ p1 * U + a1 * m + b1) (hy : y ≤ p2 * U + a2 * m + b2)
    (hp : Nat.ble (p1 + p2) p' = true) (ha : Nat.ble (a1 + a2) a' = true)
    (hb : Nat.ble (b1 + b2) b' = true) :
    x + y ≤ p' * U + a' * m + b' := by
  have h1 := Nat.add_le_add hx hy
  have hEq : (p1 * U + a1 * m + b1) + (p2 * U + a2 * m + b2) =
      (p1 + p2) * U + (a1 + a2) * m + (b1 + b2) := by
    rw [Nat.add_mul, Nat.add_mul]
    simp only [Nat.add_assoc]
    rw [Nat.add_left_comm b1 (p2 * U), Nat.add_left_comm (a1 * m) (p2 * U),
      Nat.add_left_comm b1 (a2 * m)]
  rw [hEq] at h1
  exact Nat.le_trans h1 (Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul_right U (Nat.le_of_ble_eq_true hp))
      (Nat.mul_le_mul_right m (Nat.le_of_ble_eq_true ha)))
    (Nat.le_of_ble_eq_true hb))

theorem nat_lin2_mono {x p a b p' a' b' U n m : Nat}
    (hx : x ≤ p * U + a * n + b) (hnm : n ≤ m)
    (hp : Nat.ble p p' = true) (ha : Nat.ble a a' = true) (hb : Nat.ble b b' = true) :
    x ≤ p' * U + a' * m + b' :=
  Nat.le_trans hx (Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul_right U (Nat.le_of_ble_eq_true hp))
      (Nat.mul_le_mul (Nat.le_of_ble_eq_true ha) hnm))
    (Nat.le_of_ble_eq_true hb))

theorem fuel_succ_of_add_le {n fuel : Nat} (h : n + 1 ≤ fuel) :
    ∃ f, fuel = f + 1 ∧ n ≤ f :=
  match fuel, h with
  | f + 1, h => ⟨f, rfl, Nat.le_of_succ_le_succ h⟩

theorem fuel_succ_of_pos {fuel : Nat} (h : 1 ≤ fuel) : ∃ f, fuel = f + 1 :=
  match fuel, h with
  | f + 1, _ => ⟨f, rfl⟩

theorem le_maxB_of_le_pow14 {n maxB : Nat} (hB : 2 ^ 17 ≤ maxB) (hn : n ≤ 2 ^ 14) :
    n ≤ maxB :=
  Nat.le_trans hn (Nat.le_trans (Nat.le_of_ble_eq_true (rfl)) hB)

theorem le_maxB_of_eq_32 {n maxB : Nat} (hB : 2 ^ 17 ≤ maxB) (hn : n = 32) : n ≤ maxB :=
  hn ▸ Nat.le_trans (Nat.le_of_ble_eq_true (rfl)) hB

theorem le_maxB_of_eq_64 {n maxB : Nat} (hB : 2 ^ 17 ≤ maxB) (hn : n = 64) : n ≤ maxB :=
  hn ▸ Nat.le_trans (Nat.le_of_ble_eq_true (rfl)) hB

theorem nat_add_k_l {k x X b : Nat} (hx : x ≤ X + b) : k + x ≤ X + (k + b) := by
  rw [Nat.add_left_comm X k b]; exact Nat.add_le_add_left hx k

theorem nat_add_k_r {k x X b : Nat} (hx : x ≤ X + b) : x + k ≤ X + (b + k) := by
  rw [← Nat.add_assoc]; exact Nat.add_le_add_right hx k

theorem nat_add_le_k_l {k c x X b : Nat} (hk : k ≤ c) (hx : x ≤ X + b) :
    k + x ≤ X + (c + b) :=
  Nat.le_trans (Nat.add_le_add_right hk x) (nat_add_k_l hx)

theorem nat_add_le_k_r {x k c X b : Nat} (hx : x ≤ X + b) (hk : k ≤ c) :
    x + k ≤ X + (b + c) :=
  Nat.le_trans (Nat.add_le_add_left hk x) (nat_add_k_r hx)

theorem nat_lin1_add {x y a1 b1 a2 b2 m : Nat}
    (hx : x ≤ a1 * m + b1) (hy : y ≤ a2 * m + b2) :
    x + y ≤ (a1 + a2) * m + (b1 + b2) := by
  have h := Nat.add_le_add hx hy
  rw [Nat.add_assoc, Nat.add_left_comm b1 (a2 * m), ← Nat.add_assoc, ← Nat.add_mul] at h
  exact h

theorem nat_lin2_plus {x y p1 a1 b1 p2 a2 b2 U m : Nat}
    (hx : x ≤ p1 * U + a1 * m + b1) (hy : y ≤ p2 * U + a2 * m + b2) :
    x + y ≤ (p1 + p2) * U + (a1 + a2) * m + (b1 + b2) :=
  nat_lin2_add hx hy (Nat.ble_self_eq_true _) (Nat.ble_self_eq_true _) (Nat.ble_self_eq_true _)

theorem nat_lin3_add {x y p1 a1 d1 b1 p2 a2 d2 b2 U m M : Nat}
    (hx : x ≤ p1 * U + a1 * m + d1 * M + b1) (hy : y ≤ p2 * U + a2 * m + d2 * M + b2) :
    x + y ≤ (p1 + p2) * U + (a1 + a2) * m + (d1 + d2) * M + (b1 + b2) := by
  have h := Nat.add_le_add hx hy
  have hEq : (p1 * U + a1 * m + d1 * M + b1) + (p2 * U + a2 * m + d2 * M + b2) =
      (p1 + p2) * U + (a1 + a2) * m + (d1 + d2) * M + (b1 + b2) := by
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
    simp only [Nat.add_assoc]
    rw [Nat.add_left_comm b1 (p2 * U), Nat.add_left_comm (d1 * M) (p2 * U),
      Nat.add_left_comm (a1 * m) (p2 * U),
      Nat.add_left_comm b1 (a2 * m), Nat.add_left_comm (d1 * M) (a2 * m),
      Nat.add_left_comm b1 (d2 * M)]
  exact hEq ▸ h

theorem nat_lin3_mono {x p a d b p' a' d' b' U m M : Nat}
    (hx : x ≤ p * U + a * m + d * M + b)
    (hp : Nat.ble p p' = true) (ha : Nat.ble a a' = true)
    (hd : Nat.ble d d' = true) (hb : Nat.ble b b' = true) :
    x ≤ p' * U + a' * m + d' * M + b' :=
  Nat.le_trans hx (Nat.add_le_add
    (Nat.add_le_add
      (Nat.add_le_add (Nat.mul_le_mul_right U (Nat.le_of_ble_eq_true hp))
        (Nat.mul_le_mul_right m (Nat.le_of_ble_eq_true ha)))
      (Nat.mul_le_mul_right M (Nat.le_of_ble_eq_true hd)))
    (Nat.le_of_ble_eq_true hb))

theorem nat_of_lin_to_u {x U a b m : Nat} (hx : x ≤ a * m + b) :
    x ≤ U + a * m + b :=
  Nat.le_trans hx (Nat.add_le_add_right (Nat.le_add_left (a * m) U) b)

theorem nat_lin_to_lin2_a {x a b U m : Nat} (hx : x ≤ a * m + b) :
    x ≤ 0 * U + a * m + b := by
  simpa only [Nat.zero_mul, Nat.zero_add] using hx

theorem nat_lin_to_lin2_p {x p b U m : Nat} (hx : x ≤ p * U + b) :
    x ≤ p * U + 0 * m + b := by
  simpa only [Nat.zero_mul, Nat.add_zero] using hx

theorem nat_lin2_to_lin3_pa {x p a b U m M : Nat} (hx : x ≤ p * U + a * m + b) :
    x ≤ p * U + a * m + 0 * M + b := by
  simpa only [Nat.zero_mul, Nat.add_zero] using hx

theorem nat_lin2_to_lin3_pd {x p d b U m M : Nat} (hx : x ≤ p * U + d * M + b) :
    x ≤ p * U + 0 * m + d * M + b := by
  simpa only [Nat.zero_mul, Nat.add_zero] using hx

/-! ## 5. Reflected Polynomial Checker (`NExpr`), `CostLe`, `RegMap` Symbolic Evaluator, & Shared `EvalOk` Combinators -/

inductive NExpr where
  | c : Nat → NExpr
  | v : Nat → NExpr
  | add : NExpr → NExpr → NExpr
  | mul : NExpr → NExpr → NExpr

abbrev nv (i : Nat) : NExpr := .v i
instance : Add NExpr := ⟨.add⟩
instance : Mul NExpr := ⟨.mul⟩
instance {n : Nat} : OfNat NExpr n := ⟨.c n⟩

@[expose] def natAt : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, i + 1 => natAt xs i

@[expose] def NExpr.eval (vs : List Nat) : NExpr → Nat
  | .c n => n
  | .v i => natAt vs i
  | .add a b => a.eval vs + b.eval vs
  | .mul a b => a.eval vs * b.eval vs

@[expose] def nmonEq : List Nat → List Nat → Bool
  | [], [] => true
  | x :: xs, y :: ys => Nat.beq x y && nmonEq xs ys
  | _, _ => false

@[expose] def nmonInsert (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => match Nat.ble x y with | true => x :: y :: ys | false => y :: nmonInsert x ys

@[expose] def nmonMul : List Nat → List Nat → List Nat
  | [], ys => ys
  | x :: xs, ys => nmonInsert x (nmonMul xs ys)

@[expose] def npolyAddTerm (m : List Nat) (c : Nat) : List (List Nat × Nat) → List (List Nat × Nat)
  | [] => match Nat.beq c 0 with | true => [] | false => [(m, c)]
  | (m', c') :: rest => match nmonEq m m' with
      | true => (m', c + c') :: rest
      | false => (m', c') :: npolyAddTerm m c rest

@[expose] def npolyAdd : List (List Nat × Nat) → List (List Nat × Nat) → List (List Nat × Nat)
  | [], q => q
  | (m, c) :: p, q => npolyAddTerm m c (npolyAdd p q)

@[expose] def npolyMulTerm (m : List Nat) (c : Nat) : List (List Nat × Nat) → List (List Nat × Nat)
  | [] => []
  | (m', c') :: q => npolyAddTerm (nmonMul m m') (c * c') (npolyMulTerm m c q)

@[expose] def npolyMul : List (List Nat × Nat) → List (List Nat × Nat) → List (List Nat × Nat)
  | [], _ => []
  | (m, c) :: p, q => npolyAdd (npolyMulTerm m c q) (npolyMul p q)

@[expose] def NExpr.norm : NExpr → List (List Nat × Nat)
  | .c n => match Nat.beq n 0 with | true => [] | false => [([], n)]
  | .v i => [([i], 1)]
  | .add a b => npolyAdd a.norm b.norm
  | .mul a b => npolyMul a.norm b.norm

@[expose] def npolySubTerm (m : List Nat) (c : Nat) : List (List Nat × Nat) → Option (List (List Nat × Nat))
  | [] => match Nat.beq c 0 with | true => some [] | false => none
  | (m', c') :: rest => match nmonEq m m' with
      | true => match Nat.ble c c' with | true => some ((m', c' - c) :: rest) | false => none
      | false => match npolySubTerm m c rest with | some r' => some ((m', c') :: r') | none => none

@[expose] def npolySubAll : List (List Nat × Nat) → List (List Nat × Nat) → Option (List (List Nat × Nat))
  | [], q => some q
  | (m, c) :: p, q => match npolySubTerm m c q with | some q' => npolySubAll p q' | none => none

@[expose] def nexprLeCheck (lhs rhs : NExpr) : Bool := (npolySubAll lhs.norm rhs.norm).isSome

private def nmonEval (vs : List Nat) : List Nat → Nat
  | [] => 1
  | i :: ms => natAt vs i * nmonEval vs ms

private def npolyEval (vs : List Nat) : List (List Nat × Nat) → Nat
  | [] => 0
  | (m, c) :: p => c * nmonEval vs m + npolyEval vs p

private theorem nmonEq_eq : ∀ {a b : List Nat}, nmonEq a b = true → a = b
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
      simp only [nmonEq, Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1, nmonEq_eq h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [nmonEq] at h

private theorem nmonEval_insert (vs : List Nat) (x : Nat) : ∀ ms, nmonEval vs (nmonInsert x ms) = natAt vs x * nmonEval vs ms
  | [] => rfl
  | y :: ys => by
      simp only [nmonInsert]
      cases Nat.ble x y with
      | true => rfl
      | false =>
          simp only [nmonEval, nmonEval_insert vs x ys]
          rw [Nat.mul_left_comm]

private theorem nmonEval_mul (vs : List Nat) : ∀ a b, nmonEval vs (nmonMul a b) = nmonEval vs a * nmonEval vs b
  | [], b => by simp [nmonMul, nmonEval]
  | x :: xs, b => by simp only [nmonMul, nmonEval, nmonEval_insert, nmonEval_mul vs xs b, Nat.mul_assoc]

private theorem npolyEval_addTerm (vs : List Nat) (m : List Nat) (c : Nat) :
    ∀ p, npolyEval vs (npolyAddTerm m c p) = c * nmonEval vs m + npolyEval vs p
  | [] => by
      simp only [npolyAddTerm]
      cases hc : Nat.beq c 0 with
      | true => rw [Nat.eq_of_beq_eq_true hc]; simp [npolyEval]
      | false => simp [npolyEval]
  | (m', c') :: rest => by
      simp only [npolyAddTerm]
      cases hm : nmonEq m m' with
      | true =>
          rw [nmonEq_eq hm]
          simp only [npolyEval, Nat.add_mul, Nat.add_assoc]
      | false =>
          simp only [npolyEval, npolyEval_addTerm vs m c rest, Nat.add_left_comm]

private theorem npolyEval_add (vs : List Nat) : ∀ p q, npolyEval vs (npolyAdd p q) = npolyEval vs p + npolyEval vs q
  | [], q => by simp [npolyAdd, npolyEval]
  | (m, c) :: p, q => by simp only [npolyAdd, npolyEval, npolyEval_addTerm, npolyEval_add vs p q, Nat.add_assoc]

private theorem npolyEval_mulTerm (vs : List Nat) (m : List Nat) (c : Nat) :
    ∀ q, npolyEval vs (npolyMulTerm m c q) = c * nmonEval vs m * npolyEval vs q
  | [] => by simp [npolyMulTerm, npolyEval]
  | (m', c') :: q => by
      simp only [npolyMulTerm, npolyEval, npolyEval_addTerm, npolyEval_mulTerm vs m c q,
        nmonEval_mul, Nat.mul_add]
      congr 1
      rw [Nat.mul_assoc c c', Nat.mul_left_comm c' (nmonEval vs m), ← Nat.mul_assoc c, ← Nat.mul_assoc]

private theorem npolyEval_mul (vs : List Nat) : ∀ p q, npolyEval vs (npolyMul p q) = npolyEval vs p * npolyEval vs q
  | [], q => by simp [npolyMul, npolyEval]
  | (m, c) :: p, q => by simp only [npolyMul, npolyEval, npolyEval_add, npolyEval_mulTerm, npolyEval_mul vs p q, Nat.add_mul]

private theorem npolyEval_norm (vs : List Nat) : ∀ e : NExpr, npolyEval vs e.norm = e.eval vs
  | .c n => by
      simp only [NExpr.norm, NExpr.eval]
      cases hn : Nat.beq n 0 with
      | true => exact (Nat.eq_of_beq_eq_true hn).symm
      | false => simp [npolyEval, nmonEval]
  | .v i => by simp [NExpr.norm, NExpr.eval, npolyEval, nmonEval]
  | .add a b => by simp only [NExpr.norm, NExpr.eval, npolyEval_add, npolyEval_norm]
  | .mul a b => by simp only [NExpr.norm, NExpr.eval, npolyEval_mul, npolyEval_norm]

private theorem npolySubTerm_sound (vs : List Nat) (m : List Nat) (c : Nat) :
    ∀ {q q' : List (List Nat × Nat)}, npolySubTerm m c q = some q' →
      c * nmonEval vs m + npolyEval vs q' = npolyEval vs q
  | [], q', h => by
      simp only [npolySubTerm] at h
      cases hc : Nat.beq c 0 with
      | true =>
          simp only [hc, Option.some.injEq] at h; subst h
          rw [Nat.eq_of_beq_eq_true hc]; simp [npolyEval]
      | false => simp [hc] at h
  | (m', c') :: rest, q', h => by
      simp only [npolySubTerm] at h
      cases hm : nmonEq m m' with
      | true =>
          simp only [hm] at h
          cases hle : Nat.ble c c' with
          | true =>
              simp only [hle, Option.some.injEq] at h; subst h
              rw [nmonEq_eq hm]
              simp only [npolyEval, ← Nat.add_assoc, ← Nat.add_mul,
                Nat.add_sub_of_le (Nat.le_of_ble_eq_true hle)]
          | false => simp [hle] at h
      | false =>
          simp only [hm] at h
          cases hsub : npolySubTerm m c rest with
          | none => simp [hsub] at h
          | some r' =>
              simp only [hsub, Option.some.injEq] at h; subst h
              rw [npolyEval, npolyEval, Nat.add_left_comm, npolySubTerm_sound vs m c hsub]

private theorem npolySubAll_sound (vs : List Nat) :
    ∀ {p q q' : List (List Nat × Nat)}, npolySubAll p q = some q' →
      npolyEval vs p + npolyEval vs q' = npolyEval vs q
  | [], q, q', h => by simp only [npolySubAll, Option.some.injEq] at h; subst h; simp [npolyEval]
  | (m, c) :: p, q, q', h => by
      simp only [npolySubAll] at h
      cases h1 : npolySubTerm m c q with
      | none => simp [h1] at h
      | some q1 =>
          simp only [h1] at h
          simp only [npolyEval, Nat.add_assoc, npolySubAll_sound vs h, npolySubTerm_sound vs m c h1]

theorem NExpr.le_of_check (vs : List Nat) (lhs rhs : NExpr) (h : nexprLeCheck lhs rhs = true := by rfl) :
    lhs.eval vs ≤ rhs.eval vs := by
  simp only [nexprLeCheck, Option.isSome_iff_exists] at h
  rcases h with ⟨q', hq⟩
  rw [← npolyEval_norm vs lhs, ← npolyEval_norm vs rhs, ← npolySubAll_sound vs hq]
  exact Nat.le_add_right _ _

theorem NExpr.eq_of_check (vs : List Nat) (lhs rhs : NExpr)
    (h1 : nexprLeCheck lhs rhs = true := by rfl) (h2 : nexprLeCheck rhs lhs = true := by rfl) :
    lhs.eval vs = rhs.eval vs :=
  Nat.le_antisymm (NExpr.le_of_check vs lhs rhs h1) (NExpr.le_of_check vs rhs lhs h2)

theorem nle_trans {a : Nat} (vs : List Nat) {e1 e2 : NExpr}
    (ha : a ≤ e1.eval vs) (h : nexprLeCheck e1 e2 = true := by rfl) : a ≤ e2.eval vs :=
  Nat.le_trans ha (NExpr.le_of_check vs e1 e2 h)

theorem nadd_le {a b : Nat} (vs : List Nat) {ea eb rhs : NExpr}
    (ha : a ≤ ea.eval vs) (hb : b ≤ eb.eval vs)
    (h : nexprLeCheck (.add ea eb) rhs = true := by rfl) : a + b ≤ rhs.eval vs :=
  Nat.le_trans (Nat.add_le_add ha hb) (NExpr.le_of_check vs (.add ea eb) rhs h)

@[expose] def CostLe (c : FCost) (q s b h : Nat) : Prop :=
  c.q ≤ q ∧ c.steps ≤ s ∧ c.bulk ≤ b ∧ c.heap ≤ h

theorem CostLe.add {c1 c2 : FCost} {q1 s1 b1 h1 q2 s2 b2 h2 : Nat}
    (hc1 : CostLe c1 q1 s1 b1 h1) (hc2 : CostLe c2 q2 s2 b2 h2) :
    CostLe (c1 + c2) (q1 + q2) (s1 + s2) (b1 + b2) (h1 + h2) :=
  ⟨Nat.add_le_add hc1.1 hc2.1, Nat.add_le_add hc1.2.1 hc2.2.1,
   Nat.add_le_add hc1.2.2.1 hc2.2.2.1, Nat.add_le_add hc1.2.2.2 hc2.2.2.2⟩

theorem CostLe.mono {c : FCost} {q s b h q' s' b' h' : Nat} (hc : CostLe c q s b h)
    (hq : q ≤ q') (hs : s ≤ s') (hb : b ≤ b') (hh : h ≤ h') : CostLe c q' s' b' h' :=
  ⟨Nat.le_trans hc.1 hq, Nat.le_trans hc.2.1 hs, Nat.le_trans hc.2.2.1 hb, Nat.le_trans hc.2.2.2 hh⟩

theorem CostLe.poly_mono {c : FCost} (vs : List Nat) {q1 q2 s1 s2 b1 b2 h1 h2 : NExpr}
    (hc : CostLe c (q1.eval vs) (s1.eval vs) (b1.eval vs) (h1.eval vs))
    (hq : nexprLeCheck q1 q2 = true := by rfl) (hs : nexprLeCheck s1 s2 = true := by rfl)
    (hb : nexprLeCheck b1 b2 = true := by rfl) (hh : nexprLeCheck h1 h2 = true := by rfl) :
    CostLe c (q2.eval vs) (s2.eval vs) (b2.eval vs) (h2.eval vs) :=
  hc.mono (NExpr.le_of_check vs q1 q2 hq) (NExpr.le_of_check vs s1 s2 hs)
    (NExpr.le_of_check vs b1 b2 hb) (NExpr.le_of_check vs h1 h2 hh)

theorem CostLe.of_step {s b h : Nat} : CostLe { steps := s, bulk := b, heap := h } 0 s b h :=
  ⟨Nat.le_refl 0, Nat.le_refl s, Nat.le_refl b, Nat.le_refl h⟩

theorem CostLe.of_zero : CostLe ({} : FCost) 0 0 0 0 :=
  ⟨Nat.le_refl 0, Nat.le_refl 0, Nat.le_refl 0, Nat.le_refl 0⟩

/-! ### `RegMap` Reflected Symbolic Evaluator -/

abbrev RegMap := List (FVar × FVal)

@[expose] def rmGet : RegMap → FVar → Option FVal
  | [], _ => none
  | (k, v) :: rest, r => if Nat.beq k r then some v else rmGet rest r

@[expose] def rmSet (m : RegMap) (r : FVar) (v : FVal) : RegMap := (r, v) :: m

@[expose] def rmGetList (m : RegMap) : List FVar → Option (List FVal)
  | [] => some []
  | r :: rs => match rmGet m r, rmGetList m rs with
      | some v, some vs => some (v :: vs) | _, _ => none

@[expose] def mkRegMapAux (i : Nat) : List FVal → RegMap
  | [] => []
  | v :: vs => (i, v) :: mkRegMapAux (i + 1) vs

@[expose] def mkRegMap (vs : List FVal) : RegMap := mkRegMapAux 0 vs

@[expose] def EnvAgrees (env : FEnv) (m : RegMap) : Prop :=
  ∀ r v, rmGet m r = some v → env r = v

theorem EnvAgrees.get {env : FEnv} {m : RegMap} (hA : EnvAgrees env m) (r : FVar) {v : FVal}
    (hr : rmGet m r = some v := by rfl) : env r = v := hA r v hr

theorem EnvAgrees.get_bool {env : FEnv} {m : RegMap} (hA : EnvAgrees env m) (r : FVar) {b1 b2 : Bool}
    (hr : rmGet m r = some (.bool b1) := by rfl) (hb : b1 = b2) : env r = .bool b2 :=
  hb ▸ hA.get r hr

theorem EnvAgrees.nil {env : FEnv} : EnvAgrees env [] := fun _ _ h => by cases h

theorem EnvAgrees.cons {env : FEnv} {m : RegMap} {r : FVar} {v : FVal}
    (hr : env r = v) (hA : EnvAgrees env m) : EnvAgrees env ((r, v) :: m) := by
  intro x w hx; simp only [rmGet] at hx
  cases h : Nat.beq r x with
  | true => simp only [h, ↓reduceIte, Option.some.injEq] at hx; rw [← Nat.eq_of_beq_eq_true h, hr, hx]
  | false => simp only [h, Bool.false_eq_true, ↓reduceIte] at hx; exact hA x w hx

theorem EnvAgrees.update {env : FEnv} {m : RegMap} (hA : EnvAgrees env m) (d : FVar) (v : FVal) :
    EnvAgrees (Function.update env d v) (rmSet m d v) := by
  intro r w hr; simp only [rmSet, rmGet] at hr
  cases hdr : Nat.beq d r with
  | true =>
      simp only [hdr, ↓reduceIte, Option.some.injEq] at hr; subst hr
      rw [← Nat.eq_of_beq_eq_true hdr, Function.update_self]
  | false =>
      have hne : r ≠ d := fun h => by rw [h, Nat.beq_refl] at hdr; cases hdr
      simp only [hdr, Bool.false_eq_true, ↓reduceIte] at hr
      rw [Function.update_of_ne hne]; exact hA r w hr

theorem EnvAgrees.rebind {env : FEnv} {m : RegMap} (hA : EnvAgrees env m) (d : FVar) (v : FVal)
    (hd : env d = v) : EnvAgrees env (rmSet m d v) := by
  have h := hA.update d v
  rwa [show Function.update env d v = env from by
    funext r; by_cases hr : r = d
    · subst hr; rw [Function.update_self, hd]
    · rw [Function.update_of_ne hr]] at h

theorem EnvAgrees.rebind_bool {env : FEnv} {m : RegMap} (hA : EnvAgrees env m) (d : FVar)
    {b1 b2 : Bool} (hr : rmGet m d = some (.bool b1) := by rfl) (hb : b1 = b2) :
    EnvAgrees env (rmSet m d (.bool b2)) :=
  hA.rebind d (.bool b2) (hA.get_bool d hr hb)

private theorem envAgrees_mkRegMapAux (vs : List FVal) (i : Nat) (env : FEnv)
    (h : ∀ j (hj : j < vs.length), env (i + j) = vs[j]'hj) :
    EnvAgrees env (mkRegMapAux i vs) := by
  induction vs generalizing i with
  | nil => exact EnvAgrees.nil
  | cons x xs ih =>
      refine EnvAgrees.cons (h 0 (Nat.zero_lt_succ _)) (ih (i + 1) fun j hj => ?_)
      have := h (j + 1) (Nat.succ_lt_succ hj)
      simpa only [Nat.add_assoc, Nat.add_comm 1 j, List.getElem_cons_succ] using this

theorem envAgrees_mkCalleeEnv (vs : List FVal) : EnvAgrees (mkCalleeEnv vs) (mkRegMap vs) :=
  envAgrees_mkRegMapAux vs 0 (mkCalleeEnv vs) fun j hj => by
    simp only [Nat.zero_add, mkCalleeEnv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]

private theorem rmGetList_sound {env : FEnv} {m : RegMap} (hA : EnvAgrees env m) :
    ∀ {args : List FVar} {vs : List FVal}, rmGetList m args = some vs → args.map env = vs
  | [], vs, h => by simp only [rmGetList, Option.some.injEq] at h; rw [← h]; rfl
  | r :: rs, vs, h => by
      simp only [rmGetList] at h
      cases hr : rmGet m r with
      | none => simp [hr] at h
      | some v =>
          cases hrs : rmGetList m rs with
          | none => simp [hr, hrs] at h
          | some vs' =>
              simp only [hr, hrs, Option.some.injEq] at h; subst h
              simp only [List.map_cons, hA r v hr, rmGetList_sound hA hrs]

@[expose] def rmBind {α β : Type} : Option α → (α → Option β) → Option β
  | some a, f => f a | none, _ => none

@[expose] def rmBind2 {α β γ : Type} : Option (α × β) → (α → β → Option γ) → Option γ
  | some (a, b), f => f a b | none, _ => none

@[expose] def rmNat (m : RegMap) (r : FVar) : Option Nat :=
  match rmGet m r with | some (.nat n) => some n | _ => none

@[expose] def rmBool (m : RegMap) (r : FVar) : Option Bool :=
  match rmGet m r with | some (.bool b) => some b | _ => none

@[expose] def rmBytes (m : RegMap) (r : FVar) : Option Bytes :=
  match rmGet m r with | some (.bytes bs) => some bs | _ => none

@[expose] def rmTuple (m : RegMap) (r : FVar) : Option (List FVal) :=
  match rmGet m r with | some (.tuple vs) => some vs | _ => none

@[expose] def rmList (m : RegMap) (r : FVar) : Option (List FVal) :=
  match rmGet m r with | some (.list xs) => some xs | _ => none

@[expose] def rmTag (m : RegMap) (r : FVar) : Option (Nat × FVal) :=
  match rmGet m r with | some (.tagged t v) => some (t, v) | _ => none

@[expose] def runBinOp (op : FunVM.Syntax.FBinOp) (a b : Nat) : FVal :=
  match op with
  | .add => .nat (a + b) | .sub => .nat (a - b) | .mul => .nat (a * b)
  | .div => .nat (a / b) | .mod => .nat (a % b)
  | .eq => .bool (Nat.beq a b) | .lt => .bool (Nat.blt a b) | .le => .bool (Nat.ble a b)
  | _ => op.eval a b

private theorem runBinOp_eq (op : FunVM.Syntax.FBinOp) (a b : Nat) :
    runBinOp op a b = op.eval a b := by
  cases op <;> simp [runBinOp, FunVM.Syntax.FBinOp.eval, MainSecurity.RAMBinOp.eval]
  · rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.beq_eq]
  · rw [Bool.eq_iff_iff, Nat.blt_eq, decide_eq_true_eq]
  · rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_eq]

@[expose] def runAtom (s : FStmt) (m : RegMap) : Option (RegMap × FCost) :=
  match s with
  | .skip => none
  | .seq _ _ => none
  | .ifTrue _ _ _ => none
  | .whileTrue _ _ => none
  | .call _ _ _ => none
  | .randBytes _ _ => none
  | .oracle _ _ _ _ _ _ => none
  | .mov d s => rmBind (rmGet m s) fun v => some (rmSet m d v, { steps := 1 })
  | .constUnit d => some (rmSet m d .unit, { steps := 1, heap := 1 })
  | .constBool d b => some (rmSet m d (.bool b), { steps := 1, heap := 2 })
  | .constNat d n => some (rmSet m d (.nat n), { steps := 1, heap := 2 })
  | .constZeroBytes d lv => rmBind (rmNat m lv) fun n =>
      some (rmSet m d (.bytes (List.replicate n 0)), { steps := n + 1, heap := 2 + n })
  | .constBytesLit d bs =>
      some (rmSet m d (.bytes bs), { steps := bs.length + 1, heap := 2 + bs.length })
  | .natOp d op a b => rmBind (rmNat m a) fun va => rmBind (rmNat m b) fun vb =>
      some (rmSet m d (runBinOp op va vb), { steps := 1, heap := 2 })
  | .boolNot d s => rmBind (rmBool m s) fun b =>
      some (rmSet m d (.bool !b), { steps := 1, heap := 2 })
  | .mkTuple d args => rmBind (rmGetList m args) fun vs =>
      some (rmSet m d (.tuple vs), { steps := args.length + 1, heap := 2 + args.length })
  | .getField d s idx => rmBind (rmTuple m s) fun vs => rmBind (vs[idx]?) fun v =>
      some (rmSet m d v, { steps := 1 })
  | .setField d s idx val => rmBind (rmTuple m s) fun vs => rmBind (rmGet m val) fun v =>
      if Nat.blt idx vs.length then
        some (rmSet m d (.tuple (vs.set idx v)),
          { steps := 1, bulk := vs.length, heap := 2 + vs.length })
      else none
  | .mkTag d t p => rmBind (rmGet m p) fun v =>
      some (rmSet m d (.tagged t v), { steps := 1, heap := 3 })
  | .getTag d s => rmBind (rmTag m s) fun tv =>
      some (rmSet m d (.nat tv.1), { steps := 1, heap := 2 })
  | .getPay d s => rmBind (rmTag m s) fun tv =>
      some (rmSet m d tv.2, { steps := 1 })
  | .mkNil d => some (rmSet m d (.list []), { steps := 1 })
  | .mkCons d hd tl => rmBind (rmGet m hd) fun v => rmBind (rmList m tl) fun xs =>
      some (rmSet m d (.list (v :: xs)), { steps := 1, heap := 3 })
  | .isNil d s => rmBind (rmList m s) fun xs =>
      some (rmSet m d (.bool xs.isEmpty), { steps := 1, heap := 2 })
  | .head d s => rmBind (rmList m s) fun xs =>
      match xs with | x :: _ => some (rmSet m d x, { steps := 1 }) | [] => none
  | .tail d s => rmBind (rmList m s) fun xs =>
      match xs with | _ :: xs => some (rmSet m d (.list xs), { steps := 1 }) | [] => none
  | .bytesLen d s => rmBind (rmBytes m s) fun bs =>
      some (rmSet m d (.nat bs.length), { steps := 1, heap := 2 })
  | .bytesEq d a b => rmBind (rmBytes m a) fun ba => rmBind (rmBytes m b) fun bb =>
      some (rmSet m d (.bool (ba == bb)), { steps := 1, bulk := min ba.length bb.length, heap := 2 })
  | .bytesLt d a b => rmBind (rmBytes m a) fun ba => rmBind (rmBytes m b) fun bb =>
      some (rmSet m d (.bool (FunVM.Syntax.bytesLtBool ba bb)),
        { steps := 1, bulk := min ba.length bb.length, heap := 2 })
  | .bytesConcat d a b => rmBind (rmBytes m a) fun ba => rmBind (rmBytes m b) fun bb =>
      some (rmSet m d (.bytes (ba ++ bb)),
        { steps := 1, bulk := ba.length + bb.length, heap := 2 + ba.length + bb.length })
  | .bytesSlice d s off len =>
      rmBind (rmBytes m s) fun bs => rmBind (rmNat m off) fun o => rmBind (rmNat m len) fun l =>
      if Nat.ble (o + l) bs.length then
        some (rmSet m d (.bytes ((bs.drop o).take l)), { steps := 1, bulk := l, heap := 2 + l })
      else none
  | .bytesXor d a b => rmBind (rmBytes m a) fun ba => rmBind (rmBytes m b) fun bb =>
      if Nat.beq ba.length bb.length then
        some (rmSet m d (.bytes (List.zipWith (· ^^^ ·) ba bb)),
          { steps := ba.length + 1, heap := 2 + ba.length })
      else none
  | .bytesAt d s idx => rmBind (rmBytes m s) fun bs => rmBind (rmNat m idx) fun i =>
      rmBind (bs[i]?) fun b => some (rmSet m d (.nat b.toNat), { steps := 1, heap := 2 })
  | .bytesOfByte d bv => rmBind (rmNat m bv) fun b =>
      if Nat.blt b 256 then
        some (rmSet m d (.bytes [UInt8.ofNat b]), { steps := 1, heap := 3 })
      else none

@[expose] def runBlock : FStmt → RegMap → Option (RegMap × FCost)
  | .skip, m => some (m, {})
  | .seq s1 s2, m => rmBind2 (runBlock s1 m) fun m1 c1 =>
      rmBind2 (runBlock s2 m1) fun m2 c2 => some (m2, c1 + c2)
  | .ifTrue cond sT sE, m => rmBind (rmBool m cond) fun b =>
      if b then rmBind2 (runBlock sT m) fun m' c => some (m', { steps := 1 } + c)
      else rmBind2 (runBlock sE m) fun m' c => some (m', { steps := 1 } + c)
  | s, m => runAtom s m

@[expose] def runPrefix : Nat → FStmt → RegMap → FCost → Option (FStmt × RegMap × FCost)
  | 0, s, m, c => some (s, m, c)
  | n + 1, .seq s1 s2, m, c => rmBind2 (runBlock s1 m) fun m1 c1 => runPrefix n s2 m1 (c + c1)
  | _ + 1, _, _, _ => none

private theorem rmBind_some {α β : Type} {o : Option α} {f : α → Option β} {y : β}
    (h : rmBind o f = some y) : ∃ x, o = some x ∧ f x = some y := by
  cases o with | none => cases h | some x => exact ⟨x, rfl, h⟩

private theorem rmBind2_some {α β γ : Type} {o : Option (α × β)} {f : α → β → Option γ} {z : γ}
    (h : rmBind2 o f = some z) : ∃ x y, o = some (x, y) ∧ f x y = some z := by
  cases o with | none => cases h | some p => exact ⟨p.1, p.2, rfl, h⟩

private theorem rmNat_eq {env : FEnv} {m : RegMap} (hA : EnvAgrees env m) {r n}
    (h : rmNat m r = some n) : env r = .nat n := by
  simp only [rmNat] at h; cases hg : rmGet m r with
  | none => simp [hg] at h
  | some v => cases v <;> simp [hg] at h; subst h; exact hA r _ hg

private theorem rmBool_eq {env : FEnv} {m : RegMap} (hA : EnvAgrees env m) {r b}
    (h : rmBool m r = some b) : env r = .bool b := by
  simp only [rmBool] at h; cases hg : rmGet m r with
  | none => simp [hg] at h
  | some v => cases v <;> simp [hg] at h; subst h; exact hA r _ hg

private theorem rmBytes_eq {env : FEnv} {m : RegMap} (hA : EnvAgrees env m) {r bs}
    (h : rmBytes m r = some bs) : env r = .bytes bs := by
  simp only [rmBytes] at h; cases hg : rmGet m r with
  | none => simp [hg] at h
  | some v => cases v <;> simp [hg] at h; subst h; exact hA r _ hg

private theorem rmTuple_eq {env : FEnv} {m : RegMap} (hA : EnvAgrees env m) {r vs}
    (h : rmTuple m r = some vs) : env r = .tuple vs := by
  simp only [rmTuple] at h; cases hg : rmGet m r with
  | none => simp [hg] at h
  | some v => cases v <;> simp [hg] at h; subst h; exact hA r _ hg

private theorem rmList_eq {env : FEnv} {m : RegMap} (hA : EnvAgrees env m) {r xs}
    (h : rmList m r = some xs) : env r = .list xs := by
  simp only [rmList] at h; cases hg : rmGet m r with
  | none => simp [hg] at h
  | some v => cases v <;> simp [hg] at h; subst h; exact hA r _ hg

private theorem rmTag_eq {env : FEnv} {m : RegMap} (hA : EnvAgrees env m) {r tv}
    (h : rmTag m r = some tv) : env r = .tagged tv.1 tv.2 := by
  simp only [rmTag] at h; cases hg : rmGet m r with
  | none => simp [hg] at h
  | some v => cases v <;> simp [hg] at h; subst h; exact hA r _ hg

private theorem bytes_beq_eq_decide (a b : Bytes) : (a == b) = decide (a = b) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]

private theorem runAtom_sound {s : FStmt} {m m' : RegMap} {c : FCost} {env : FEnv}
    (hA : EnvAgrees env m) (hR : runAtom s m = some (m', c)) :
    ∃ env', evalPureAtom s env = some (env', c) ∧ EnvAgrees env' m' := by
  cases s with
  | skip | seq _ _ | ifTrue _ _ _ | whileTrue _ _ | call _ _ _ | randBytes _ _ | oracle _ _ _ _ _ _ =>
      cases hR
  | mov d s =>
      rcases rmBind_some hR with ⟨v, hv, h⟩; simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨_, by simp only [evalPureAtom, hA s v hv], hA.update d v⟩
  | constUnit d =>
      simp only [runAtom, Option.some.injEq, Prod.mk.injEq] at hR; rcases hR with ⟨rfl, rfl⟩
      exact ⟨_, rfl, hA.update d .unit⟩
  | constBool d b =>
      simp only [runAtom, Option.some.injEq, Prod.mk.injEq] at hR; rcases hR with ⟨rfl, rfl⟩
      exact ⟨_, rfl, hA.update d (.bool b)⟩
  | constNat d n =>
      simp only [runAtom, Option.some.injEq, Prod.mk.injEq] at hR; rcases hR with ⟨rfl, rfl⟩
      exact ⟨_, rfl, hA.update d (.nat n)⟩
  | constZeroBytes d lv =>
      rcases rmBind_some hR with ⟨n, hn, h⟩; simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨_, by simp only [evalPureAtom, rmNat_eq hA hn], hA.update d _⟩
  | constBytesLit d bs =>
      simp only [runAtom, Option.some.injEq, Prod.mk.injEq] at hR; rcases hR with ⟨rfl, rfl⟩
      exact ⟨_, rfl, hA.update d (.bytes bs)⟩
  | natOp d op a b =>
      rcases rmBind_some hR with ⟨va, hva, h1⟩; rcases rmBind_some h1 with ⟨vb, hvb, h⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      exact ⟨Function.update env d (op.eval va vb),
        by simp only [evalPureAtom, rmNat_eq hA hva, rmNat_eq hA hvb],
        by rw [runBinOp_eq]; exact hA.update d _⟩
  | boolNot d s =>
      rcases rmBind_some hR with ⟨b, hb, h⟩; simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨_, by simp only [evalPureAtom, rmBool_eq hA hb], hA.update d _⟩
  | mkTuple d args =>
      rcases rmBind_some hR with ⟨vs, hvs, h⟩; simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨_, by simp only [evalPureAtom, rmGetList_sound hA hvs], hA.update d _⟩
  | getField d s idx =>
      rcases rmBind_some hR with ⟨vs, hvs, h1⟩; rcases rmBind_some h1 with ⟨v, hv, h⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      exact ⟨_, by simp only [evalPureAtom, rmTuple_eq hA hvs, hv, Option.map_some], hA.update d v⟩
  | setField d s idx val =>
      rcases rmBind_some hR with ⟨vs, hvs, h1⟩; rcases rmBind_some h1 with ⟨v, hv, h2⟩
      cases hlt : Nat.blt idx vs.length with
      | false => simp [hlt] at h2
      | true =>
          simp only [hlt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h2; rcases h2 with ⟨rfl, rfl⟩
          exact ⟨_, by simp only [evalPureAtom, rmTuple_eq hA hvs, hA val v hv,
            Nat.blt_eq.mp hlt, ↓reduceIte], hA.update d _⟩
  | mkTag d t p =>
      rcases rmBind_some hR with ⟨v, hv, h⟩; simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨_, by simp only [evalPureAtom, hA p v hv], hA.update d _⟩
  | getTag d s =>
      rcases rmBind_some hR with ⟨tv, htv, h⟩; simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨_, by simp only [evalPureAtom, rmTag_eq hA htv], hA.update d _⟩
  | getPay d s =>
      rcases rmBind_some hR with ⟨tv, htv, h⟩; simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨_, by simp only [evalPureAtom, rmTag_eq hA htv], hA.update d _⟩
  | mkNil d =>
      simp only [runAtom, Option.some.injEq, Prod.mk.injEq] at hR; rcases hR with ⟨rfl, rfl⟩
      exact ⟨_, rfl, hA.update d _⟩
  | mkCons d hd tl =>
      rcases rmBind_some hR with ⟨v, hv, h1⟩; rcases rmBind_some h1 with ⟨xs, hxs, h⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      exact ⟨_, by simp only [evalPureAtom, hA hd v hv, rmList_eq hA hxs], hA.update d _⟩
  | isNil d s =>
      rcases rmBind_some hR with ⟨xs, hxs, h⟩; simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨_, by simp only [evalPureAtom, rmList_eq hA hxs], hA.update d _⟩
  | head d s =>
      rcases rmBind_some hR with ⟨xs, hxs, h1⟩
      cases xs with | nil => cases h1 | cons x tl =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨rfl, rfl⟩
        exact ⟨_, by simp only [evalPureAtom, rmList_eq hA hxs], hA.update d x⟩
  | tail d s =>
      rcases rmBind_some hR with ⟨xs, hxs, h1⟩
      cases xs with | nil => cases h1 | cons x tl =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨rfl, rfl⟩
        exact ⟨_, by simp only [evalPureAtom, rmList_eq hA hxs], hA.update d _⟩
  | bytesLen d s =>
      rcases rmBind_some hR with ⟨bs, hbs, h⟩; simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨_, by simp only [evalPureAtom, rmBytes_eq hA hbs], hA.update d _⟩
  | bytesEq d a b =>
      rcases rmBind_some hR with ⟨ba, hba, h1⟩; rcases rmBind_some h1 with ⟨bb, hbb, h⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      exact ⟨Function.update env d (.bool (decide (ba = bb))),
        by simp only [evalPureAtom, rmBytes_eq hA hba, rmBytes_eq hA hbb],
        by rw [bytes_beq_eq_decide]; exact hA.update d _⟩
  | bytesLt d a b =>
      rcases rmBind_some hR with ⟨ba, hba, h1⟩; rcases rmBind_some h1 with ⟨bb, hbb, h⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      exact ⟨_, by simp only [evalPureAtom, rmBytes_eq hA hba, rmBytes_eq hA hbb], hA.update d _⟩
  | bytesConcat d a b =>
      rcases rmBind_some hR with ⟨ba, hba, h1⟩; rcases rmBind_some h1 with ⟨bb, hbb, h⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      exact ⟨_, by simp only [evalPureAtom, rmBytes_eq hA hba, rmBytes_eq hA hbb], hA.update d _⟩
  | bytesSlice d s off len =>
      rcases rmBind_some hR with ⟨bs, hbs, h1⟩; rcases rmBind_some h1 with ⟨o, ho, h2⟩
      rcases rmBind_some h2 with ⟨l, hl, h3⟩
      cases hle : Nat.ble (o + l) bs.length with
      | false => simp [hle] at h3
      | true =>
          simp only [hle, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h3; rcases h3 with ⟨rfl, rfl⟩
          exact ⟨_, by simp only [evalPureAtom, rmBytes_eq hA hbs, rmNat_eq hA ho, rmNat_eq hA hl,
            Nat.le_of_ble_eq_true hle, ↓reduceIte], hA.update d _⟩
  | bytesXor d a b =>
      rcases rmBind_some hR with ⟨ba, hba, h1⟩; rcases rmBind_some h1 with ⟨bb, hbb, h2⟩
      cases heq : Nat.beq ba.length bb.length with
      | false => simp [heq] at h2
      | true =>
          simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h2; rcases h2 with ⟨rfl, rfl⟩
          exact ⟨_, by simp only [evalPureAtom, rmBytes_eq hA hba, rmBytes_eq hA hbb,
            Nat.eq_of_beq_eq_true heq, ↓reduceIte], hA.update d _⟩
  | bytesAt d s idx =>
      rcases rmBind_some hR with ⟨bs, hbs, h1⟩; rcases rmBind_some h1 with ⟨i, hi, h2⟩
      rcases rmBind_some h2 with ⟨b, hb, h3⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at h3; rcases h3 with ⟨rfl, rfl⟩
      exact ⟨_, by simp only [evalPureAtom, rmBytes_eq hA hbs, rmNat_eq hA hi, hb, Option.map_some],
        hA.update d _⟩
  | bytesOfByte d bv =>
      rcases rmBind_some hR with ⟨b, hb, h1⟩
      cases hlt : Nat.blt b 256 with
      | false => simp [hlt] at h1
      | true =>
          simp only [hlt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨rfl, rfl⟩
          exact ⟨_, by simp only [evalPureAtom, rmNat_eq hA hb, Nat.blt_eq.mp hlt, ↓reduceIte],
            hA.update d _⟩

theorem runBlock_sound {s : FStmt} {m m' : RegMap} {c : FCost} {env : FEnv}
    (hA : EnvAgrees env m) (hR : runBlock s m = some (m', c)) :
    ∃ env', evalPureBlock s env = some (env', c) ∧ EnvAgrees env' m' := by
  induction s generalizing m m' c env with
  | skip =>
      simp only [runBlock, Option.some.injEq, Prod.mk.injEq] at hR; rcases hR with ⟨rfl, rfl⟩
      exact ⟨env, rfl, hA⟩
  | seq s1 s2 ih1 ih2 =>
      rcases rmBind2_some hR with ⟨m1, c1, h1, h1'⟩
      rcases rmBind2_some h1' with ⟨m2, c2, h2, h2'⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at h2'; rcases h2' with ⟨rfl, rfl⟩
      rcases ih1 hA h1 with ⟨e1, he1, hA1⟩
      rcases ih2 hA1 h2 with ⟨e2, he2, hA2⟩
      exact ⟨e2, by simp only [evalPureBlock, he1, he2], hA2⟩
  | ifTrue cond sT sE ihT ihE =>
      rcases rmBind_some hR with ⟨b, hb, h1⟩
      cases b with
      | true =>
          simp only [↓reduceIte] at h1
          rcases rmBind2_some h1 with ⟨m1, c1, hT, h2⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at h2; rcases h2 with ⟨rfl, rfl⟩
          rcases ihT hA hT with ⟨e1, he1, hA1⟩
          exact ⟨e1, by simp only [evalPureBlock, rmBool_eq hA hb, he1], hA1⟩
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h1
          rcases rmBind2_some h1 with ⟨m1, c1, hE, h2⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at h2; rcases h2 with ⟨rfl, rfl⟩
          rcases ihE hA hE with ⟨e1, he1, hA1⟩
          exact ⟨e1, by simp only [evalPureBlock, rmBool_eq hA hb, he1], hA1⟩
  | whileTrue _ _ _ | call _ _ _ | randBytes _ _ | oracle _ _ _ _ _ _ => cases hR
  | _ => exact runAtom_sound hA hR

theorem runPrefix_sound : ∀ {n : Nat} {s sRest : FStmt} {m m' : RegMap} {c0 cPre : FCost} {env : FEnv},
    EnvAgrees env m → runPrefix n s m c0 = some (sRest, m', cPre) →
    ∃ env', evalPurePrefix n s env c0 = some (sRest, env', cPre) ∧ EnvAgrees env' m'
  | 0, s, sRest, m, m', c0, cPre, env, hA, hR => by
      simp only [runPrefix, Option.some.injEq, Prod.mk.injEq] at hR; rcases hR with ⟨rfl, rfl, rfl⟩
      exact ⟨env, rfl, hA⟩
  | n + 1, s, sRest, m, m', c0, cPre, env, hA, hR => by
      cases s with
      | seq s1 s2 =>
          rcases rmBind2_some hR with ⟨m1, c1, h1, h2⟩
          rcases runBlock_sound hA h1 with ⟨e1, he1, hA1⟩
          rcases runPrefix_sound hA1 h2 with ⟨e2, he2, hA2⟩
          exact ⟨e2, by simp only [evalPurePrefix, he1, he2], hA2⟩
      | _ => cases hR

theorem evalOk_peel_regs {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    {p : FProg} {fuel n : Nat} {s sRest : FStmt} {env : FEnv} {m m' : RegMap} {cPre : FCost}
    {α : Type} {comp : OracleComp (unifSpec + W) α} {post : α → FEnv → FCost → Prop}
    (hA : EnvAgrees env m) (hR : runPrefix n s m {} = some (sRest, m', cPre))
    (hRest : ∀ env', EnvAgrees env' m' → EvalOk oracleSem p fuel sRest env' comp (fun a e c => post a e (cPre + c))) :
    EvalOk oracleSem p fuel s env comp post := by
  rcases runPrefix_sound hA hR with ⟨env', hPre, hA'⟩
  exact EvalOk.peel_prefix hPre (hRest env' hA')

theorem evalOk_block_regs {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    {p : FProg} {fuel : Nat} {s : FStmt} {env : FEnv} {m m' : RegMap} {c : FCost}
    {α : Type} {a : α} {comp : OracleComp (unifSpec + W) α} {post : α → FEnv → FCost → Prop}
    (hA : EnvAgrees env m) (hR : runBlock s m = some (m', c)) (hComp : comp = pure a)
    (hPost : ∀ env', EnvAgrees env' m' → post a env' c) :
    EvalOk oracleSem p fuel s env comp post := by
  rcases runBlock_sound hA hR with ⟨env', hB, hA'⟩
  exact hComp ▸ EvalOk.of_evalPureBlock hB (hPost env' hA')

theorem evalFStmt_block_regs_ex {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    {p : FProg} {fuel : Nat} {s : FStmt} {env : FEnv} {m m1 : RegMap} {c1 : FCost}
    {P : FEnv → FCost → Prop}
    (hA : EnvAgrees env m) (hR : runBlock s m = some (m1, c1))
    (hPost : ∀ env1, EnvAgrees env1 m1 → P env1 c1) :
    ∃ e' c, evalFStmt oracleSem p fuel s env = pure (some (e', c)) ∧ P e' c := by
  rcases runBlock_sound hA hR with ⟨e1, hB, hA1⟩
  exact ⟨e1, c1, evalFStmt_of_evalPureBlock fuel hB, hPost e1 hA1⟩

theorem evalFStmt_peel_regs_ex {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    {p : FProg} {fuel n : Nat} {s sRest : FStmt} {env : FEnv} {m m1 : RegMap} {c1 : FCost}
    {P : FEnv → FCost → Prop}
    (hA : EnvAgrees env m) (hR : runPrefix n s m {} = some (sRest, m1, c1))
    (hRest : ∀ env1, EnvAgrees env1 m1 →
      ∃ e2 c2, evalFStmt oracleSem p fuel sRest env1 = pure (some (e2, c2)) ∧ P e2 (c1 + c2)) :
    ∃ e' c, evalFStmt oracleSem p fuel s env = pure (some (e', c)) ∧ P e' c := by
  rcases runPrefix_sound hA hR with ⟨e1, hPre, hA1⟩
  rcases hRest e1 hA1 with ⟨e2, c2, h2, hP⟩
  have hAux : ∀ (k : Nat) {st stR : FStmt} {en en1 : FEnv} {c0 c' : FCost},
      evalPurePrefix k st en c0 = some (stR, en1, c') →
      evalFStmt oracleSem p fuel stR en1 = pure (some (e2, c2)) →
      ∃ c, evalFStmt oracleSem p fuel st en = pure (some (e2, c)) ∧ c0 + c = c' + c2 := by
    intro k; induction k with
    | zero =>
        intro st stR en en1 c0 c' hp hr
        simp only [evalPurePrefix, Option.some.injEq, Prod.mk.injEq] at hp
        rcases hp with ⟨rfl, rfl, rfl⟩; exact ⟨c2, hr, rfl⟩
    | succ k ih =>
        intro st stR en en1 c0 c' hp hr
        cases st with
        | seq sa sb =>
            simp only [evalPurePrefix] at hp
            cases ha : evalPureBlock sa en with
            | none => simp [ha] at hp
            | some pa =>
                rcases pa with ⟨ea, ca⟩; simp only [ha] at hp
                rcases ih hp hr with ⟨cb, hsb, hcb⟩
                refine ⟨ca + cb, ?_, by rw [← FCost.add_assoc, hcb]⟩
                rw [FunVM.Syntax.evalFStmt_seq, evalFStmt_of_evalPureBlock fuel ha, fOptBind, pure_bind]
                dsimp only; rw [hsb, fOptMap_pure_some]
        | _ => simp [evalPurePrefix] at hp
  rcases hAux n hPre h2 with ⟨c, hev, hce⟩
  rw [FCost.add_zero_left] at hce
  exact ⟨e2, c, hev, hce ▸ hP⟩

/-! ### Shared `EvalOk` Monadic & Register-Map Combinators -/

theorem env_patch {e e' : FEnv} {v : FVar} {x : FVal} (he : e = e') (hv : e v = x) :
    e = Function.update e' v x := by
  subst he; funext r; by_cases h : r = v
  · subst h; rw [Function.update_self, hv]
  · rw [Function.update_of_ne h]

theorem EvalOk.conseq_support {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    {p : FProg} {fuel : Nat} {s : FStmt} {env : FEnv} {α : Type}
    {comp : OracleComp (unifSpec + W) α} {post post' : α → FEnv → FCost → Prop}
    (h : EvalOk oracleSem p fuel s env comp post)
    (hp : ∀ a e c, a ∈ support comp → post a e c → post' a e c) :
    EvalOk oracleSem p fuel s env comp post' := by
  rcases h with ⟨m, hm1, hm2, hm3⟩
  refine ⟨m, hm1, fun t ht => hp t.1 t.2.1 t.2.2 ?_ (hm2 t ht), hm3⟩
  rw [← hm1, map_eq_bind_pure_comp]; exact MonadAttach.mem_support_bind.mpr ⟨t, ht, by simp⟩

theorem EvalOk.seq_step {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    {p : FProg} {fuel : Nat} {s1 s2 : FStmt} {env : FEnv} {α β : Type}
    {comp1 : OracleComp (unifSpec + W) α} {post1 : α → FEnv → FCost → Prop}
    {comp2 : α → OracleComp (unifSpec + W) β} {post : β → FEnv → FCost → Prop}
    (h1 : EvalOk oracleSem p fuel s1 env comp1 post1)
    (h2 : ∀ a e1 c1, post1 a e1 c1 →
      EvalOk oracleSem p fuel s2 e1 (comp2 a) (fun b e2 c2 => post b e2 (c1 + c2))) :
    EvalOk oracleSem p fuel (.seq s1 s2) env (comp1 >>= comp2) post :=
  (h1.seq h2).conseq rfl (fun _ _ _ ⟨_, _, _, _, _, hp, hce⟩ => hce ▸ hp)

theorem EvalOk.seq_step_pure {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    {p : FProg} {fuel : Nat} {s1 s2 : FStmt} {env : FEnv} {α β : Type} {a0 : α}
    {post1 : α → FEnv → FCost → Prop} {comp : OracleComp (unifSpec + W) β}
    {post : β → FEnv → FCost → Prop}
    (h1 : EvalOk oracleSem p fuel s1 env (pure a0) post1)
    (h2 : ∀ a e1 c1, post1 a e1 c1 →
      EvalOk oracleSem p fuel s2 e1 comp (fun b e2 c2 => post b e2 (c1 + c2))) :
    EvalOk oracleSem p fuel (.seq s1 s2) env comp post :=
  (EvalOk.seq_step h1 h2).conseq (pure_bind a0 _) (fun _ _ _ h => h)

theorem EvalOk.seq_randBytes {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    {p : FProg} {fuel : Nat} {dst nBytes : Nat} {sRest : FStmt} {env : FEnv}
    {α : Type} {k : Bytes → OracleComp (unifSpec + W) α} {post : α → FEnv → FCost → Prop}
    (hRest : ∀ bs : Bytes, bs.length = nBytes →
      EvalOk oracleSem p fuel sRest (Function.update env dst (.bytes bs)) (k bs)
        (fun a e c => post a e ({ steps := nBytes + 1, heap := 2 + nBytes } + c))) :
    EvalOk oracleSem p fuel (.seq (.randBytes dst nBytes) sRest) env (sampleBytes nBytes >>= k) post :=
  EvalOk.seq_step
    (post1 := fun bs e c => bs.length = nBytes ∧ e = Function.update env dst (.bytes bs) ∧
      c = { steps := nBytes + 1, heap := 2 + nBytes })
    (EvalOk.randBytes (fun _ hbs => ⟨hbs, rfl, rfl⟩))
    (fun bs _ _ ⟨hbs, he, hc⟩ => he ▸ hc ▸ hRest bs hbs)

theorem evalOk_call_regs {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    {p : FProg} {fuel fnId : Nat} {dst : FVar} {args : List FVar} {env : FEnv} {m : RegMap}
    {argVals : List FVal} {fn : FFunc} {α : Type} {comp : OracleComp (unifSpec + W) α}
    {post : α → FEnv → FCost → Prop}
    (hfn : p[fnId]? = some fn) (harity : args.length = fn.arity)
    (hA : EnvAgrees env m) (hArgs : rmGetList m args = some argVals)
    (hBody : EvalOk oracleSem p fuel fn.body (mkCalleeEnv argVals) comp
      (fun a e0 c0 => post a (Function.update env dst (e0 0)) ({ steps := args.length + 2 } + c0))) :
    EvalOk oracleSem p (fuel + 1) (.call dst fnId args) env comp post :=
  EvalOk.call hfn harity ((rmGetList_sound hA hArgs).symm ▸ hBody)

theorem evalOk_seq_call_regs {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    {p : FProg} {fuel fnId : Nat} {dst : FVar} {args : List FVar} {sRest : FStmt}
    {env : FEnv} {m : RegMap} {argVals : List FVal} {fn : FFunc}
    {α β : Type} {comp1 : OracleComp (unifSpec + W) α} {post1 : α → FEnv → FCost → Prop}
    {comp2 : α → OracleComp (unifSpec + W) β} {post : β → FEnv → FCost → Prop}
    {retOf : α → FVal}
    (hfn : p[fnId]? = some fn) (harity : args.length = fn.arity)
    (hA : EnvAgrees env m) (hArgs : rmGetList m args = some argVals)
    (hBody : EvalOk oracleSem p fuel fn.body (mkCalleeEnv argVals) comp1 post1)
    (hRet : ∀ a e0 c0, post1 a e0 c0 → e0 0 = retOf a)
    (hRest : ∀ a e0 c0, post1 a e0 c0 →
      ∀ env', EnvAgrees env' (rmSet m dst (retOf a)) →
        EvalOk oracleSem p (fuel + 1) sRest env' (comp2 a)
          (fun b e2 c2 => post b e2 ({ steps := args.length + 2 } + c0 + c2))) :
    EvalOk oracleSem p (fuel + 1) (.seq (.call dst fnId args) sRest) env (comp1 >>= comp2) post :=
  EvalOk.seq_step
    (post1 := fun a e c => ∃ e0 c0, post1 a e0 c0 ∧ e0 0 = retOf a ∧
      e = Function.update env dst (e0 0) ∧ c = { steps := args.length + 2 } + c0)
    (evalOk_call_regs hfn harity hA hArgs
      (hBody.conseq rfl fun a e0 c0 hp => ⟨e0, c0, hp, hRet a e0 c0 hp, rfl, rfl⟩))
    (fun a _ _ ⟨e0, c0, hp, hret, he, hc⟩ => by
      subst he; subst hc
      exact hRest a e0 c0 hp _ (hret ▸ hA.update dst _))

theorem evalOk_seq_call_pure_regs {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    {p : FProg} {fuel fnId : Nat} {dst : FVar} {args : List FVar} {sRest : FStmt}
    {env : FEnv} {m : RegMap} {argVals : List FVal} {fn : FFunc} {e0 : FEnv} {c0 : FCost}
    {retVal : FVal} {α : Type} {comp : OracleComp (unifSpec + W) α} {post : α → FEnv → FCost → Prop}
    (hfn : p[fnId]? = some fn) (harity : args.length = fn.arity)
    (hA : EnvAgrees env m) (hArgs : rmGetList m args = some argVals)
    (hB : evalFStmt oracleSem p fuel fn.body (mkCalleeEnv argVals) = pure (some (e0, c0)))
    (hRet : e0 0 = retVal)
    (hRest : ∀ env', EnvAgrees env' (rmSet m dst retVal) →
      EvalOk oracleSem p (fuel + 1) sRest env' comp
        (fun a e2 c2 => post a e2 ({ steps := args.length + 2 } + c0 + c2))) :
    EvalOk oracleSem p (fuel + 1) (.seq (.call dst fnId args) sRest) env comp post :=
  (evalOk_seq_call_regs (comp1 := pure ()) (comp2 := fun _ => comp) (retOf := fun _ => retVal)
    hfn harity hA hArgs (EvalOk.of_evalFStmt_pure hB (a := ()) (post := fun _ e c => e = e0 ∧ c = c0) ⟨rfl, rfl⟩)
    (fun _ _ _ ⟨he, _⟩ => he ▸ hRet)
    (fun _ _ _ ⟨_, hc⟩ env' hA' => hc ▸ hRest env' hA')).conseq (pure_bind () _) (fun _ _ _ h => h)

theorem evalOk_seq_randBytes_regs {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    {p : FProg} {fuel : Nat} {dst nBytes : Nat} {sRest : FStmt} {env : FEnv} {m : RegMap}
    {α : Type} {k : Bytes → OracleComp (unifSpec + W) α} {post : α → FEnv → FCost → Prop}
    (hA : EnvAgrees env m)
    (hRest : ∀ bs : Bytes, bs.length = nBytes →
      ∀ env', EnvAgrees env' (rmSet m dst (.bytes bs)) →
        EvalOk oracleSem p fuel sRest env' (k bs)
          (fun a e c => post a e ({ steps := nBytes + 1, heap := 2 + nBytes } + c))) :
    EvalOk oracleSem p fuel (.seq (.randBytes dst nBytes) sRest) env (sampleBytes nBytes >>= k) post :=
  EvalOk.seq_randBytes fun bs hbs => hRest bs hbs _ (hA.update dst (.bytes bs))

theorem evalOk_ifTrue_true_regs {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    {p : FProg} {fuel : Nat} {cond : FVar} {sT sE : FStmt} {env : FEnv} {m : RegMap}
    {α : Type} {comp : OracleComp (unifSpec + W) α} {post : α → FEnv → FCost → Prop}
    (hA : EnvAgrees env m) {b : Bool} (hc : rmGet m cond = some (.bool b) := by rfl) (hb : b = true)
    (hT : EvalOk oracleSem p fuel sT env comp (fun a e c => post a e ({ steps := 1 } + c))) :
    EvalOk oracleSem p fuel (.ifTrue cond sT sE) env comp post :=
  EvalOk.ifTrue_true (hA.get_bool cond hc hb) hT

theorem evalOk_ifTrue_false_regs {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    {p : FProg} {fuel : Nat} {cond : FVar} {sT sE : FStmt} {env : FEnv} {m : RegMap}
    {α : Type} {comp : OracleComp (unifSpec + W) α} {post : α → FEnv → FCost → Prop}
    (hA : EnvAgrees env m) {b : Bool} (hc : rmGet m cond = some (.bool b) := by rfl) (hb : b = false)
    (hE : EvalOk oracleSem p fuel sE env comp (fun a e c => post a e ({ steps := 1 } + c))) :
    EvalOk oracleSem p fuel (.ifTrue cond sT sE) env comp post :=
  EvalOk.ifTrue_false (hA.get_bool cond hc hb) hE

theorem uint32_beq_ofNat_iff (x : UInt32) (n : Nat) :
    (x == UInt32.ofNat n) = decide (x.toNat = n % 2 ^ 32) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← UInt32.toNat_inj]
  exact ⟨fun h => by rw [h]; exact UInt32.toNat_ofNat, fun h => by rw [h]; exact UInt32.toNat_ofNat.symm⟩

end Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase
