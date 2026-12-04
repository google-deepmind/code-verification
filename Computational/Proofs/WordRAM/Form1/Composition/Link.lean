/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.Assembly  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.LiftCompile  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.LiftCompileJ  -- proof-setup: allow-public-import
import Computational.Proofs.LibsignalCli.GenericGameModel

/-!
# Composition option C: `ModelRAMLinked` from lift-and-compile (SC5, untrusted)

Generic transfer of the lift-and-compile simulation lemmas of `Session/LiftCompile.lean` through
the trusted primitive simulation `ModelPrimArgs.run` (`capQ` at classes `modelCls`, then
`ModelPrimArgs.sim`), and the assembly of `ModelRAMLinked S ℓ (atomicFamily Pt S ℓ)` from the
resulting simulation equalities:

* `modelRun_liftCompileB_eq`: `MP.run W dW qW c (compiled eval) = R.eval Adv x` for a lifted,
  compiled one-stage reduction (from `liftCompileB_capQ_eq` at `implT = id'`);
* `modelRun_liftCompile2B_pair_eq`: the two-stage analogue, as an equality of the stage-1 runs
  paired with their stage-2 continuations (from `liftCompile2B_capQ_game_eq` at `implT = id'`,
  `Φ c f = pure (c, f)`);
* `kindAdv_eq_of_run_eq`, `prefixFields_of_pair_eq`: the composition link fields from those
  equalities;
* `KindSimEq` / `PrefixSimEq`: the per-instance simulation equalities (the exact conclusions of the
  two lemmas above at `kindWire` / `prefixWire`);
* `modelRAMLink_of_simEq`, `modelRAMLinked_atomic_of_simEq`, `modelSecureRAM_of_simEq`: the
  composition statement from a word-RAM family `D` with `ModelRAMRedsOK` and the two simulation
  equalities. The query-count conjuncts come from `concreteCompositionRedsAtomic_spec`.

All remaining hypotheses are the (named) compiler / wire holes of `liftCompileB_capQ_eq` and
`liftCompile2B_capQ_game_eq` (`RedHolesRB`, `RedHoles2NYB`, `WireIso`, `BridgeCompat`, `AnsOK`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.Link

open scoped ENNReal BigOperators
open OracleSpec OracleComp
open _root_.MainSecurity (BitCodec LawfulBitCodec OracleRAMTransducer RAMMacros RAMSnapshot
  TransducerWireSpec TwoStageWireSpec TwoStageRAMTransducer RAMWordWindow ramWireMax RAMWidthOK
  AllGameQueriesFit)
open _root_.ReductionDsl (Sig Ty Ops Iface GameCodec CostedReduction TwoStageCostedReduction)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed OpQTbl SampQTbl RestQ withOpQ liftRed AnsOK
  liftRed2)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs wireSpec AnsPred)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompileRed (RedCode)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB RedHolesRB AllGameQueries)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (compileRed2B RedHoles2NYB)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso)
open Computational.Proofs.WordRAM.Session.LiftCompile (BridgeCompat wireBridgeT
  liftCompileB_capQ_eq liftCompile2B_capQ_game_eq)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (BridgeCompatJ liftRestRed liftRestRed2
  liftRest_capQ_eq liftRest2_capQ_game_eq)
open CryptoVerification.E2E.RAM (MPrimG ModelPrimArgs modelCls modelDflt)

/-! ## 1. One stage -/

section OneStage

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt]
  {ιW : Type} {W : OracleSpec ιW}
  {S : Sig} {O : Ops S} {I : Iface S (unifSpec + W)}
  {Emb : TEmbed (unifSpec + W) (unifSpec + (MPrimG ℓ Pt + W))}
  {tbl : OpQTbl O (unifSpec + (MPrimG ℓ Pt + W))} {stbl : SampQTbl I (unifSpec + (MPrimG ℓ Pt + W))}
  {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
  {ιS' : Type} {S' : OracleSpec ιS'} [BitCodec S'.Domain] [BitCodec (Σ q : S'.Domain, S'.Range q)]

/-- **One-stage link through `ModelPrimArgs.run`.** The trusted primitive simulation of the
lifted, compiled reduction equals the DSL reduction. -/
theorem modelRun_liftCompileB_eq
    [BitCodec (Σ g : (withOpQ I Emb tbl stbl).Tag, ((withOpQ I Emb tbl stbl).dom g).denote)]
    [BitCodec (Σ q : (Σ g : (withOpQ I Emb tbl stbl).Tag, ((withOpQ I Emb tbl stbl).dom g).denote),
      (wireSpec (withOpQ I Emb tbl stbl)).Range q)]
    {B w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred (withOpQ I Emb tbl stbl)}
    {Q_in : G.Domain → Prop} {E : ExtCode O} {EC : ExtCodeC O (withOpQ I Emb tbl stbl)}
    (MP : ModelPrimArgs ℓ Pt)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (rc : RedCode)
    (e : WireIso (wireSpec (withOpQ I Emb tbl stbl)) S')
    (wt : TransducerWireSpec G S' (unifSpec + (MPrimG ℓ Pt + W)) rIn.denote aIn.denote
      aOut.denote out.denote)
    (hcompat : BridgeCompat e wt.bridge)
    (InvN : Nat → RAMSnapshot numRegs → R.σ.denote → Prop) (Reach : Nat → R.σ.denote → Prop)
    (x : rIn.denote) (qFuel : Nat)
    (h : RedHolesRB B w M enc A Q_in E EC (liftRed I Emb tbl stbl R) rc
      (wt.withBridge (wireBridgeT (withOpQ I Emb tbl stbl))) InvN Reach x qFuel)
    (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (hQ : ∀ a, IsQueryBoundP (Adv a) (fun q => q.isRight = true) qFuel)
    (hG : ∀ a, AllGameQueries Q_in (Adv a))
    (hA : AnsOK I Emb tbl stbl (MP.sim W))
    (dW : (t : ιW) → W t) (qW c : ℕ)
    (hd : ∀ g x, A g x ((withOpQ I Emb tbl stbl).dec g x
      (modelDflt ℓ Pt W dW ((withOpQ I Emb tbl stbl).enc g x))))
    (himpl : ∀ g x u, u ∈ support (MP.sim W
      ((withOpQ I Emb tbl stbl).enc g x)) → A g x ((withOpQ I Emb tbl stbl).dec g x u))
    (hY : ∀ j, IsQueryBoundP ((liftRed I Emb tbl stbl R).eval Adv x)
      (fun i => modelCls ℓ Pt ιW j i = true) (![qW, c] j)) :
    MP.run W dW qW c ((compileRedB B w E EC (liftRed I Emb tbl stbl R) rc).eval w M wt Adv x
      qFuel) = R.eval Adv x := by
  have key := liftCompileB_capQ_eq R rc e wt hcompat InvN Reach x qFuel h hB hw Adv hQ hG hA
    (QueryImpl.id' (unifSpec + W)) (modelCls ℓ Pt ιW) ![qW, c] (modelDflt ℓ Pt W dW) hd
    (by simpa [QueryImpl.apply_compose, simulateQ_id'] using himpl) hY
  rw [QueryImpl.simulateQ_compose, simulateQ_id', simulateQ_id'] at key
  exact key

end OneStage

/-! ## 2. Two stages -/

section TwoStage

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt]
  {ιW : Type} {W : OracleSpec ιW}
  {S : Sig} {O : Ops S} {I : Iface S (unifSpec + W)}
  {Emb : TEmbed (unifSpec + W) (unifSpec + (MPrimG ℓ Pt + W))}
  {tbl : OpQTbl O (unifSpec + (MPrimG ℓ Pt + W))} {stbl : SampQTbl I (unifSpec + (MPrimG ℓ Pt + W))}
  {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}
  {ιS₁ ιS₂ : Type} {S₁ : OracleSpec ιS₁} {S₂ : OracleSpec ιS₂}
  [BitCodec S₁.Domain] [BitCodec (Σ q : S₁.Domain, S₁.Range q)]
  [BitCodec S₂.Domain] [BitCodec (Σ q : S₂.Domain, S₂.Range q)]

/-- **Two-stage link through `ModelPrimArgs.run`**: the stage-1 run, paired with its stage-2
continuation, equals the DSL stage-1 run paired with the DSL stage-2 continuation. -/
theorem modelRun_liftCompile2B_pair_eq
    [BitCodec (Σ g : (withOpQ I Emb tbl stbl).Tag, ((withOpQ I Emb tbl stbl).dom g).denote)]
    [BitCodec (Σ q : (Σ g : (withOpQ I Emb tbl stbl).Tag, ((withOpQ I Emb tbl stbl).dom g).denote),
      (wireSpec (withOpQ I Emb tbl stbl)).Range q)]
    {B w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred (withOpQ I Emb tbl stbl)}
    {Q_in : G.Domain → Prop} {E : ExtCode O}
    {EC : ExtCodeC O (withOpQ I Emb tbl stbl)}
    (MP : ModelPrimArgs ℓ Pt)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) (rc : RedCode2)
    (e₁ : WireIso (wireSpec (withOpQ I Emb tbl stbl)) S₁)
    (e₂ : WireIso (wireSpec (withOpQ I Emb tbl stbl)) S₂)
    (ws : TwoStageWireSpec G S₁ S₂ (unifSpec + (MPrimG ℓ Pt + W)) rIn.denote ch.denote
      rIn2.denote aIn.denote aOut.denote out.denote)
    (hc₁ : BridgeCompat e₁ ws.bridge₁) (hc₂ : BridgeCompat e₂ ws.bridge₂)
    (Inv1 Inv2 : Nat → RAMSnapshot numRegs → (liftRed2 I Emb tbl stbl R).σ.denote → Prop)
    (InvP : RAMSnapshot numRegs → (liftRed2 I Emb tbl stbl R).π.denote →
      (liftRed2 I Emb tbl stbl R).σ.denote → Prop)
    (Reach1 Reach2 : Nat → (liftRed2 I Emb tbl stbl R).σ.denote → Prop)
    (ReachP : (liftRed2 I Emb tbl stbl R).π.denote → (liftRed2 I Emb tbl stbl R).σ.denote → Prop)
    (q₁ q₂ : Nat) (x : rIn.denote)
    (h : RedHoles2NYB B w M enc A Q_in (fun _ => True) E EC (liftRed2 I Emb tbl stbl R) rc
      (ws.withBridges (wireBridgeT (withOpQ I Emb tbl stbl)) (wireBridgeT (withOpQ I Emb tbl stbl)))
      Inv1 Inv2 InvP Reach1 Reach2 ReachP q₁ q₂ x)
    (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (hAdv : ∀ a, AllGameQueries Q_in (Adv a))
    (hA : AnsOK I Emb tbl stbl (MP.sim W))
    (dW : (t : ιW) → W t) (qW₁ qW₂ c : ℕ)
    (hd : ∀ g x, A g x ((withOpQ I Emb tbl stbl).dec g x
      (modelDflt ℓ Pt W dW ((withOpQ I Emb tbl stbl).enc g x))))
    (himpl : ∀ g x u, u ∈ support (MP.sim W
      ((withOpQ I Emb tbl stbl).enc g x)) → A g x ((withOpQ I Emb tbl stbl).dec g x u))
    (hY₁ : ∀ j, IsQueryBoundP ((liftRed2 I Emb tbl stbl R).eval1 Adv x q₁ ws.cAOut.defaultVal)
      (fun i => modelCls ℓ Pt ιW j i = true) (![qW₁, c] j))
    (hY₂ : ∀ m y j, IsQueryBoundP
      ((liftRed2 I Emb tbl stbl R).eval2 m y q₂ ws.cAOut.defaultVal)
      (fun i => modelCls ℓ Pt ιW j i = true) (![qW₂, c] j)) :
    (MP.run W dW qW₁ c
        ((compileRed2B B w E EC (liftRed2 I Emb tbl stbl R) rc).eval1 w M ws Adv x q₁) >>=
      fun o => pure (o.1, fun y => MP.run W dW qW₂ c
        ((compileRed2B B w E EC (liftRed2 I Emb tbl stbl R) rc).eval2 w M ws o.2 y q₂))) =
      (R.eval1 Adv x q₁ ws.cAOut.defaultVal >>=
        fun o => pure (o.1, fun y => R.eval2 o.2 y q₂ ws.cAOut.defaultVal)) := by
  have key := liftCompile2B_capQ_game_eq (YOK := fun _ => True) R rc e₁ e₂ ws hc₁ hc₂
    Inv1 Inv2 InvP Reach1 Reach2 ReachP q₁ q₂ x h hB hw Adv hAdv hA
    (QueryImpl.id' (unifSpec + W)) (modelCls ℓ Pt ιW) ![qW₁, c] ![qW₂, c] (modelDflt ℓ Pt W dW)
    hd (by simpa [QueryImpl.apply_compose, simulateQ_id'] using himpl) hY₁
    (fun m y _ j => hY₂ m y j)
    (fun c f => (pure (c, f) : OracleComp (unifSpec + W) _))
    (fun c f g hfg => by
      have : f = g := funext fun y => by simpa only [simulateQ_id'] using hfg y trivial
      rw [this])
  rw [QueryImpl.simulateQ_compose, simulateQ_id', simulateQ_id'] at key
  exact key

end TwoStage

/-! ## 3. The composition link fields -/

section Fields

open CryptoGames.LibsignalSession (Crypto PublicKey GhostState)
open CryptoGames.SM (MakesAtMostQueries gameR)
open CryptoVerification.E2E (Bytes stageOneAsProbComp)
open CryptoVerification.E2E.RAM (SessG BhG PrefixCtx kindAdv prefixStage1 prefixStage2)

/-- The single-session `SM` adversary type of the composition (codomain of `prefixStage2`). -/
abbrev SmAdv (ℓ : ℕ) : Type :=
  CryptoGames.SM.Adversary (GhostState Bytes) (CryptoGames.CBC.Plain ℓ) (BitVec 512) Bytes

/-- `stageOneAsProbComp` commutes with a pure post-map. -/
theorem stageOne_bind_pure {ℓ : ℕ} {α β : Type} (X : OracleComp (unifSpec + SessG ℓ) α)
    (g : α → β) :
    stageOneAsProbComp (X >>= fun o => pure (g o)) = g <$> stageOneAsProbComp X := by
  simp [stageOneAsProbComp, map_eq_bind_pure_comp]

/-- Stage-1-mixed experiments agree when the stage-1 runs paired with their stage-2
continuations agree. -/
theorem stageOne_mixed_eq_of_pair_eq {ℓ : ℕ} {α β β' γ δ : Type}
    (X : OracleComp (unifSpec + SessG ℓ) (α × β)) (X' : OracleComp (unifSpec + SessG ℓ) (α × β'))
    (f : β → γ) (f' : β' → γ)
    (h : (X >>= fun o => pure (o.1, f o.2)) = (X' >>= fun o => pure (o.1, f' o.2)))
    (Ψ : α → γ → ProbComp δ) :
    (stageOneAsProbComp X >>= fun o => Ψ o.1 (f o.2)) =
      (stageOneAsProbComp X' >>= fun o => Ψ o.1 (f' o.2)) := by
  have h' := congrArg stageOneAsProbComp h
  rw [stageOne_bind_pure X (fun o => (o.1, f o.2)),
    stageOne_bind_pure X' (fun o => (o.1, f' o.2))] at h'
  have h'' := congrArg (fun m => m >>= fun p => Ψ p.1 p.2) h'
  simpa only [map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] using h''

/-- Every stage-2 continuation reached by stage 1 is a DSL stage-2 continuation reached by the DSL
stage 1, when the paired runs agree. -/
theorem stageOne_cont_of_pair_eq {ℓ : ℕ} {α β β' γ : Type}
    (X : OracleComp (unifSpec + SessG ℓ) (α × β)) (X' : OracleComp (unifSpec + SessG ℓ) (α × β'))
    (f : β → γ) (f' : β' → γ)
    (h : (X >>= fun o => pure (o.1, f o.2)) = (X' >>= fun o => pure (o.1, f' o.2)))
    (o : α × β) (ho : o ∈ support (stageOneAsProbComp X)) :
    ∃ o' ∈ support (stageOneAsProbComp X'), f' o'.2 = f o.2 := by
  have h' := congrArg (fun m => support (stageOneAsProbComp m)) h
  simp only [stageOne_bind_pure, support_map] at h'
  have hmem : (o.1, f o.2) ∈ (fun o => (o.1, f' o.2)) '' support (stageOneAsProbComp X') := by
    rw [← h']; exact ⟨o, ho, rfl⟩
  obtain ⟨o', ho', he⟩ := hmem
  exact ⟨o', ho', congrArg Prod.snd he⟩

/-- **`kindAdv` transfer**: when the trusted run of the word-RAM `kindRed` equals `X`, the composed
`KeyInd` adversary is `⟨X⟩`. -/
theorem kindAdv_eq_of_run_eq {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (w qTot c : ℕ)
    (wire : TransducerWireSpec (BhG S ℓ) (MPrimG ℓ Pt + SignalPqxdh.keyIndSpec S)
      (unifSpec + (MPrimG ℓ Pt + SignalPqxdh.keyIndSpec S)) Unit Unit Bool Bool)
    (Rk : OracleRAMTransducer) (B : OracleComp (unifSpec + BhG S ℓ) Bool)
    (X : OracleComp (unifSpec + SignalPqxdh.keyIndSpec S) Bool)
    (h : MP.run (SignalPqxdh.keyIndSpec S) (fun _ => SignalPqxdh.KeyIndResponse.noneResp)
      (2 * qTot) c (Rk.eval w RAMMacros.none wire (fun _ => B) () qTot) = X) :
    kindAdv MP w qTot c wire Rk B = ⟨X⟩ := by
  unfold kindAdv; rw [h]

/-- **`prefixBias` / `prefixMQ` transfer** for one session: from the paired-run equality of the
word-RAM `prefixRed` (stage 1 at `SM` cap `0`, stage 2 at cap `qTot`) with a DSL stage-1 run `X'`
and continuations `f'`, every stage-1-mixed experiment agrees at every `flip`, and stage-2 query
bounds transfer. -/
theorem prefixFields_of_pair_eq {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (w qTot c : ℕ) (Rp : TwoStageRAMTransducer)
    (B : OracleComp (unifSpec + BhG S ℓ) Bool) {β : Type}
    (X' : OracleComp (unifSpec + SessG ℓ) (PrefixCtx × β))
    (f' : β → Bool → SmAdv ℓ)
    (h : (prefixStage1 MP w qTot c Rp B >>= fun o =>
        pure (o.1, fun flip => prefixStage2 (S := S) MP w qTot c Rp o.2 flip)) =
      (X' >>= fun o => pure (o.1, f' o.2))) :
    (∀ {δ : Type} (Ψ : PrefixCtx → SmAdv ℓ → ProbComp δ) (flip : Bool),
      (stageOneAsProbComp (prefixStage1 MP w qTot c Rp B) >>= fun o =>
          Ψ o.1 (prefixStage2 (S := S) MP w qTot c Rp o.2 flip)) =
        (stageOneAsProbComp X' >>= fun o => Ψ o.1 (f' o.2 flip))) ∧
    (∀ (q : ℕ),
      (∀ o' ∈ support (stageOneAsProbComp X'), ∀ flip, MakesAtMostQueries (f' o'.2 flip) q) →
      ∀ o ∈ support (stageOneAsProbComp (prefixStage1 MP w qTot c Rp B)), ∀ flip,
        MakesAtMostQueries (prefixStage2 (S := S) MP w qTot c Rp o.2 flip) q) := by
  refine ⟨fun Ψ flip => ?_, fun q hq o ho flip => ?_⟩
  · exact stageOne_mixed_eq_of_pair_eq _ X'
      (fun m flip => prefixStage2 (S := S) MP w qTot c Rp m flip) f' h (fun a g => Ψ a (g flip))
  · obtain ⟨o', ho', he⟩ := stageOne_cont_of_pair_eq _ X'
      (fun m flip => prefixStage2 (S := S) MP w qTot c Rp m flip) f' h o ho
    have := hq o' ho' flip
    rwa [show f' o'.2 flip = prefixStage2 (S := S) MP w qTot c Rp o.2 flip from
      congrFun he flip] at this

end Fields

/-! ## 4. `ModelRAMLink` and `ModelRAMLinked` from the simulation equalities -/

section Linked

open CryptoGames.LibsignalSession (Crypto PublicKey GhostState)
open CryptoGames.SM (MakesAtMostQueries gameR)
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrV1SessionUniformCoins)
open CryptoVerification.E2E (Bytes bhTargetGameSpec stageOneAsProbComp keyIndReductionBudget
  CompositionCostedReductions bhE2ECostBudget bhE2EExpWithKi KeyIndAdvantageForHandshake
  paramsIdsWithSpqr sessionSchemeFixedSpk configRefuseEarlyBobCorr modelIface modelAdvRun
  ComposedAdvantage)
open CryptoVerification.E2E.RAM (SessG PrefixCtx ModelRAMReds ModelRAMFamily ModelRAMRedsOK
  prefixStage1 prefixStage2 kindWire modelRAMTime modelRAMTimeByKind modelWireMin ModelSecureRAM)
open Computational.Proofs.WordRAM.Form1.Composition.Assembly (ModelRAMLink atomicFamily)
open Computational.Proofs.E2E.Dsl.M4ReductionsIface (BhTargetAdvPerInstanceBounded
  bhTargetAdvPerInstanceBounded_modelAdvRun)
open Computational.Proofs.E2E.Dsl.M4AtomicWitness (concreteCompositionRedsAtomic_spec)

/-- The **kind simulation equality** of a word-RAM `kindRed` against `X` on `B_A`: the trusted
primitive run of the word-RAM eval is `X` (the conclusion of `modelRun_liftCompileB_eq` at
`kindWire`). -/
@[expose] def KindSimEq {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt]
    [Inhabited Pt] (S : SignalPqxdh.Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w qTot c : ℕ)
    (Rk : OracleRAMTransducer) (X : OracleComp (unifSpec + SignalPqxdh.keyIndSpec S) Bool)
    (B_A : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool) : Prop :=
  MP.run (SignalPqxdh.keyIndSpec S) (fun _ => SignalPqxdh.KeyIndResponse.noneResp) (2 * qTot) c
    (Rk.eval w RAMMacros.none (kindWire S ℓ Pt) (fun _ => B_A) () qTot) = X

/-- The **prefix simulation equality** of a word-RAM `prefixRed` against a DSL stage-1 run `X'` with
stage-2 continuations `f'` (the conclusion of `modelRun_liftCompile2B_pair_eq` at `prefixWire`). -/
@[expose] def PrefixSimEq {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt]
    [Inhabited Pt] (S : SignalPqxdh.Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w qTot c : ℕ)
    (Rp : TwoStageRAMTransducer) {β : Type} (X' : OracleComp (unifSpec + SessG ℓ) (PrefixCtx × β))
    (f' : β → Bool → SmAdv ℓ)
    (B_A : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool) : Prop :=
  (prefixStage1 (S := S) MP w qTot c Rp B_A >>= fun o =>
      pure (o.1, fun flip => prefixStage2 (S := S) MP w qTot c Rp o.2 flip)) =
    (X' >>= fun o => pure (o.1, f' o.2))

/-- The per-instance word-RAM obligation of the composition, with the link reduced to the two
simulation equalities (`KindSimEq` and `PrefixSimEq`) under `LawfulBitCodec Pt`: a family `D` with
`ModelRAMRedsOK` whose `kindRed` / `prefixRed k` simulate the atomic DSL `kindRed` / `prefixRed k`
through `ModelPrimArgs.run`.

**Remaining obligations & why each is satisfiable** (instantiated in the concrete `compileRedB` /
`compileRed2B` assembly over `liftRestRed` / `liftRestRed2` + `e2eRawTbl` + `e2eWireBij`):
1. `LawfulBitCodec Pt` is carried explicitly (required by `ModelRAMRedsOK`'s `LawfulBitCodec` /
   `CanonBitCodec` conjuncts on `MPrimG ℓ Pt + W`, proved in `CompositionCodecsLawful`).
2. Target and primitive wire bijections (`WireIso` + `BridgeCompatJ`) are **already proved** via
   `e2eKeyIndWireBij` / `e2eSessionWireBij` (`Composition/WireBij`) + `e2ePrimBij` / `e2eWireBij`
   (`OpQueryE2EBij`) + `WireIso.ofBij` (`Session/WireBijIso`), using `e2eRawTbl` (which keeps raw
   `primSpec` answers on the wire and applies `pbytesTakeK` in `OpQ.post`, avoiding truncation loss
   of injectivity).
3. `AnsOK` under `ModelPrimArgs.sim` is **already proved** (`OpQueryModelSim.sim_ansOK` /
   `OpQueryE2EBij.sim_ansOK_raw`).
4. Remaining OPEN obligations on the compiled transducers `compileRedB` / `compileRed2B` at
   `RAMMacros.none`:
   - macro-free inline code `ExtOKOn` on the pure ops of `atomicPureOps` actually reached by
     `atomicFamily` not yet in `CompMFTable.compEMF` (14 pure wire/SPQR/state-codec functions over
     `Bytes`/`GhostState`/`BinState`, all total computable pure functions independent of
     `Pt`/`decT`/`encT`, hence implementable by loop-free/bounded-loop word-RAM sequences at
     `RAMMacros.none`);
   - `RedHolesRB` / `RedHoles2NYB` codec, answer-predicate (`hd`/`himpl`), reachability/halting
     chains (`RAMHandleChainHaltsWithin`, `RAMStage1ChainHaltsWithin`), and per-kind step budgets
     (`RAMKindBudget`, `RAMKindBudget2`) at `ramTime` (satisfiable because `atomicFamily` is proved
     `OpsSizeHonest` / `CompositionCostedReductionsBounded` in `M4AtomicWitness`, `n ≥ 2^16`, and
     `RAMWidthOK` provides `2×` the combined uniform + per-kind step budget);
   - lifted query-class bounds `hY`, `hY₁`, `hY₂` (`modelCls`, being proved in `LiftModelCaps`). -/
@[expose] def ModelRAMSimLinked {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt]
    [Inhabited Pt] (S : SignalPqxdh.Setup) (ℓ : ℕ) : Prop :=
  LawfulBitCodec Pt →
  ∀ (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (Dh : CryptoGames.CKA.DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (lam : Pt)
    (w n : ℕ), RAMWordWindow w → modelWireMin ≤ n → n ≤ ramWireMax →
    SignalPqxdh.SetupFits32 S →
    ∃ D : ModelRAMFamily,
      (∀ (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ),
        RAMWidthOK w
            (2 * (modelRAMTime S ℓ qep b qStart qs n + modelRAMTimeByKind S ℓ qep b qStart qs n))
            n →
          ModelRAMRedsOK S ℓ Pt qep w n b qStart qs
            (D b qStart (∑ k ∈ Finset.range qStart, qs k)
              (Finset.sup (Finset.range qStart) qs))) ∧
      ∀ (_hP : SignalPqxdh.WellFormedPrimitivesδ P)
        (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
        (_hW : RAMWidthOK w
          (2 * (modelRAMTime S ℓ qep b qStart qs n + modelRAMTimeByKind S ℓ qep b qStart qs n))
          n)
        (B_A : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool)
        (_hB : BhTargetAdvPerInstanceBounded S B_A b qStart qs)
        (_hfit : AllGameQueriesFit n B_A),
        KindSimEq S ℓ (⟨P, ⟨C, K, Dh, encPt, encT, decT, lam⟩⟩ : ModelPrimArgs ℓ Pt) w
            (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
            (bhE2ECostBudget S b qStart (∑ k ∈ Finset.range qStart, qs k)
              (Finset.sup (Finset.range qStart) qs) qep ℓ)
            (D b qStart (∑ k ∈ Finset.range qStart, qs k)
              (Finset.sup (Finset.range qStart) qs)).kindRed
            ((atomicFamily Pt S ℓ P C K qep decT encT b qStart
              (∑ k ∈ Finset.range qStart, qs k)
              (Finset.sup (Finset.range qStart) qs)).kindRed.eval (fun _ => B_A) ()) B_A ∧
          ∀ k < qStart,
            PrefixSimEq S ℓ (⟨P, ⟨C, K, Dh, encPt, encT, decT, lam⟩⟩ : ModelPrimArgs ℓ Pt) w
              (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
              (bhE2ECostBudget S b qStart (∑ k ∈ Finset.range qStart, qs k)
                (Finset.sup (Finset.range qStart) qs) qep ℓ)
              ((D b qStart (∑ k ∈ Finset.range qStart, qs k)
                (Finset.sup (Finset.range qStart) qs)).prefixRed k)
              (((atomicFamily Pt S ℓ P C K qep decT encT b qStart
                (∑ k ∈ Finset.range qStart, qs k)
                (Finset.sup (Finset.range qStart) qs)).prefixRed k).eval1 (fun _ => B_A) ()
                (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) false)
              (fun m flip => ((atomicFamily Pt S ℓ P C K qep decT encT b qStart
                (∑ k ∈ Finset.range qStart, qs k)
                (Finset.sup (Finset.range qStart) qs)).prefixRed k).eval2 m flip
                (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) false) B_A

/-- Transfer of the three headline conjuncts along a `ModelRAMLink` to an abstract `Re` (keeping
`Re` opaque so `whnf` never unfolds `concreteCompositionRedsAtomicV2`). -/
theorem composedFields_of_link {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (S : SignalPqxdh.Setup) (ℓ : ℕ)
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (MP : ModelPrimArgs ℓ Pt)
    (w : ℕ) (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (qTot c : ℕ)
    (R : ModelRAMReds) (Re : CompositionCostedReductions S ℓ P C K qep decT encT)
    (A : OracleComp (CryptoVerification.E2E.composedSpec S ℓ (GhostState Bytes)) Bool)
    (L : ModelRAMLink S ℓ P C K qep decT encT MP w b qStart qs qTot c R Re (modelAdvRun A))
    (hBias : 𝒟[bhE2EExpWithKi true S P (SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P) C K ℓ qep
        decT encT (modelAdvRun A)].boolBias ≤
      2 * KeyIndAdvantageForHandshake S P (SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P)
          ⟨Re.kindRed.eval (fun _ => modelAdvRun A) ()⟩ +
        ∑ k ∈ Finset.range qStart, ⨆ flip : Bool,
          𝒟[stageOneAsProbComp ((Re.prefixRed k).eval1 (fun _ => modelAdvRun A) () qTot false) >>=
            fun o =>
              gameR
                (sessionSchemeFixedSpk
                  (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) o.1.1 o.1.2.1) ℓ o.1.2.2)
                3 qep (configRefuseEarlyBobCorr decT encT)
                ((Re.prefixRed k).eval2 o.2 flip qTot false)].boolBias) :
    SignalPqxdh.QueryBounded (CryptoVerification.E2E.RAM.kindAdv MP w qTot c (kindWire S ℓ Pt)
        R.kindRed (modelAdvRun A)) (keyIndReductionBudget S qStart b) ∧
      (∀ k < qStart,
        ∀ o ∈ support (stageOneAsProbComp (prefixStage1 MP w qTot c (R.prefixRed k)
          (modelAdvRun A))),
        ∀ flip, MakesAtMostQueries (prefixStage2 MP w qTot c (R.prefixRed k) o.2 flip) (qs k)) ∧
      ComposedAdvantage
          (modelIface (ℓ := ℓ) P (SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P) C K qep decT encT) A ≤
        2 * KeyIndAdvantageForHandshake S P (SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P)
            (CryptoVerification.E2E.RAM.kindAdv MP w qTot c (kindWire S ℓ Pt) R.kindRed
              (modelAdvRun A)) +
          ∑ k ∈ Finset.range qStart, ⨆ flip : Bool,
            𝒟[stageOneAsProbComp (prefixStage1 MP w qTot c (R.prefixRed k) (modelAdvRun A)) >>=
              fun o =>
                gameR
                  (sessionSchemeFixedSpk
                    (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) o.1.1 o.1.2.1) ℓ
                    o.1.2.2)
                  3 qep (configRefuseEarlyBobCorr decT encT)
                  (prefixStage2 MP w qTot c (R.prefixRed k) o.2 flip)].boolBias := by
  refine ⟨L.kindQB, L.prefixMQ, ?_⟩
  have hAdvEq :
      ComposedAdvantage
        (modelIface (ℓ := ℓ) P (SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P) C K qep decT encT) A =
        𝒟[bhE2EExpWithKi true S P (SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P) C K ℓ qep decT encT
          (modelAdvRun A)].boolBias :=
    congrArg (fun p => 𝒟[p].boolBias)
      (CryptoVerification.E2E.composedExp_modelIface (S := S) (ℓ := ℓ) (Pt := Pt)
        P (SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P) C K qep decT encT A)
  rw [hAdvEq, L.kindAdv]
  have hSum :
      (∑ k ∈ Finset.range qStart, ⨆ flip : Bool,
          𝒟[stageOneAsProbComp (prefixStage1 MP w qTot c (R.prefixRed k) (modelAdvRun A)) >>=
            fun o =>
              gameR
                (sessionSchemeFixedSpk
                  (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) o.1.1 o.1.2.1) ℓ o.1.2.2)
                3 qep (configRefuseEarlyBobCorr decT encT)
                (prefixStage2 MP w qTot c (R.prefixRed k) o.2 flip)].boolBias) =
        ∑ k ∈ Finset.range qStart, ⨆ flip : Bool,
          𝒟[stageOneAsProbComp ((Re.prefixRed k).eval1 (fun _ => modelAdvRun A) () qTot false) >>=
            fun o =>
              gameR
                (sessionSchemeFixedSpk
                  (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) o.1.1 o.1.2.1) ℓ o.1.2.2)
                3 qep (configRefuseEarlyBobCorr decT encT)
                ((Re.prefixRed k).eval2 o.2 flip qTot false)].boolBias :=
    Finset.sum_congr rfl fun k hk => iSup_congr fun flip =>
      congrArg (fun d => d.boolBias) (L.prefixBias k (Finset.mem_range.mp hk) flip)
  rw [hSum]
  exact hBias

end Linked

end Computational.Proofs.WordRAM.Form1.Composition.Link
