/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.OpQuery  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.QueryCapTransfer  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.QueryCapTransfer2  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.WireTransport  -- proof-setup: allow-public-import
public import Computational.Proofs.IntermediateSpecs.MainSecurity.RAMNative  -- proof-setup: allow-public-import

/-!
# Lift-and-compile: op-as-query lift + `compileRedB` + wire transport (SC2)

Untrusted, proofs only. Generic composition used by every Session/Composition family:

1. `liftRed I Emb tbl stbl R` (SC7′) rewrites the DSL reduction `R` over `I` (target `T`) into a
   reduction over `I' := withOpQ I Emb tbl stbl` (target `T'`), sending tabled ops/samplers to
   `T'`-queries;
2. `compileRedB` compiles it to a word-RAM transducer over the compile wire `wireSpec I'`;
3. `WireTransport` re-indexes the compile wire onto the trusted challenger spec `S'` along a
   `WireIso (wireSpec I') S'`.

Main results:
* `liftCompileB_capQ_eq`: under a capped trusted game, the trusted RAM `eval` simulated through
  `implT ∘ₛ ans` equals the DSL `R.eval` simulated through `implT`.
* `liftCompileB_eval_eq_stateful`: the uncapped stateful-challenger form.
* `liftCompileB_bounded`: `RAMTransducerBounded` on the trusted wire at
  `ramBudget w n (ramTime c qFuel n)`.
-/

public section

set_option autoImplicit false

open MainSecurity (BitCodec LawfulBitCodec CanonBitCodec OracleRAMTransducer RAMMacros RAMSnapshot
  RAMHandleChainHaltsWithin RAMTransducerBounded TargetWireBridge TransducerWireSpec
  TwoStageWireSpec TwoStageRAMBudget RAMTwoStageBounded RAMStage1ChainHaltsWithin)
open MainSecurity.RAMBound (ramBudget ramTime adviceBudget ramTimeK ramQueryIOK ramTime0)
open _root_.ReductionDsl (Sig Ty Ops Iface GameCodec CostedReduction TwoStageCostedReduction)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed OpQTbl SampQTbl withOpQ liftRed AnsOK
  simulateQ_liftRed_eval liftRed2 simulateQ_liftRed2_eval1 simulateQ_liftRed2_eval2)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs wireSpec wireBridge AnsPred)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompileRed (RedCode)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB RedHolesRB AllGameQueries
  compileRedB_eval_eqR_stateful compileRedB_time_le_ramTime phaseOverhead)
open Computational.Proofs.WordRAM.Compile.GuardInv (AnswersInSInv)
open _root_.MainSecurity (capQ)
open Computational.Proofs.WordRAM.Form1.QueryCapTransfer (compileRedB_capQ_game_eq)
open Computational.Proofs.WordRAM.Form1.QueryCapTransfer2 (compileRed2B_capQ_game_eq)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (compileRed2B RedHoles2NYB)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso eval_transport
  ramTransducerBounded_transport eval1_transport eval2_transport ramTwoStageBounded_transport)

namespace Computational.Proofs.WordRAM.Session.LiftCompile

open OracleComp OracleSpec

/-! ## 1. The compile-wire bridge as a `TargetWireBridge` -/

section Bridge

variable {S : Sig} {ι : Type} {T : OracleSpec ι}

/-- `wireBridge I` packaged as a trusted-shape `TargetWireBridge`. -/
@[expose] def wireBridgeT (I : Iface S T) : TargetWireBridge (wireSpec I) T where
  fwdUnif := I.fwdU
  fwdChal := fun gx => I.dec gx.1 gx.2 <$> (liftM (T.query (I.enc gx.1 gx.2)) : OracleComp T _)

theorem wireBridgeT_toQueryImpl (I : Iface S T) :
    (wireBridgeT I).toQueryImpl = wireBridge I := by
  funext t
  rcases t with u | ⟨g, x⟩ <;> rfl

end Bridge

/-! ## 2. Eval equality -/

section Eval

variable {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
  {I : Iface S T} {Emb : TEmbed T T'} {tbl : OpQTbl O T'} {stbl : SampQTbl I T'}
  {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
  [BitCodec (Σ g : (withOpQ I Emb tbl stbl).Tag, ((withOpQ I Emb tbl stbl).dom g).denote)]
  [BitCodec (Σ q : (Σ g : (withOpQ I Emb tbl stbl).Tag, ((withOpQ I Emb tbl stbl).dom g).denote),
    (wireSpec (withOpQ I Emb tbl stbl)).Range q)]
  {ιS' : Type} {S' : OracleSpec ιS'} [BitCodec S'.Domain] [BitCodec (Σ q : S'.Domain, S'.Range q)]

/-- Bridge compatibility of a trusted wire with the compile wire of `I'`, along `e`. -/
@[expose] def BridgeCompat (e : WireIso (wireSpec (withOpQ I Emb tbl stbl)) S')
    (b' : TargetWireBridge S' T') : Prop :=
  ∀ q, simulateQ b'.toQueryImpl (e.impl q) = wireBridge (withOpQ I Emb tbl stbl) q

/-- **Trusted `eval` = compile-wire `eval`** of the lifted, compiled reduction. -/
theorem liftCompileB_eval_wire {B w : Nat} {M : RAMMacros} {E : ExtCode O}
    {EC : ExtCodeC O (withOpQ I Emb tbl stbl)}
    (R : CostedReduction O I G Cd rIn aIn aOut out) (rc : RedCode)
    (e : WireIso (wireSpec (withOpQ I Emb tbl stbl)) S')
    (wt : TransducerWireSpec G S' T' rIn.denote aIn.denote aOut.denote out.denote)
    (hcompat : BridgeCompat e wt.bridge)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) (qFuel : Nat) :
    (compileRedB B w E EC (liftRed I Emb tbl stbl R) rc).eval w M wt Adv x qFuel =
      (compileRedB B w E EC (liftRed I Emb tbl stbl R) rc).eval w M
        (wt.withBridge (wireBridgeT (withOpQ I Emb tbl stbl))) Adv x qFuel :=
  eval_transport e _ w M wt _ Adv x qFuel fun q => by
    rw [hcompat q, wireBridgeT_toQueryImpl]

/-- **Lift-and-compile, capped game equality.** Under a capped trusted target implementation
`implT ∘ₛ ans`, the trusted RAM transducer agrees with the DSL reduction `R` under `implT`. -/
theorem liftCompileB_capQ_eq {B w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred (withOpQ I Emb tbl stbl)}
    {Q_in : G.Domain → Prop} {E : ExtCode O} {EC : ExtCodeC O (withOpQ I Emb tbl stbl)}
    (R : CostedReduction O I G Cd rIn aIn aOut out) (rc : RedCode)
    (e : WireIso (wireSpec (withOpQ I Emb tbl stbl)) S')
    (wt : TransducerWireSpec G S' T' rIn.denote aIn.denote aOut.denote out.denote)
    (hcompat : BridgeCompat e wt.bridge)
    (InvN : Nat → RAMSnapshot numRegs → R.σ.denote → Prop) (Reach : Nat → R.σ.denote → Prop)
    (x : rIn.denote) (qFuel : Nat)
    (h : RedHolesRB B w M enc A Q_in E EC (liftRed I Emb tbl stbl R) rc
      (wt.withBridge (wireBridgeT (withOpQ I Emb tbl stbl))) InvN Reach x qFuel)
    (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (hQ : ∀ a, IsQueryBoundP (Adv a) (fun q => q.isRight = true) qFuel)
    (hG : ∀ a, AllGameQueries Q_in (Adv a))
    {ans : QueryImpl T' (OracleComp T)} (hA : AnsOK I Emb tbl stbl ans)
    {ιo : Type} {spec' : OracleSpec ιo} (implT : QueryImpl T (OracleComp spec'))
    {k : ℕ} (ps : Fin k → ι' → Bool) (b : Fin k → ℕ) (d : (i : ι') → T' i)
    (hd : ∀ g x, A g x ((withOpQ I Emb tbl stbl).dec g x (d ((withOpQ I Emb tbl stbl).enc g x))))
    (himpl : ∀ g x u, u ∈ support ((implT ∘ₛ ans) ((withOpQ I Emb tbl stbl).enc g x)) →
      A g x ((withOpQ I Emb tbl stbl).dec g x u))
    (hY : ∀ j, IsQueryBoundP ((liftRed I Emb tbl stbl R).eval Adv x)
      (fun i => ps j i = true) (b j)) :
    simulateQ (implT ∘ₛ ans)
        (capQ ps b d ((compileRedB B w E EC (liftRed I Emb tbl stbl R) rc).eval w M wt Adv x
          qFuel)) =
      simulateQ implT (R.eval Adv x) := by
  rw [liftCompileB_eval_wire R rc e wt hcompat Adv x qFuel,
    compileRedB_capQ_game_eq (liftRed I Emb tbl stbl R) rc _ InvN Reach x qFuel h hB hw
      (wireBridgeT_toQueryImpl _) Adv hQ hG (implT ∘ₛ ans) ps b d hd himpl hY,
    QueryImpl.simulateQ_compose, simulateQ_liftRed_eval hA]

/-- **Lift-and-compile, stateful challenger equality** (no cap). -/
theorem liftCompileB_eval_eq_stateful {B w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred (withOpQ I Emb tbl stbl)}
    {Q_in : G.Domain → Prop} {E : ExtCode O} {EC : ExtCodeC O (withOpQ I Emb tbl stbl)}
    (R : CostedReduction O I G Cd rIn aIn aOut out) (rc : RedCode)
    (e : WireIso (wireSpec (withOpQ I Emb tbl stbl)) S')
    (wt : TransducerWireSpec G S' T' rIn.denote aIn.denote aOut.denote out.denote)
    (hcompat : BridgeCompat e wt.bridge)
    (InvN : Nat → RAMSnapshot numRegs → R.σ.denote → Prop) (Reach : Nat → R.σ.denote → Prop)
    (x : rIn.denote) (qFuel : Nat)
    (h : RedHolesRB B w M enc A Q_in E EC (liftRed I Emb tbl stbl R) rc
      (wt.withBridge (wireBridgeT (withOpQ I Emb tbl stbl))) InvN Reach x qFuel)
    (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (hQ : ∀ a, IsQueryBoundP (Adv a) (fun q => q.isRight = true) qFuel)
    (hG : ∀ a, AllGameQueries Q_in (Adv a))
    {ans : QueryImpl T' (OracleComp T)} (hA : AnsOK I Emb tbl stbl ans)
    {ιo : Type} {spec' : OracleSpec ιo} {σ : Type}
    (chal : QueryImpl T (StateT σ (OracleComp spec'))) (Inv : σ → Prop)
    (hAns : AnswersInSInv ((chal ∘ₛ ans) ∘ₛ wireBridge (withOpQ I Emb tbl stbl)) A Inv)
    (s : σ) (hs : Inv s) :
    (simulateQ (chal ∘ₛ ans)
        ((compileRedB B w E EC (liftRed I Emb tbl stbl R) rc).eval w M wt Adv x qFuel)).run s =
      (simulateQ chal (R.eval Adv x)).run s := by
  rw [liftCompileB_eval_wire R rc e wt hcompat Adv x qFuel,
    compileRedB_eval_eqR_stateful (liftRed I Emb tbl stbl R) rc _ InvN Reach x qFuel h hB hw
      (wireBridgeT_toQueryImpl _) Adv hQ hG (chal ∘ₛ ans) Inv hAns s hs,
    QueryImpl.simulateQ_compose, simulateQ_liftRed_eval hA]

end Eval

/-! ## 3. Bounded-ness on the trusted wire -/

section Bounded

variable {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
  {I : Iface S T} {Emb : TEmbed T T'} {tbl : OpQTbl O T'} {stbl : SampQTbl I T'}
  {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
  [BitCodec (Σ g : (withOpQ I Emb tbl stbl).Tag, ((withOpQ I Emb tbl stbl).dom g).denote)]
  [BitCodec (Σ q : (Σ g : (withOpQ I Emb tbl stbl).Tag, ((withOpQ I Emb tbl stbl).dom g).denote),
    (wireSpec (withOpQ I Emb tbl stbl)).Range q)]
  {ιS' : Type} {S' : OracleSpec ιS'} [BitCodec S'.Domain] [BitCodec (Σ q : S'.Domain, S'.Range q)]

/-- The compiler's internal `ramTime` is below the trusted `RAMBound.ramTime`. -/
theorem compileSim_ramTime_le (c q n : Nat) :
    Computational.Proofs.WordRAM.Compile.CompileSim.ramTime c q n ≤ ramTime c q n := by
  simp only [Computational.Proofs.WordRAM.Compile.CompileSim.ramTime, ramTime, ramTimeK,
    ramQueryIOK, ramTime0]
  generalize (q + 1) * (n + 1) = X
  omega

end Bounded

/-! ## 4. Two-stage variant (D-11) -/

section TwoStage

variable {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
  {I : Iface S T} {Emb : TEmbed T T'} {tbl : OpQTbl O T'} {stbl : SampQTbl I T'}
  {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}
  [BitCodec (Σ g : (withOpQ I Emb tbl stbl).Tag, ((withOpQ I Emb tbl stbl).dom g).denote)]
  [BitCodec (Σ q : (Σ g : (withOpQ I Emb tbl stbl).Tag, ((withOpQ I Emb tbl stbl).dom g).denote),
    (wireSpec (withOpQ I Emb tbl stbl)).Range q)]
  {ιS₁ ιS₂ : Type} {S₁ : OracleSpec ιS₁} {S₂ : OracleSpec ιS₂}
  [BitCodec S₁.Domain] [BitCodec (Σ q : S₁.Domain, S₁.Range q)]
  [BitCodec S₂.Domain] [BitCodec (Σ q : S₂.Domain, S₂.Range q)]

/-- **Lift-and-compile, two-stage capped game equality.** Stage 1 and every Stage-2 call of the
trusted two-stage RAM transducer are capped separately; under `implT ∘ₛ ans` they agree with the DSL
stages of `R` under `implT`, inside any continuation `Φ` observing Stage 2 only through
`simulateQ implT` on `YOK` inputs. -/
theorem liftCompile2B_capQ_game_eq {B w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred (withOpQ I Emb tbl stbl)}
    {Q_in : G.Domain → Prop} {YOK : rIn2.denote → Prop} {E : ExtCode O}
    {EC : ExtCodeC O (withOpQ I Emb tbl stbl)}
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) (rc : RedCode2)
    (e₁ : WireIso (wireSpec (withOpQ I Emb tbl stbl)) S₁)
    (e₂ : WireIso (wireSpec (withOpQ I Emb tbl stbl)) S₂)
    (ws : TwoStageWireSpec G S₁ S₂ T' rIn.denote ch.denote rIn2.denote aIn.denote aOut.denote
      out.denote)
    (hc₁ : BridgeCompat e₁ ws.bridge₁) (hc₂ : BridgeCompat e₂ ws.bridge₂)
    (Inv1 Inv2 : Nat → RAMSnapshot numRegs → (liftRed2 I Emb tbl stbl R).σ.denote → Prop)
    (InvP : RAMSnapshot numRegs → (liftRed2 I Emb tbl stbl R).π.denote →
      (liftRed2 I Emb tbl stbl R).σ.denote → Prop)
    (Reach1 Reach2 : Nat → (liftRed2 I Emb tbl stbl R).σ.denote → Prop)
    (ReachP : (liftRed2 I Emb tbl stbl R).π.denote → (liftRed2 I Emb tbl stbl R).σ.denote → Prop)
    (q₁ q₂ : Nat) (x : rIn.denote)
    (h : RedHoles2NYB B w M enc A Q_in YOK E EC (liftRed2 I Emb tbl stbl R) rc
      (ws.withBridges (wireBridgeT (withOpQ I Emb tbl stbl)) (wireBridgeT (withOpQ I Emb tbl stbl)))
      Inv1 Inv2 InvP Reach1 Reach2 ReachP q₁ q₂ x)
    (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (hAdv : ∀ a, AllGameQueries Q_in (Adv a))
    {ans : QueryImpl T' (OracleComp T)} (hA : AnsOK I Emb tbl stbl ans)
    {ιo : Type} {spec' : OracleSpec ιo} (implT : QueryImpl T (OracleComp spec'))
    {k : ℕ} (ps : Fin k → ι' → Bool) (b₁ b₂ : Fin k → ℕ) (d : (i : ι') → T' i)
    (hd : ∀ g x, A g x ((withOpQ I Emb tbl stbl).dec g x (d ((withOpQ I Emb tbl stbl).enc g x))))
    (himpl : ∀ g x u, u ∈ support ((implT ∘ₛ ans) ((withOpQ I Emb tbl stbl).enc g x)) →
      A g x ((withOpQ I Emb tbl stbl).dec g x u))
    (hY₁ : ∀ j, IsQueryBoundP ((liftRed2 I Emb tbl stbl R).eval1 Adv x q₁ ws.cAOut.defaultVal)
      (fun i => ps j i = true) (b₁ j))
    (hY₂ : ∀ m y, YOK y → ∀ j, IsQueryBoundP
      ((liftRed2 I Emb tbl stbl R).eval2 m y q₂ ws.cAOut.defaultVal)
      (fun i => ps j i = true) (b₂ j))
    {β : Type} (Φ : ch.denote → (rIn2.denote → OracleComp T out.denote) → OracleComp spec' β)
    (hΦ : ∀ c f g, (∀ y, YOK y → simulateQ implT (f y) = simulateQ implT (g y)) →
      Φ c f = Φ c g) :
    (simulateQ (implT ∘ₛ ans)
        (capQ ps b₁ d ((compileRed2B B w E EC (liftRed2 I Emb tbl stbl R) rc).eval1 w M ws Adv x
          q₁)) >>= fun o =>
        Φ o.1 fun y => simulateQ ans
          (capQ ps b₂ d ((compileRed2B B w E EC (liftRed2 I Emb tbl stbl R) rc).eval2 w M ws o.2 y
            q₂))) =
      (simulateQ implT (R.eval1 Adv x q₁ ws.cAOut.defaultVal) >>= fun o =>
        Φ o.1 fun y => R.eval2 o.2 y q₂ ws.cAOut.defaultVal) := by
  have h1 := eval1_transport e₁ (b₁ := wireBridgeT (withOpQ I Emb tbl stbl))
    (b₂ := wireBridgeT (withOpQ I Emb tbl stbl))
    (R := compileRed2B B w E EC (liftRed2 I Emb tbl stbl R) rc) (wd := w) (M := M) (w := ws)
    (fun q => by rw [hc₁ q, wireBridgeT_toQueryImpl]) Adv x q₁
  have h2 : ∀ mid y, (compileRed2B B w E EC (liftRed2 I Emb tbl stbl R) rc).eval2 w M ws mid y q₂ =
      (compileRed2B B w E EC (liftRed2 I Emb tbl stbl R) rc).eval2 w M
        (ws.withBridges (wireBridgeT (withOpQ I Emb tbl stbl))
          (wireBridgeT (withOpQ I Emb tbl stbl))) mid y q₂ := fun mid y =>
    eval2_transport e₂ (b₁ := wireBridgeT (withOpQ I Emb tbl stbl))
      (b₂ := wireBridgeT (withOpQ I Emb tbl stbl))
      (R := compileRed2B B w E EC (liftRed2 I Emb tbl stbl R) rc) (wd := w) (M := M) (w := ws)
      (fun q => by rw [hc₂ q, wireBridgeT_toQueryImpl]) mid y q₂
  have key := compileRed2B_capQ_game_eq (liftRed2 I Emb tbl stbl R) rc
    (ws.withBridges (wireBridgeT (withOpQ I Emb tbl stbl)) (wireBridgeT (withOpQ I Emb tbl stbl)))
    Inv1 Inv2 InvP Reach1 Reach2 ReachP q₁ q₂ x h hB hw
    (wireBridgeT_toQueryImpl _) (wireBridgeT_toQueryImpl _) Adv hAdv (implT ∘ₛ ans) ps b₁ b₂ d
    hd himpl hY₁ hY₂ (fun c f => Φ c fun y => simulateQ ans (f y))
    (fun c f g hfg => hΦ c _ _ fun y hy => by
      simpa only [QueryImpl.simulateQ_compose] using hfg y hy)
  simp only [h1, h2]
  refine key.trans ?_
  rw [QueryImpl.simulateQ_compose, simulateQ_liftRed2_eval1 hA]
  refine bind_congr fun o => ?_
  simp only [simulateQ_liftRed2_eval2 hA]
  rfl

end TwoStage

end Computational.Proofs.WordRAM.Session.LiftCompile
