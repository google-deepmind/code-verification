/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.QueryCapTransfer2Shared  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.LiftCompileSess  -- proof-setup: allow-public-import

/-!
# Shared-budget two-stage lift-and-compile onto `runAdv2` (SC2)

Untrusted, proofs only. The trusted two-stage adversary maps `runAdv2` (`Specifications/Session/
HeadlineRAM.lean`) put **one** `capQ` over `eval1 >>= fun r => eval2 r.2 ()`. This file transports
`QueryCapTransfer2Shared.compileRed2B_capQ_shared_eq` along a `WireIso`, through the `addRest`
lift, and onto `runAdv2` for the full-`sessTbl` Session lift:

* `compileJ2_capQ_shared_eq`: generic `J`, shared cap, via `eval1_transport`/`eval2_transport`.
* `liftRest2_capQ_shared_eq`: the `addRest` lift, down to the DSL two-stage run.
* `runAdv2_sessCompile2B`: `runAdv2 P W g dIn dA w qF qOut c (compiled lift) Adv x =
  R.eval1 Adv x qF dflt >>= fun o => R.eval2 o.2 () qF dflt`.
-/

public section

set_option autoImplicit false

open MainSecurity (BitCodec RAMMacros RAMSnapshot GameWireCodec TwoStageWireSpec)
open _root_.ReductionDsl (Sig Ty Ops Iface GameCodec TwoStageCostedReduction atomicSig
  atomicSessionOps)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed OpQTbl SampQTbl withOpQ liftRed2 AnsOK
  RestQ WireBij simulateQ_liftRed2_eval1 simulateQ_liftRed2_eval2 inlRed2_eval1 inlRed2_eval2)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL sessIface sampRest noStbl
  sessWireBij)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs wireSpec AnsPred)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (compileRed2B RedHoles2NYB)
open _root_.MainSecurity (capQ)
open Computational.Proofs.WordRAM.Form1.QueryCapTransfer2Shared (compileRed2B_capQ_shared_eq)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso eval1_transport eval2_transport)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT wireBridgeT_toQueryImpl)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (BridgeCompatJ liftRestRed2)

open CryptoVerification.E2E.RAM (SessPrimArgs runAdv2 advWire2 advCls advDflt)
open SessionPrim (sessPrimSpec)

open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open MainSecurity (capQ)
open Matrix (vecCons vecEmpty)
open ReductionDsl (GameCodec Iface Ops Sig TwoStageCostedReduction Ty atomicSessionOps atomicSig)

namespace Computational.Proofs.WordRAM.Session.LiftCompileSess2

open OracleComp OracleSpec

/-! ## 1. Generic `J` -/

section Generic

variable {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'} {J : Iface S T'}
  {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}
  [BitCodec (Σ g : J.Tag, (J.dom g).denote)]
  [BitCodec (Σ q : (Σ g : J.Tag, (J.dom g).denote), (wireSpec J).Range q)]
  {ιS₁ ιS₂ : Type} {S₁ : OracleSpec ιS₁} {S₂ : OracleSpec ιS₂}
  [BitCodec S₁.Domain] [BitCodec (Σ q : S₁.Domain, S₁.Range q)]
  [BitCodec S₂.Domain] [BitCodec (Σ q : S₂.Domain, S₂.Range q)]

/-- **Generic shared-budget two-stage capped equality** over `J`, on the trusted wires. -/
theorem compileJ2_capQ_shared_eq {B w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred J}
    {Q_in : G.Domain → Prop} {YOK : rIn2.denote → Prop} {E : ExtCode O} {EC : ExtCodeC O J}
    (R : TwoStageCostedReduction O J G Cd rIn aIn aOut ch rIn2 out) (rc : RedCode2)
    (e₁ : WireIso (wireSpec J) S₁) (e₂ : WireIso (wireSpec J) S₂)
    (ws : TwoStageWireSpec G S₁ S₂ T' rIn.denote ch.denote rIn2.denote aIn.denote aOut.denote
      out.denote)
    (hc₁ : BridgeCompatJ e₁ ws.bridge₁) (hc₂ : BridgeCompatJ e₂ ws.bridge₂)
    (Inv1 Inv2 : Nat → RAMSnapshot numRegs → R.σ.denote → Prop)
    (InvP : RAMSnapshot numRegs → R.π.denote → R.σ.denote → Prop)
    (Reach1 Reach2 : Nat → R.σ.denote → Prop) (ReachP : R.π.denote → R.σ.denote → Prop)
    (q₁ q₂ : Nat) (x : rIn.denote)
    (h : RedHoles2NYB B w M enc A Q_in YOK E EC R rc
      (ws.withBridges (wireBridgeT J) (wireBridgeT J))
      Inv1 Inv2 InvP Reach1 Reach2 ReachP q₁ q₂ x)
    (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (hAdv : ∀ a, AllGameQueries Q_in (Adv a))
    {ιo : Type} {spec' : OracleSpec ιo} (impl : QueryImpl T' (OracleComp spec'))
    {k : ℕ} (ps : Fin k → ι' → Bool) (b : Fin k → ℕ) (d : (i : ι') → T' i)
    (hd : ∀ g x, A g x (J.dec g x (d (J.enc g x))))
    (himpl : ∀ g x u, u ∈ support (impl (J.enc g x)) → A g x (J.dec g x u))
    (y : rIn2.denote) (hy : YOK y)
    (hY : ∀ j, IsQueryBoundP (R.eval1 Adv x q₁ ws.cAOut.defaultVal >>= fun o =>
      R.eval2 o.2 y q₂ ws.cAOut.defaultVal) (fun i => ps j i = true) (b j)) :
    simulateQ impl (capQ ps b d ((compileRed2B B w E EC R rc).eval1 w M ws Adv x q₁ >>= fun o =>
        (compileRed2B B w E EC R rc).eval2 w M ws o.2 y q₂)) =
      simulateQ impl (R.eval1 Adv x q₁ ws.cAOut.defaultVal >>= fun o =>
        R.eval2 o.2 y q₂ ws.cAOut.defaultVal) := by
  have h1 := eval1_transport e₁ (b₁ := wireBridgeT J) (b₂ := wireBridgeT J)
    (R := compileRed2B B w E EC R rc) (wd := w) (M := M) (w := ws)
    (fun q => by rw [hc₁ q, wireBridgeT_toQueryImpl]) Adv x q₁
  have h2 : ∀ mid y, (compileRed2B B w E EC R rc).eval2 w M ws mid y q₂ =
      (compileRed2B B w E EC R rc).eval2 w M
        (ws.withBridges (wireBridgeT J) (wireBridgeT J)) mid y q₂ := fun mid y =>
    eval2_transport e₂ (b₁ := wireBridgeT J) (b₂ := wireBridgeT J)
      (R := compileRed2B B w E EC R rc) (wd := w) (M := M) (w := ws)
      (fun q => by rw [hc₂ q, wireBridgeT_toQueryImpl]) mid y q₂
  simp only [h1, h2]
  exact compileRed2B_capQ_shared_eq R rc (ws.withBridges (wireBridgeT J) (wireBridgeT J))
    Inv1 Inv2 InvP Reach1 Reach2 ReachP q₁ q₂ x h hB hw
    (wireBridgeT_toQueryImpl _) (wireBridgeT_toQueryImpl _) Adv hAdv impl ps b d
    hd himpl y hy hY

end Generic

/-! ## 2. The `addRest` lift -/

section Rest

variable {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
  {I : Iface S T} {Emb : TEmbed T T'} {tbl : OpQTbl O T'} {stbl : SampQTbl I T'}
  {Rt : RestQ S T'}
  {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}

/-- The lifted two-stage run is answered by `ans` as the DSL two-stage run. -/
theorem simulateQ_liftRestRed2_run {ans : QueryImpl T' (OracleComp T)} (hA : AnsOK I Emb tbl stbl ans)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote)
    (q₁ q₂ : ℕ) (y : rIn2.denote) (dflt : aOut.denote) :
    simulateQ ans ((liftRestRed2 I Emb tbl stbl Rt R).eval1 Adv x q₁ dflt >>= fun o =>
        (liftRestRed2 I Emb tbl stbl Rt R).eval2 o.2 y q₂ dflt) =
      (R.eval1 Adv x q₁ dflt >>= fun o => R.eval2 o.2 y q₂ dflt) := by
  simp only [liftRestRed2, inlRed2_eval1, inlRed2_eval2]
  rw [simulateQ_bind, simulateQ_liftRed2_eval1 hA]
  simp only [simulateQ_liftRed2_eval2 hA]

variable
  [BitCodec (Σ g : (Computational.Proofs.ReductionDsl.OpQuery.Iface.addRest
      (withOpQ I Emb tbl stbl) Rt).Tag,
    ((Computational.Proofs.ReductionDsl.OpQuery.Iface.addRest (withOpQ I Emb tbl stbl) Rt).dom
      g).denote)]
  [BitCodec (Σ q : (Σ g : (Computational.Proofs.ReductionDsl.OpQuery.Iface.addRest
      (withOpQ I Emb tbl stbl) Rt).Tag,
    ((Computational.Proofs.ReductionDsl.OpQuery.Iface.addRest (withOpQ I Emb tbl stbl) Rt).dom
      g).denote),
    (wireSpec (Computational.Proofs.ReductionDsl.OpQuery.Iface.addRest
      (withOpQ I Emb tbl stbl) Rt)).Range q)]
  {ιS₁ ιS₂ : Type} {S₁ : OracleSpec ιS₁} {S₂ : OracleSpec ιS₂}
  [BitCodec S₁.Domain] [BitCodec (Σ q : S₁.Domain, S₁.Range q)]
  [BitCodec S₂.Domain] [BitCodec (Σ q : S₂.Domain, S₂.Range q)]

/-- **`addRest` lift-and-compile, shared-budget two-stage capped equality.** -/
theorem liftRest2_capQ_shared_eq {B w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred (Computational.Proofs.ReductionDsl.OpQuery.Iface.addRest
      (withOpQ I Emb tbl stbl) Rt)}
    {Q_in : G.Domain → Prop} {YOK : rIn2.denote → Prop} {E : ExtCode O}
    {EC : ExtCodeC O (Computational.Proofs.ReductionDsl.OpQuery.Iface.addRest
      (withOpQ I Emb tbl stbl) Rt)}
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) (rc : RedCode2)
    (e₁ : WireIso (wireSpec (Computational.Proofs.ReductionDsl.OpQuery.Iface.addRest
      (withOpQ I Emb tbl stbl) Rt)) S₁)
    (e₂ : WireIso (wireSpec (Computational.Proofs.ReductionDsl.OpQuery.Iface.addRest
      (withOpQ I Emb tbl stbl) Rt)) S₂)
    (ws : TwoStageWireSpec G S₁ S₂ T' rIn.denote ch.denote rIn2.denote aIn.denote aOut.denote
      out.denote)
    (hc₁ : BridgeCompatJ e₁ ws.bridge₁) (hc₂ : BridgeCompatJ e₂ ws.bridge₂)
    (Inv1 Inv2 : Nat → RAMSnapshot numRegs → (liftRestRed2 I Emb tbl stbl Rt R).σ.denote → Prop)
    (InvP : RAMSnapshot numRegs → (liftRestRed2 I Emb tbl stbl Rt R).π.denote →
      (liftRestRed2 I Emb tbl stbl Rt R).σ.denote → Prop)
    (Reach1 Reach2 : Nat → (liftRestRed2 I Emb tbl stbl Rt R).σ.denote → Prop)
    (ReachP : (liftRestRed2 I Emb tbl stbl Rt R).π.denote →
      (liftRestRed2 I Emb tbl stbl Rt R).σ.denote → Prop)
    (q₁ q₂ : Nat) (x : rIn.denote)
    (h : RedHoles2NYB B w M enc A Q_in YOK E EC (liftRestRed2 I Emb tbl stbl Rt R) rc
      (ws.withBridges (wireBridgeT (Computational.Proofs.ReductionDsl.OpQuery.Iface.addRest
          (withOpQ I Emb tbl stbl) Rt))
        (wireBridgeT (Computational.Proofs.ReductionDsl.OpQuery.Iface.addRest
          (withOpQ I Emb tbl stbl) Rt)))
      Inv1 Inv2 InvP Reach1 Reach2 ReachP q₁ q₂ x)
    (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (hAdv : ∀ a, AllGameQueries Q_in (Adv a))
    {ans : QueryImpl T' (OracleComp T)} (hA : AnsOK I Emb tbl stbl ans)
    {ιo : Type} {spec' : OracleSpec ιo} (implT : QueryImpl T (OracleComp spec'))
    {k : ℕ} (ps : Fin k → ι' → Bool) (b : Fin k → ℕ) (d : (i : ι') → T' i)
    (hd : ∀ g x, A g x ((Computational.Proofs.ReductionDsl.OpQuery.Iface.addRest
        (withOpQ I Emb tbl stbl) Rt).dec g x
      (d ((Computational.Proofs.ReductionDsl.OpQuery.Iface.addRest
        (withOpQ I Emb tbl stbl) Rt).enc g x))))
    (himpl : ∀ g x u,
      u ∈ support ((implT ∘ₛ ans) ((Computational.Proofs.ReductionDsl.OpQuery.Iface.addRest
        (withOpQ I Emb tbl stbl) Rt).enc g x)) →
        A g x ((Computational.Proofs.ReductionDsl.OpQuery.Iface.addRest
          (withOpQ I Emb tbl stbl) Rt).dec g x u))
    (y : rIn2.denote) (hy : YOK y)
    (hY : ∀ j, IsQueryBoundP ((liftRestRed2 I Emb tbl stbl Rt R).eval1 Adv x q₁
        ws.cAOut.defaultVal >>= fun o =>
      (liftRestRed2 I Emb tbl stbl Rt R).eval2 o.2 y q₂ ws.cAOut.defaultVal)
      (fun i => ps j i = true) (b j)) :
    simulateQ (implT ∘ₛ ans)
        (capQ ps b d ((compileRed2B B w E EC (liftRestRed2 I Emb tbl stbl Rt R) rc).eval1 w M ws
          Adv x q₁ >>= fun o =>
          (compileRed2B B w E EC (liftRestRed2 I Emb tbl stbl Rt R) rc).eval2 w M ws o.2 y q₂)) =
      simulateQ implT (R.eval1 Adv x q₁ ws.cAOut.defaultVal >>= fun o =>
        R.eval2 o.2 y q₂ ws.cAOut.defaultVal) := by
  rw [compileJ2_capQ_shared_eq (liftRestRed2 I Emb tbl stbl Rt R) rc e₁ e₂ ws hc₁ hc₂
      Inv1 Inv2 InvP Reach1 Reach2 ReachP q₁ q₂ x h hB hw Adv hAdv (implT ∘ₛ ans) ps b d
      hd himpl y hy hY,
    QueryImpl.simulateQ_compose, simulateQ_liftRestRed2_run hA]

end Rest

/-! ## 3. `runAdv2` for the full-`sessTbl` Session lift -/

section Sess

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
  [BitCodec (Σ t : W.Domain, W.Range t)] [∀ t, Inhabited (W t)]
  {C : Crypto} {K : CryptoVerification.LibsignalSpqrV1.MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
  {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
  {rIn aIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote] [BitCodec aIn.denote]

end Sess

end Computational.Proofs.WordRAM.Session.LiftCompileSess2
