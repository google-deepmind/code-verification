/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`KCOK`, `lowerKindC`, `rkSiteD`, `compKindAnsPred` exported)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr
-- proof-setup: allow-public-import (`compPureGateHooks`, `compPureCw` in exported `kWalkC`)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit
-- proof-setup: allow-public-import (`kLive` in exported `KCfg.Sound`)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindActive
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift

/-!
# Generic computation walker `kWalkC` into `KCOK` (GENERIC-KOK Track A3)

Untrusted, proofs only. `kWalkC` runs the existing NatRange walkers (`aComp`, `wComp`, `qComp`,
`cWork`) directly on `lowerKindC c`. Since `KCOK P c Q B` is by definition
`KindOK … P (lowerKindC c) Q B`, soundness `kWalkC_sound` is one instance of the generic bridge
`kindOK_of_aComp`, plus `KindOK.post_and`, which adds an independent semantic support triple. No
per-program induction is needed.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindWalkC

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMWordWindow)
open _root_.SignalPqxdh (Primitives Setup)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (Comp Env Expr Iface Ops Sig Ty atomicE2EOps atomicPureOps atomicSig
  e2eKeyIndTargetIface)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv EnvSat IfHooks OpHooks Sat Shp aComp)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift (cWork wComp)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit (activeAnsPred compPureCw
  compPureGateHooks compPureGateHooks_sound)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindActive (KindOK.of_active kLive
  queriesIn_kLive_lowerKindC)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (KindOK kindOK_of_aComp
  lowerKindC lowerKindC_bind lowerKindC_caseOpt_pure lowerKindC_caseSum_pure lowerKindC_ite_pure
  lowerKindC_iter_pure lowerKindC_query_pure lowerKindC_ret lowerKindC_sample_pure lowerKindE_pure
  pureifyExpr qComp rkPureOpW_le_of_gate rkSiteD)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsPureE2EOp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KCOK)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface hwPos)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)

/-! ## `KindOK.post_and` -/

section PostAnd

variable {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}

/-- Strengthen a `KindOK` post with an independent semantic support triple `Rsem`. -/
theorem KindOK.post_and {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {A : AnsPred I} {Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop} {W : SiteD O I}
    {Γ : List (Ty S₀)} {t : Ty S₀} {P : Env Γ → Prop} {cm : Comp O I Γ t}
    {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (h : KindOK w enc A Q_dom W P cm Q B) (Rsem : Env Γ → t.denote → Prop)
    (hsem : ∀ ρ, P ρ → EnvFitsW w enc ρ → ∀ y ∈ gsupp I A (wireEval cm ρ), Rsem ρ y) :
    KindOK w enc A Q_dom W P cm (fun ρ y => Q ρ y ∧ Rsem ρ y) B where
  sok :=
    { fits := h.sok.fits
      post := fun ρ hp hρ y hy => ⟨h.sok.post ρ hp hρ y hy, hsem ρ hp hρ y hy⟩
      dyn := h.sok.dyn }
  qfit := h.qfit

end PostAnd

/-! ## The walker -/

/-- Result of walking a computation: output shape, collected obligation, static cost. -/
structure KRes {S₀ : Sig} (t : Ty S₀) where
  shp : Shp t
  ok : Prop
  cost : ℕ

/-- Walker configuration: pure-op gate parameters, base op hooks, interface hooks, and the static
sampler/query weights and query-domain predicate used by `cWork`/`qComp`. -/
structure KCfg (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt) (w : ℕ)
    (hw : 0 < w) where
  L : ℕ
  G : ℕ
  Nb : ℕ
  K : ℕ
  H : OpHooks (atomicPureOps ℓ Pt)
  Gi : IfHooks (compKindIface S ℓ Pt MP w hw)
  ws : (s : (compKindIface S ℓ Pt MP w hw).smp.Samp) →
    Shp ((compKindIface S ℓ Pt MP w hw).smp.sDom s) → ℕ
  wq : (g : (compKindIface S ℓ Pt MP w hw).Tag) → Shp ((compKindIface S ℓ Pt MP w hw).dom g) → ℕ
  qd : (g : (compKindIface S ℓ Pt MP w hw).Tag) → Shp ((compKindIface S ℓ Pt MP w hw).dom g) → Prop

/-- Gated op hooks of a configuration. -/
@[expose] def KCfg.hooks {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw : 0 < w} (cfg : KCfg S ℓ Pt MP w hw) :
    OpHooks (atomicPureOps ℓ Pt) :=
  compPureGateHooks w cfg.L cfg.G cfg.Nb cfg.K cfg.H

/-- **`kWalkL`**: NatRange shape/obligation/cost walk of an already-lowered computation `lc`. -/
@[expose] def kWalkL {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw : 0 < w} (cfg : KCfg S ℓ Pt MP w hw)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (ε : AEnv Γ)
    (lc : Comp (atomicPureOps ℓ Pt) (compKindIface S ℓ Pt MP w hw) Γ t) : KRes t where
  shp := (aComp w cfg.hooks cfg.Gi ε lc).1
  ok := (aComp w cfg.hooks cfg.Gi ε lc).2 ∧ wComp w cfg.hooks cfg.Gi ε lc ∧
    qComp w cfg.hooks cfg.Gi cfg.qd ε lc
  cost := cWork w cfg.hooks cfg.Gi (compPureCw ℓ Pt cfg.L cfg.G cfg.Nb cfg.K) cfg.ws cfg.wq ε lc

/-- **`kWalkC`**: `kWalkL` of `lowerKindC c`. -/
@[expose] def kWalkC (S : Setup) (ℓ : ℕ) {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w) (cfg : KCfg S ℓ Pt MP w hw)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (ε : AEnv Γ)
    (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) Γ t) : KRes t :=
  kWalkL cfg ε (lowerKindC S ℓ MP w hw c)

/-- Soundness obligations of a configuration against `rkSiteD`/`compKindAnsPred`. The answer hook
need only be sound on live (`kLive`, i.e. `.inl`) tags: `lowerKindC` never queries `.inr`. -/
structure KCfg.Sound {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw : 0 < w} (cap : ℕ)
    (qc : QueryCode (compKindIface S ℓ Pt MP w hw))
    (Q_dom : ∀ g : (compKindIface S ℓ Pt MP w hw).Tag,
      ((compKindIface S ℓ Pt MP w hw).dom g).denote → Prop)
    (cfg : KCfg S ℓ Pt MP w hw) : Prop where
  hH : cfg.H.Sound (aEnc ℓ Pt)
  hS : cfg.Gi.SmpSound (aEnc ℓ Pt)
  hA : cfg.Gi.AnsSound (aEnc ℓ Pt) (activeAnsPred kLive (compKindAnsPred S ℓ Pt MP w hw cap))
  hsmp : ∀ s sh x, Sat (aEnc ℓ Pt) _ sh x → 6 ≤ cfg.ws s sh
  hqry : ∀ g sh x, Sat (aEnc ℓ Pt) _ sh x → qc.XQ g x + 6 ≤ cfg.wq g sh
  hqd : ∀ g sh x, Sat (aEnc ℓ Pt) _ sh x → cfg.qd g sh → Q_dom g x

/-- **`kWalkL_sound`**: a successful walk of any `lc` equal to `lowerKindC c`, plus an independent
semantic support triple `Rsem`, gives `KCOK` with post `Sat shp ∧ Rsem` at budget `cost`. -/
theorem kWalkL_sound {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    (cfg : KCfg S ℓ Pt MP w (hwPos hWin)) (hcfg : cfg.Sound cap qc Q_dom)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (ε : AEnv Γ)
    (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) Γ t)
    (lc : Comp (atomicPureOps ℓ Pt) (compKindIface S ℓ Pt MP w (hwPos hWin)) Γ t)
    (hl : lowerKindC S ℓ MP w (hwPos hWin) c = lc)
    (henv : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → EnvSat (aEnc ℓ Pt) ε ρ)
    (hok : (kWalkL cfg ε lc).ok)
    (Rsem : Env Γ → t.denote → Prop)
    (hsem : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      ∀ y ∈ gsupp (compKindIface S ℓ Pt MP w (hwPos hWin))
        (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap)
        (wireEval (lowerKindC S ℓ MP w (hwPos hWin) c) ρ), Rsem ρ y) :
    KCOK S ℓ w cap MP hWin qc Q_dom P c
      (fun ρ y => Sat (aEnc ℓ Pt) t (kWalkL cfg ε lc).shp y ∧ Rsem ρ y)
      (kWalkL cfg ε lc).cost := by
  unfold KCOK
  refine KindOK.post_and ?_ Rsem hsem
  refine KindOK.of_active ?_ (queriesIn_kLive_lowerKindC S ℓ MP w (hwPos hWin) c)
  rw [hl]
  exact kindOK_of_aComp (compPureGateHooks w cfg.L cfg.G cfg.Nb cfg.K cfg.H) cfg.Gi
    (compPureGateHooks_sound w cfg.L cfg.G cfg.Nb cfg.K cfg.H hcfg.hH) hcfg.hS hcfg.hA
    (compPureCw ℓ Pt cfg.L cfg.G cfg.Nb cfg.K) cfg.ws cfg.wq cfg.qd
    (fun o s x hx hf =>
      rkPureOpW_le_of_gate hWin cfg.L cfg.G cfg.Nb cfg.K cfg.H hcfg.hH o s x hx hf)
    hcfg.hsmp hcfg.hqry hcfg.hqd ε henv hok.1 hok.2.1 hok.2.2
    (fun _ _ _ _ h => h) le_rfl

/-- **`kWalkC_sound`**: `kWalkL_sound` at `lc := lowerKindC c`. -/
theorem kWalkC_sound {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    (cfg : KCfg S ℓ Pt MP w (hwPos hWin)) (hcfg : cfg.Sound cap qc Q_dom)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (ε : AEnv Γ)
    (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) Γ t)
    (henv : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → EnvSat (aEnc ℓ Pt) ε ρ)
    (hok : (kWalkC S ℓ MP w (hwPos hWin) cfg ε c).ok)
    (Rsem : Env Γ → t.denote → Prop)
    (hsem : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      ∀ y ∈ gsupp (compKindIface S ℓ Pt MP w (hwPos hWin))
        (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap)
        (wireEval (lowerKindC S ℓ MP w (hwPos hWin) c) ρ), Rsem ρ y) :
    KCOK S ℓ w cap MP hWin qc Q_dom P c
      (fun ρ y => Sat (aEnc ℓ Pt) t (kWalkC S ℓ MP w (hwPos hWin) cfg ε c).shp y ∧ Rsem ρ y)
      (kWalkC S ℓ MP w (hwPos hWin) cfg ε c).cost :=
  kWalkL_sound cfg hcfg ε c _ rfl henv hok Rsem hsem

/-! ## Cheap source-level lowering `sLowerC?`

`lowerKindC` does not reduce cheaply (`liftE` scans the operator table and `pureifyComp` carries
proofs), so `sLowerC?` lowers the pure fragment by plain structural recursion, and `sLowerC?_spec`
identifies the result with `lowerKindC`. -/

section SLower

variable {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
  {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}

/-- Proof-free projection of an `atomicE2EOps` expression onto `atomicPureOps` (`none` on a
non-pure operator). -/
@[expose] def pureE? : {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} →
    Expr (atomicE2EOps ℓ P C K decT encT) Γ t → Option (Expr (atomicPureOps ℓ Pt) Γ t)
  | _, _, .var v => some (.var v)
  | _, _, .unit => some .unit
  | _, _, .bool b => some (.bool b)
  | _, _, .nat n => some (.nat n)
  | _, _, .none => some .none
  | _, _, .nil => some .nil
  | _, _, .op (Sum.inl (Sum.inl o)) a => (pureE? a).map (.op o)
  | _, _, .op (Sum.inl (Sum.inr _)) _ => none
  | _, _, .op (Sum.inr _) _ => none
  | _, _, .mulK k a => (pureE? a).map (.mulK k)
  | _, _, .divK k a => (pureE? a).map (.divK k)
  | _, _, .modK k a => (pureE? a).map (.modK k)
  | _, _, .not a => (pureE? a).map .not
  | _, _, .fst a => (pureE? a).map .fst
  | _, _, .snd a => (pureE? a).map .snd
  | _, _, .inl a => (pureE? a).map .inl
  | _, _, .inr a => (pureE? a).map .inr
  | _, _, .some a => (pureE? a).map .some
  | _, _, .len a => (pureE? a).map .len
  | _, _, .tconst a => (pureE? a).map .tconst
  | _, _, .add a b => (pureE? a).bind fun a' => (pureE? b).map (.add a')
  | _, _, .sub a b => (pureE? a).bind fun a' => (pureE? b).map (.sub a')
  | _, _, .lt a b => (pureE? a).bind fun a' => (pureE? b).map (.lt a')
  | _, _, .eqN a b => (pureE? a).bind fun a' => (pureE? b).map (.eqN a')
  | _, _, .and a b => (pureE? a).bind fun a' => (pureE? b).map (.and a')
  | _, _, .pair a b => (pureE? a).bind fun a' => (pureE? b).map (.pair a')
  | _, _, .cons a b => (pureE? a).bind fun a' => (pureE? b).map (.cons a')
  | _, _, .take a b => (pureE? a).bind fun a' => (pureE? b).map (.take a')
  | _, _, .appendL k a b => (pureE? a).bind fun a' => (pureE? b).map (.appendL k a')
  | _, _, .findB k a b => (pureE? a).bind fun a' => (pureE? b).map (.findB k a')
  | _, _, .anyB k a b => (pureE? a).bind fun a' => (pureE? b).map (.anyB k a')
  | _, _, .mapB k a b => (pureE? a).bind fun a' => (pureE? b).map (.mapB k a')
  | _, _, .tget a b => (pureE? a).bind fun a' => (pureE? b).map (.tget a')
  | _, _, .letE a b => (pureE? a).bind fun a' => (pureE? b).map (.letE a')
  | _, _, .ite a b c => (pureE? a).bind fun a' => (pureE? b).bind fun b' =>
      (pureE? c).map (.ite a' b')
  | _, _, .caseOpt a b c => (pureE? a).bind fun a' => (pureE? b).bind fun b' =>
      (pureE? c).map (.caseOpt a' b')
  | _, _, .caseSum a b c => (pureE? a).bind fun a' => (pureE? b).bind fun b' =>
      (pureE? c).map (.caseSum a' b')
  | _, _, .foldrB k a b c => (pureE? a).bind fun a' => (pureE? b).bind fun b' =>
      (pureE? c).map (.foldrB k a' b')
  | _, _, .tset a b c => (pureE? a).bind fun a' => (pureE? b).bind fun b' =>
      (pureE? c).map (.tset a' b')

private theorem map_some_inv {α β : Type _} {f : α → β} {x : Option α} {y : β}
    (h : x.map f = some y) : ∃ a, x = some a ∧ f a = y := by
  cases x with
  | none => cases h
  | some a => exact ⟨a, rfl, Option.some.inj h⟩

set_option hygiene false in
local macro "pe1" : tactic => `(tactic| (
  intro e' h
  simp only [pureE?, Option.map_eq_some_iff] at h
  obtain ⟨a', ha, rfl⟩ := h
  obtain ⟨h1, rfl⟩ := ih a' ha
  exact ⟨h1, rfl⟩))

set_option hygiene false in
local macro "pe2" : tactic => `(tactic| (
  intro e' h
  simp only [pureE?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨a', ha, b', hb, rfl⟩ := h
  obtain ⟨h1, rfl⟩ := ih1 a' ha
  obtain ⟨h2, rfl⟩ := ih2 b' hb
  exact ⟨⟨h1, h2⟩, rfl⟩))

set_option hygiene false in
local macro "pe3" : tactic => `(tactic| (
  intro e' h
  simp only [pureE?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨a', ha, b', hb, c', hc, rfl⟩ := h
  obtain ⟨h1, rfl⟩ := ih1 a' ha
  obtain ⟨h2, rfl⟩ := ih2 b' hb
  obtain ⟨h3, rfl⟩ := ih3 c' hc
  exact ⟨⟨h1, h2, h3⟩, rfl⟩))

/-- `pureE?` agrees with `pureifyExpr`. -/
theorem pureE?_spec {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicE2EOps ℓ P C K decT encT) Γ t) :
    ∀ e', pureE? e = some e' → ∃ h : ExprOps IsPureE2EOp e, pureifyExpr e h = e' := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil =>
    intro e' h; simp only [pureE?, Option.some.injEq] at h; subst h; exact ⟨trivial, rfl⟩
  | op o a ih =>
    rcases o with (o | o) | o
    · intro e' h
      simp only [pureE?] at h
      obtain ⟨a', ha, rfl⟩ := map_some_inv h
      obtain ⟨h1, rfl⟩ := ih a' ha
      exact ⟨⟨trivial, h1⟩, rfl⟩
    all_goals (intro e' h; simp only [pureE?, reduceCtorEq] at h)
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih
  | inr _ ih | some _ ih | len _ ih | tconst _ ih => pe1
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2
  | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 | tget _ _ ih1 ih2
  | letE _ _ ih1 ih2 => pe2
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
  | foldrB _ _ _ _ ih1 ih2 ih3 | tset _ _ _ ih1 ih2 ih3 => pe3

end SLower

/-- **`sLowerC?`**: proof-free structural lowering of the pure fragment (pure `ret`/`sample`/
`query`/`bind`/`ite`/`caseOpt`/`caseSum`/`iter`; `none` elsewhere). -/
@[expose] def sLowerC? (S : Setup) (ℓ : ℕ) {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w) :
    {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} →
    Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) Γ t →
    Option (Comp (atomicPureOps ℓ Pt) (compKindIface S ℓ Pt MP w hw) Γ t)
  | _, _, .ret e => (pureE? e).map .ret
  | _, _, .sample s e => (pureE? e).map (.sample (I := compKindIface S ℓ Pt MP w hw) s)
  | _, _, .query g e =>
    (pureE? e).map (.query (I := compKindIface S ℓ Pt MP w hw) (.inl (.inr (.inr g))))
  | _, _, .bind c k => (sLowerC? S ℓ MP w hw c).bind fun c' =>
      (sLowerC? S ℓ MP w hw k).map (.bind c')
  | _, _, .ite b c d => (pureE? b).bind fun b' => (sLowerC? S ℓ MP w hw c).bind fun c' =>
      (sLowerC? S ℓ MP w hw d).map (.ite b' c')
  | _, _, .caseOpt e n s => (pureE? e).bind fun e' => (sLowerC? S ℓ MP w hw n).bind fun n' =>
      (sLowerC? S ℓ MP w hw s).map (.caseOpt e' n')
  | _, _, .caseSum e l r => (pureE? e).bind fun e' => (sLowerC? S ℓ MP w hw l).bind fun l' =>
      (sLowerC? S ℓ MP w hw r).map (.caseSum e' l')
  | _, _, .iter n e body => (pureE? e).bind fun e' =>
      (sLowerC? S ℓ MP w hw body).map (.iter n e')
  | _, _, .findM _ _ _ => none
  | _, _, .anyM _ _ _ => none
  | _, _, .mapM _ _ _ => none
  | _, _, .consumeFirstM _ _ _ _ => none
  | _, _, .foldM _ _ _ _ => none

/-- `sLowerC?` agrees with `lowerKindC`. -/
theorem sLowerC?_spec (S : Setup) (ℓ : ℕ) {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) Γ t) :
    ∀ c', sLowerC? S ℓ MP w hw c = some c' → lowerKindC S ℓ MP w hw c = c' := by
  induction c with
  | ret e =>
    intro c' h
    simp only [sLowerC?, Option.map_eq_some_iff] at h
    obtain ⟨e', he, rfl⟩ := h
    obtain ⟨hp, rfl⟩ := pureE?_spec e e' he
    exact (lowerKindC_ret S ℓ MP w hw e).trans (lowerKindE_pure S ℓ MP w hw e hp)
  | sample s e =>
    intro c' h
    simp only [sLowerC?] at h
    obtain ⟨e', he, rfl⟩ := map_some_inv h
    obtain ⟨hp, rfl⟩ := pureE?_spec e e' he
    exact lowerKindC_sample_pure S ℓ MP w hw s e hp
  | query g e =>
    intro c' h
    simp only [sLowerC?] at h
    obtain ⟨e', he, rfl⟩ := map_some_inv h
    obtain ⟨hp, rfl⟩ := pureE?_spec e e' he
    exact lowerKindC_query_pure S ℓ MP w hw g e hp
  | bind c k ihc ihk =>
    intro c' h
    simp only [sLowerC?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨c₁, hc, k₁, hk, rfl⟩ := h
    rw [lowerKindC_bind, ihc c₁ hc, ihk k₁ hk]
  | ite b c d ihc ihd =>
    intro c' h
    simp only [sLowerC?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨b₁, hb, c₁, hc, d₁, hd, rfl⟩ := h
    obtain ⟨hp, rfl⟩ := pureE?_spec b b₁ hb
    rw [lowerKindC_ite_pure S ℓ MP w hw b c d hp, ihc c₁ hc, ihd d₁ hd]
  | caseOpt e n s ihn ihs =>
    intro c' h
    simp only [sLowerC?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨e₁, he, n₁, hn, s₁, hs, rfl⟩ := h
    obtain ⟨hp, rfl⟩ := pureE?_spec e e₁ he
    rw [lowerKindC_caseOpt_pure S ℓ MP w hw e n s hp, ihn n₁ hn, ihs s₁ hs]
  | caseSum e l r ihl ihr =>
    intro c' h
    simp only [sLowerC?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨e₁, he, l₁, hl, r₁, hr, rfl⟩ := h
    obtain ⟨hp, rfl⟩ := pureE?_spec e e₁ he
    rw [lowerKindC_caseSum_pure S ℓ MP w hw e l r hp, ihl l₁ hl, ihr r₁ hr]
  | iter n e body ih =>
    intro c' h
    simp only [sLowerC?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨e₁, he, b₁, hb, rfl⟩ := h
    obtain ⟨hp, rfl⟩ := pureE?_spec e e₁ he
    rw [lowerKindC_iter_pure S ℓ MP w hw n e body hp, ih b₁ hb]
  | findM | anyM | mapM | consumeFirstM | foldM =>
    intro c' h; simp only [sLowerC?, reduceCtorEq] at h

/-- **`kWalkS`**: `kWalkL` of the cheap lowering `sLowerC? c`. -/
@[expose] def kWalkS (S : Setup) (ℓ : ℕ) {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w) (cfg : KCfg S ℓ Pt MP w hw)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (ε : AEnv Γ)
    (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) Γ t)
    (hs : (sLowerC? S ℓ MP w hw c).isSome) : KRes t :=
  kWalkL cfg ε ((sLowerC? S ℓ MP w hw c).get hs)

/-- **`kWalkS_sound`**: `kWalkL_sound` at the cheap lowering. -/
theorem kWalkS_sound {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    (cfg : KCfg S ℓ Pt MP w (hwPos hWin)) (hcfg : cfg.Sound cap qc Q_dom)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (ε : AEnv Γ)
    (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) Γ t)
    (hs : (sLowerC? S ℓ MP w (hwPos hWin) c).isSome)
    (henv : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → EnvSat (aEnc ℓ Pt) ε ρ)
    (hok : (kWalkS S ℓ MP w (hwPos hWin) cfg ε c hs).ok)
    (Rsem : Env Γ → t.denote → Prop)
    (hsem : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      ∀ y ∈ gsupp (compKindIface S ℓ Pt MP w (hwPos hWin))
        (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap)
        (wireEval (lowerKindC S ℓ MP w (hwPos hWin) c) ρ), Rsem ρ y) :
    KCOK S ℓ w cap MP hWin qc Q_dom P c
      (fun ρ y => Sat (aEnc ℓ Pt) t (kWalkS S ℓ MP w (hwPos hWin) cfg ε c hs).shp y ∧ Rsem ρ y)
      (kWalkS S ℓ MP w (hwPos hWin) cfg ε c hs).cost :=
  kWalkL_sound cfg hcfg ε c _ (sLowerC?_spec S ℓ MP w (hwPos hWin) c _ (Option.some_get hs).symm)
    henv hok Rsem hsem

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindWalkC
