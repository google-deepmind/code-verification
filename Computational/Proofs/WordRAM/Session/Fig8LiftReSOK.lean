/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SessionCostedHalt  -- proof-setup: allow-public-import dummyFig8SmRed appears in exported definitions
public import Computational.Proofs.WordRAM.Session.Fig8LiftSOK  -- proof-setup: allow-public-import SessOK and its combinators appear in exported definitions
public import Computational.Proofs.WordRAM.Session.Fig8SimBridge  -- proof-setup: allow-public-import Fig8SimPkg and fig8ROutBound_inl_none appear in exported definitions
public import Computational.Proofs.WordRAM.Session.LiftReC  -- proof-setup: allow-public-import liftReC appears in exported definitions
public import Computational.Proofs.ReductionDsl.PureAuxMacroLift  -- proof-setup: allow-public-import PureAuxBundle and compilePureAuxComp appear in exported definitions

/-!
# `SessOK → Fig8SimPkg` Constructor & Closed Dummy Packages (`Fig8LiftReSOK`)

**Not trusted.** `Fig8G` mirror of `OuterDFDeliverForgeLift.DFSimPkg.of_sessOK`:

* `Fig8SimPkg.of_sessOK`: builds a `Fig8SimPkg` from `RedOps`, `GsuppFiniteAll`, and `SessOK`
  certificates (on `sessDynKit`) for `liftReC … R₀.init/handle/finish`.
* `dummyFig8SmRed_fig8SimPkg`, `dummyRed_inlNone_fig8SimPkg`: closed packages
  (`xI = xS = xF = 0`); the latter discharges the `hDummy` argument of `Fig8SimPkg.guardRed`.
* Generic `liftReC` structure/SessOK-transfer combinators (`LiftQFree` heads):
  `liftReC_{ret,ite,caseOpt,caseSum,query,sample_bool}_of_qFree` and
  `SessOK.liftRe_{ret,ite,caseOpt,caseSum,query,sample_bool}` (with `liftReC_bind` from `LiftReC`
  and `SessOK.liftRe_bind`), stated for an arbitrary target interface `I`, answer predicate `A`, and
  site data `Wd`, so they are reusable for `Fig8G`, `CkaG`, and DF reductions.
* Source-level induction for compiled pure/aux programs: `LExprOK` (leaf obligation on a compiled
  expression), the derivation `SrcOK M P c Q B` over source `Comp` constructors
  (`ret/bind/ite/caseOpt/caseSum/sample/query/iter/findM/anyM/mapM/consumeFirstM/foldM/conseq`), soundness
  `SrcOK.sessOK : SrcOK … c … → SessOK … (liftReC (compilePureAuxComp M c)) …`, and the
  `KitMacroCert`-shaped site adapters `SrcOK.sample_of_call` / `SrcOK.query_of_call`. 
* Generic base rules `SessOK.mapM` / `SessOK.consumeFirstM` (any `S/O/I`), and loop transfer
  combinators `liftReC_{iter,findM,anyM,mapM,consumeFirstM,foldM}_of_qFree` and
  `SessOK.liftRe_{iter,findM,anyM,mapM,consumeFirstM,foldM}`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8G)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec RAMMacros)
open ReductionDsl (Comp CostedReduction Env Expr Iface Ops Sig Ty UniformSamplerTag atomicFig8Ops
  atomicSessionOps atomicSig fig8SmCodec)

namespace Computational.Proofs.WordRAM.Session.Fig8LiftReSOK

open SessionPrim (sessPrimSpec)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.MacroLift (dummyRed)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl SampQTbl TEmbed guardQ liftC liftE qFree)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.SessionCostedHalt (dummyFig8SmRed)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (RedOps)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI reSampR)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessDynKit sitesOK_of_compOps)
open Computational.Proofs.WordRAM.Session.Fig8Compile (fig8ToSessOps inlOpsC inlOpsE
  inlOpsE_eval liftSessBaseRed ptStbl sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (fig8ToSessOps_redOps fig8UnliftedOpB
  reSamp_liftSessBaseRed_redOps)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl exprFitsW_inlOpsE
  exprWork_inlOpsE)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (Fig8RMatch fig8RMatch_inl_none)
open Computational.Proofs.WordRAM.Session.Fig8SimBridge (Fig8ROutBound Fig8SimPkg
  fig8ROutBound_inl_none)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC)

/-- **Master `SessOK → Fig8SimPkg` constructor**: builds `Fig8SimPkg` directly from `RedOps`,
`GsuppFiniteAll`, and `SessOK` certificates on `init`, `handle`, and `finish`. -/
noncomputable def Fig8SimPkg.of_sessOK {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {n q : ℕ}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)))}
    (hfin : GsuppFiniteAll (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))) Ans)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    {Q_in : (Fig8G Pt ℓ).Domain → Prop}
    {qFuel xI xS xF : ℕ}
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) .unit .unit .bool .bool)
    (hOps₀ : RedOps (fun o => fig8UnliftedOpB o = true) R₀)
    (Reach : ℕ → R₀.σ.denote → Prop)
    (hQinVal : ∀ t, Q_in t →
      ValFitsW w (aEnc ℓ Pt) (fig8SmCodec ℓ Pt).Q ((fig8SmCodec ℓ Pt).qenc t))
    (hReachVal : ∀ k s, k ≤ qFuel → Reach k s → ValFitsW w (aEnc ℓ Pt) R₀.σ s)
    (hInit : SessOK w (aEnc ℓ Pt) Ans (sessDynKit hw64 hw192 RAMMacros.none hfin qc).W
      (fun _ => True)
      (liftReC C K Dh encPt encT decT lam I (by omega) R₀.init)
      (fun _ v => Reach qFuel v.2) xI)
    (hHandle : ∀ k < qFuel, ∀ t, Q_in t →
      SessOK w (aEnc ℓ Pt) Ans (sessDynKit hw64 hw192 RAMMacros.none hfin qc).W
        (fun ρ => Reach (k + 1) (envHd ρ) ∧ envHd (envTl ρ) = (fig8SmCodec ℓ Pt).qenc t)
        (liftReC C K Dh encPt encT decT lam I (by omega) R₀.handle)
        (fun _ v => Reach k v.2 ∧ Fig8RMatch t v.1 ∧
          Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1) xS)
    (hFin : ∀ k ≤ qFuel,
      SessOK w (aEnc ℓ Pt) Ans (sessDynKit hw64 hw192 RAMMacros.none hfin qc).W
        (fun ρ => Reach k (envHd ρ))
        (liftReC C K Dh encPt encT decT lam I (by omega) R₀.finish)
        (fun _ _ => True) xF) :
    Fig8SimPkg C K Dh encPt encT decT lam I w (by omega) n q Ans qc Q_in qFuel xI xS xF R₀ :=
  let hw0 : 0 < w := by omega
  let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
  let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
    (fig8ToSessOps K decT R₀))
  let kit := sessDynKit hw64 hw192 RAMMacros.none hfin qc
  have hRops := reSamp_liftSessBaseRed_redOps f (fig8ToSessOps_redOps K decT hOps₀)
  { Reach := Reach
    qinVal := hQinVal
    reachVal := hReachVal
    reachInit := fun v hv => hInit.post (.cons () .nil) trivial ⟨trivial, trivial⟩ v hv
    reachStep := fun k s hk hR t ht v hv =>
      ((hHandle k hk t ht).post (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))
        ⟨hR, rfl⟩ ⟨hReachVal (k + 1) s (by omega) hR, hQinVal t ht, trivial⟩ v hv).1
    fitsInit := hInit.fits (.cons () .nil) trivial ⟨trivial, trivial⟩
    fitsStep := fun k t s hk ht hR hs hq =>
      (hHandle k hk t ht).fits (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))
        ⟨hR, rfl⟩ ⟨hs, hq, trivial⟩
    fitsFin := fun k s b hk hR hs =>
      (hFin k hk).fits (.cons s (.cons b .nil)) hR ⟨hs, trivial, trivial⟩
    xInit :=
      let ⟨XI, hXI, hbI⟩ := kit.xVD R_re.init
      ⟨XI, hXI, (hbI _ (sitesOK_of_compOps Ans R_re.init _ hRops.1)).trans
        (hInit.dyn (.cons () .nil) trivial ⟨trivial, trivial⟩)⟩
    xStep :=
      let ⟨XS, hXS, hbS⟩ := kit.xVD R_re.handle
      ⟨XS, hXS, fun k t s hk ht hR hs hq =>
        (hbS _ (sitesOK_of_compOps Ans R_re.handle _ hRops.2.1)).trans
          ((hHandle k hk t ht).dyn (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))
            ⟨hR, rfl⟩ ⟨hs, hq, trivial⟩)⟩
    xFin :=
      let ⟨XF, hXF, hbF⟩ := kit.xVD R_re.finish
      ⟨XF, hXF, fun k s b hk hR hs =>
        (hbF _ (sitesOK_of_compOps Ans R_re.finish _ hRops.2.2)).trans
          ((hFin k hk).dyn (.cons s (.cons b .nil)) hR ⟨hs, trivial, trivial⟩)⟩
    outMatch := fun k t s hk ht hR hs hq v hv =>
      let ⟨_, hm, hob⟩ :=
        (hHandle k hk t ht).post (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))
          ⟨hR, rfl⟩ ⟨hs, hq, trivial⟩ v hv
      ⟨hm, hob⟩ }

/-- Closed `Fig8SimPkg` for `dummyFig8SmRed` (`xI = 0`, `xS = 0`, `xF = 0`). -/
noncomputable def dummyFig8SmRed_fig8SimPkg {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {ιW : Type} {W : OracleSpec ιW}
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (n q : ℕ)
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)))}
    (hfin : GsuppFiniteAll (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))) Ans)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (Q_in : (Fig8G Pt ℓ).Domain → Prop)
    (hQinVal : ∀ t, Q_in t →
      ValFitsW w (aEnc ℓ Pt) (fig8SmCodec ℓ Pt).Q ((fig8SmCodec ℓ Pt).qenc t))
    (qFuel : ℕ) :
    Fig8SimPkg C K Dh encPt encT decT lam I w (by omega) n q Ans qc Q_in qFuel 0 0 0
      (dummyFig8SmRed ℓ C Dh encPt encT lam (withAtomicSmp I)) :=
  Fig8SimPkg.of_sessOK hw64 hw192 hfin qc
    (dummyFig8SmRed ℓ C Dh encPt encT lam (withAtomicSmp I))
    ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩
    (fun _ _ => True)
    hQinVal
    (fun _ _ _ _ => trivial)
    (SessOK.ret Ans _ (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial)
      (fun _ _ _ => le_rfl))
    (fun _ _ t _ =>
      SessOK.ret Ans _ (fun _ _ _ => ⟨trivial, trivial⟩)
        (fun _ _ _ => ⟨trivial, fig8RMatch_inl_none t, fig8ROutBound_inl_none w n q⟩)
        (fun _ _ _ => le_rfl))
    (fun _ _ =>
      SessOK.ret Ans _ (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => le_rfl))

/-- Closed `Fig8SimPkg` for `dummyRed .unit (.inl .none) (.bool false)` (the `guardRed false`
branch); discharges `Fig8SimPkg.guardRed`'s `hDummy`. -/
noncomputable def dummyRed_inlNone_fig8SimPkg {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {ιW : Type} {W : OracleSpec ιW}
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (n q : ℕ)
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)))}
    (hfin : GsuppFiniteAll (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))) Ans)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (Q_in : (Fig8G Pt ℓ).Domain → Prop)
    (hQinVal : ∀ t, Q_in t →
      ValFitsW w (aEnc ℓ Pt) (fig8SmCodec ℓ Pt).Q ((fig8SmCodec ℓ Pt).qenc t))
    (qFuel : ℕ) :
    Fig8SimPkg C K Dh encPt encT decT lam I w (by omega) n q Ans qc Q_in qFuel 0 0 0
      (dummyRed (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (I := withAtomicSmp I)
        (G := Fig8G Pt ℓ) (C := fig8SmCodec ℓ Pt) (rIn := .unit) (aOut := .bool)
        .unit (.inl .none) (.bool false)) :=
  Fig8SimPkg.of_sessOK hw64 hw192 hfin qc _
    ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩
    (fun _ _ => True)
    hQinVal
    (fun _ _ _ _ => trivial)
    (SessOK.ret Ans _ (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial)
      (fun _ _ _ => le_rfl))
    (fun _ _ t _ =>
      SessOK.ret Ans _ (fun _ _ _ => ⟨trivial, trivial⟩)
        (fun _ _ _ => ⟨trivial, fig8RMatch_inl_none t, fig8ROutBound_inl_none w n q⟩)
        (fun _ _ _ => le_rfl))
    (fun _ _ =>
      SessOK.ret Ans _ (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => le_rfl))

/-! ## Generic base `SessOK` rules for `mapM` / `consumeFirstM`

`Fig8LiftSOK` provides `SessOK.{iter,findM,anyM,foldM}`; these two complete the loop family. They
are stated for an arbitrary `S/O/I`, so the Multi-FS router kit can reuse them. -/

section GenericLoops

open _root_.MainSecurity (Fits)
open Computational.Proofs.WordRAM.Compile.Interface (wireEval gsupp)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.DynSites (dynX)
open Computational.Proofs.WordRAM.Compile.ExprCompile (loopX)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_mapML_mem gsupp_consumeFirstML_mem)

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

private theorem sum_map_le_const' {α : Type} (c : ℕ) :
    ∀ (xs : List α) (f : α → ℕ), (∀ x ∈ xs, f x ≤ c) → (xs.map f).sum ≤ xs.length * c
  | [], _, _ => by simp
  | x :: xs, f, h => by
    have h1 := h x List.mem_cons_self
    have h2 := sum_map_le_const' c xs f fun y hy => h y (List.mem_cons_of_mem x hy)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-- `mapM`: each element result satisfies `R`; the output length equals the clamped input length. -/
theorem SessOK.mapM {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {W : SiteD O I} {Γ : List (Ty S)} {a b : Ty S}
    {P : Env Γ → Prop} (Kc Mc : ℕ) (l : Expr O Γ (.list a)) (f : Comp O I (a :: Γ) b)
    {ElemOK : Env Γ → a.denote → Prop} {R : Env Γ → b.denote → Prop} {Bl Bf : ℕ}
    (hK : Fits w Kc)
    (hl : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc l ρ ∧ exprWork W.f l ρ ≤ Bl ∧
      ((l.eval ρ).take Kc).length ≤ Mc ∧ ∀ x ∈ (l.eval ρ).take Kc, ElemOK ρ x)
    (hf : SessOK w enc A W (fun ρ' => P (envTl ρ') ∧ ElemOK (envTl ρ') (envHd ρ')) f
      (fun ρ' y => R (envTl ρ') y) Bf) :
    SessOK w enc A W P (.mapM Kc l f)
      (fun ρ ys => ys.length = ((l.eval ρ).take Kc).length ∧ ∀ y ∈ ys, R ρ y) (Bl + Mc * Bf) where
  fits ρ hP hρ := by
    obtain ⟨hlf, _, _, hle⟩ := hl ρ hP hρ
    have hlv := exprFitsW_val w enc l ρ hρ hlf
    exact ⟨hK, hlf, fun x hx =>
      hf.fits (.cons x ρ) ⟨hP, hle x hx⟩ ⟨hlv.2 x (List.mem_of_mem_take hx), hρ⟩⟩
  post ρ hP hρ ys hys := by
    obtain ⟨hlf, _, _, hle⟩ := hl ρ hP hρ
    have hlv := exprFitsW_val w enc l ρ hρ hlf
    obtain ⟨hlen, hm⟩ := gsupp_mapML_mem (A := A) _ _ _ hys
    refine ⟨hlen, fun y hy => ?_⟩
    obtain ⟨x, hx, hyx⟩ := hm y hy
    exact hf.post (.cons x ρ) ⟨hP, hle x hx⟩ ⟨hlv.2 x (List.mem_of_mem_take hx), hρ⟩ y hyx
  dyn ρ hP hρ := by
    obtain ⟨hlf, hlw, hlen, hle⟩ := hl ρ hP hρ
    have hlv := exprFitsW_val w enc l ρ hρ hlf
    dsimp only [dynX, loopX]
    refine Nat.add_le_add hlw ?_
    exact (sum_map_le_const' Bf ((l.eval ρ).take Kc) _ fun x hx =>
      hf.dyn (.cons x ρ) ⟨hP, hle x hx⟩ ⟨hlv.2 x (List.mem_of_mem_take hx), hρ⟩).trans
      (Nat.mul_le_mul_right Bf hlen)

/-- `consumeFirstM`: every output entry is an input entry or its `mk`-mark; length preserved. -/
theorem SessOK.consumeFirstM {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {W : SiteD O I} {Γ : List (Ty S)} {a : Ty S}
    {P : Env Γ → Prop} (Kc Mc : ℕ) (l : Expr O Γ (.list a)) (p : Comp O I (a :: Γ) .bool)
    (mk : Expr O (a :: Γ) a)
    {ElemOK : Env Γ → a.denote → Prop} {Bl Bp Bm : ℕ} (hK : Fits w Kc)
    (hl : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc l ρ ∧ exprWork W.f l ρ ≤ Bl ∧
      ((l.eval ρ).take Kc).length ≤ Mc ∧ ∀ x ∈ (l.eval ρ).take Kc, ElemOK ρ x)
    (hp : SessOK w enc A W (fun ρ' => P (envTl ρ') ∧ ElemOK (envTl ρ') (envHd ρ')) p
      (fun _ _ => True) Bp)
    (hmk : ∀ ρ', P (envTl ρ') ∧ ElemOK (envTl ρ') (envHd ρ') → EnvFitsW w enc ρ' →
      exprFitsW w enc mk ρ' ∧ exprWork W.f mk ρ' ≤ Bm) :
    SessOK w enc A W P (.consumeFirstM Kc l p mk)
      (fun ρ r => r.2.length = ((l.eval ρ).take Kc).length ∧
        ∀ y ∈ r.2, ∃ x ∈ (l.eval ρ).take Kc, y = x ∨ y = mk.eval (.cons x ρ))
      (Bl + Mc * (Bp + Bm)) where
  fits ρ hP hρ := by
    obtain ⟨hlf, _, _, hle⟩ := hl ρ hP hρ
    have hlv := exprFitsW_val w enc l ρ hρ hlf
    exact ⟨hK, hlf, fun x hx =>
      ⟨hp.fits (.cons x ρ) ⟨hP, hle x hx⟩ ⟨hlv.2 x (List.mem_of_mem_take hx), hρ⟩,
        (hmk (.cons x ρ) ⟨hP, hle x hx⟩ ⟨hlv.2 x (List.mem_of_mem_take hx), hρ⟩).1⟩⟩
  post ρ _ _ r hr := gsupp_consumeFirstML_mem (A := A) _ _ _ _ hr
  dyn ρ hP hρ := by
    obtain ⟨hlf, hlw, hlen, hle⟩ := hl ρ hP hρ
    have hlv := exprFitsW_val w enc l ρ hρ hlf
    dsimp only [dynX, loopX]
    refine Nat.add_le_add hlw ?_
    exact (sum_map_le_const' (Bp + Bm) ((l.eval ρ).take Kc) _ fun x hx =>
      Nat.add_le_add
        (hp.dyn (.cons x ρ) ⟨hP, hle x hx⟩ ⟨hlv.2 x (List.mem_of_mem_take hx), hρ⟩)
        (hmk (.cons x ρ) ⟨hP, hle x hx⟩ ⟨hlv.2 x (List.mem_of_mem_take hx), hρ⟩).2).trans
      (Nat.mul_le_mul_right (Bp + Bm) hlen)

end GenericLoops

/-! ## Structural `liftReC` equations on tabled-op-free heads -/

section LiftReStruct

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
  (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)

/-- Expression image of `liftReC` on a tabled-op-free expression (`inlOpsE ∘ inlOpsE`). -/
@[expose, reducible] def liftReX {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t) :
    Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t :=
  inlOpsE (inlOpsE e)

omit [BitCodec Pt] [SampleableType Pt] in
theorem liftReX_eval {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t) (ρ : Env Γ) :
    (liftReX C K Dh encPt encT decT lam e).eval ρ = e.eval ρ := by
  simp only [liftReX, inlOpsE_eval]

omit [BitCodec Pt] [SampleableType Pt] in
theorem exprFitsW_liftReX (enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t) (ρ : Env Γ) :
    exprFitsW w enc (liftReX C K Dh encPt encT decT lam e) ρ ↔ exprFitsW w enc e ρ := by
  simp only [liftReX, exprFitsW_inlOpsE]

omit [BitCodec Pt] [SampleableType Pt] in
theorem exprWork_liftReX
    (wf : (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op) →
      ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).dom o).denote → ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t) (ρ : Env Γ) :
    exprWork wf (liftReX C K Dh encPt encT decT lam e) ρ =
      exprWork (fun o x => wf (.inl (.inl o)) x) e ρ := by
  simp only [liftReX, exprWork_inlOpsE]

/-- Tabled-op freedom of the lifted expression, read on the source expression. -/
@[expose, reducible] def LiftQFree {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t) : Prop :=
  qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (liftReX C K Dh encPt encT decT lam e) = true

private theorem liftE_eq_ret_of_qFree' {S' : Sig} {O' : Ops S'} {ι₁ ι₂ : Type}
    {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂} (I' : Iface S' T₁) (Emb : TEmbed T₁ T₂)
    (tbl : OpQTbl O' T₂) (stbl : SampQTbl I' T₂) :
    ∀ {Γ : List (Ty S')} {t : Ty S'} (e : Expr O' Γ t),
      qFree tbl e = true → liftE I' Emb tbl stbl e = .ret e
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _
  | _, _, .none, _ | _, _, .nil, _ => rfl
  | _, _, .op o a, hq => by
    have h1 : (tbl o).isSome = false := by
      simp only [qFree, Bool.and_eq_true, Bool.not_eq_true'] at hq; exact hq.1
    simp only [liftE, h1, Bool.false_eq_true, ↓reduceDIte, guardQ, hq, ↓reduceIte]
  | _, _, .mulK _ _, hq | _, _, .divK _ _, hq | _, _, .modK _ _, hq | _, _, .not _, hq
  | _, _, .fst _, hq | _, _, .snd _, hq | _, _, .inl _, hq | _, _, .inr _, hq
  | _, _, .some _, hq | _, _, .len _, hq | _, _, .tconst _, hq
  | _, _, .add _ _, hq | _, _, .sub _ _, hq | _, _, .lt _ _, hq | _, _, .eqN _ _, hq
  | _, _, .and _ _, hq | _, _, .pair _ _, hq | _, _, .cons _ _, hq | _, _, .take _ _, hq
  | _, _, .appendL _ _ _, hq | _, _, .findB _ _ _, hq | _, _, .anyB _ _ _, hq
  | _, _, .mapB _ _ _, hq | _, _, .tget _ _, hq | _, _, .letE _ _, hq
  | _, _, .ite _ _ _, hq | _, _, .caseOpt _ _ _, hq | _, _, .caseSum _ _ _, hq
  | _, _, .foldrB _ _ _ _, hq | _, _, .tset _ _ _, hq => by
    simp only [liftE, guardQ, hq, ↓reduceIte]

theorem liftReC_ret_of_qFree {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t)
    (hq : LiftQFree (W := W) C K Dh encPt encT decT lam e) :
    liftReC C K Dh encPt encT decT lam I hw0 (.ret e) =
      .ret (liftReX C K Dh encPt encT decT lam e) := by
  simp only [liftReC, inlOpsC, liftC, liftE_eq_ret_of_qFree' _ _ _ _ _ hq]
  rfl

theorem liftReC_ite_of_qFree {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (b : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ .bool)
    (c d : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t)
    (hq : LiftQFree (W := W) C K Dh encPt encT decT lam b) :
    liftReC C K Dh encPt encT decT lam I hw0 (.ite b c d) =
      .ite (liftReX C K Dh encPt encT decT lam b)
        (liftReC C K Dh encPt encT decT lam I hw0 c)
        (liftReC C K Dh encPt encT decT lam I hw0 d) := by
  simp only [liftReC, inlOpsC, liftC, hq, ↓reduceIte]
  rfl

theorem liftReC_caseOpt_of_qFree {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.opt a))
    (n : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t)
    (s : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (a :: Γ) t)
    (hq : LiftQFree (W := W) C K Dh encPt encT decT lam e) :
    liftReC C K Dh encPt encT decT lam I hw0 (.caseOpt e n s) =
      .caseOpt (liftReX C K Dh encPt encT decT lam e)
        (liftReC C K Dh encPt encT decT lam I hw0 n)
        (liftReC C K Dh encPt encT decT lam I hw0 s) := by
  simp only [liftReC, inlOpsC, liftC, hq, ↓reduceIte]
  rfl

theorem liftReC_caseSum_of_qFree {Γ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.sum a b))
    (l : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (a :: Γ) t)
    (r : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (b :: Γ) t)
    (hq : LiftQFree (W := W) C K Dh encPt encT decT lam e) :
    liftReC C K Dh encPt encT decT lam I hw0 (.caseSum e l r) =
      .caseSum (liftReX C K Dh encPt encT decT lam e)
        (liftReC C K Dh encPt encT decT lam I hw0 l)
        (liftReC C K Dh encPt encT decT lam I hw0 r) := by
  simp only [liftReC, inlOpsC, liftC, hq, ↓reduceIte]
  rfl

theorem liftReC_query_of_qFree {Γ : List (Ty (atomicSig ℓ Pt))} (g : I.Tag)
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (I.dom g))
    (hq : LiftQFree (W := W) C K Dh encPt encT decT lam e) :
    liftReC C K Dh encPt encT decT lam I hw0 (.query (I := withAtomicSmp I) g e) =
      .query (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
          (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))
        (.inr (.inr g)) (liftReX C K Dh encPt encT decT lam e) := by
  simp only [liftReC, inlOpsC, liftC, hq, ↓reduceIte]
  rfl

theorem liftReC_sample_bool_of_qFree {Γ : List (Ty (atomicSig ℓ Pt))}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ .unit)
    (hq : LiftQFree (W := W) C K Dh encPt encT decT lam e) :
    liftReC C K Dh encPt encT decT lam I hw0
        (.sample (I := withAtomicSmp I) UniformSamplerTag.bool e) =
      .sample (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
          (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))
        UniformSamplerTag.bool (liftReX C K Dh encPt encT decT lam e) := by
  have hs : (ptStbl ℓ Pt W I UniformSamplerTag.bool).isSome = false := rfl
  simp only [liftReC, inlOpsC, liftC, hs, Bool.false_eq_true, ↓reduceDIte, hq, ↓reduceIte]
  rfl

theorem liftReC_iter_of_qFree {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (n : ℕ)
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t)
    (body : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (t :: Γ) t)
    (hq : LiftQFree (W := W) C K Dh encPt encT decT lam e) :
    liftReC C K Dh encPt encT decT lam I hw0 (.iter n e body) =
      .iter n (liftReX C K Dh encPt encT decT lam e) (liftReC C K Dh encPt encT decT lam I hw0 body) := by
  simp only [liftReC, inlOpsC, liftC, hq, ↓reduceIte]
  rfl

theorem liftReC_findM_of_qFree {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)} (Kc : ℕ)
    (l : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.list a))
    (p : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (a :: Γ) .bool)
    (hq : LiftQFree (W := W) C K Dh encPt encT decT lam l) :
    liftReC C K Dh encPt encT decT lam I hw0 (.findM Kc l p) =
      .findM Kc (liftReX C K Dh encPt encT decT lam l) (liftReC C K Dh encPt encT decT lam I hw0 p) := by
  simp only [liftReC, inlOpsC, liftC, hq, ↓reduceIte]
  rfl

theorem liftReC_anyM_of_qFree {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)} (Kc : ℕ)
    (l : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.list a))
    (p : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (a :: Γ) .bool)
    (hq : LiftQFree (W := W) C K Dh encPt encT decT lam l) :
    liftReC C K Dh encPt encT decT lam I hw0 (.anyM Kc l p) =
      .anyM Kc (liftReX C K Dh encPt encT decT lam l) (liftReC C K Dh encPt encT decT lam I hw0 p) := by
  simp only [liftReC, inlOpsC, liftC, hq, ↓reduceIte]
  rfl

theorem liftReC_foldM_of_qFree {Γ : List (Ty (atomicSig ℓ Pt))} {a u : Ty (atomicSig ℓ Pt)}
    (Kc : ℕ) (l : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.list a))
    (z : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ u)
    (f : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (a :: u :: Γ) u)
    (hql : LiftQFree (W := W) C K Dh encPt encT decT lam l) (hqz : LiftQFree (W := W) C K Dh encPt encT decT lam z) :
    liftReC C K Dh encPt encT decT lam I hw0 (.foldM Kc l z f) =
      .foldM Kc (liftReX C K Dh encPt encT decT lam l) (liftReX C K Dh encPt encT decT lam z) (liftReC C K Dh encPt encT decT lam I hw0 f) := by
  simp only [liftReC, inlOpsC, liftC, hql, hqz, Bool.and_self, ↓reduceIte]
  rfl

theorem liftReC_mapM_of_qFree {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)} (Kc : ℕ)
    (l : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.list a))
    (f : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (a :: Γ) b)
    (hq : LiftQFree (W := W) C K Dh encPt encT decT lam l) :
    liftReC C K Dh encPt encT decT lam I hw0 (.mapM Kc l f) =
      .mapM Kc (liftReX C K Dh encPt encT decT lam l) (liftReC C K Dh encPt encT decT lam I hw0 f) := by
  simp only [liftReC, inlOpsC, liftC, hq, ↓reduceIte]
  rfl

theorem liftReC_consumeFirstM_of_qFree {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    (Kc : ℕ) (l : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.list a))
    (p : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (a :: Γ) .bool)
    (mk : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (a :: Γ) a)
    (hql : LiftQFree (W := W) C K Dh encPt encT decT lam l) (hqm : LiftQFree (W := W) C K Dh encPt encT decT lam mk) :
    liftReC C K Dh encPt encT decT lam I hw0 (.consumeFirstM Kc l p mk) =
      .consumeFirstM Kc (liftReX C K Dh encPt encT decT lam l) (liftReC C K Dh encPt encT decT lam I hw0 p) (liftReX C K Dh encPt encT decT lam mk) := by
  simp only [liftReC, inlOpsC, liftC, hql, hqm, Bool.and_self, ↓reduceIte]
  rfl

end LiftReStruct

/-! ## Generic `SessOK` transfer combinators through `liftReC`

Each combinator is parametric in the answer predicate `A` and the site table `Wd`, and states its
leaf obligations on the **source** (`atomicFig8Ops`) expressions: fits and eval are read back
along `liftReX`, and work is charged on the `.inl (.inl ·)` restriction of `Wd.f`. -/

section LiftReSOK

open _root_.MainSecurity (Fits)

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
  {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
  {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}

theorem SessOK.liftRe_ret {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t)
    (hq : LiftQFree (W := W) C K Dh encPt encT decT lam e)
    (hfits : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc e ρ)
    (hpost : ∀ ρ, P ρ → EnvFitsW w enc ρ → Q ρ (e.eval ρ))
    (hdyn : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprWork (fun o x => Wd.f (.inl (.inl o)) x) e ρ ≤ B) :
    SessOK w enc A Wd P (liftReC C K Dh encPt encT decT lam I hw0 (.ret e)) Q B := by
  rw [liftReC_ret_of_qFree C K Dh encPt encT decT lam I hw0 e hq]
  exact SessOK.ret A Wd
    (fun ρ hp hρ => (exprFitsW_liftReX C K Dh encPt encT decT lam enc e ρ).2 (hfits ρ hp hρ))
    (fun ρ hp hρ => by rw [liftReX_eval]; exact hpost ρ hp hρ)
    (fun ρ hp hρ => by rw [exprWork_liftReX]; exact hdyn ρ hp hρ)

theorem SessOK.liftRe_ite {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop} {Bb Bbody : ℕ}
    (b : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ .bool)
    {c d : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t}
    (hq : LiftQFree (W := W) C K Dh encPt encT decT lam b)
    (hb : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc b ρ ∧
      exprWork (fun o x => Wd.f (.inl (.inl o)) x) b ρ ≤ Bb)
    (hc : SessOK w enc A Wd (fun ρ => P ρ ∧ b.eval ρ = true)
      (liftReC C K Dh encPt encT decT lam I hw0 c) Q Bbody)
    (hd : SessOK w enc A Wd (fun ρ => P ρ ∧ b.eval ρ = false)
      (liftReC C K Dh encPt encT decT lam I hw0 d) Q Bbody) :
    SessOK w enc A Wd P (liftReC C K Dh encPt encT decT lam I hw0 (.ite b c d)) Q
      (Bb + Bbody) := by
  rw [liftReC_ite_of_qFree C K Dh encPt encT decT lam I hw0 b c d hq]
  refine SessOK.ite
    (fun ρ hp hρ => ⟨(exprFitsW_liftReX C K Dh encPt encT decT lam enc b ρ).2 (hb ρ hp hρ).1,
      by rw [exprWork_liftReX]; exact (hb ρ hp hρ).2⟩)
    (hc.conseq (fun ρ h => ⟨h.1, by rw [← liftReX_eval C K Dh encPt encT decT lam]; exact h.2⟩)
      (fun _ _ _ h => h) le_rfl)
    (hd.conseq (fun ρ h => ⟨h.1, by rw [← liftReX_eval C K Dh encPt encT decT lam]; exact h.2⟩)
      (fun _ _ _ h => h) le_rfl)

theorem SessOK.liftRe_caseOpt {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Qa : Env Γ → a.denote → Prop} {Q : Env Γ → t.denote → Prop}
    {Be Bbody : ℕ}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.opt a))
    {n : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t}
    {s : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (a :: Γ) t}
    (hq : LiftQFree (W := W) C K Dh encPt encT decT lam e)
    (he : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc e ρ ∧
      exprWork (fun o x => Wd.f (.inl (.inl o)) x) e ρ ≤ Be ∧
      ∀ x, e.eval ρ = some x → Qa ρ x)
    (hn : SessOK w enc A Wd (fun ρ => P ρ ∧ e.eval ρ = none)
      (liftReC C K Dh encPt encT decT lam I hw0 n) Q Bbody)
    (hs : SessOK w enc A Wd (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      (liftReC C K Dh encPt encT decT lam I hw0 s) (fun ρ' y => Q (envTl ρ') y) Bbody) :
    SessOK w enc A Wd P (liftReC C K Dh encPt encT decT lam I hw0 (.caseOpt e n s)) Q
      (Be + Bbody) := by
  rw [liftReC_caseOpt_of_qFree C K Dh encPt encT decT lam I hw0 e n s hq]
  refine SessOK.caseOpt
    (fun ρ hp hρ => ⟨(exprFitsW_liftReX C K Dh encPt encT decT lam enc e ρ).2 (he ρ hp hρ).1,
      by rw [exprWork_liftReX]; exact (he ρ hp hρ).2.1,
      fun x hx => (he ρ hp hρ).2.2 x (by rw [← liftReX_eval C K Dh encPt encT decT lam]; exact hx)⟩)
    (hn.conseq (fun ρ h => ⟨h.1, by rw [← liftReX_eval C K Dh encPt encT decT lam]; exact h.2⟩)
      (fun _ _ _ h => h) le_rfl)
    hs

theorem SessOK.liftRe_caseSum {Γ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop}
    {Q : Env Γ → t.denote → Prop} {Be Bbody : ℕ}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.sum a b))
    {l : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (a :: Γ) t}
    {r : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (b :: Γ) t}
    (hq : LiftQFree (W := W) C K Dh encPt encT decT lam e)
    (he : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc e ρ ∧
      exprWork (fun o x => Wd.f (.inl (.inl o)) x) e ρ ≤ Be ∧
      (∀ x, e.eval ρ = .inl x → Qa ρ x) ∧ (∀ y, e.eval ρ = .inr y → Qb ρ y))
    (hl : SessOK w enc A Wd (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      (liftReC C K Dh encPt encT decT lam I hw0 l) (fun ρ' z => Q (envTl ρ') z) Bbody)
    (hr : SessOK w enc A Wd (fun ρ' => P (envTl ρ') ∧ Qb (envTl ρ') (envHd ρ'))
      (liftReC C K Dh encPt encT decT lam I hw0 r) (fun ρ' z => Q (envTl ρ') z) Bbody) :
    SessOK w enc A Wd P (liftReC C K Dh encPt encT decT lam I hw0 (.caseSum e l r)) Q
      (Be + Bbody) := by
  rw [liftReC_caseSum_of_qFree C K Dh encPt encT decT lam I hw0 e l r hq]
  refine SessOK.caseSum
    (fun ρ hp hρ => ⟨(exprFitsW_liftReX C K Dh encPt encT decT lam enc e ρ).2 (he ρ hp hρ).1,
      by rw [exprWork_liftReX]; exact (he ρ hp hρ).2.1,
      fun x hx => (he ρ hp hρ).2.2.1 x
        (by rw [← liftReX_eval C K Dh encPt encT decT lam]; exact hx),
      fun y hy => (he ρ hp hρ).2.2.2 y
        (by rw [← liftReX_eval C K Dh encPt encT decT lam]; exact hy)⟩)
    hl hr

/-- `L_query`: one target query `g` (any tag of `I`, e.g. each `SMTagDF`/`Fig8G` tag) through
the lift becomes `.query (.inr (.inr g))` on the session interface. -/
theorem SessOK.liftRe_query {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (g : I.Tag) (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (I.dom g))
    {Q : Env Γ → (I.cod g).denote → Prop} {Be Bq : ℕ}
    (hq : LiftQFree (W := W) C K Dh encPt encT decT lam e)
    (he : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc e ρ ∧
      exprWork (fun o x => Wd.f (.inl (.inl o)) x) e ρ ≤ Be ∧
      Wd.q (.inr (.inr g)) (e.eval ρ) ≤ Bq)
    (hans : ∀ ρ, P ρ → EnvFitsW w enc ρ →
      ∀ y, A (.inr (.inr g)) (e.eval ρ) y → ValFitsW w enc (I.cod g) y ∧ Q ρ y) :
    SessOK w enc A Wd P
      (liftReC C K Dh encPt encT decT lam I hw0 (.query (I := withAtomicSmp I) g e)) Q
      (Be + Bq) := by
  rw [liftReC_query_of_qFree C K Dh encPt encT decT lam I hw0 g e hq]
  refine SessOK.query (A := A) (W := Wd) (Q := Q) (Be := Be) (Bq := Bq) (Sum.inr (Sum.inr g)) (liftReX C K Dh encPt encT decT lam e)
    (fun ρ hp hρ => ⟨(exprFitsW_liftReX C K Dh encPt encT decT lam enc e ρ).2 (he ρ hp hρ).1,
      (exprWork_liftReX C K Dh encPt encT decT lam _ e ρ).trans_le (he ρ hp hρ).2.1,
      by erw [liftReX_eval C K Dh encPt encT decT lam e ρ]; exact (he ρ hp hρ).2.2⟩)
    (fun ρ hp hρ y hy => hans ρ hp hρ y (by erw [liftReX_eval C K Dh encPt encT decT lam e ρ] at hy; exact hy))

/-- `L_sample`: a uniform-bit sample `$ᵗ Bool` through the lift stays a `.sample .bool`. -/
theorem SessOK.liftRe_sample_bool {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ .unit)
    {Q : Env Γ → Bool → Prop} {Be Bs : ℕ}
    (hq : LiftQFree (W := W) C K Dh encPt encT decT lam e)
    (he : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc e ρ ∧
      exprWork (fun o x => Wd.f (.inl (.inl o)) x) e ρ ≤ Be ∧
      Wd.s UniformSamplerTag.bool (e.eval ρ) ≤ Bs)
    (hsmp : ∀ ρ, P ρ → EnvFitsW w enc ρ →
      ∀ y ∈ support ((reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
          (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)).smp.samp
          UniformSamplerTag.bool (e.eval ρ)),
        ValFitsW w enc .bool y ∧ Q ρ y) :
    SessOK w enc A Wd P
      (liftReC C K Dh encPt encT decT lam I hw0
        (.sample (I := withAtomicSmp I) UniformSamplerTag.bool e)) Q (Be + Bs) := by
  rw [liftReC_sample_bool_of_qFree C K Dh encPt encT decT lam I hw0 e hq]
  refine SessOK.sample (A := A) (W := Wd) (Q := Q) (Be := Be) (Bs := Bs) UniformSamplerTag.bool (liftReX C K Dh encPt encT decT lam e)
    (fun ρ hp hρ => ⟨(exprFitsW_liftReX C K Dh encPt encT decT lam enc e ρ).2 (he ρ hp hρ).1,
      (exprWork_liftReX C K Dh encPt encT decT lam _ e ρ).trans_le (he ρ hp hρ).2.1,
      by erw [liftReX_eval C K Dh encPt encT decT lam e ρ]; exact (he ρ hp hρ).2.2⟩)
    (fun ρ hp hρ y hy => hsmp ρ hp hρ y (by erw [liftReX_eval C K Dh encPt encT decT lam e ρ] at hy; exact hy))

/-- `L_bind`: `liftReC` commutes with `.bind` definitionally (`LiftReC.liftReC_bind`). -/
theorem SessOK.liftRe_bind {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop}
    {Bc Bk : ℕ}
    {c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ a}
    {k : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (a :: Γ) b}
    (hc : SessOK w enc A Wd P (liftReC C K Dh encPt encT decT lam I hw0 c) Qa Bc)
    (hk : SessOK w enc A Wd (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      (liftReC C K Dh encPt encT decT lam I hw0 k) (fun ρ' y => Qb (envTl ρ') y) Bk) :
    SessOK w enc A Wd P (liftReC C K Dh encPt encT decT lam I hw0 (.bind c k)) Qb (Bc + Bk) :=
  SessOK.bind hc hk

/-- `L_iter`: loop with an index-indexed invariant `Inv`. -/
theorem SessOK.liftRe_iter {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (n : ℕ) (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t)
    {body : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (t :: Γ) t}
    (Inv : Env Γ → ℕ → t.denote → Prop) {Be Bb : ℕ} (hn : Fits w n)
    (hq : LiftQFree (W := W) C K Dh encPt encT decT lam e)
    (he : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc e ρ ∧ exprWork (fun o x => Wd.f (.inl (.inl o)) x) e ρ ≤ Be ∧
      Inv ρ 0 (e.eval ρ))
    (hb : ∀ j < n, SessOK w enc A Wd (fun ρ' => P (envTl ρ') ∧ Inv (envTl ρ') j (envHd ρ'))
      (liftReC C K Dh encPt encT decT lam I hw0 body) (fun ρ' y => Inv (envTl ρ') (j + 1) y) Bb) :
    SessOK w enc A Wd P (liftReC C K Dh encPt encT decT lam I hw0 (.iter n e body)) (fun ρ y => Inv ρ n y)
      (Be + n * Bb) := by
  rw [liftReC_iter_of_qFree C K Dh encPt encT decT lam I hw0 n e body hq]
  exact SessOK.iter n _ _ Inv hn
    (fun ρ hp hρ => ⟨(exprFitsW_liftReX C K Dh encPt encT decT lam enc e ρ).2 (he ρ hp hρ).1, (exprWork_liftReX C K Dh encPt encT decT lam _ e ρ).trans_le (he ρ hp hρ).2.1,
      by erw [liftReX_eval C K Dh encPt encT decT lam e ρ]; exact (he ρ hp hρ).2.2⟩) hb

/-- `L_findM`. -/
theorem SessOK.liftRe_findM {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (Kc Mc : ℕ) (l : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.list a))
    {p : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (a :: Γ) .bool}
    {ElemOK : Env Γ → a.denote → Prop} {Bl Bp : ℕ} (hK : Fits w Kc)
    (hq : LiftQFree (W := W) C K Dh encPt encT decT lam l)
    (hl : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc l ρ ∧ exprWork (fun o x => Wd.f (.inl (.inl o)) x) l ρ ≤ Bl ∧
      ((l.eval ρ).take Kc).length ≤ Mc ∧ ∀ x ∈ (l.eval ρ).take Kc, ElemOK ρ x)
    (hp : SessOK w enc A Wd (fun ρ' => P (envTl ρ') ∧ ElemOK (envTl ρ') (envHd ρ'))
      (liftReC C K Dh encPt encT decT lam I hw0 p) (fun _ _ => True) Bp) :
    SessOK w enc A Wd P (liftReC C K Dh encPt encT decT lam I hw0 (.findM Kc l p))
      (fun ρ y => ∀ x, y = some x → ElemOK ρ x) (Bl + Mc * Bp) := by
  rw [liftReC_findM_of_qFree C K Dh encPt encT decT lam I hw0 Kc l p hq]
  exact SessOK.findM Kc Mc _ _ hK
    (fun ρ hp hρ => ⟨(exprFitsW_liftReX C K Dh encPt encT decT lam enc l ρ).2 (hl ρ hp hρ).1, (exprWork_liftReX C K Dh encPt encT decT lam _ l ρ).trans_le (hl ρ hp hρ).2.1,
      by erw [liftReX_eval C K Dh encPt encT decT lam l ρ]; exact (hl ρ hp hρ).2.2⟩) hp

/-- `L_anyM`. -/
theorem SessOK.liftRe_anyM {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (Kc Mc : ℕ) (l : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.list a))
    {p : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (a :: Γ) .bool}
    {ElemOK : Env Γ → a.denote → Prop} {Bl Bp : ℕ} (hK : Fits w Kc)
    (hq : LiftQFree (W := W) C K Dh encPt encT decT lam l)
    (hl : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc l ρ ∧ exprWork (fun o x => Wd.f (.inl (.inl o)) x) l ρ ≤ Bl ∧
      ((l.eval ρ).take Kc).length ≤ Mc ∧ ∀ x ∈ (l.eval ρ).take Kc, ElemOK ρ x)
    (hp : SessOK w enc A Wd (fun ρ' => P (envTl ρ') ∧ ElemOK (envTl ρ') (envHd ρ'))
      (liftReC C K Dh encPt encT decT lam I hw0 p) (fun _ _ => True) Bp) :
    SessOK w enc A Wd P (liftReC C K Dh encPt encT decT lam I hw0 (.anyM Kc l p)) (fun _ _ => True) (Bl + Mc * Bp) := by
  rw [liftReC_anyM_of_qFree C K Dh encPt encT decT lam I hw0 Kc l p hq]
  exact SessOK.anyM Kc Mc _ _ hK
    (fun ρ hp hρ => ⟨(exprFitsW_liftReX C K Dh encPt encT decT lam enc l ρ).2 (hl ρ hp hρ).1, (exprWork_liftReX C K Dh encPt encT decT lam _ l ρ).trans_le (hl ρ hp hρ).2.1,
      by erw [liftReX_eval C K Dh encPt encT decT lam l ρ]; exact (hl ρ hp hρ).2.2⟩) hp

/-- `L_foldM`: post is stated on the **source** list length. -/
theorem SessOK.liftRe_foldM {Γ : List (Ty (atomicSig ℓ Pt))} {a u : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (Kc : ℕ) (l : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.list a))
    (z : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ u)
    {f : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (a :: u :: Γ) u}
    (ElemOK : Env Γ → a.denote → Prop) (Inv : Env Γ → ℕ → u.denote → Prop)
    {Bl Bz Bf : ℕ} (hK : Fits w Kc)
    (hql : LiftQFree (W := W) C K Dh encPt encT decT lam l) (hqz : LiftQFree (W := W) C K Dh encPt encT decT lam z)
    (hl : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc l ρ ∧ exprWork (fun o x => Wd.f (.inl (.inl o)) x) l ρ ≤ Bl ∧
      ∀ x ∈ (l.eval ρ).take Kc, ElemOK ρ x)
    (hz : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc z ρ ∧ exprWork (fun o x => Wd.f (.inl (.inl o)) x) z ρ ≤ Bz ∧
      Inv ρ 0 (z.eval ρ))
    (hf : ∀ j < Kc, SessOK w enc A Wd
      (fun ρ' => P (envTl (envTl ρ')) ∧ ElemOK (envTl (envTl ρ')) (envHd ρ') ∧
        Inv (envTl (envTl ρ')) j (envHd (envTl ρ')))
      (liftReC C K Dh encPt encT decT lam I hw0 f) (fun ρ' y => Inv (envTl (envTl ρ')) (j + 1) y) Bf) :
    SessOK w enc A Wd P (liftReC C K Dh encPt encT decT lam I hw0 (.foldM Kc l z f))
      (fun ρ y => Inv ρ (min Kc (l.eval ρ).length) y) (Bl + Bz + Kc * Bf) := by
  rw [liftReC_foldM_of_qFree C K Dh encPt encT decT lam I hw0 Kc l z f hql hqz]
  exact (SessOK.foldM Kc _ _ _ ElemOK Inv hK
    (fun ρ hp hρ => ⟨(exprFitsW_liftReX C K Dh encPt encT decT lam enc l ρ).2 (hl ρ hp hρ).1, (exprWork_liftReX C K Dh encPt encT decT lam _ l ρ).trans_le (hl ρ hp hρ).2.1,
      by erw [liftReX_eval C K Dh encPt encT decT lam l ρ]; exact (hl ρ hp hρ).2.2⟩)
    (fun ρ hp hρ => ⟨(exprFitsW_liftReX C K Dh encPt encT decT lam enc z ρ).2 (hz ρ hp hρ).1, (exprWork_liftReX C K Dh encPt encT decT lam _ z ρ).trans_le (hz ρ hp hρ).2.1,
      by erw [liftReX_eval C K Dh encPt encT decT lam z ρ]; exact (hz ρ hp hρ).2.2⟩) hf).conseq
    (fun _ h => h) (fun ρ y _ h => by erw [liftReX_eval C K Dh encPt encT decT lam l ρ] at h; exact h) le_rfl

/-- `L_mapM`: post on the **source** list. -/
theorem SessOK.liftRe_mapM {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (Kc Mc : ℕ) (l : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.list a))
    {f : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (a :: Γ) b}
    {ElemOK : Env Γ → a.denote → Prop} {R : Env Γ → b.denote → Prop} {Bl Bf : ℕ}
    (hK : Fits w Kc) (hq : LiftQFree (W := W) C K Dh encPt encT decT lam l)
    (hl : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc l ρ ∧ exprWork (fun o x => Wd.f (.inl (.inl o)) x) l ρ ≤ Bl ∧
      ((l.eval ρ).take Kc).length ≤ Mc ∧ ∀ x ∈ (l.eval ρ).take Kc, ElemOK ρ x)
    (hf : SessOK w enc A Wd (fun ρ' => P (envTl ρ') ∧ ElemOK (envTl ρ') (envHd ρ'))
      (liftReC C K Dh encPt encT decT lam I hw0 f) (fun ρ' y => R (envTl ρ') y) Bf) :
    SessOK w enc A Wd P (liftReC C K Dh encPt encT decT lam I hw0 (.mapM Kc l f))
      (fun ρ ys => ys.length = ((l.eval ρ).take Kc).length ∧ ∀ y ∈ ys, R ρ y) (Bl + Mc * Bf) := by
  rw [liftReC_mapM_of_qFree C K Dh encPt encT decT lam I hw0 Kc l f hq]
  exact (SessOK.mapM Kc Mc _ _ hK
    (fun ρ hp hρ => ⟨(exprFitsW_liftReX C K Dh encPt encT decT lam enc l ρ).2 (hl ρ hp hρ).1, (exprWork_liftReX C K Dh encPt encT decT lam _ l ρ).trans_le (hl ρ hp hρ).2.1,
      by erw [liftReX_eval C K Dh encPt encT decT lam l ρ]; exact (hl ρ hp hρ).2.2⟩) hf).conseq
    (fun _ h => h) (fun ρ y _ h => by erw [liftReX_eval C K Dh encPt encT decT lam l ρ] at h; exact h) le_rfl

/-- `L_consumeFirstM`: post on the **source** list and mark. -/
theorem SessOK.liftRe_consumeFirstM {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (Kc Mc : ℕ) (l : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.list a))
    {p : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (a :: Γ) .bool}
    (mk : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (a :: Γ) a)
    {ElemOK : Env Γ → a.denote → Prop} {Bl Bp Bm : ℕ} (hK : Fits w Kc)
    (hql : LiftQFree (W := W) C K Dh encPt encT decT lam l) (hqm : LiftQFree (W := W) C K Dh encPt encT decT lam mk)
    (hl : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc l ρ ∧ exprWork (fun o x => Wd.f (.inl (.inl o)) x) l ρ ≤ Bl ∧
      ((l.eval ρ).take Kc).length ≤ Mc ∧ ∀ x ∈ (l.eval ρ).take Kc, ElemOK ρ x)
    (hp : SessOK w enc A Wd (fun ρ' => P (envTl ρ') ∧ ElemOK (envTl ρ') (envHd ρ'))
      (liftReC C K Dh encPt encT decT lam I hw0 p) (fun _ _ => True) Bp)
    (hmk : ∀ ρ', P (envTl ρ') ∧ ElemOK (envTl ρ') (envHd ρ') → EnvFitsW w enc ρ' →
      exprFitsW w enc mk ρ' ∧ exprWork (fun o x => Wd.f (.inl (.inl o)) x) mk ρ' ≤ Bm) :
    SessOK w enc A Wd P (liftReC C K Dh encPt encT decT lam I hw0 (.consumeFirstM Kc l p mk))
      (fun ρ r => r.2.length = ((l.eval ρ).take Kc).length ∧
        ∀ y ∈ r.2, ∃ x ∈ (l.eval ρ).take Kc, y = x ∨ y = mk.eval (.cons x ρ))
      (Bl + Mc * (Bp + Bm)) := by
  rw [liftReC_consumeFirstM_of_qFree C K Dh encPt encT decT lam I hw0 Kc l p mk hql hqm]
  have hmkE : ∀ ρ', (liftReX C K Dh encPt encT decT lam mk).eval ρ' = mk.eval ρ' := fun ρ' => liftReX_eval C K Dh encPt encT decT lam mk ρ'
  exact (SessOK.consumeFirstM Kc Mc _ _ _ hK
    (fun ρ hp hρ => ⟨(exprFitsW_liftReX C K Dh encPt encT decT lam enc l ρ).2 (hl ρ hp hρ).1, (exprWork_liftReX C K Dh encPt encT decT lam _ l ρ).trans_le (hl ρ hp hρ).2.1,
      by erw [liftReX_eval C K Dh encPt encT decT lam l ρ]; exact (hl ρ hp hρ).2.2⟩) hp
    (fun ρ hp hρ => ⟨(exprFitsW_liftReX C K Dh encPt encT decT lam enc mk ρ).2 (hmk ρ hp hρ).1, (exprWork_liftReX C K Dh encPt encT decT lam _ mk ρ).trans_le (hmk ρ hp hρ).2⟩)).conseq
    (fun _ h => h) (fun ρ y _ h => by erw [liftReX_eval C K Dh encPt encT decT lam l ρ] at h; simpa only [hmkE] using h)
    le_rfl

end LiftReSOK

/-! ## Source-level induction: `SessOK` of `liftReC (compilePureAuxComp M c)`

`SrcOK M P c Q B` is a Hoare-style derivation over the **source** program `c : Comp O₁ I₁ Γ t`
whose pre/post live on the **mapped** (target) environment `Env (mapCtx M.fSort auxT Γ)`. Each
pure-expression site carries an `LExprOK` obligation on the compiled expression
`compilePureAuxExpr M e`; each sampler/query site carries a lifted `SessOK` for the macro call
`callMacroAux M.fSort auxT Γ (M.sampMacro s | M.queryMacro g)` (exactly the shape of
`SessKitSOK.KitMacroCert.samp_call` / `query_call`; see `SrcOK.sample_of_call`). The soundness
theorem `SrcOK.sessOK` turns a derivation into `SessOK` of the lifted compiled program. -/

section CompilePureAuxInd

open _root_.MainSecurity (Fits)

open Computational.Proofs.ReductionDsl.MacroLift (mapCtx mapTy callMacroAux auxVar)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle compilePureAuxComp
  compilePureAuxExpr)

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
  {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
  {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
  {S₁ : Sig} {O₁ : Ops S₁} {I₁ : Iface S₁ (unifSpec + W)} {auxT : Ty (atomicSig ℓ Pt)}

variable (K decT hw0 enc Wd) in
/-- Leaf obligation on a target (`atomicFig8Ops`) expression: tabled-op freedom of its lift,
`exprFitsW`, work on the `.inl (.inl ·)` restriction of `Wd.f`, and a value post `Q`. -/
@[expose] def LExprOK {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (P : Env Γ → Prop) (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t)
    (Q : Env Γ → t.denote → Prop) (B : ℕ) : Prop :=
  LiftQFree (W := W) C K Dh encPt encT decT lam e ∧
    ∀ ρ, P ρ → EnvFitsW w enc ρ →
      exprFitsW w enc e ρ ∧ exprWork (fun o x => Wd.f (.inl (.inl o)) x) e ρ ≤ B ∧ Q ρ (e.eval ρ)

variable (K decT hw0 enc A Wd) in
/-- Source-level derivation for `liftReC (compilePureAuxComp M c)` (see section docstring). -/
inductive SrcOK (M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      I₁ (withAtomicSmp I) auxT) :
    {Γ : List (Ty S₁)} → {t : Ty S₁} → (Env (mapCtx M.fSort auxT Γ) → Prop) →
      Comp O₁ I₁ Γ t → (Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort t).denote → Prop) →
      ℕ → Prop
  | ret {Γ t P Q B} {e : Expr O₁ Γ t} :
      LExprOK K decT hw0 enc Wd P (compilePureAuxExpr M e) Q B → SrcOK M P (.ret e) Q B
  | bind {Γ : List (Ty S₁)} {a b : Ty S₁} {P : Env (mapCtx M.fSort auxT Γ) → Prop}
      {Qb : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort b).denote → Prop} {Bc Bk : ℕ}
      {c : Comp O₁ I₁ Γ a} {k : Comp O₁ I₁ (a :: Γ) b}
      (Qa : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort a).denote → Prop) :
      SrcOK M P c Qa Bc →
      SrcOK M (fun ρ' : Env (mapCtx M.fSort auxT (a :: Γ)) => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) k
        (fun (ρ' : Env (mapCtx M.fSort auxT (a :: Γ))) y => Qb (envTl ρ') y) Bk →
      SrcOK M P (.bind c k) Qb (Bc + Bk)
  | ite {Γ t P Q Bb Bbody} {b : Expr O₁ Γ .bool} {c d : Comp O₁ I₁ Γ t} :
      LExprOK K decT hw0 enc Wd P (compilePureAuxExpr M b) (fun _ _ => True) Bb →
      SrcOK M (fun ρ => P ρ ∧ (compilePureAuxExpr M b).eval ρ = true) c Q Bbody →
      SrcOK M (fun ρ => P ρ ∧ (compilePureAuxExpr M b).eval ρ = false) d Q Bbody →
      SrcOK M P (.ite b c d) Q (Bb + Bbody)
  | caseOpt {Γ : List (Ty S₁)} {a t : Ty S₁} {P : Env (mapCtx M.fSort auxT Γ) → Prop}
      {Q : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort t).denote → Prop} {Be Bbody : ℕ}
      {e : Expr O₁ Γ (.opt a)} {n : Comp O₁ I₁ Γ t}
      {s : Comp O₁ I₁ (a :: Γ) t}
      (Qa : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort a).denote → Prop) :
      LExprOK K decT hw0 enc Wd P (compilePureAuxExpr M e)
        (fun ρ v => ∀ x, v = some x → Qa ρ x) Be →
      SrcOK M (fun ρ => P ρ ∧ (compilePureAuxExpr M e).eval ρ = none) n Q Bbody →
      SrcOK M (fun ρ' : Env (mapCtx M.fSort auxT (a :: Γ)) => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) s
        (fun ρ' y => Q (envTl ρ') y) Bbody →
      SrcOK M P (.caseOpt e n s) Q (Be + Bbody)
  | caseSum {Γ : List (Ty S₁)} {a b t : Ty S₁} {P : Env (mapCtx M.fSort auxT Γ) → Prop}
      {Q : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort t).denote → Prop} {Be Bbody : ℕ}
      {e : Expr O₁ Γ (.sum a b)} {l : Comp O₁ I₁ (a :: Γ) t}
      {r : Comp O₁ I₁ (b :: Γ) t}
      (Qa : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort a).denote → Prop)
      (Qb : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort b).denote → Prop) :
      LExprOK K decT hw0 enc Wd P (compilePureAuxExpr M e)
        (fun ρ v => (∀ x, v = .inl x → Qa ρ x) ∧ (∀ y, v = .inr y → Qb ρ y)) Be →
      SrcOK M (fun ρ' : Env (mapCtx M.fSort auxT (a :: Γ)) => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) l
        (fun ρ' z => Q (envTl ρ') z) Bbody →
      SrcOK M (fun ρ' : Env (mapCtx M.fSort auxT (b :: Γ)) => P (envTl ρ') ∧ Qb (envTl ρ') (envHd ρ')) r
        (fun ρ' z => Q (envTl ρ') z) Bbody →
      SrcOK M P (.caseSum e l r) Q (Be + Bbody)
  | sample {Γ : List (Ty S₁)} {P : Env (mapCtx M.fSort auxT Γ) → Prop} (s : I₁.smp.Samp)
      {Q : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort (I₁.smp.sTy s)).denote → Prop}
      {Be Bs : ℕ} {e : Expr O₁ Γ (I₁.smp.sDom s)}
      (Qe : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort (I₁.smp.sDom s)).denote → Prop) :
      LExprOK K decT hw0 enc Wd P (compilePureAuxExpr M e) Qe Be →
      SessOK w enc A Wd (fun ρ => P (envTl ρ) ∧ Qe (envTl ρ) (envHd ρ))
        (liftReC C K Dh encPt encT decT lam I hw0 (callMacroAux M.fSort auxT Γ (M.sampMacro s)))
        (fun ρ y => Q (envTl ρ) y) Bs →
      SrcOK M P (.sample s e) Q (Be + Bs)
  | query {Γ : List (Ty S₁)} {P : Env (mapCtx M.fSort auxT Γ) → Prop} (g : I₁.Tag)
      {Q : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort (I₁.cod g)).denote → Prop}
      {Be Bq : ℕ} {e : Expr O₁ Γ (I₁.dom g)}
      (Qe : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort (I₁.dom g)).denote → Prop) :
      LExprOK K decT hw0 enc Wd P (compilePureAuxExpr M e) Qe Be →
      SessOK w enc A Wd (fun ρ => P (envTl ρ) ∧ Qe (envTl ρ) (envHd ρ))
        (liftReC C K Dh encPt encT decT lam I hw0 (callMacroAux M.fSort auxT Γ (M.queryMacro g)))
        (fun ρ y => Q (envTl ρ) y) Bq →
      SrcOK M P (.query g e) Q (Be + Bq)
  | iter {Γ : List (Ty S₁)} {t : Ty S₁} {P : Env (mapCtx M.fSort auxT Γ) → Prop} (n : ℕ)
      {e : Expr O₁ Γ t} {body : Comp O₁ I₁ (t :: Γ) t}
      (Inv : Env (mapCtx M.fSort auxT Γ) → ℕ → (mapTy M.fSort t).denote → Prop) {Be Bb : ℕ} :
      Fits w n →
      LExprOK K decT hw0 enc Wd P (compilePureAuxExpr M e) (fun ρ v => Inv ρ 0 v) Be →
      (∀ j < n, SrcOK M (fun ρ' : Env (mapCtx M.fSort auxT (t :: Γ)) => P (envTl ρ') ∧ Inv (envTl ρ') j (envHd ρ'))
        body (fun (ρ' : Env (mapCtx M.fSort auxT (t :: Γ))) y => Inv (envTl ρ') (j + 1) y) Bb) →
      SrcOK M P (.iter n e body) (fun ρ y => Inv ρ n y) (Be + n * Bb)
  | findM {Γ : List (Ty S₁)} {a : Ty S₁} {P : Env (mapCtx M.fSort auxT Γ) → Prop} (Kc Mc : ℕ)
      {l : Expr O₁ Γ (.list a)} {p : Comp O₁ I₁ (a :: Γ) .bool}
      (ElemOK : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort a).denote → Prop) {Bl Bp : ℕ} :
      Fits w Kc →
      LExprOK K decT hw0 enc Wd P (compilePureAuxExpr M l)
        (fun ρ (v : List (mapTy M.fSort a).denote) => (v.take Kc).length ≤ Mc ∧ ∀ x ∈ v.take Kc, ElemOK ρ x) Bl →
      SrcOK M (fun ρ' : Env (mapCtx M.fSort auxT (a :: Γ)) => P (envTl ρ') ∧ ElemOK (envTl ρ') (envHd ρ')) p
        (fun _ _ => True) Bp →
      SrcOK M P (.findM Kc l p) (fun ρ (y : Option (mapTy M.fSort a).denote) => ∀ x, y = some x → ElemOK ρ x)
        (Bl + Mc * Bp)
  | anyM {Γ : List (Ty S₁)} {a : Ty S₁} {P : Env (mapCtx M.fSort auxT Γ) → Prop} (Kc Mc : ℕ)
      {l : Expr O₁ Γ (.list a)} {p : Comp O₁ I₁ (a :: Γ) .bool}
      (ElemOK : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort a).denote → Prop) {Bl Bp : ℕ} :
      Fits w Kc →
      LExprOK K decT hw0 enc Wd P (compilePureAuxExpr M l)
        (fun ρ (v : List (mapTy M.fSort a).denote) => (v.take Kc).length ≤ Mc ∧ ∀ x ∈ v.take Kc, ElemOK ρ x) Bl →
      SrcOK M (fun ρ' : Env (mapCtx M.fSort auxT (a :: Γ)) => P (envTl ρ') ∧ ElemOK (envTl ρ') (envHd ρ')) p
        (fun _ _ => True) Bp →
      SrcOK M P (.anyM Kc l p) (fun _ _ => True) (Bl + Mc * Bp)
  | mapM {Γ : List (Ty S₁)} {a b : Ty S₁} {P : Env (mapCtx M.fSort auxT Γ) → Prop} (Kc Mc : ℕ)
      {l : Expr O₁ Γ (.list a)} {f : Comp O₁ I₁ (a :: Γ) b}
      (ElemOK : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort a).denote → Prop) (R : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort b).denote → Prop) {Bl Bf : ℕ} :
      Fits w Kc →
      LExprOK K decT hw0 enc Wd P (compilePureAuxExpr M l)
        (fun ρ (v : List (mapTy M.fSort a).denote) => (v.take Kc).length ≤ Mc ∧ ∀ x ∈ v.take Kc, ElemOK ρ x) Bl →
      SrcOK M (fun ρ' : Env (mapCtx M.fSort auxT (a :: Γ)) => P (envTl ρ') ∧ ElemOK (envTl ρ') (envHd ρ')) f
        (fun (ρ' : Env (mapCtx M.fSort auxT (a :: Γ))) y => R (envTl ρ') y) Bf →
      SrcOK M P (.mapM Kc l f)
        (fun ρ (ys : List (mapTy M.fSort b).denote) =>
          ys.length = (((compilePureAuxExpr M l).eval ρ).take Kc).length ∧ ∀ y ∈ ys, R ρ y)
        (Bl + Mc * Bf)
  | consumeFirstM {Γ : List (Ty S₁)} {a : Ty S₁} {P : Env (mapCtx M.fSort auxT Γ) → Prop} (Kc Mc : ℕ)
      {l : Expr O₁ Γ (.list a)} {p : Comp O₁ I₁ (a :: Γ) .bool} {mk : Expr O₁ (a :: Γ) a}
      (ElemOK : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort a).denote → Prop) {Bl Bp Bm : ℕ} :
      Fits w Kc →
      LExprOK K decT hw0 enc Wd P (compilePureAuxExpr M l)
        (fun ρ (v : List (mapTy M.fSort a).denote) => (v.take Kc).length ≤ Mc ∧ ∀ x ∈ v.take Kc, ElemOK ρ x) Bl →
      SrcOK M (fun ρ' : Env (mapCtx M.fSort auxT (a :: Γ)) => P (envTl ρ') ∧ ElemOK (envTl ρ') (envHd ρ')) p
        (fun _ _ => True) Bp →
      LExprOK K decT hw0 enc Wd
        (fun ρ' : Env (mapCtx M.fSort auxT (a :: Γ)) => P (envTl ρ') ∧ ElemOK (envTl ρ') (envHd ρ'))
        (compilePureAuxExpr M mk) (fun _ _ => True) Bm →
      SrcOK M P (.consumeFirstM Kc l p mk)
        (fun ρ (r : Bool × List (mapTy M.fSort a).denote) =>
          r.2.length = (((compilePureAuxExpr M l).eval ρ).take Kc).length ∧
          ∀ y ∈ r.2, ∃ x ∈ ((compilePureAuxExpr M l).eval ρ).take Kc,
            y = x ∨ y = (compilePureAuxExpr M mk).eval (.cons x ρ))
        (Bl + Mc * (Bp + Bm))
  | foldM {Γ : List (Ty S₁)} {a u : Ty S₁} {P : Env (mapCtx M.fSort auxT Γ) → Prop} (Kc : ℕ)
      {l : Expr O₁ Γ (.list a)} {z : Expr O₁ Γ u} {f : Comp O₁ I₁ (a :: u :: Γ) u}
      (ElemOK : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort a).denote → Prop) (Inv : Env (mapCtx M.fSort auxT Γ) → ℕ → (mapTy M.fSort u).denote → Prop)
      {Bl Bz Bf : ℕ} :
      Fits w Kc →
      LExprOK K decT hw0 enc Wd P (compilePureAuxExpr M l)
        (fun ρ (v : List (mapTy M.fSort a).denote) => ∀ x ∈ v.take Kc, ElemOK ρ x) Bl →
      LExprOK K decT hw0 enc Wd P (compilePureAuxExpr M z) (fun ρ v => Inv ρ 0 v) Bz →
      (∀ j < Kc, SrcOK M
        (fun ρ' : Env (mapCtx M.fSort auxT (a :: u :: Γ)) => P (envTl (envTl ρ')) ∧
          ElemOK (envTl (envTl ρ')) (envHd ρ') ∧ Inv (envTl (envTl ρ')) j (envHd (envTl ρ')))
        f (fun (ρ' : Env (mapCtx M.fSort auxT (a :: u :: Γ))) y => Inv (envTl (envTl ρ')) (j + 1) y) Bf) →
      SrcOK M P (.foldM Kc l z f)
        (fun ρ y => Inv ρ (min Kc ((compilePureAuxExpr M l).eval ρ).length) y) (Bl + Bz + Kc * Bf)
  | conseq {Γ t P P' Q Q' B B'} {c : Comp O₁ I₁ Γ t} :
      SrcOK M P c Q B → (∀ ρ, P' ρ → P ρ) → (∀ ρ y, P' ρ → Q ρ y → Q' ρ y) → B ≤ B' →
      SrcOK M P' c Q' B'
  /-- Escape hatch: a direct `SessOK` of the lifted compiled program (e.g. for expressions whose
  compiled macro contains tabled ops such as `.ptEq`, which have no `LExprOK`). -/
  | lifted {Γ t P Q B} {c : Comp O₁ I₁ Γ t} :
      SessOK w enc A Wd P (liftReC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp M c)) Q B →
      SrcOK M P c Q B

/-- **Soundness**: a source-level derivation yields `SessOK` of the lifted compiled program. -/
theorem SrcOK.sessOK
    {M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      I₁ (withAtomicSmp I) auxT}
    {Γ : List (Ty S₁)} {t : Ty S₁} {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {c : Comp O₁ I₁ Γ t} {Q : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort t).denote → Prop}
    {B : ℕ} (h : SrcOK K decT hw0 enc A Wd M P c Q B) :
    SessOK w enc A Wd P (liftReC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp M c)) Q B := by
  induction h with
  | ret he =>
    simp only [compilePureAuxComp]
    exact SessOK.liftRe_ret _ he.1 (fun ρ hp hρ => (he.2 ρ hp hρ).1)
      (fun ρ hp hρ => (he.2 ρ hp hρ).2.2) (fun ρ hp hρ => (he.2 ρ hp hρ).2.1)
  | bind Qa _ _ ihc ihk =>
    simp only [compilePureAuxComp]
    exact SessOK.liftRe_bind ihc ihk
  | ite hb _ _ ihc ihd =>
    simp only [compilePureAuxComp]
    exact SessOK.liftRe_ite _ hb.1
      (fun ρ hp hρ => ⟨(hb.2 ρ hp hρ).1, (hb.2 ρ hp hρ).2.1⟩) ihc ihd
  | caseOpt Qa he _ _ ihn ihs =>
    simp only [compilePureAuxComp]
    exact SessOK.liftRe_caseOpt (Qa := Qa) _ he.1
      (fun ρ hp hρ => ⟨(he.2 ρ hp hρ).1, (he.2 ρ hp hρ).2.1, (he.2 ρ hp hρ).2.2⟩) ihn ihs
  | caseSum Qa Qb he _ _ ihl ihr =>
    simp only [compilePureAuxComp]
    exact SessOK.liftRe_caseSum (Qa := Qa) (Qb := Qb) _ he.1
      (fun ρ hp hρ => ⟨(he.2 ρ hp hρ).1, (he.2 ρ hp hρ).2.1, (he.2 ρ hp hρ).2.2⟩) ihl ihr
  | sample s Qe he hcall =>
    simp only [compilePureAuxComp]
    exact SessOK.liftRe_bind
      (SessOK.liftRe_ret (Q := Qe) _ he.1 (fun ρ hp hρ => (he.2 ρ hp hρ).1)
        (fun ρ hp hρ => (he.2 ρ hp hρ).2.2) (fun ρ hp hρ => (he.2 ρ hp hρ).2.1))
      hcall
  | query g Qe he hcall =>
    simp only [compilePureAuxComp]
    exact SessOK.liftRe_bind
      (SessOK.liftRe_ret (Q := Qe) _ he.1 (fun ρ hp hρ => (he.2 ρ hp hρ).1)
        (fun ρ hp hρ => (he.2 ρ hp hρ).2.2) (fun ρ hp hρ => (he.2 ρ hp hρ).2.1))
      hcall
  | iter n Inv hn he _ ih =>
    simp only [compilePureAuxComp]
    exact SessOK.liftRe_iter n _ Inv hn he.1 (fun ρ hp hρ => he.2 ρ hp hρ) ih
  | findM Kc Mc ElemOK hK hl _ ihp =>
    simp only [compilePureAuxComp]
    exact SessOK.liftRe_findM Kc Mc _ hK hl.1 (fun ρ hp hρ => hl.2 ρ hp hρ) ihp
  | anyM Kc Mc ElemOK hK hl _ ihp =>
    simp only [compilePureAuxComp]
    exact SessOK.liftRe_anyM Kc Mc _ hK hl.1 (fun ρ hp hρ => hl.2 ρ hp hρ) ihp
  | mapM Kc Mc ElemOK R hK hl _ ihf =>
    simp only [compilePureAuxComp]
    exact SessOK.liftRe_mapM Kc Mc _ hK hl.1 (fun ρ hp hρ => hl.2 ρ hp hρ) ihf
  | consumeFirstM Kc Mc ElemOK hK hl _ hm ihp =>
    simp only [compilePureAuxComp]
    exact SessOK.liftRe_consumeFirstM Kc Mc _ _ hK hl.1 hm.1 (fun ρ hp hρ => hl.2 ρ hp hρ) ihp
      (fun ρ hp hρ => ⟨(hm.2 ρ hp hρ).1, (hm.2 ρ hp hρ).2.1⟩)
  | foldM Kc ElemOK Inv hK hl hz _ ihf =>
    simp only [compilePureAuxComp]
    exact SessOK.liftRe_foldM Kc _ _ ElemOK Inv hK hl.1 hz.1 (fun ρ hp hρ => hl.2 ρ hp hρ)
      (fun ρ hp hρ => hz.2 ρ hp hρ) ihf
  | conseq _ hP hQ hB ih => exact ih.conseq hP hQ hB
  | lifted h => exact h

/-- Sampler site from a **call-site certificate** in the `KitMacroCert.samp_call` shape
(pre/post on `(arg, aux)` with `aux` read at `auxVar`). -/
theorem SrcOK.sample_of_call
    {M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      I₁ (withAtomicSmp I) auxT}
    {Γ : List (Ty S₁)} {P : Env (mapCtx M.fSort auxT Γ) → Prop} (s : I₁.smp.Samp)
    {e : Expr O₁ Γ (I₁.smp.sDom s)}
    {Q : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort (I₁.smp.sTy s)).denote → Prop}
    {SPre : (mapTy M.fSort (I₁.smp.sDom s)).denote → auxT.denote → Prop}
    {SPost : (mapTy M.fSort (I₁.smp.sDom s)).denote → auxT.denote →
      (mapTy M.fSort (I₁.smp.sTy s)).denote → Prop}
    {Be Bs : ℕ} (Qe : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort (I₁.smp.sDom s)).denote → Prop)
    (he : LExprOK K decT hw0 enc Wd P (compilePureAuxExpr M e) Qe Be)
    (hcall : SessOK w enc A Wd
      (fun ρ : Env (mapTy M.fSort (I₁.smp.sDom s) :: mapCtx M.fSort auxT Γ) =>
        SPre (envHd ρ) ((envTl ρ).get (auxVar M.fSort auxT Γ)))
      (liftReC C K Dh encPt encT decT lam I hw0 (callMacroAux M.fSort auxT Γ (M.sampMacro s)))
      (fun ρ y => SPost (envHd ρ) ((envTl ρ).get (auxVar M.fSort auxT Γ)) y) Bs)
    (hpre : ∀ ρ x, P ρ → Qe ρ x → SPre x (ρ.get (auxVar M.fSort auxT Γ)))
    (hpost : ∀ ρ x y, P ρ → Qe ρ x → SPost x (ρ.get (auxVar M.fSort auxT Γ)) y → Q ρ y) :
    SrcOK K decT hw0 enc A Wd M P (.sample s e) Q (Be + Bs) :=
  .sample s Qe he (hcall.conseq (fun _ h => hpre _ _ h.1 h.2)
    (fun _ _ h hy => hpost _ _ _ h.1 h.2 hy) le_rfl)

/-- Query site from a **call-site certificate** in the `KitMacroCert.query_call` shape. -/
theorem SrcOK.query_of_call
    {M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      I₁ (withAtomicSmp I) auxT}
    {Γ : List (Ty S₁)} {P : Env (mapCtx M.fSort auxT Γ) → Prop} (g : I₁.Tag)
    {e : Expr O₁ Γ (I₁.dom g)}
    {Q : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort (I₁.cod g)).denote → Prop}
    {QPre : (mapTy M.fSort (I₁.dom g)).denote → auxT.denote → Prop}
    {QPost : (mapTy M.fSort (I₁.dom g)).denote → auxT.denote →
      (mapTy M.fSort (I₁.cod g)).denote → Prop}
    {Be Bq : ℕ} (Qe : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort (I₁.dom g)).denote → Prop)
    (he : LExprOK K decT hw0 enc Wd P (compilePureAuxExpr M e) Qe Be)
    (hcall : SessOK w enc A Wd
      (fun ρ : Env (mapTy M.fSort (I₁.dom g) :: mapCtx M.fSort auxT Γ) =>
        QPre (envHd ρ) ((envTl ρ).get (auxVar M.fSort auxT Γ)))
      (liftReC C K Dh encPt encT decT lam I hw0 (callMacroAux M.fSort auxT Γ (M.queryMacro g)))
      (fun ρ y => QPost (envHd ρ) ((envTl ρ).get (auxVar M.fSort auxT Γ)) y) Bq)
    (hpre : ∀ ρ x, P ρ → Qe ρ x → QPre x (ρ.get (auxVar M.fSort auxT Γ)))
    (hpost : ∀ ρ x y, P ρ → Qe ρ x → QPost x (ρ.get (auxVar M.fSort auxT Γ)) y → Q ρ y) :
    SrcOK K decT hw0 enc A Wd M P (.query g e) Q (Be + Bq) :=
  .query g Qe he (hcall.conseq (fun _ h => hpre _ _ h.1 h.2)
    (fun _ _ h hy => hpost _ _ _ h.1 h.2 hy) le_rfl)

end CompilePureAuxInd

/-! ## Satisfiability witnesses (regime A: `w = 64`, `n = 2 ^ 20`; regime B: `w = 192`, `n = 2 ^ 130`)

The `Fig8SimPkg.of_sessOK` hypothesis bundle is inhabited at the locked challSim/privRedB
instantiation (`Ans := fig8ChalAnsA_at w (18 * ℓ + 2 ^ 23) (fig8AnsCap ℓ q n) fig8CapNat`,
`qc := f8SessQueryCode_tight …`, `hfin := f8_gsuppFiniteAll_at`) with a non-vacuous query
predicate (`natFieldsFit ∧ Fits w |encode t|`), via the closed dummy package. -/

section Witness

open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8ChalAnsA_at fig8CapNat)
open Computational.Proofs.WordRAM.Session.Fig8TightCodecs (f8SessQueryCode_tight)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (f8_gsuppFiniteAll_at)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8AnsCap)
open Computational.Proofs.WordRAM.Session.NatFieldsFit (natFieldsFit)
open Computational.Proofs.WordRAM.Session.Fig8SimBridge
  (fig8_valFitsW_qenc_of_natFieldsFit_and_fits)
open _root_.ReductionDsl (fig8SmIface)
open _root_.MainSecurity (Fits LawfulBitCodec)


end Witness

end Computational.Proofs.WordRAM.Session.Fig8LiftReSOK
