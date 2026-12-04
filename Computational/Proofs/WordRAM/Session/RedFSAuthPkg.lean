/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.RedFSAuthAdapters  -- proof-setup: allow-public-import Fig8SimPkg26 and clamped peelers appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8OpCerts  -- proof-setup: allow-public-import Fig8Budget, Fig8LoopBudget, fig8Env, fig8OpHooks appear in exported statements
public import Computational.Proofs.WordRAM.Session.Fig8RedNodes  -- proof-setup: allow-public-import fsHLay3_of_srcNodes appears in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8WireBij  -- proof-setup: allow-public-import fsaeadHeaderWireBij appears in exported signatures
public import Computational.Proofs.WordRAM.Session.FsCongrInst  -- proof-setup: allow-public-import sharedWF_fs_default used in discharged bridge
public import Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs  -- proof-setup: allow-public-import redFSAuthMultiBucketProg appears in exported signatures
public import Computational.Proofs.ReductionDsl.CostAlg.CompSitesV  -- proof-setup: allow-public-import opCharge appears in exported statements
import Computational.Proofs.WordRAM.Session.Fig8AstOps
import Computational.Proofs.WordRAM.Session.Fig8TightCodecs
import Computational.Proofs.WordRAM.Native.SessLayPt

/-!
# `#47 redFSAuth` Simulation Package Assembly (`Session/RedFSAuthPkg`, C7B-FS)

**Not trusted.** Discharges every currently available ingredient for **`#47 redFSAuth`**
(`v1SessionRedsHaltedClamped.fig8.redFSAuth stage la j tL t`), closing the entire static wrapper,
operator certificates, router init/guard, `ckaToFig8Adapters` `SubstOK` peeling, `.ch` arm,
`RedGenOK1` (`hGen`), `hOps`, `hPrimA`/`hChDflt`/`hChWFit`, and `hLay3` layout obligation:

* **§1 Full `ckaOpMacro` operator cert package (`Fig8OpCerts.ckaOpMacro_aOk_all`)**:
  discharges `exprFitsW`, `Sat` output shape, and dynamic `exprWork ≤ opCharge cw` for **every**
  `CKAOp` (including `ckaInit{A,B}`, `ckaSend`, `ckaRecv`, `prng{Init,Up}`,
  `fsInit{Sender,Receiver}`, **`fsSend`**, **`fsReceive B`**, `eq{T,I,M,E}`, `lamI`, `defaultE`),
  keeping `opW`, `cw` (`sessOpAnsCap ℓ`), `K`, and `N` **completely parametric**.
* **§2 `initRouterStExpr` & parametric `RouterQueryCert` slot**:
  closed `LiftQFree` (`rfl`), `exprFitsW`, `exprWork = 0` for `initRouterStExpr`, and the clean
  `RouterQueryCert` contract waiting for KIT Checkpoint 2 (`RouterQuerySessOK.routerQueryMacro_sessOK`),
  feeding `RouterSessOK.SubstOK.query` for all `FSHdrTag` sites (`tr`, `ch`, `cs`, `cr`, `dl`, `ij`).
* **§3 Complete `compilePureAuxRed` `SubstOK` adapter peeling (`init`, `handle`, `finish`)**:
  peels `fig8SplitIn` (with `LiftQFree`, `eval = ((), (idOf .A, idOf .B))`, `exprFitsW` from
  `RAMWordWindow w`), `fig8AdaptQ` (`exprWork = 0`), `fig8AdaptR` (`exprWork = 0`, `SrcROutOK` →
  `Fig8RMatch ∧ Fig8ROutBound{,26}`), `adaptAIn`, `adaptAOut`, and `adaptOut` off
  `substQueryComp … (compilePureAuxRed (fsMultiPureAuxBundle …) (ckaToFig8Adapters …) R)`.
* **§4 `RedFSAuthCoreArms` & `.ch` arm discharge**:
  decomposes `redFSAuthMultiBucketProg.handle` into its 5 `SM.spec` arms (`tr`, `ch`, `dl`, `ij`,
  `cr`) and **discharges the `.ch` arm outright** (returns `.none` with `0` extra work).
* **§5 Full `#47 redFSAuth` `hLay3`, `hGen`, `Fig8SimPkg26` → `SessAdvUnliftSimHoles` assembly**:
  discharges `hOps`, `hGen` (`fig8RedGenOK1_fs_tight`), `hPrimA`, `hChDflt`, `hChWFit`, and `hLay3`
  (`fsHLay3_of_srcNodes` + `v1SessionRedsHaltedClamped_bounded`) directly on
  `(v1SessionRedsHaltedClamped … qep q).fig8.redFSAuth stage la j tL t` for **arbitrary `qep`**
  (parametric in `xI`, `xS`, `xF`, `fig8PhaseCostCap` / `hCost`). Both the widened **`Fig8SimPkg26`**
  bridge (matching `ch-c7b` @ `6fe4eaab19`) and the tight **`Fig8SimPkg`** hook are exported.
* **§6 Joint Regime A (`w = 64, n = 2 ^ 20`) & Regime B (`w = 192, n = 2 ^ 130`) satisfiability
  witnesses** for **`RedFSAuthOpBudget`**.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CKA (CKAOp DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.PRFPRNG (FSHdrTag)
open CryptoGames.SM (admissibleLastLeakGuesses)
open CryptoGames.SM.Construction (healEpoch)
open CryptoVerification.E2E (Bytes idsOf v1SessionRedsHaltedClamped
  v1SessionRedsHaltedClamped_bounded)
open CryptoVerification.E2E.RAM (Fig8G FsG gameOf sessionRAMTimeMax)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMMacros RAMWidthOK RAMWordWindow)
open ReductionDsl (Comp CostedReduction Env Expr Iface IdKey Ty Var atomicFig8Ops
  atomicSessionOps atomicSig fig8SmCodec fsaeadHeaderIface)

namespace Computational.Proofs.WordRAM.Session.RedFSAuthPkg

open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs (redFSAuthMultiBucketProg)
open Computational.Proofs.ReductionDsl.CostAlg.CompSitesV (opCharge)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.Fig8Atomic (idKeyLitExpr idKeyLitExpr_eval)
open Computational.Proofs.ReductionDsl.MacroLift (mapTy)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle callAdaptR callAdaptR_eval
  compilePureAuxComp compilePureAuxRed)
open Computational.Proofs.SessionCostedFig8.Bundles (ckaOpMacro fig8CkaOpsShallow fig8RedsInst)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (ckaToFig8Adapters fSortCKA
  fig8AdaptQ fig8AdaptR fig8SplitIn fig8SrcQT fig8SrcRT)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (envFst2 envId1 evalEnvMap exprWk1
  fsMultiPureAuxBundle fsaeadMultiAtomicIface initRouterStExpr liftEnv1 liftEnvFst
  routerQueryMacro routerStTy substExpr substExpr_eval substQueryComp substQueryRed)
open Computational.Proofs.WordRAM.Compile.CompCompile (compReq)
open Computational.Proofs.WordRAM.Compile.CompileSim (RedGenOK1)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW opFitsK)
open Computational.Proofs.WordRAM.Compile.NatRange (OpHooks Sat Shp aExpr)
open Computational.Proofs.WordRAM.Compile.Phase (LayoutOK)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI reSampR)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf_spec)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (clamped_fig8_redFSAuth_redOps sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fits_fsCapNat fsCapNat
  fsChalAnsA_at_prim sharedWF_fs_imp_fsChalAnsA_at)
open Computational.Proofs.WordRAM.Session.Fig8Compile (fig8ToSessOps liftSessBaseRed reSampEC
  sessBaseIface sessReSampFn sessReSampWireBij withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (sessBaseExtCodeC sessPureExtCode
  sessWireAnsA)
open Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped (SessAdvUnliftSimHoles)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (LExprOK LiftQFree)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envHd_cons envTl envTl_cons)
open Computational.Proofs.WordRAM.Session.Fig8OpCerts (Fig8Budget Fig8LoopBudget
  bits_le_div32_kit ckaOpMacro_aOk_all fig8Budget_w192 fig8Budget_w64 fig8Env fig8LoopBudget_w192
  fig8LoopBudget_w64 fig8OpHooks fig8OpHooks_sound opField_of_aExpr)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (Fig8RMatch)
open Computational.Proofs.WordRAM.Session.Fig8RedNodes (compNodes_phases_le_fig8SrcNodes_of_le
  fsHLay3_of_srcNodes)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (fig8Delta fig8Dst fig8FB fig8HB
  fig8PhaseCostCap fig8PrimCap fig8RedParamsInst fig8TD fig8TS fig8TS_ge_142 fig8XF fig8XI fig8XS
  fig8_hLayHB fig8_hQMaxFit fig8_hWidth fig8_hΔ fig8_htD fig8_htS fsQC mkFig8SimRedParams
  mkFig8SimRedParams_hp)
open Computational.Proofs.WordRAM.Session.Fig8SimAssembler (fig8Class_hAdv fig8QinOf
  fig8QinOf_hQin)
open Computational.Proofs.WordRAM.Session.Fig8SimBridge (Fig8ROutBound Fig8SimPkg)
open Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkg (fits_fig8PrimCap fits_fsAnsCap_slice
  fsCertAns)
open Computational.Proofs.WordRAM.Session.Fig8TightCodecs (fig8RedGenOK1_fs_tight)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fsaeadHeaderWireBij)
open Computational.Proofs.WordRAM.Session.FsCongrInst (sharedWF_fs_default)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fsAnsCap sessionClassesAbs sharedWF_fs)
open Computational.Proofs.WordRAM.Session.RedFSAuthAdapters (Fig8SimPkg26
 compileFsMultiAtomic_guard_holds exprFitsW_fig8AdaptQ 
 fig8SimPkg26_clamped_redFSAuth_std 
 fig8QinVal_of_slice
 fsCertAns_gsuppFiniteAll)
open Computational.Proofs.WordRAM.Session.RedFSAuthPosts (Fig8ROutBound26 SrcROutOK
 fig8AdaptR_post26)
open Computational.Proofs.WordRAM.Session.RouterSessOK (SubstOK kitSessTriple_substQueryRed)
open Computational.Proofs.WordRAM.Session.SessKitSOK (KitSessTriple)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (ofCapAndNat)

/-! ## §1. Full `ckaOpMacro` operator certificate package (`Fig8OpCerts.ckaOpMacro_aOk_all`) -/

section OpCerts

/-- Parametric word/shape budget covering EVERY `CKAOp` of `ckaOpMacro` (including both `fsSend`
and `fsReceive B0` with the bounded `25000`-jump skip loop `fsRecvExpr`). -/
structure RedFSAuthOpBudget (w K N ℓ B0 : ℕ) : Prop where
  budget : Fig8Budget w K N ℓ
  loopBudget : Fig8LoopBudget w K ℓ
  bitsNb : ReductionDsl.bits (N + 1) ≤ K
  b0Le : B0 ≤ N

/-- **Regime A (`w = 64`)** witness for `RedFSAuthOpBudget` (covers `ℓ ≤ 2 ^ 40`, `q ≤ 2 ^ 20`,
`B0 = (q + 1) * 25001 ≤ 2 ^ 40`). -/
theorem redFSAuthOpBudget_w64 {ℓ q : ℕ} (hℓ : ℓ ≤ 2 ^ 40) (hq : q ≤ 2 ^ 20) :
    RedFSAuthOpBudget 64 (2 ^ 40) (2 ^ 40) ℓ ((q + 1) * (maxForwardJumps + 1)) where
  budget := fig8Budget_w64 (2 ^ 40) (2 ^ 40) ℓ le_rfl le_rfl hℓ
  loopBudget := fig8LoopBudget_w64 (2 ^ 40) ℓ le_rfl hℓ
  bitsNb := (bits_le_div32_kit _).trans (by norm_num)
  b0Le := by
    have hmJ : maxForwardJumps = 25000 := rfl
    rw [hmJ]
    nlinarith

/-- **Regime B (`w = 192`, `n = 2 ^ 130`)** witness for `RedFSAuthOpBudget` (covers `ℓ ≤ 2 ^ 140`,
`q ≤ 2 ^ 120`, `B0 = (q + 1) * 25001 ≤ 2 ^ 140`). -/
theorem redFSAuthOpBudget_w192 {ℓ q : ℕ} (hℓ : ℓ ≤ 2 ^ 140) (hq : q ≤ 2 ^ 120) :
    RedFSAuthOpBudget 192 (2 ^ 140) (2 ^ 140) ℓ ((q + 1) * (maxForwardJumps + 1)) where
  budget := fig8Budget_w192 (2 ^ 140) (2 ^ 140) ℓ le_rfl le_rfl hℓ
  loopBudget := fig8LoopBudget_w192 (2 ^ 140) ℓ le_rfl hℓ
  bitsNb := (bits_le_div32_kit _).trans (by norm_num)
  b0Le := by
    have hmJ : maxForwardJumps = 25000 := rfl
    rw [hmJ]
    have hpow : (2 ^ 120 + 1) * 25001 ≤ (2 : ℕ) ^ 140 := by norm_num
    nlinarith

end OpCerts

/-! ## §2. `initRouterStExpr` & parametric `RouterQueryCert` (KIT Checkpoint 2 slot) -/

section RouterCert

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

omit [BitCodec Pt] [SampleableType Pt] in
/-- `initRouterStExpr` is unconditionally `exprFitsW`. -/
theorem exprFitsW_initRouterStExpr {Γ : List (Ty (atomicSig ℓ Pt))}
    (enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool) (ρ : Env Γ) :
    exprFitsW w enc (initRouterStExpr ℓ Pt C Dh encPt encT lam (Γ := Γ)) ρ :=
  ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
/-- `initRouterStExpr` value unconditionally satisfies `ValFitsW w`. -/
theorem initRouterSt_valFitsW :
    ValFitsW w (aEnc ℓ Pt) (routerStTy ℓ Pt)
      (fun _ => (false, none), fun _ => (false, none)) :=
  ⟨fun _ _ => ⟨trivial, trivial⟩, fun _ _ => ⟨trivial, trivial⟩⟩

/-- Parametric certificate bundle for `routerQueryMacro` (all 6 `FSHdrTag`s): matches KIT's
planned `RouterQuerySessOK.routerQueryMacro_sessOK` export on `origin/swarat/ch-kit-r`. -/
structure RouterQueryCert (idOf : Party → IdentityKey) (hw0 : 0 < w)
    (Ans : AnsPred (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt))
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0)))
    (Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0)))
    (stage la : Bool) (j qR : ℕ)
    (RInv : ℕ → (routerStTy ℓ Pt).denote → Prop)
    (QPre : (g : FSHdrTag) → ℕ →
      (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom
        (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.toFsTag g))).denote → Prop)
    (QPost : (g : FSHdrTag) → ℕ →
      (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom
        (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.toFsTag g))).denote →
      ((fsaeadHeaderIface ℓ Pt).cod
        (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.toFsTag g)).denote → Prop)
    (qB : FSHdrTag → ℕ) : Prop where
  rInit : RInv 0 (fun _ => (false, none), fun _ => (false, none))
  rVal : ∀ u r, RInv u r → ValFitsW w (aEnc ℓ Pt) (routerStTy ℓ Pt) r
  queryOK : ∀ (g : FSHdrTag) (u : ℕ),
    SessOK w (aEnc ℓ Pt) Ans Wd
      (fun ρ : Env [_, routerStTy ℓ Pt] => QPre g u (envHd ρ) ∧ RInv u (envHd (envTl ρ)))
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR g))
      (fun ρ y => QPost g u (envHd ρ) y.1 ∧ RInv (u + 1) y.2) (qB g)

/-- Converts a `RouterQueryCert` query-site proof straight into a `SubstOK.query` rule on
`fsaeadMultiAtomicIface`. -/
theorem RouterQueryCert.substQuery {idOf : Party → IdentityKey} {hw0 : 0 < w}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt))
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
    {stage la : Bool} {j qep qR B0 : ℕ}
    {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop}
    {QPre : (g : FSHdrTag) → ℕ →
      (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom
        (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.toFsTag g))).denote → Prop}
    {QPost : (g : FSHdrTag) → ℕ →
      (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom
        (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.toFsTag g))).denote →
      ((fsaeadHeaderIface ℓ Pt).cod
        (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.toFsTag g)).denote → Prop}
    {qB : FSHdrTag → ℕ}
    (hc : RouterQueryCert idOf hw0 Ans Wd stage la j qR RInv QPre QPost qB)
    (g : FSHdrTag) (u : ℕ)
    {Γ Δ : List (Ty (atomicSig ℓ Pt))}
    {envMap : ∀ ⦃v⦄, Var Γ v → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ v}
    {rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt)}
    {P : Env Δ → Prop} {Be : ℕ}
    {e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ
      ((fsaeadMultiAtomicIface ℓ Pt qep qR B0).dom g)}
    {Q : Env Δ → (Ty.prod ((fsaeadMultiAtomicIface ℓ Pt qep qR B0).cod g)
        (routerStTy ℓ Pt)).denote → Prop}
    (he : LExprOK K decT hw0 (aEnc ℓ Pt) Wd P (.pair (substExpr envMap e) rExpr)
      (fun _ v => QPre g u v.1 ∧ RInv u v.2) Be)
    (hpost : ∀ ρ y, P ρ →
      QPost g u ((substExpr envMap e).eval ρ) y.1 → RInv (u + 1) y.2 → Q ρ y) :
    SubstOK K decT hw0 (aEnc ℓ Pt) Ans Wd
      (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0)
      (I := fsaeadHeaderIface ℓ Pt)
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR)
      envMap rExpr P (.query g e) Q (Be + qB g) :=
  SubstOK.query (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0)
    (I := fsaeadHeaderIface ℓ Pt) (W := FsG Pt ℓ) g
    (fun qv rv => QPre g u qv ∧ RInv u rv)
    (fun qv _ y => QPost g u qv y.1 ∧ RInv (u + 1) y.2)
    he (hc.queryOK g u) (fun ρ y hp hy => hpost ρ y hp hy.1 hy.2)

end RouterCert

/-! ## §3. Complete `compilePureAuxRed` + `substQueryRed` adapter peeling -/

section CoreAdapterPeeling

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {idOf : Party → IdentityKey}

/-- Source type of any multi-session `fsaeadMultiHeaderAdIface` 4-oracle `SM.spec` reduction
passed into `compileFsMultiAtomic`. -/
abbrev FsMultiCkaRed (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (B0 : ℕ) :=
  CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
    (CryptoGames.SM.Construction.fsaeadMultiHeaderAdIface
      (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
      (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
      (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
      (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
      (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × CryptoGames.CBC.Plain ℓ)
      (ℕ × CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32)
      ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
    (CryptoGames.SM.spec
      (CryptoGames.Ratchet.LibsignalSim.Fig8St Pt)
      (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × CryptoGames.CBC.Plain ℓ)
      (BitVec 256)
      (CryptoGames.Ratchet.LibsignalSim.Fig8C Pt))
    (CryptoGames.PRFPRNG.prngSMCodec
      (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
      (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
      (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
      (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
      (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × CryptoGames.CBC.Plain ℓ)
      (ℕ × CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32))
    .unit .unit .bool .bool

/-- Pure wiring/structural AST test: contains zero operators, tables, arithmetic, or loops. -/
private def isWireOnly {S : ReductionDsl.Sig} {O : ReductionDsl.Ops S} :
    {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Bool
  | _, _, .var _ => true
  | _, _, .unit => true
  | _, _, .none => true
  | _, _, .bool _ => true
  | _, _, .fst e => isWireOnly e
  | _, _, .snd e => isWireOnly e
  | _, _, .inl e => isWireOnly e
  | _, _, .inr e => isWireOnly e
  | _, _, .some e => isWireOnly e
  | _, _, .not e => isWireOnly e
  | _, _, .pair a b => isWireOnly a && isWireOnly b
  | _, _, .and a b => isWireOnly a && isWireOnly b
  | _, _, .ite c t f => isWireOnly c && isWireOnly t && isWireOnly f
  | _, _, .caseOpt e n s => isWireOnly e && isWireOnly n && isWireOnly s
  | _, _, .caseSum e l r => isWireOnly e && isWireOnly l && isWireOnly r
  | _, _, .letE e b => isWireOnly e && isWireOnly b
  | _, _, _ => false

private theorem isWireOnly_renameM {S : ReductionDsl.Sig} {O : ReductionDsl.Ops S}
    {Γ Δ : List (Ty S)} (ren : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    {t : Ty S} (e : Expr O Γ t) :
    isWireOnly (e.renameM ren) = isWireOnly e := by
  induction e generalizing Δ with
  | var _ | unit | none | bool _ => rfl
  | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih | not _ ih =>
    exact ih ren
  | pair _ _ iha ihb | and _ _ iha ihb =>
    simp [Expr.renameM, isWireOnly, iha ren, ihb ren]
  | ite _ _ _ ihc iht ihf =>
    simp [Expr.renameM, isWireOnly, ihc ren, iht ren, ihf ren]
  | caseOpt _ _ _ ihe ihn ihs =>
    simp [Expr.renameM, isWireOnly, ihe ren, ihn ren, ihs _]
  | caseSum _ _ _ ihe ihl ihr =>
    simp [Expr.renameM, isWireOnly, ihe ren, ihl _, ihr _]
  | letE _ _ ihe ihb =>
    simp [Expr.renameM, isWireOnly, ihe ren, ihb _]
  | _ => rfl

private theorem isWireOnly_substExpr {S : ReductionDsl.Sig} {O : ReductionDsl.Ops S}
    {Γ Δ : List (Ty S)}
    (envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u)
    (henv : ∀ ⦃u⦄ (v : Var Γ u), isWireOnly (envMap v) = true)
    {t : Ty S} (e : Expr O Γ t) (he : isWireOnly e = true) :
    isWireOnly (substExpr envMap e) = true := by
  induction e generalizing Δ with
  | var v => exact henv v
  | unit | none | bool _ => rfl
  | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih | not _ ih =>
    exact ih envMap henv he
  | pair _ _ iha ihb | and _ _ iha ihb =>
    simp only [isWireOnly, Bool.and_eq_true] at he
    simp only [substExpr, isWireOnly, Bool.and_eq_true]
    exact ⟨iha envMap henv he.1, ihb envMap henv he.2⟩
  | ite _ _ _ ihc iht ihf =>
    simp only [isWireOnly, Bool.and_eq_true] at he
    simp only [substExpr, isWireOnly, Bool.and_eq_true]
    exact ⟨⟨ihc envMap henv he.1.1, iht envMap henv he.1.2⟩, ihf envMap henv he.2⟩
  | caseOpt _ _ _ ihe ihn ihs =>
    simp only [isWireOnly, Bool.and_eq_true] at he
    simp only [substExpr, isWireOnly, Bool.and_eq_true]
    refine ⟨⟨ihe envMap henv he.1.1, ihn envMap henv he.1.2⟩, ihs (liftEnv1 envMap) ?_ he.2⟩
    intro u v
    cases v with
    | zero => rfl
    | succ v' => exact (isWireOnly_renameM _ _).trans (henv v')
  | caseSum _ _ _ ihe ihl ihr =>
    simp only [isWireOnly, Bool.and_eq_true] at he
    simp only [substExpr, isWireOnly, Bool.and_eq_true]
    refine ⟨⟨ihe envMap henv he.1.1, ihl (liftEnv1 envMap) ?_ he.1.2⟩,
      ihr (liftEnv1 envMap) ?_ he.2⟩
    · intro u v; cases v with
      | zero => rfl
      | succ v' => exact (isWireOnly_renameM _ _).trans (henv v')
    · intro u v; cases v with
      | zero => rfl
      | succ v' => exact (isWireOnly_renameM _ _).trans (henv v')
  | letE _ _ ihe ihb =>
    simp only [isWireOnly, Bool.and_eq_true] at he
    simp only [substExpr, isWireOnly, Bool.and_eq_true]
    refine ⟨ihe envMap henv he.1, ihb (liftEnv1 envMap) ?_ he.2⟩
    intro u v
    cases v with
    | zero => rfl
    | succ v' => exact (isWireOnly_renameM _ _).trans (henv v')
  | _ => cases he

private theorem exprFitsW_of_isWireOnly {S : ReductionDsl.Sig} {O : ReductionDsl.Ops S}
    (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (he : isWireOnly e = true) (ρ : Env Γ) :
    exprFitsW w enc e ρ := by
  induction e with
  | var _ | unit | none | bool _ => trivial
  | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih | not _ ih =>
    exact ih he ρ
  | pair _ _ iha ihb | and _ _ iha ihb =>
    simp only [isWireOnly, Bool.and_eq_true] at he
    exact ⟨iha he.1 ρ, ihb he.2 ρ⟩
  | ite _ _ _ ihc iht ihf =>
    simp only [isWireOnly, Bool.and_eq_true] at he
    refine ⟨ihc he.1.1 ρ, ?_⟩
    cases _ : (Expr.eval _ ρ) <;> [exact ihf he.2 ρ; exact iht he.1.2 ρ]
  | caseOpt _ _ _ ihe ihn ihs =>
    simp only [isWireOnly, Bool.and_eq_true] at he
    refine ⟨ihe he.1.1 ρ, ?_⟩
    cases _ : (Expr.eval _ ρ) with
    | none => exact ihn he.1.2 ρ
    | some a => exact ihs he.2 (.cons a ρ)
  | caseSum _ _ _ ihe ihl ihr =>
    simp only [isWireOnly, Bool.and_eq_true] at he
    refine ⟨ihe he.1.1 ρ, ?_⟩
    cases _ : (Expr.eval _ ρ) with
    | inl a => exact ihl he.1.2 (.cons a ρ)
    | inr b => exact ihr he.2 (.cons b ρ)
  | letE _ _ ihe ihb =>
    simp only [isWireOnly, Bool.and_eq_true] at he
    exact ⟨ihe he.1 ρ, ihb he.2 (.cons _ ρ)⟩
  | _ => cases he

private theorem exprWork_of_isWireOnly {S : ReductionDsl.Sig} {O : ReductionDsl.Ops S}
    (opW : (o : O.Op) → (O.dom o).denote → ℕ)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (he : isWireOnly e = true) (ρ : Env Γ) :
    exprWork opW e ρ = 0 := by
  induction e with
  | var _ | unit | none | bool _ => rfl
  | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih | not _ ih =>
    exact ih he ρ
  | pair _ _ iha ihb | and _ _ iha ihb =>
    simp only [isWireOnly, Bool.and_eq_true] at he
    simp [exprWork, iha he.1 ρ, ihb he.2 ρ]
  | ite c _ _ ihc iht ihf =>
    simp only [isWireOnly, Bool.and_eq_true] at he
    simp [exprWork, ihc he.1.1 ρ, iht he.1.2 ρ, ihf he.2 ρ]
  | caseOpt e _ _ ihe ihn ihs =>
    simp only [isWireOnly, Bool.and_eq_true] at he
    simp only [exprWork, ihe he.1.1 ρ, Nat.zero_add]
    cases e.eval ρ with
    | none => exact ihn he.1.2 ρ
    | some a => exact ihs he.2 (.cons a ρ)
  | caseSum e _ _ ihe ihl ihr =>
    simp only [isWireOnly, Bool.and_eq_true] at he
    simp only [exprWork, ihe he.1.1 ρ, Nat.zero_add]
    cases e.eval ρ with
    | inl a => exact ihl he.1.2 (.cons a ρ)
    | inr b => exact ihr he.2 (.cons b ρ)
  | letE _ _ ihe ihb =>
    simp only [isWireOnly, Bool.and_eq_true] at he
    simp [exprWork, ihe he.1 ρ, ihb he.2 (.cons _ ρ)]
  | _ => cases he

omit [BitCodec Pt] [SampleableType Pt] in
private theorem liftQFree_of_isWireOnly {ιW : Type} {W : OracleSpec ιW}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t) (he : isWireOnly e = true) :
    LiftQFree (W := W) C K Dh encPt encT decT lam e := by
  induction e with
  | var _ | unit | none | bool _ => rfl
  | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih | not _ ih =>
    exact ih he
  | pair _ _ iha ihb | and _ _ iha ihb =>
    simp only [isWireOnly, Bool.and_eq_true] at he
    have h1 := iha he.1; have h2 := ihb he.2
    simp only [LiftQFree, Fig8LiftReSOK.liftReX, Fig8Compile.inlOpsE,
      ReductionDsl.OpQuery.qFree, Bool.and_eq_true] at h1 h2 ⊢
    exact ⟨h1, h2⟩
  | ite _ _ _ ihc iht ihf =>
    simp only [isWireOnly, Bool.and_eq_true] at he
    have h1 := ihc he.1.1; have h2 := iht he.1.2; have h3 := ihf he.2
    simp only [LiftQFree, Fig8LiftReSOK.liftReX, Fig8Compile.inlOpsE,
      ReductionDsl.OpQuery.qFree, Bool.and_eq_true] at h1 h2 h3 ⊢
    exact ⟨⟨h1, h2⟩, h3⟩
  | caseOpt _ _ _ ihe ihn ihs =>
    simp only [isWireOnly, Bool.and_eq_true] at he
    have h1 := ihe he.1.1; have h2 := ihn he.1.2; have h3 := ihs he.2
    simp only [LiftQFree, Fig8LiftReSOK.liftReX, Fig8Compile.inlOpsE,
      ReductionDsl.OpQuery.qFree, Bool.and_eq_true] at h1 h2 h3 ⊢
    exact ⟨⟨h1, h2⟩, h3⟩
  | caseSum _ _ _ ihe ihl ihr =>
    simp only [isWireOnly, Bool.and_eq_true] at he
    have h1 := ihe he.1.1; have h2 := ihl he.1.2; have h3 := ihr he.2
    simp only [LiftQFree, Fig8LiftReSOK.liftReX, Fig8Compile.inlOpsE,
      ReductionDsl.OpQuery.qFree, Bool.and_eq_true] at h1 h2 h3 ⊢
    exact ⟨⟨h1, h2⟩, h3⟩
  | letE _ _ ihe ihb =>
    simp only [isWireOnly, Bool.and_eq_true] at he
    have h1 := ihe he.1; have h2 := ihb he.2
    simp only [LiftQFree, Fig8LiftReSOK.liftReX, Fig8Compile.inlOpsE,
      ReductionDsl.OpQuery.qFree, Bool.and_eq_true] at h1 h2 ⊢
    exact ⟨h1, h2⟩
  | _ => cases he

private theorem isWireOnly_envId1 {S : ReductionDsl.Sig} {O : ReductionDsl.Ops S} {a : Ty S} :
    ∀ ⦃u⦄ (v : Var [a] u), isWireOnly (envId1 (O := O) (a := a) v) = true
  | _, .zero => rfl

private theorem isWireOnly_envFst2 {S : ReductionDsl.Sig} {O : ReductionDsl.Ops S} {a b r : Ty S} :
    ∀ ⦃u⦄ (v : Var [a, b] u), isWireOnly (envFst2 (O := O) (a := a) (b := b) (r := r) v) = true
  | _, .zero => rfl
  | _, .succ .zero => rfl

private theorem isWireOnly_liftEnvFst {S : ReductionDsl.Sig} {O : ReductionDsl.Ops S}
    {a rStTy : Ty S} {Γ Δ : List (Ty S)}
    {envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u}
    (henv : ∀ ⦃u⦄ (v : Var Γ u), isWireOnly (envMap v) = true) :
    ∀ ⦃u⦄ (v : Var (a :: Γ) u), isWireOnly (liftEnvFst (rStTy := rStTy) envMap v) = true
  | _, .zero => rfl
  | _, .succ v' => (isWireOnly_renameM _ _).trans (henv v')

omit [BitCodec Pt] [SampleableType Pt] in
private theorem isWireOnly_fig8AdaptQ :
    isWireOnly (fig8AdaptQ ℓ Pt C Dh encPt encT lam) = true := rfl

omit [BitCodec Pt] [SampleableType Pt] in
private theorem isWireOnly_fig8AdaptR :
    isWireOnly (fig8AdaptR ℓ Pt C Dh encPt encT lam) = true := rfl

private theorem lExprOK_substPair_wire {hw0 : 0 < w}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {a rStTy : Ty (atomicSig ℓ Pt)}
    {envMap : ∀ ⦃u⦄, Var Γ u → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
    {e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ a}
    {rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ rStTy}
    {P : Env Δ → Prop} {Q : Env Δ → (Ty.prod a rStTy).denote → Prop}
    (henv : ∀ ⦃u⦄ (v : Var Γ u), isWireOnly (envMap v) = true)
    (he : isWireOnly e = true) (hr : isWireOnly rExpr = true)
    (hQ : ∀ ρ, P ρ → Q ρ (e.eval (evalEnvMap envMap ρ), rExpr.eval ρ)) :
    LExprOK K decT hw0 (aEnc ℓ Pt) Wd P (.pair (substExpr envMap e) rExpr) Q 0 := by
  have hp : isWireOnly (.pair (substExpr envMap e) rExpr) = true :=
    (Bool.and_eq_true _ _).mpr ⟨isWireOnly_substExpr envMap henv e he, hr⟩
  refine ⟨liftQFree_of_isWireOnly _ hp, fun ρ hP _ =>
    ⟨exprFitsW_of_isWireOnly w (aEnc ℓ Pt) _ hp ρ,
     by rw [exprWork_of_isWireOnly _ _ hp ρ], ?_⟩⟩
  simpa [Expr.eval, substExpr_eval] using hQ ρ hP

omit [SampleableType Pt] in
/-- Unconditional `exprFitsW` of `idKeyLitExpr` at any word width `64 ≤ w ≤ 192`. -/
theorem exprFitsW_idKeyLitExpr (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {Γ : List (Ty (atomicSig ℓ Pt))} (ik : IdentityKey) (ρ : Env Γ) :
    exprFitsW w (aEnc ℓ Pt) (idKeyLitExpr ℓ Pt C Dh encPt encT lam (Γ := Γ) ik) ρ := by
  have hpow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hpbLen : (CryptoVerification.E2E.vecU8 ik.publicKey.bytes).length = 32 := by
    simp [CryptoVerification.E2E.vecU8, CryptoVerification.E2E.toU8, ik.publicKey.bytes.toList_length]
  have hEncPb : (aEnc ℓ Pt (ReductionDsl.AtomicSort.pbytes 32)
      (CryptoVerification.E2E.vecU8 ik.publicKey.bytes)).length = 289 := by
    rw [Computational.Proofs.WordRAM.Native.PqLay.pb_encode_length, hpbLen]
  have hEncIk : (aEnc ℓ Pt ReductionDsl.AtomicSort.idKey ik).length = 256 := by
    rcases ik with ⟨⟨bs⟩⟩
    change (BitCodec.encode (⟨⟨bs⟩⟩ : IdentityKey)).length = 256
    simp [BitCodec.encode]
  simp only [idKeyLitExpr, Computational.Proofs.ReductionDsl.Fig8Atomic.opPure, exprFitsW]
  refine ⟨⟨trivial, ?_, ?_⟩, ?_, ?_⟩
  · change Fits w (aEnc ℓ Pt (ReductionDsl.AtomicSort.pbytes 32)
        (CryptoVerification.E2E.vecU8 ik.publicKey.bytes)).length
    unfold Fits; rw [hEncPb]; exact lt_of_lt_of_le (by norm_num) hpow
  · unfold Fits opFitsK ReductionDsl.Ops.ioW
    simp only [atomicFig8Ops, ReductionDsl.atomicFsOps, ReductionDsl.Ops.sum,
      ReductionDsl.atomicPureOps, ReductionDsl.AtomicPureOp.dom, ReductionDsl.AtomicPureOp.cod,
      ReductionDsl.AtomicPureOp.eval, ReductionDsl.Ty.io, atomicSig, ReductionDsl.AtomicSort.io,
      Expr.eval, Sum.elim, hpbLen]
    have hmul : 16 * w * (1 + ((32 + 31) / 32 + 1) + 1) ≤ 16 * 192 * 4 := by nlinarith
    exact lt_of_le_of_lt hmul (lt_of_lt_of_le (by norm_num) hpow)
  · change Fits w (aEnc ℓ Pt ReductionDsl.AtomicSort.idKey
      ((idKeyLitExpr ℓ Pt C Dh encPt encT lam (Γ := Γ) ik).eval ρ)).length
    rw [idKeyLitExpr_eval]
    unfold Fits; rw [hEncIk]; exact lt_of_lt_of_le (by norm_num) hpow
  · unfold Fits opFitsK ReductionDsl.Ops.ioW
    simp only [atomicFig8Ops, ReductionDsl.atomicFsOps, ReductionDsl.Ops.sum,
      ReductionDsl.atomicPureOps, ReductionDsl.AtomicPureOp.dom, ReductionDsl.AtomicPureOp.cod,
      ReductionDsl.AtomicPureOp.eval, ReductionDsl.Ty.io, atomicSig, ReductionDsl.AtomicSort.io,
      Expr.eval, Sum.elim, hpbLen]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 hw192))
      (lt_of_lt_of_le (by norm_num) hpow)

omit [BitCodec Pt] [SampleableType Pt] in
/-- Exact operator work bound (`bSplit`) of `fig8SplitIn` under `Wd.f`. -/
theorem exprWork_fig8SplitIn
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o).denote → ℕ)
    (ρ : Env [.unit]) :
    exprWork opW (fig8SplitIn ℓ Pt C Dh encPt encT idOf lam) ρ =
      exprWork opW (idKeyLitExpr ℓ Pt C Dh encPt encT lam (Γ := [.unit]) (idOf .A)) ρ +
      exprWork opW (idKeyLitExpr ℓ Pt C Dh encPt encT lam (Γ := [.unit]) (idOf .B)) ρ := by
  simp [fig8SplitIn, exprWork]

/-- Exact peeling of **`init`** of `compilePureAuxRed (fsMultiPureAuxBundle …) (ckaToFig8Adapters …) R`
inside `substQueryComp`: strips `fig8SplitIn`, `snd`, `fst`, and the trailing re-association
`(.pair (.unit) (.pair (.snd v0) v2))`, leaving ONLY a single `SubstOK` goal on the
compiled core `Comp.wkTop2 (compilePureAuxComp M R.init)`. -/
theorem substOK_compilePureAuxRed_init {hw64 : 64 ≤ w} {hw192 : w ≤ 192}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt))
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w
        (by omega)))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w
          (by omega)))}
    (stage la : Bool) (j qep qR B0 : ℕ)
    (R : FsMultiCkaRed ℓ Pt C Dh encPt encT idOf lam B0)
    {rSt : (routerStTy ℓ Pt).denote → Prop}
    {Reach : ((mapTy (fSortCKA ℓ Pt) R.σ).denote × (IdentityKey × IdentityKey)) ×
      (routerStTy ℓ Pt).denote → Prop}
    {bSplit bCore : ℕ}
    (hbSplit : ∀ ρ : Env [.unit],
      exprWork (fun o x => Wd.f (.inl (.inl o)) x)
        (fig8SplitIn ℓ Pt C Dh encPt encT idOf lam) ρ ≤ bSplit)
    (hInitR : rSt (fun _ => (false, none), fun _ => (false, none)))
    (hCore :
      let M := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ (BitVec 256))
      let mapSamp : ∀ (s : (fsaeadMultiAtomicIface ℓ Pt qep qR B0).smp.Samp)
          {Δ : List (Ty (atomicSig ℓ Pt))},
          Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ
            ((fsaeadMultiAtomicIface ℓ Pt qep qR B0).smp.sDom s) →
            Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
              (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) Δ
              ((fsaeadMultiAtomicIface ℓ Pt qep qR B0).smp.sTy s) :=
        fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e
      let qImpl := routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR
      let env3 := liftEnvFst (a := .unit) (rStTy := routerStTy ℓ Pt)
        (liftEnvFst (a := .prod IdKey IdKey) (rStTy := routerStTy ℓ Pt)
          (liftEnvFst (a := .prod .unit (.prod IdKey IdKey)) (rStTy := routerStTy ℓ Pt)
            (envId1 (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (a := .unit))))
      SubstOK K decT (by omega) (aEnc ℓ Pt) Ans Wd mapSamp qImpl
        env3 (.snd (.var .zero))
        (fun ρ =>
          (envHd (envTl ρ)).1 = (idOf .A, idOf .B) ∧
          rSt (envHd ρ).2)
        (Comp.wkTop2 (compilePureAuxComp M R.init))
        (fun _ (v : (Ty.prod (.prod .unit (mapTy (fSortCKA ℓ Pt) R.σ)) (routerStTy ℓ Pt)).denote) =>
          Reach ((v.1.2, (idOf .A, idOf .B)), v.2)) bCore) :
    let M := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ (BitVec 256))
    let Ad := ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam
    let mapSamp : ∀ (s : (fsaeadMultiAtomicIface ℓ Pt qep qR B0).smp.Samp)
        {Δ : List (Ty (atomicSig ℓ Pt))},
        Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ
          ((fsaeadMultiAtomicIface ℓ Pt qep qR B0).smp.sDom s) →
          Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
            (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) Δ
            ((fsaeadMultiAtomicIface ℓ Pt qep qR B0).smp.sTy s) :=
      fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e
    let qImpl := routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR
    SessOK w (aEnc ℓ Pt) Ans Wd (fun _ => True)
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (by omega)
        (substQueryComp mapSamp qImpl envId1 (initRouterStExpr ℓ Pt C Dh encPt encT lam)
          (compilePureAuxRed M Ad R).init))
      (fun _ v => Reach (v.1.2, v.2)) (bSplit + bCore) := by
  intro M Ad mapSamp qImpl
  have hE0 := isWireOnly_envId1 (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (a := .unit)
  have hE1 := isWireOnly_liftEnvFst (a := .prod .unit (.prod IdKey IdKey))
    (rStTy := routerStTy ℓ Pt) hE0
  have hE2 := isWireOnly_liftEnvFst (a := .prod IdKey IdKey) (rStTy := routerStTy ℓ Pt) hE1
  have hE3 := isWireOnly_liftEnvFst (a := .unit) (rStTy := routerStTy ℓ Pt) hE2
  have hE4 := isWireOnly_liftEnvFst (a := .prod .unit (mapTy (fSortCKA ℓ Pt) R.σ))
    (rStTy := routerStTy ℓ Pt) hE3
  have hS : SubstOK K decT (by omega) (aEnc ℓ Pt) Ans Wd mapSamp qImpl envId1
      (initRouterStExpr ℓ Pt C Dh encPt encT lam)
      (fun _ => True) (compilePureAuxRed M Ad R).init
      (fun _ v => Reach (v.1.2, v.2)) (bSplit + (0 + (0 + (bCore + 0)))) := by
    refine .bind (fun _ v => v.1 = ((), (idOf .A, idOf .B)) ∧ rSt v.2)
      (.ret ⟨rfl, fun ρ _ _ => ?_⟩) ?_
    · refine ⟨?_, ?_, ?_⟩
      · refine ⟨⟨trivial,
            exprFitsW_idKeyLitExpr hw64 hw192 (idOf .A) ρ,
            exprFitsW_idKeyLitExpr hw64 hw192 (idOf .B) ρ⟩,
          exprFitsW_initRouterStExpr (aEnc ℓ Pt) ρ⟩
      · change exprWork _ (fig8SplitIn ℓ Pt C Dh encPt encT idOf lam) ρ + 0 ≤ bSplit
        have := hbSplit ρ; omega
      · exact ⟨by
          dsimp only [Expr.eval]
          rw [substExpr_eval]
          rcases ρ with _ | ⟨⟨⟩, ρ⟩
          change ((), (idKeyLitExpr ℓ Pt C Dh encPt encT lam (idOf .A) |>.eval _,
            idKeyLitExpr ℓ Pt C Dh encPt encT lam (idOf .B) |>.eval _)) = _
          rw [idKeyLitExpr_eval, idKeyLitExpr_eval],
          hInitR⟩
    · refine .bind (fun _ v => v.1 = (idOf .A, idOf .B) ∧ rSt v.2)
        (.ret (lExprOK_substPair_wire hE1 rfl rfl fun ρ₁ hp => by
          obtain ⟨-, h1, h2⟩ := hp
          rcases ρ₁ with _ | ⟨⟨p1, r1⟩, ρ₁⟩
          dsimp only [envHd_cons, envTl_cons, evalEnvMap, liftEnvFst, Expr.eval] at h1 h2 ⊢
          exact ⟨congrArg Prod.snd h1, h2⟩)) ?_
      refine .bind (fun ρ₂ v => (envHd ρ₂).1 = (idOf .A, idOf .B) ∧ rSt v.2)
        (.ret (lExprOK_substPair_wire hE2 rfl rfl fun ρ₂ hp => by
          obtain ⟨_, h1, h2⟩ := hp
          rcases ρ₂ with _ | ⟨⟨_, _⟩, ρ₂⟩
          exact ⟨h1, h2⟩)) ?_
      refine .bind (fun _ v => Reach ((v.1.2, (idOf .A, idOf .B)), v.2))
        (hCore.conseq (fun _ hp => hp.2) (fun _ _ _ h => h) le_rfl) ?_
      refine .ret (lExprOK_substPair_wire hE4 rfl rfl fun ρ₄ hp => by
        obtain ⟨⟨⟨⟨_, _⟩, h1, _⟩, _⟩, hR⟩ := hp
        rcases ρ₄ with _ | ⟨⟨u4, r4⟩, _ | ⟨⟨u3, r3⟩, _ | ⟨⟨u2, r2⟩, _ | ⟨⟨u1, r1⟩, ρ₄⟩⟩⟩⟩
        dsimp only [envHd, envTl, evalEnvMap, liftEnvFst, envId1, Expr.eval] at h1 hR ⊢
        change Reach ((u4.2, u2), r4)
        rw [show u2 = (idOf .A, idOf .B) from h1]
        exact hR)
  exact hS.sessOK.conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- Exact peeling of **`handle`** of `compilePureAuxRed (fsMultiPureAuxBundle …) (ckaToFig8Adapters …) R`
inside `substQueryComp` (**ZERO** extra dynamic work: `0 + 0 + 0 + bCore + 0 = bCore`!):
parametric in source postcondition `OutP` transported via `fig8AdaptR` (`hOut`). -/
theorem substOK_compilePureAuxRed_handle {hw0 : 0 < w}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt))
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
    (stage la : Bool) (j qep qR B0 : ℕ)
    (R : FsMultiCkaRed ℓ Pt C Dh encPt encT idOf lam B0)
    (Pre : ((mapTy (fSortCKA ℓ Pt) R.σ).denote × (IdentityKey × IdentityKey)) ×
      (routerStTy ℓ Pt).denote → Prop)
    (Post : ((mapTy (fSortCKA ℓ Pt) R.σ).denote × (IdentityKey × IdentityKey)) ×
      (routerStTy ℓ Pt).denote → Prop)
    (SrcOut : (fig8SrcRT ℓ Pt).denote → Prop)
    (WireOut : (fig8SmCodec ℓ Pt).R.denote → Prop)
    (tq : (Fig8G Pt ℓ).Domain) {bCore : ℕ}
    (hAuxEq : ∀ s r, Pre (s, r) → s.2 = (idOf .A, idOf .B))
    (hOut : ∀ r₂, SrcOut r₂ →
      WireOut ((fig8AdaptR ℓ Pt C Dh encPt encT lam).eval
        (.cons r₂ (.cons ((fig8SmCodec ℓ Pt).qenc tq) .nil))))
    (hCore :
      let M := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ (BitVec 256))
      let mapSamp : ∀ (s : (fsaeadMultiAtomicIface ℓ Pt qep qR B0).smp.Samp)
          {Δ : List (Ty (atomicSig ℓ Pt))},
          Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ
            ((fsaeadMultiAtomicIface ℓ Pt qep qR B0).smp.sDom s) →
            Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
              (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) Δ
              ((fsaeadMultiAtomicIface ℓ Pt qep qR B0).smp.sTy s) :=
        fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e
      let qImpl := routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR
      let env3 := liftEnvFst (a := mapTy (fSortCKA ℓ Pt) R.σ) (rStTy := routerStTy ℓ Pt)
        (liftEnvFst (a := fig8SrcQT ℓ Pt) (rStTy := routerStTy ℓ Pt)
          (liftEnvFst (a := .prod IdKey IdKey) (rStTy := routerStTy ℓ Pt)
            (envFst2 (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
              (a := (compilePureAuxRed M (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R).σ)
              (b := (fig8SmCodec ℓ Pt).Q) (r := routerStTy ℓ Pt))))
      SubstOK K decT hw0 (aEnc ℓ Pt) Ans Wd mapSamp qImpl
        env3 (.snd (.var .zero))
        (fun ρ =>
          Pre (((envHd ρ).1, (envHd (envTl (envTl ρ))).1), (envHd ρ).2) ∧
          (envHd (envTl ρ)).1 = (fig8AdaptQ ℓ Pt C Dh encPt encT lam).eval
            (.cons ((fig8SmCodec ℓ Pt).qenc tq) .nil) ∧
          (envHd (envTl (envTl ρ))).1 = (idOf .A, idOf .B))
        (Comp.wkTop3 (compilePureAuxComp M R.handle))
        (fun _ (v : (Ty.prod (.prod (fig8SrcRT ℓ Pt) (mapTy (fSortCKA ℓ Pt) R.σ)) (routerStTy ℓ Pt)).denote) =>
          Post ((v.1.2, (idOf .A, idOf .B)), v.2) ∧ SrcOut v.1.1) bCore) :
    let M := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ (BitVec 256))
    let Ad := ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam
    let mapSamp : ∀ (s : (fsaeadMultiAtomicIface ℓ Pt qep qR B0).smp.Samp)
        {Δ : List (Ty (atomicSig ℓ Pt))},
        Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ
          ((fsaeadMultiAtomicIface ℓ Pt qep qR B0).smp.sDom s) →
          Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
            (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) Δ
            ((fsaeadMultiAtomicIface ℓ Pt qep qR B0).smp.sTy s) :=
      fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e
    let qImpl := routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR
    SessOK w (aEnc ℓ Pt) Ans Wd
      (fun ρ => Pre (envHd ρ) ∧ envHd (envTl ρ) = (fig8SmCodec ℓ Pt).qenc tq)
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (substQueryComp mapSamp qImpl envFst2 (.snd (.var .zero))
          (compilePureAuxRed M Ad R).handle))
      (fun _ v => Post (v.1.2, v.2) ∧ WireOut v.1.1) bCore := by
  intro M Ad mapSamp qImpl
  have hE0 := isWireOnly_envFst2 (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
    (a := (compilePureAuxRed M Ad R).σ) (b := (fig8SmCodec ℓ Pt).Q) (r := routerStTy ℓ Pt)
  have hE1 := isWireOnly_liftEnvFst (a := .prod IdKey IdKey) (rStTy := routerStTy ℓ Pt) hE0
  have hE2 := isWireOnly_liftEnvFst (a := fig8SrcQT ℓ Pt) (rStTy := routerStTy ℓ Pt) hE1
  have hE3 := isWireOnly_liftEnvFst (a := mapTy (fSortCKA ℓ Pt) R.σ) (rStTy := routerStTy ℓ Pt) hE2
  have hE4 := isWireOnly_liftEnvFst (a := .prod (fig8SrcRT ℓ Pt) (mapTy (fSortCKA ℓ Pt) R.σ))
    (rStTy := routerStTy ℓ Pt) hE3
  have hS : SubstOK K decT hw0 (aEnc ℓ Pt) Ans Wd mapSamp qImpl
      (envFst2 (a := (compilePureAuxRed M Ad R).σ) (b := (fig8SmCodec ℓ Pt).Q) (r := routerStTy ℓ Pt))
      (.snd (.var .zero))
      (fun ρ => Pre (envHd ρ) ∧ envHd (envTl ρ) = (fig8SmCodec ℓ Pt).qenc tq)
      (compilePureAuxRed M Ad R).handle
      (fun _ v => Post (v.1.2, v.2) ∧ WireOut v.1.1) (0 + (0 + (0 + (bCore + 0)))) := by
    refine .bind (fun ρ v => v.1 = (envHd ρ).1.2 ∧ v.2 = (envHd ρ).2)
      (.ret (lExprOK_substPair_wire hE0 rfl rfl fun ρ _ => by
        rcases ρ with _ | ⟨⟨_, _⟩, _ | ⟨_, _⟩⟩; exact ⟨rfl, rfl⟩)) ?_
    refine .bind (fun ρ₁ v =>
        v.1 = (fig8AdaptQ ℓ Pt C Dh encPt encT lam).eval (.cons (envHd (envTl (envTl ρ₁))) .nil) ∧
        v.2 = (envHd ρ₁).2)
      (.ret (lExprOK_substPair_wire hE1
        (show (true && isWireOnly (Expr.wkTop1 (fig8AdaptQ ℓ Pt C Dh encPt encT lam))) = true from
          (isWireOnly_renameM _ (fig8AdaptQ ℓ Pt C Dh encPt encT lam)).trans
            isWireOnly_fig8AdaptQ)
        rfl fun ρ₁ _ => by
          rcases ρ₁ with _ | ⟨⟨a₁, r₁⟩, _ | ⟨⟨s₀, r₀⟩, _ | ⟨q₂, ρ⟩⟩⟩
          refine ⟨?_, rfl⟩
          exact Expr.renameM_eval (fig8AdaptQ ℓ Pt C Dh encPt encT lam) fun _ v => by
            cases v with | zero => rfl | succ w => nomatch w)) ?_
    · refine .bind (fun ρ₂ v => v.1 = (envHd (envTl (envTl ρ₂))).1.1 ∧ v.2 = (envHd ρ₂).2)
        (.ret (lExprOK_substPair_wire hE2 rfl rfl fun ρ₂ _ => by
          rcases ρ₂ with _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _⟩⟩⟩; exact ⟨rfl, rfl⟩)) ?_
      refine .bind (fun _ v => Post ((v.1.2, (idOf .A, idOf .B)), v.2) ∧ SrcOut v.1.1)
        (hCore.conseq (fun ρ₃ hp => ?_) (fun _ _ _ h => h) le_rfl) ?_
      · obtain ⟨⟨⟨⟨hPre, hQ⟩, hA1, hR1⟩, hAq, hR2⟩, hS1, hR3⟩ := hp
        rcases ρ₃ with _ | ⟨⟨sr, rs3⟩, _ | ⟨⟨qa, rs2⟩, _ | ⟨⟨ax, rs1⟩, _ | ⟨⟨s0, rs0⟩, _ | ⟨q2, ρ⟩⟩⟩⟩⟩
        change Pre (s0, rs0) at hPre
        change q2 = (fig8SmCodec ℓ Pt).qenc tq at hQ
        change ax = s0.2 at hA1; change rs1 = rs0 at hR1
        change qa = (fig8AdaptQ ℓ Pt C Dh encPt encT lam).eval (.cons q2 .nil) at hAq
        change rs2 = rs1 at hR2
        change sr = s0.1 at hS1; change rs3 = rs2 at hR3
        have hAux := hAuxEq s0 rs0 hPre
        refine ⟨?_, ?_, ?_⟩
        · change Pre ((sr, ax), rs3)
          rw [hS1, hA1, hR3, hR2, hR1]; exact hPre
        · change qa = _
          rw [hAq, hQ]
        · change ax = _
          exact hA1.trans hAux
      · refine .ret (lExprOK_substPair_wire hE4
          (by
            change (true && isWireOnly (callAdaptR (fig8AdaptR ℓ Pt C Dh encPt encT lam))) &&
              ((true : Bool) && (true : Bool)) = true
            exact (Bool.and_eq_true _ _).mpr
              ⟨(Bool.and_eq_true _ _).mpr
                ⟨rfl, (isWireOnly_renameM _ (fig8AdaptR ℓ Pt C Dh encPt encT lam)).trans
                  isWireOnly_fig8AdaptR⟩,
               rfl⟩)
          rfl fun ρ₄ hp => by
            obtain ⟨⟨⟨⟨⟨hPre, hQ⟩, hA1, _⟩, _, _⟩, _, _⟩, hPost, hSrc⟩ := hp
            rcases ρ₄ with _ | ⟨⟨out, rs4⟩, _ | ⟨⟨sr, rs3⟩, _ | ⟨⟨qa, rs2⟩, _ | ⟨⟨ax, rs1⟩, _ | ⟨⟨s0, rs0⟩, _ | ⟨q2, ρ⟩⟩⟩⟩⟩⟩
            change Pre (s0, rs0) at hPre
            change q2 = (fig8SmCodec ℓ Pt).qenc tq at hQ
            change ax = s0.2 at hA1
            change Post ((out.2, (idOf .A, idOf .B)), rs4) at hPost
            change SrcOut out.1 at hSrc
            have hax : ax = (idOf .A, idOf .B) := hA1.trans (hAuxEq s0 rs0 hPre)
            refine ⟨?_, ?_⟩
            · change Post ((out.2, ax), rs4)
              rw [hax]; exact hPost
            · cases ρ
              have hev := callAdaptR_eval (fig8AdaptR ℓ Pt C Dh encPt encT lam)
                out.1 out sr qa ax s0 q2
              change WireOut ((callAdaptR (fig8AdaptR ℓ Pt C Dh encPt encT lam)).eval
                (.cons out.1 (.cons out (.cons sr (.cons qa (.cons ax (.cons s0 (.cons q2 .nil))))))))
              rw [hev, hQ]
              exact hOut out.1 hSrc)
  exact hS.sessOK.conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- Widened (`Fig8ROutBound26`, arm 0 = `48 * ℓ + 2 ^ 26`) specialization of
`substOK_compilePureAuxRed_handle`. -/
theorem substOK_compilePureAuxRed_handle26 {hw0 : 0 < w}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt))
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
    {n q : ℕ} (stage la : Bool) (j qep qR B0 : ℕ)
    (R : FsMultiCkaRed ℓ Pt C Dh encPt encT idOf lam B0)
    (Pre : ((mapTy (fSortCKA ℓ Pt) R.σ).denote × (IdentityKey × IdentityKey)) ×
      (routerStTy ℓ Pt).denote → Prop)
    (Post : ((mapTy (fSortCKA ℓ Pt) R.σ).denote × (IdentityKey × IdentityKey)) ×
      (routerStTy ℓ Pt).denote → Prop)
    (tq : (Fig8G Pt ℓ).Domain) {bCore : ℕ}
    (hAuxEq : ∀ s r, Pre (s, r) → s.2 = (idOf .A, idOf .B))
    (hCore :
      let M := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ (BitVec 256))
      let mapSamp : ∀ (s : (fsaeadMultiAtomicIface ℓ Pt qep qR B0).smp.Samp)
          {Δ : List (Ty (atomicSig ℓ Pt))},
          Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ
            ((fsaeadMultiAtomicIface ℓ Pt qep qR B0).smp.sDom s) →
            Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
              (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) Δ
              ((fsaeadMultiAtomicIface ℓ Pt qep qR B0).smp.sTy s) :=
        fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e
      let qImpl := routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR
      let env3 := liftEnvFst (a := mapTy (fSortCKA ℓ Pt) R.σ) (rStTy := routerStTy ℓ Pt)
        (liftEnvFst (a := fig8SrcQT ℓ Pt) (rStTy := routerStTy ℓ Pt)
          (liftEnvFst (a := .prod IdKey IdKey) (rStTy := routerStTy ℓ Pt)
            (envFst2 (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
              (a := (compilePureAuxRed M (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R).σ)
              (b := (fig8SmCodec ℓ Pt).Q) (r := routerStTy ℓ Pt))))
      SubstOK K decT hw0 (aEnc ℓ Pt) Ans Wd mapSamp qImpl
        env3 (.snd (.var .zero))
        (fun ρ =>
          Pre (((envHd ρ).1, (envHd (envTl (envTl ρ))).1), (envHd ρ).2) ∧
          (envHd (envTl ρ)).1 = (fig8AdaptQ ℓ Pt C Dh encPt encT lam).eval
            (.cons ((fig8SmCodec ℓ Pt).qenc tq) .nil) ∧
          (envHd (envTl (envTl ρ))).1 = (idOf .A, idOf .B))
        (Comp.wkTop3 (compilePureAuxComp M R.handle))
        (fun _ (v : (Ty.prod (.prod (fig8SrcRT ℓ Pt) (mapTy (fSortCKA ℓ Pt) R.σ)) (routerStTy ℓ Pt)).denote) =>
          Post ((v.1.2, (idOf .A, idOf .B)), v.2) ∧
          SrcROutOK (ℓ := ℓ) (Pt := Pt)
            (48 * ℓ + 2 ^ 26) (2 * n + 48 * ℓ + 2 ^ 26) (48 * ℓ + 2 ^ 28 * (q + 2))
            tq v.1.1) bCore) :
    let M := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ (BitVec 256))
    let Ad := ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam
    let mapSamp : ∀ (s : (fsaeadMultiAtomicIface ℓ Pt qep qR B0).smp.Samp)
        {Δ : List (Ty (atomicSig ℓ Pt))},
        Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ
          ((fsaeadMultiAtomicIface ℓ Pt qep qR B0).smp.sDom s) →
          Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
            (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) Δ
            ((fsaeadMultiAtomicIface ℓ Pt qep qR B0).smp.sTy s) :=
      fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e
    let qImpl := routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR
    SessOK w (aEnc ℓ Pt) Ans Wd
      (fun ρ => Pre (envHd ρ) ∧ envHd (envTl ρ) = (fig8SmCodec ℓ Pt).qenc tq)
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (substQueryComp mapSamp qImpl envFst2 (.snd (.var .zero))
          (compilePureAuxRed M Ad R).handle))
      (fun _ v => Post (v.1.2, v.2) ∧ Fig8RMatch tq v.1.1 ∧
        Fig8ROutBound26 (ℓ := ℓ) (Pt := Pt) w n q v.1.1) bCore :=
  substOK_compilePureAuxRed_handle stage la j qep qR B0 R Pre Post
    (SrcROutOK (ℓ := ℓ) (Pt := Pt)
      (48 * ℓ + 2 ^ 26) (2 * n + 48 * ℓ + 2 ^ 26) (48 * ℓ + 2 ^ 28 * (q + 2)) tq)
    (fun r => Fig8RMatch tq r ∧ Fig8ROutBound26 (ℓ := ℓ) (Pt := Pt) w n q r)
    tq hAuxEq
    (fun r₂ hr => fig8AdaptR_post26 (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam) w n q tq r₂ hr)
    hCore

/-- Exact peeling of **`finish`** of `compilePureAuxRed (fsMultiPureAuxBundle …) (ckaToFig8Adapters …) R`
inside `substQueryComp` (**ZERO** extra dynamic work: `0 + 0 + 0 + bCore + 0 = bCore`!). -/
theorem substOK_compilePureAuxRed_finish {hw0 : 0 < w}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt))
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
    (stage la : Bool) (j qep qR B0 : ℕ)
    (R : FsMultiCkaRed ℓ Pt C Dh encPt encT idOf lam B0)
    (Pre : ((mapTy (fSortCKA ℓ Pt) R.σ).denote × (IdentityKey × IdentityKey)) ×
      (routerStTy ℓ Pt).denote → Prop)
    {bCore : ℕ}
    (hAuxEq : ∀ s r, Pre (s, r) → s.2 = (idOf .A, idOf .B))
    (hCore :
      let M := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ (BitVec 256))
      let mapSamp : ∀ (s : (fsaeadMultiAtomicIface ℓ Pt qep qR B0).smp.Samp)
          {Δ : List (Ty (atomicSig ℓ Pt))},
          Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ
            ((fsaeadMultiAtomicIface ℓ Pt qep qR B0).smp.sDom s) →
            Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
              (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) Δ
              ((fsaeadMultiAtomicIface ℓ Pt qep qR B0).smp.sTy s) :=
        fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e
      let qImpl := routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR
      let env3 := liftEnvFst (a := mapTy (fSortCKA ℓ Pt) R.σ) (rStTy := routerStTy ℓ Pt)
        (liftEnvFst (a := .bool) (rStTy := routerStTy ℓ Pt)
          (liftEnvFst (a := .prod IdKey IdKey) (rStTy := routerStTy ℓ Pt)
            (envFst2 (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
              (a := (compilePureAuxRed M (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R).σ)
              (b := .bool) (r := routerStTy ℓ Pt))))
      SubstOK K decT hw0 (aEnc ℓ Pt) Ans Wd mapSamp qImpl
        env3 (.snd (.var .zero))
        (fun ρ =>
          Pre (((envHd ρ).1, (envHd (envTl (envTl ρ))).1), (envHd ρ).2) ∧
          (envHd (envTl (envTl ρ))).1 = (idOf .A, idOf .B))
        (Comp.wkTop3 (compilePureAuxComp M R.finish))
        (fun _ _ => True) bCore) :
    let M := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ (BitVec 256))
    let Ad := ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam
    let mapSamp : ∀ (s : (fsaeadMultiAtomicIface ℓ Pt qep qR B0).smp.Samp)
        {Δ : List (Ty (atomicSig ℓ Pt))},
        Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ
          ((fsaeadMultiAtomicIface ℓ Pt qep qR B0).smp.sDom s) →
          Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
            (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) Δ
            ((fsaeadMultiAtomicIface ℓ Pt qep qR B0).smp.sTy s) :=
      fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e
    let qImpl := routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR
    SessOK w (aEnc ℓ Pt) Ans Wd (fun ρ => Pre (envHd ρ))
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (substQueryComp mapSamp qImpl envFst2 (.snd (.var .zero))
          (compilePureAuxRed M Ad R).finish))
      (fun _ _ => True) bCore := by
  intro M Ad mapSamp qImpl
  have hE0 := isWireOnly_envFst2 (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
    (a := (compilePureAuxRed M Ad R).σ) (b := .bool) (r := routerStTy ℓ Pt)
  have hE1 := isWireOnly_liftEnvFst (a := .prod IdKey IdKey) (rStTy := routerStTy ℓ Pt) hE0
  have hE2 := isWireOnly_liftEnvFst (a := .bool) (rStTy := routerStTy ℓ Pt) hE1
  have hE3 := isWireOnly_liftEnvFst (a := mapTy (fSortCKA ℓ Pt) R.σ) (rStTy := routerStTy ℓ Pt) hE2
  have hE4 := isWireOnly_liftEnvFst (a := .bool) (rStTy := routerStTy ℓ Pt) hE3
  have hS : SubstOK K decT hw0 (aEnc ℓ Pt) Ans Wd mapSamp qImpl
      (envFst2 (a := (compilePureAuxRed M Ad R).σ) (b := .bool) (r := routerStTy ℓ Pt))
      (.snd (.var .zero))
      (fun ρ => Pre (envHd ρ)) (compilePureAuxRed M Ad R).finish
      (fun _ _ => True) (0 + (0 + (0 + (bCore + 0)))) := by
    refine .bind (fun ρ v => v.1 = (envHd ρ).1.2 ∧ v.2 = (envHd ρ).2)
      (.ret (lExprOK_substPair_wire hE0 rfl rfl fun ρ _ => by
        rcases ρ with _ | ⟨⟨_, _⟩, _ | ⟨_, _⟩⟩; exact ⟨rfl, rfl⟩)) ?_
    refine .bind (fun ρ₁ v => v.2 = (envHd ρ₁).2)
      (.ret (lExprOK_substPair_wire hE1 rfl rfl fun ρ₁ _ => by
        rcases ρ₁ with _ | ⟨⟨_, _⟩, _⟩; rfl)) ?_
    refine .bind (fun ρ₂ v => v.1 = (envHd (envTl (envTl ρ₂))).1.1 ∧ v.2 = (envHd ρ₂).2)
      (.ret (lExprOK_substPair_wire hE2 rfl rfl fun ρ₂ _ => by
        rcases ρ₂ with _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _⟩⟩⟩; exact ⟨rfl, rfl⟩)) ?_
    refine .bind (fun _ _ => True) (hCore.conseq (fun ρ₃ hp => ?_) (fun _ _ _ _ => trivial) le_rfl) ?_
    · obtain ⟨⟨⟨hPre, hA1, hR1⟩, hR2⟩, hS1, hR3⟩ := hp
      rcases ρ₃ with _ | ⟨⟨sr, rs3⟩, _ | ⟨⟨bo, rs2⟩, _ | ⟨⟨ax, rs1⟩, _ | ⟨⟨s0, rs0⟩, _ | ⟨b, ρ⟩⟩⟩⟩⟩
      change Pre (s0, rs0) at hPre
      change ax = s0.2 at hA1; change rs1 = rs0 at hR1
      change rs2 = rs1 at hR2
      change sr = s0.1 at hS1; change rs3 = rs2 at hR3
      refine ⟨?_, ?_⟩
      · change Pre ((sr, ax), rs3)
        rw [hS1, hA1, hR3, hR2, hR1]; exact hPre
      · change ax = _
        exact hA1.trans (hAuxEq s0 rs0 hPre)
    · refine .ret (lExprOK_substPair_wire hE4 rfl rfl fun _ _ => trivial)
  exact hS.sessOK.conseq (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)

end CoreAdapterPeeling

/-! ## §4. Source `.ch` arm discharge & `RedFSAuthCoreBundle` -/

section CoreBundle

/-- The `.ch` arm of `redFSAuthMultiBucketProg.handle` always returns
`.inl (.inl (.inl (.inr none)))` and leaves state unchanged, so `SrcROutOK` holds for **every**
`(cap0, cap1, cap2)` on any `.ch` query. -/
theorem srcROutOK_ch_none {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (cap0 cap1 cap2 : ℕ)
    (p : Party) (m0 m1 : CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart ×
      CryptoGames.CBC.Plain ℓ) (r : Option (BitVec 256)) :
    SrcROutOK (ℓ := ℓ) (Pt := Pt) cap0 cap1 cap2
      (.inl (.inl (.inl (.inr (p, m0, m1, r)))))
      (.inl (.inl (.inl (.inr none)))) :=
  fun _ h => by cases h

/-- Core `SubstOK` certificate triple for **`redFSAuthMultiBucketProg`** (at a single clamped
`(qep', stage, la, j, tL, t)`). All outer glue (`clampSessionCostedReductionFamily`,
`compileFsMultiAtomic` guard split, `substQueryRed` re-association, **`ckaToFig8Adapters`
`fig8SplitIn`/`fig8AdaptQ`/`fig8AdaptR` peeling**, `SrcROutOK → Fig8RMatch ∧ Fig8ROutBound26`)
is **already discharged** in `substOK_compilePureAuxRed_{init,handle26,finish}`. -/
structure RedFSAuthCoreCert {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (stage la : Bool) (j qep' : ℕ) (tL : Option ℕ) (t : ℕ)
    (xI xS xF : ℕ) : Prop where
  spec :
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let Ans := fsCertAns (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w n q
    let hfin : GsuppFiniteAll
        (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
          (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))
        (fsCertAns (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w n q) :=
      fsCertAns_gsuppFiniteAll (ℓ := ℓ) (n := n) (q := q) hw0 hLawfulPt C K Dh encPt encT decT lam
    let qc := fsQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 n q
    let Wd := (sessDynKit hWin.1 hWin.2 RAMMacros.none
      (A := fsCertAns (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w n q) hfin qc).W
    let B0 := (q + 1) * (maxForwardJumps + 1)
    let sIdx := (q + 1) * (t - healEpoch tL) + j
    let qR := min (2 * q) (q + 2)
    let idOf := idsOf idA idB
    let M := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256))
    let R := redFSAuthMultiBucketProg (q + 1) B0 1 qep' maxForwardJumps (decide (j = 0)) la tL
      (decide (Party.senderOf t == .A))
    let mapSamp : ∀ (s : (fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.Samp)
        {Δ : List (Ty (atomicSig ℓ Pt))},
        Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ
          ((fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.sDom s) →
          Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
            (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) Δ
            ((fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.sTy s) :=
      fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e
    let qImpl := routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR
    ∃ (Reach : ℕ → ((mapTy (fSortCKA ℓ Pt) R.σ).denote × (IdentityKey × IdentityKey)) ×
          (routerStTy ℓ Pt).denote → Prop)
      (rInitPred : (routerStTy ℓ Pt).denote → Prop)
      (bSplit bInit : ℕ),
      (bSplit + bInit ≤ xI) ∧
      (∀ ρ : Env [.unit], exprWork (fun o x => Wd.f (.inl (.inl o)) x)
        (fig8SplitIn ℓ Pt C Dh encPt encT idOf lam) ρ ≤ bSplit) ∧
      (rInitPred (fun _ => (false, none), fun _ => (false, none))) ∧
      (∀ k s r, k ≤ q → Reach k (s, r) →
        ValFitsW w (aEnc ℓ Pt)
          (.prod (.prod (mapTy (fSortCKA ℓ Pt) R.σ) (.prod IdKey IdKey)) (routerStTy ℓ Pt))
          (s, r) ∧
        s.2 = (idOf .A, idOf .B)) ∧
      (SubstOK K decT hw0 (aEnc ℓ Pt) Ans Wd mapSamp qImpl
        (liftEnvFst (a := .unit) (rStTy := routerStTy ℓ Pt)
          (liftEnvFst (a := .prod IdKey IdKey) (rStTy := routerStTy ℓ Pt)
            (liftEnvFst (a := .prod .unit (.prod IdKey IdKey)) (rStTy := routerStTy ℓ Pt)
              (envId1 (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (a := .unit)))))
        (.snd (.var .zero))
        (fun ρ => (envHd (envTl ρ)).1 = (idOf .A, idOf .B) ∧ rInitPred (envHd ρ).2)
        (Comp.wkTop2 (compilePureAuxComp M R.init))
        (fun _ (v : (Ty.prod (.prod .unit (mapTy (fSortCKA ℓ Pt) R.σ)) (routerStTy ℓ Pt)).denote) =>
          Reach q ((v.1.2, (idOf .A, idOf .B)), v.2)) bInit) ∧
      (∀ k < q, ∀ tq, fig8QinOf Pt ℓ w n tq →
        SubstOK K decT hw0 (aEnc ℓ Pt) Ans Wd mapSamp qImpl
          (liftEnvFst (a := mapTy (fSortCKA ℓ Pt) R.σ) (rStTy := routerStTy ℓ Pt)
            (liftEnvFst (a := fig8SrcQT ℓ Pt) (rStTy := routerStTy ℓ Pt)
              (liftEnvFst (a := .prod IdKey IdKey) (rStTy := routerStTy ℓ Pt)
                (envFst2 (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
                  (a := (compilePureAuxRed M (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R).σ)
                  (b := (fig8SmCodec ℓ Pt).Q) (r := routerStTy ℓ Pt)))))
          (.snd (.var .zero))
          (fun ρ =>
            Reach (k + 1) (((envHd ρ).1, (envHd (envTl (envTl ρ))).1), (envHd ρ).2) ∧
            (envHd (envTl ρ)).1 = (fig8AdaptQ ℓ Pt C Dh encPt encT lam).eval
              (.cons ((fig8SmCodec ℓ Pt).qenc tq) .nil) ∧
            (envHd (envTl (envTl ρ))).1 = (idOf .A, idOf .B))
          (Comp.wkTop3 (compilePureAuxComp M R.handle))
          (fun _ (v : (Ty.prod (.prod (fig8SrcRT ℓ Pt) (mapTy (fSortCKA ℓ Pt) R.σ))
              (routerStTy ℓ Pt)).denote) =>
            Reach k ((v.1.2, (idOf .A, idOf .B)), v.2) ∧
            SrcROutOK (ℓ := ℓ) (Pt := Pt)
              (48 * ℓ + 2 ^ 26) (2 * n + 48 * ℓ + 2 ^ 26) (48 * ℓ + 2 ^ 28 * (q + 2))
              tq v.1.1) xS) ∧
      (∀ k ≤ q,
        SubstOK K decT hw0 (aEnc ℓ Pt) Ans Wd mapSamp qImpl
          (liftEnvFst (a := mapTy (fSortCKA ℓ Pt) R.σ) (rStTy := routerStTy ℓ Pt)
            (liftEnvFst (a := .bool) (rStTy := routerStTy ℓ Pt)
              (liftEnvFst (a := .prod IdKey IdKey) (rStTy := routerStTy ℓ Pt)
                (envFst2 (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
                  (a := (compilePureAuxRed M (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R).σ)
                  (b := .bool) (r := routerStTy ℓ Pt)))))
          (.snd (.var .zero))
          (fun ρ =>
            Reach k (((envHd ρ).1, (envHd (envTl (envTl ρ))).1), (envHd ρ).2) ∧
            (envHd (envTl (envTl ρ))).1 = (idOf .A, idOf .B))
          (Comp.wkTop3 (compilePureAuxComp M R.finish))
          (fun _ _ => True) xF)

/-- Assembles **`Fig8SimPkg26`** for `(v1SessionRedsHaltedClamped … qep q).fig8.redFSAuth` at
**arbitrary `qep`** directly from `RedFSAuthCoreCert` on the clamped epochs `qep' ≤ q + 5`!
All outer budgets `(xI, xS, xF)` remain **completely parametric**. -/
noncomputable def redFSAuth_pkg26_of_core {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hLawfulPt : LawfulBitCodec Pt)
    {C : Crypto} {K : MlKem} {idA idB : IdentityKey} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (qep : ℕ) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {xI xS xF : ℕ} (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ)
    (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 1 + 1))
    (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 1 + 2))
    (hCore : ∀ qep' : ℕ, qep' ≤ q + 5 →
      tL ∈ admissibleLastLeakGuesses (2 + 1) (qep' + 1) →
      t ∈ Finset.Ico (healEpoch tL) (qep' + 2) →
      RedFSAuthCoreCert (ℓ := ℓ) (w := w) (n := n) (q := q) (Pt := Pt)
        hWin hLawfulPt C K idA idB Dh encPt encT decT lam stage la j qep' tL t xI xS xF) :
    Fig8SimPkg26 C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w
      (pos_of_ramWordWindow hWin) n q (fsCertAns C K Dh encPt encT decT lam w n q)
      (fsQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)
      (fig8QinOf Pt ℓ w n) q xI xS xF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redFSAuth
        stage la j tL t) := by
  refine fig8SimPkg26_clamped_redFSAuth_std hWin hℓ hLawfulPt qep hW stage la j tL t htL ht ?_
  intro qep' hqep' htL' ht'
  dsimp only
  intro _
  obtain ⟨Reach, rInitPred, bSplit, bInit, hBLe, hbSplit, hInitR, hValAux, hInit, hHandle, hFin⟩ :=
    (hCore qep' hqep' htL' ht').spec
  refine ⟨Reach, kitSessTriple_substQueryRed (hw64 := hWin.1) (hw192 := hWin.2)
    (I₁ := fsaeadMultiAtomicIface ℓ Pt qep' (min (2 * q) (q + 2))
      ((q + 1) * (maxForwardJumps + 1)))
    (I := fsaeadHeaderIface ℓ Pt)
    (initRouterStExpr ℓ Pt C Dh encPt encT lam)
    (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
    (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idsOf idA idB) (lam := lam) stage la
      ((q + 1) * (t - healEpoch tL) + j) (min (2 * q) (q + 2)))
    _ Reach (fig8QinOf Pt ℓ w n)
    (fun tq r => Fig8RMatch tq r ∧ Fig8ROutBound26 (ℓ := ℓ) (Pt := Pt) w n q r)
    q xI xS xF
    (fun k sr hk hR => (hValAux k sr.1 sr.2 hk hR).1)
    ((substOK_compilePureAuxRed_init (hw64 := hWin.1) (hw192 := hWin.2) stage la
      ((q + 1) * (t - healEpoch tL) + j) qep' (min (2 * q) (q + 2))
      ((q + 1) * (maxForwardJumps + 1)) _ hbSplit hInitR hInit).conseq
      (fun _ h => h) (fun _ _ _ h => h) hBLe)
    (fun k hk tq htq =>
      substOK_compilePureAuxRed_handle26 (hw0 := pos_of_ramWordWindow hWin) stage la
        ((q + 1) * (t - healEpoch tL) + j) qep' (min (2 * q) (q + 2))
        ((q + 1) * (maxForwardJumps + 1)) _ (Reach (k + 1)) (Reach k) tq
        (fun s r hR => (hValAux (k + 1) s r (by omega) hR).2) (hHandle k hk tq htq))
    (fun k hk =>
      substOK_compilePureAuxRed_finish (hw0 := pos_of_ramWordWindow hWin) stage la
        ((q + 1) * (t - healEpoch tL) + j) qep' (min (2 * q) (q + 2))
        ((q + 1) * (maxForwardJumps + 1)) _ (Reach k)
        (fun s r hR => (hValAux k s r hk hR).2) (hFin k hk))⟩

end CoreBundle

end Computational.Proofs.WordRAM.Session.RedFSAuthPkg
