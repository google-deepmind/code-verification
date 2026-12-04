/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.RedFSAuthPosts  -- proof-setup: allow-public-import Fig8ROutBound26 and SrcROutOK appear in exported signatures
public import Computational.Proofs.WordRAM.Session.RouterSessOK  -- proof-setup: allow-public-import SubstOK and kitSessTriple_substQueryRed appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8SimAssembler  -- proof-setup: allow-public-import fig8QinOf appears in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkg  -- proof-setup: allow-public-import fsCertAns appears in exported signatures
public import Computational.Proofs.WordRAM.Session.SessLiftSOK  -- proof-setup: allow-public-import SessAdvUnliftSimHoles and fs_gsuppFiniteAll_at appear in exported signatures
public import Computational.Proofs.LibsignalCli.HeadlineSession  -- proof-setup: allow-public-import v1SessionRedsHaltedClamped appears in exported signatures
public import Computational.Proofs.SessionCostedFig8.Bundles  -- proof-setup: allow-public-import fig8RedsInst appears in exported signatures
import Computational.Proofs.WordRAM.Session.Fig8AstOps
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Session.LinkInst

/-!
# `#47 redFSAuth` Adapters: `KitSessTriple`, Guard Split, Clamp Peeler & `ckaToFig8Adapters` (`Session/RedFSAuthAdapters`, C7B-FS)

**Not trusted.** Glue layer converting KIT's `RouterSessOK` / `SubstOK` / `KitSessTriple` exports
into a `Fig8SimPkg` (and `Fig8SimPkg26` aligned with `origin/swarat/ch-c7b`'s `6fe4eaab19`
arm-0 widening `48 * ℓ + 2 ^ 26`) matching `Fig8SimResidualInst.fig8SimInst_redFSAuth`:

* **§1 `KitSessTriple → Fig8SimPkg` & `Fig8SimPkg26`**: exact `Fig8G` mirrors of
  `KitDFSimBridge.DFSimPkg.of_kitTriple{,Ex}`, closed `fsCertAns` `GsuppFiniteAll`, closed
  `fig8QinOf` `ValFitsW`, plus a `NatCodecHolesRB` / `SessAdvUnliftSimHoles` bridge for
  `Fig8SimPkg26` (using `Fig8ROutBound26.tSerBound_le` + `fig8SmRSerCode_serNatOKP_split`).
* **§2 `compileFsMultiAtomic` guard split (with `t`-dependent `OutP`)**: generalizes
  `RouterSessOK.kitSessTriple_compileFsMultiAtomic` from uniform `OutP₀` to tag-dependent
  `OutP : (Fig8G Pt ℓ).Domain → _ → Prop` (`Fig8RMatch t r ∧ Fig8ROutBound{,26} w n q r`), plus
  the arithmetic lemma `compileFsMultiAtomic_guard_holds` showing the router guard holds on every
  valid `(tL, t, j)` triple at `B0 = (q + 1) * (maxForwardJumps + 1)`.
* **§3 Total clamp peeler (`clampSessionCostedReductionFamily` / `clampFig8CostedReds`)**: reduces
  `(v1SessionRedsHaltedClamped … qep q).fig8.redFSAuth stage la j tL t` for **arbitrary** `qep`
  (including `qep = 2 ^ 100`) to `fig8RedsInst` at `qep' ≤ q + 4`, discharging every clamped
  `dummyFig8SmRed` branch via `dummyFig8SmRed_fig8SimPkg{,26}` at dynamic budget `0`.
* **§4 `ckaToFig8Adapters` peeling inside `substQueryComp`**: `SubstOK` reductions peeling
  `fig8SplitIn`, `fig8AdaptQ`, `fig8AdaptR`, `adaptAIn`, `adaptAOut`, and `adaptOut` off
  `compilePureAuxRed (fsMultiPureAuxBundle …) (ckaToFig8Adapters …) R` using pure `LiftQFree`
  (`rfl`) `LExprOK` certificates, reducing `compileFsMultiAtomic` directly to the three core
  `compilePureAuxComp M R.{init,handle,finish}` bodies.
* **§5 Regime A (`w = 64, n = 2 ^ 20`) & Regime B (`w = 192, n = 2 ^ 130`) satisfiability witnesses**.

All `xI`, `xS`, `xF`, `capPrim`, and `Ans`/`qc` parameters remain **parametric**.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.SM (admissibleLastLeakGuesses)
open CryptoGames.SM.Construction (healEpoch)
open CryptoVerification.E2E (Bytes idsOf v1SessionRedsHaltedClamped v1SessionRedsHaltedClamped_eq
  v1SessionRedsHaltedRaw v1SessionRedsHaltedRaw_eq)
open CryptoVerification.E2E.RAM (Fig8G FsG advWire gameOf sessionRAMTimeMax)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec OracleRangeCodec RAMMacros RAMWidthOK
  RAMWordWindow)
open ReductionDsl (Comp CostedReduction Env Expr GameCodec Iface Ops Sig Ty Var atomicFig8Ops
  atomicSessionOps atomicSig fig8SmCodec fsaeadHeaderIface)

namespace Computational.Proofs.WordRAM.Session.RedFSAuthAdapters

open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bool_length encode_unit_length
  lawfulBitCodec_bool)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.MacroLift (dummyRed guardRed mapCtx mapTy)
open Computational.Proofs.ReductionDsl.OpQuery (WireBij)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle callAdaptR
  compilePureAuxComp compilePureAuxRed)
open Computational.Proofs.SessionCostedFig8.Bundles (fig8RedsInst)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (ckaToFig8Adapters fig8AdaptQ
  fig8AdaptR fig8SplitIn fig8SrcQT fig8SrcRT)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (compileFsMultiAtomic envFst2
  envId1 exprWk1 fsMultiPureAuxBundle fsaeadMultiAtomicIface initRouterStExpr liftEnv1 liftEnvFst
  routerQueryMacro substExpr substQueryComp substQueryRed)
open Computational.Proofs.SessionCostedHalt (clampFig8CostedReds clampSessionCostedReductionFamily
  clampSessionCostedReductions dummyFig8CostedReds dummyFig8SmRed)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (RedOps)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB compReq)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compMFTbl)
open Computational.Proofs.WordRAM.Compile.CompileRed (compilePhase)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries RedGenOK1)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp
  wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.Phase (Hmax InvN LayoutOK)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length_le)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (clamped_fig8_redFSAuth_redOps
  fig8RedsInst_redFSAuth_redOps redOps_compileFsMultiAtomic sessDynKit sitesOK_of_compOps)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fsCapNat)
open Computational.Proofs.WordRAM.Session.Fig8Compile (SessRedParams fig8ToSessOps
  liftSessBaseRed reSampEC sessBaseIface sessReSampFn sessReSampWireBij withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (fig8ToSessOps_redOps fig8UnliftedOpB
  reSamp_liftSessBaseRed_redOps sessBaseExtCodeC sessPureExtCode sessWireAnsA)
open Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped (SessAdvUnliftSimHoles)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (Fig8SimPkg.of_sessOK LExprOK LiftQFree
  dummyFig8SmRed_fig8SimPkg dummyRed_inlNone_fig8SimPkg)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envHd_cons envTl envTl_cons)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (Fig8RMatch fig8RMatch_inl_none
  fig8SmCodecCode fig8SmRSerCode fig8SmRSerLen fig8SmRTSer fig8SmR_decR_eq_rdec
  fig8SmSer_bool_serNatOKP fig8SmSer_unit_serNatOKP nativeWire_decodeOut_eq
  phaseDesCode_bool_desOK phaseDesCode_unit_desOK)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (fig8PrimCap fig8_hQMaxFit fsQC)
open Computational.Proofs.WordRAM.Session.Fig8SimAssembler (fig8QinOf fig8QinOf_hQin)
open Computational.Proofs.WordRAM.Session.Fig8SimBridge (Fig8ROutBound Fig8SimPkg
  fig8_valFitsW_qenc_of_natFieldsFit_and_fits fig8StepTD fig8StepTS)
open Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkg (fsCertAns)
open Computational.Proofs.WordRAM.Session.Fig8TightCodecs (fig8SmCodecCode_step_desOK_tight
  fig8SmRSerCode_serNatOKP_split)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fsAnsCap sessQueryMaxF8)
open Computational.Proofs.WordRAM.Session.NatFieldsFit (natFieldsFit)
open Computational.Proofs.WordRAM.Session.RedFSAuthPosts (Fig8ROutBound26 SrcROutOK
 fig8AdaptR_post26 fig8ROutBound26_inl_none fig8ROutBound_to_26)
open Computational.Proofs.WordRAM.Session.RouterSessOK (SubstOK 
 kitSessTriple_substQueryRed)
open Computational.Proofs.WordRAM.Session.SessKitSOK (KitSessTriple kitDummyHandle_fig8Sm)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (fs_gsuppFiniteAll_at
  sessAdvSimHoles_of_redHolesRB)
open Computational.Proofs.WordRAM.Session.SpkExtCode (NatCodecHolesRB blockAt_finN_des
  blockAt_finN_ser blockAt_initN_des blockAt_initN_ser blockAt_stepN_des blockAt_stepN_ser
  nativeRC sessInlineExtCode_extOKOn_false)

/-! ## §1. `KitSessTriple → Fig8SimPkg`, `Fig8SimPkg26`, & shared helpers -/

section SimPkgHelpers

/-- Every `t` satisfying `fig8QinOf Pt ℓ w n` gives `ValFitsW w` on `(fig8SmCodec ℓ Pt).qenc t`,
discharged from `Fits w (sessQueryMaxF8 ℓ n)`. -/
theorem fig8QinVal_of_fits {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w n : ℕ}
    (hQMaxFit : Fits w (sessQueryMaxF8 ℓ n)) :
    ∀ t, fig8QinOf Pt ℓ w n t →
      ValFitsW w (aEnc ℓ Pt) (fig8SmCodec ℓ Pt).Q ((fig8SmCodec ℓ Pt).qenc t) := by
  intro t ht
  obtain ⟨hnf, hlen⟩ := fig8QinOf_hQin t ht
  exact fig8_valFitsW_qenc_of_natFieldsFit_and_fits t hnf (lt_of_le_of_lt hlen hQMaxFit)

/-- Same `fig8QinVal` discharged directly from `Fig8Slice` parameters (`RAMWordWindow w`,
`ℓ < 10 ^ 6`, `RAMWidthOK`). -/
theorem fig8QinVal_of_slice {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w n qep q : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    ∀ t, fig8QinOf Pt ℓ w n t →
      ValFitsW w (aEnc ℓ Pt) (fig8SmCodec ℓ Pt).Q ((fig8SmCodec ℓ Pt).qenc t) :=
  fig8QinVal_of_fits (fig8_hQMaxFit hWin hℓ hW)

/-- Closed `GsuppFiniteAll` on `FsG Pt ℓ` for `fsCertAns`. -/
theorem fsCertAns_gsuppFiniteAll {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w) (hLawfulPt : LawfulBitCodec Pt)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    GsuppFiniteAll
      (reSampI
        (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))
      (fsCertAns C K Dh encPt encT decT lam w n q) :=
  Computational.Proofs.WordRAM.Session.SessOpAnsCap.fs_gsuppFiniteAll_opCap hLawfulPt
    (Computational.Proofs.WordRAM.Session.SessOpAnsCap.sessOpAnsCap_le_primCap ℓ)
    (fsAnsCap ℓ q n) _

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {n q : ℕ}

/-- Complete simulation package matching `Fig8SimBridge.Fig8SimPkg` **with widened arm 0
`Fig8ROutBound26`** (`48 * ℓ + 2 ^ 26`, aligned with `origin/swarat/ch-c7b` @ `6fe4eaab19`).
Once `6fe4eaab19` is merged, `Fig8ROutBound26` and `Fig8SimBridge.Fig8ROutBound` are
definitionally identical; even BEFORE the merge, `fig8SimPkg26_to_sessAdvSimHoles` closes the
entire RAM bridge `SessAdvUnliftSimHoles` without editing `Fig8SimBridge.lean`. -/
structure Fig8SimPkg26 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (w : ℕ) (hw0 : 0 < w) (n q : ℕ)
    (Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)))
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (Q_in : (Fig8G Pt ℓ).Domain → Prop)
    (qFuel xI xS xF : ℕ)
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) .unit .unit .bool .bool) where
  Reach : ℕ → R₀.σ.denote → Prop
  qinVal : ∀ t, Q_in t →
    ValFitsW w (aEnc ℓ Pt) (fig8SmCodec ℓ Pt).Q ((fig8SmCodec ℓ Pt).qenc t)
  reachVal : ∀ k s, k ≤ qFuel → Reach k s → ValFitsW w (aEnc ℓ Pt) R₀.σ s
  reachInit :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT R₀))
    ∀ v ∈ gsupp _ Ans (wireEval R_re.init (.cons () .nil)), Reach qFuel v.2
  reachStep :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT R₀))
    ∀ k s, k < qFuel → Reach (k + 1) s → ∀ t, Q_in t →
      ∀ v ∈ gsupp _ Ans
        (wireEval R_re.handle (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))),
        Reach k v.2
  fitsInit :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT R₀))
    compFitsW w (aEnc ℓ Pt) Ans R_re.init (.cons () .nil)
  fitsStep :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT R₀))
    ∀ k t s, k < qFuel → Q_in t → Reach (k + 1) s →
      ValFitsW w (aEnc ℓ Pt) R₀.σ s →
      ValFitsW w (aEnc ℓ Pt) (fig8SmCodec ℓ Pt).Q ((fig8SmCodec ℓ Pt).qenc t) →
      compFitsW w (aEnc ℓ Pt) Ans R_re.handle
        (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))
  fitsFin :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT R₀))
    ∀ k s (b : Bool), k ≤ qFuel → Reach k s → ValFitsW w (aEnc ℓ Pt) R₀.σ s →
      compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil))
  xInit :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT R₀))
    ∃ X, CompXB Ans E_sess EC_re R_re.init X ∧ X (.cons () .nil) ≤ xI
  xStep :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT R₀))
    ∃ X, CompXB Ans E_sess EC_re R_re.handle X ∧
      ∀ k t s, k < qFuel → Q_in t → Reach (k + 1) s →
        ValFitsW w (aEnc ℓ Pt) R₀.σ s →
        ValFitsW w (aEnc ℓ Pt) (fig8SmCodec ℓ Pt).Q ((fig8SmCodec ℓ Pt).qenc t) →
        X (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil)) ≤ xS
  xFin :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT R₀))
    ∃ X, CompXB Ans E_sess EC_re R_re.finish X ∧
      ∀ k s (b : Bool), k ≤ qFuel → Reach k s → ValFitsW w (aEnc ℓ Pt) R₀.σ s →
        X (.cons s (.cons b .nil)) ≤ xF
  outMatch :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT R₀))
    ∀ k t s, k < qFuel → Q_in t → Reach (k + 1) s →
      ValFitsW w (aEnc ℓ Pt) R₀.σ s →
      ValFitsW w (aEnc ℓ Pt) (fig8SmCodec ℓ Pt).Q ((fig8SmCodec ℓ Pt).qenc t) →
      ∀ v ∈ gsupp _ Ans
        (wireEval R_re.handle (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))),
        Fig8RMatch t v.1 ∧ Fig8ROutBound26 (ℓ := ℓ) (Pt := Pt) w n q v.1

/-- Tight `Fig8SimPkg` embeds into `Fig8SimPkg26`. -/
def Fig8SimPkg26.of_tight {hw0 : 0 < w}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    {Q_in : (Fig8G Pt ℓ).Domain → Prop} {qFuel xI xS xF : ℕ}
    {R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) .unit .unit .bool .bool}
    (pkg : Fig8SimPkg C K Dh encPt encT decT lam I w hw0 n q Ans qc Q_in qFuel xI xS xF R₀) :
    Fig8SimPkg26 C K Dh encPt encT decT lam I w hw0 n q Ans qc Q_in qFuel xI xS xF R₀ where
  Reach := pkg.Reach
  qinVal := pkg.qinVal
  reachVal := pkg.reachVal
  reachInit := pkg.reachInit
  reachStep := pkg.reachStep
  fitsInit := pkg.fitsInit
  fitsStep := pkg.fitsStep
  fitsFin := pkg.fitsFin
  xInit := pkg.xInit
  xStep := pkg.xStep
  xFin := pkg.xFin
  outMatch k t s hk ht hR hs hq v hv :=
    let ⟨hm, hb⟩ := pkg.outMatch k t s hk ht hR hs hq v hv
    ⟨hm, fig8ROutBound_to_26 hb⟩

/-- `Fig8SimPkg26` converts directly to `Fig8SimBridge.Fig8SimPkg` (arm 0 is `48 * ℓ + 2 ^ 26`
in both). -/
def Fig8SimPkg26.toPkg {hw0 : 0 < w}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    {Q_in : (Fig8G Pt ℓ).Domain → Prop} {qFuel xI xS xF : ℕ}
    {R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) .unit .unit .bool .bool}
    (pkg : Fig8SimPkg26 C K Dh encPt encT decT lam I w hw0 n q Ans qc Q_in qFuel xI xS xF R₀) :
    Fig8SimPkg C K Dh encPt encT decT lam I w hw0 n q Ans qc Q_in qFuel xI xS xF R₀ where
  Reach := pkg.Reach
  qinVal := pkg.qinVal
  reachVal := pkg.reachVal
  reachInit := pkg.reachInit
  reachStep := pkg.reachStep
  fitsInit := pkg.fitsInit
  fitsStep := pkg.fitsStep
  fitsFin := pkg.fitsFin
  xInit := pkg.xInit
  xStep := pkg.xStep
  xFin := pkg.xFin
  outMatch k t s hk ht hR hs hq v hv :=
    let ⟨hm, hb⟩ := pkg.outMatch k t s hk ht hR hs hq v hv
    ⟨hm, (Computational.Proofs.WordRAM.Session.RedFSAuthPosts.fig8ROutBound_iff_at w n q v.1).mpr hb⟩

/-- Monotonicity of `Fig8SimPkg26` in `(xI, xS, xF)`. -/
def Fig8SimPkg26.mono_bounds {hw0 : 0 < w}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    {Q_in : (Fig8G Pt ℓ).Domain → Prop} {qFuel xI xS xF xI' xS' xF' : ℕ}
    {R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) .unit .unit .bool .bool}
    (pkg : Fig8SimPkg26 C K Dh encPt encT decT lam I w hw0 n q Ans qc Q_in qFuel xI xS xF R₀)
    (hxI : xI ≤ xI') (hxS : xS ≤ xS') (hxF : xF ≤ xF') :
    Fig8SimPkg26 C K Dh encPt encT decT lam I w hw0 n q Ans qc Q_in qFuel xI' xS' xF' R₀ where
  Reach := pkg.Reach
  qinVal := pkg.qinVal
  reachVal := pkg.reachVal
  reachInit := pkg.reachInit
  reachStep := pkg.reachStep
  fitsInit := pkg.fitsInit
  fitsStep := pkg.fitsStep
  fitsFin := pkg.fitsFin
  xInit := let ⟨X, hX, hb⟩ := pkg.xInit; ⟨X, hX, hb.trans hxI⟩
  xStep := let ⟨X, hX, hb⟩ := pkg.xStep
    ⟨X, hX, fun k t s hk ht hR hs hq => (hb k t s hk ht hR hs hq).trans hxS⟩
  xFin := let ⟨X, hX, hb⟩ := pkg.xFin
    ⟨X, hX, fun k s b hk hR hs => (hb k s b hk hR hs).trans hxF⟩
  outMatch := pkg.outMatch

/-- `if c then Rt else Re` combinator for `Fig8SimPkg26`. -/
def Fig8SimPkg26.ite (c : Prop) [Decidable c] {hw0 : 0 < w}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    {Q_in : (Fig8G Pt ℓ).Domain → Prop} {qFuel xI xS xF : ℕ}
    {Rt Re : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) .unit .unit .bool .bool}
    (ht : c → Fig8SimPkg26 C K Dh encPt encT decT lam I w hw0 n q Ans qc Q_in qFuel xI xS xF Rt)
    (he : ¬c → Fig8SimPkg26 C K Dh encPt encT decT lam I w hw0 n q Ans qc Q_in qFuel xI xS xF Re) :
    Fig8SimPkg26 C K Dh encPt encT decT lam I w hw0 n q Ans qc Q_in qFuel xI xS xF
      (if c then Rt else Re) := by
  split_ifs with hc
  · exact ht hc
  · exact he hc

/-- `SessOK → Fig8SimPkg26` master constructor. -/
noncomputable def Fig8SimPkg26.of_sessOK (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)))}
    (hfin : GsuppFiniteAll (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))) Ans)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    {Q_in : (Fig8G Pt ℓ).Domain → Prop} {qFuel xI xS xF : ℕ}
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
          Fig8ROutBound26 (ℓ := ℓ) (Pt := Pt) w n q v.1) xS)
    (hFin : ∀ k ≤ qFuel,
      SessOK w (aEnc ℓ Pt) Ans (sessDynKit hw64 hw192 RAMMacros.none hfin qc).W
        (fun ρ => Reach k (envHd ρ))
        (liftReC C K Dh encPt encT decT lam I (by omega) R₀.finish)
        (fun _ _ => True) xF) :
    Fig8SimPkg26 C K Dh encPt encT decT lam I w (by omega) n q Ans qc Q_in qFuel xI xS xF R₀ :=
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

/-- **`KitSessTriple` → `Fig8SimPkg26`** (at widened arm-0 `48 * ℓ + 2 ^ 26`). -/
noncomputable def fig8SimPkg26_of_kitTriple (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)))}
    (hfin : GsuppFiniteAll (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))) Ans)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    {Q_in : (Fig8G Pt ℓ).Domain → Prop} {qFuel xI xS xF : ℕ}
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) .unit .unit .bool .bool)
    (hOps₀ : RedOps (fun o => fig8UnliftedOpB o = true) R₀)
    (hQinVal : ∀ t, Q_in t →
      ValFitsW w (aEnc ℓ Pt) (fig8SmCodec ℓ Pt).Q ((fig8SmCodec ℓ Pt).qenc t))
    (Reach : ℕ → R₀.σ.denote → Prop)
    (T : KitSessTriple hw64 hw192 hfin qc R₀ Reach Q_in
      (fun t r => Fig8RMatch t r ∧ Fig8ROutBound26 (ℓ := ℓ) (Pt := Pt) w n q r)
      qFuel xI xS xF) :
    Fig8SimPkg26 C K Dh encPt encT decT lam I w (by omega) n q Ans qc Q_in qFuel xI xS xF R₀ :=
  Fig8SimPkg26.of_sessOK hw64 hw192 hfin qc R₀ hOps₀ Reach hQinVal T.reachVal T.init
    (fun k hk t ht => (T.handle k hk t ht).conseq (fun _ h => h)
      (fun _ _ _ h => ⟨h.1, h.2.1, h.2.2⟩) le_rfl)
    T.fin

/-- **`∃ Reach, KitSessTriple` → `Fig8SimPkg26`**. -/
noncomputable def fig8SimPkg26_of_kitTripleEx (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)))}
    (hfin : GsuppFiniteAll (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))) Ans)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    {Q_in : (Fig8G Pt ℓ).Domain → Prop} {qFuel xI xS xF : ℕ}
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) .unit .unit .bool .bool)
    (hOps₀ : RedOps (fun o => fig8UnliftedOpB o = true) R₀)
    (hQinVal : ∀ t, Q_in t →
      ValFitsW w (aEnc ℓ Pt) (fig8SmCodec ℓ Pt).Q ((fig8SmCodec ℓ Pt).qenc t))
    (hT : ∃ Reach, KitSessTriple hw64 hw192 hfin qc R₀ Reach Q_in
      (fun t r => Fig8RMatch t r ∧ Fig8ROutBound26 (ℓ := ℓ) (Pt := Pt) w n q r)
      qFuel xI xS xF) :
    Fig8SimPkg26 C K Dh encPt encT decT lam I w (by omega) n q Ans qc Q_in qFuel xI xS xF R₀ :=
  fig8SimPkg26_of_kitTriple hw64 hw192 hfin qc R₀ hOps₀ hQinVal hT.choose hT.choose_spec

/-- Closed `Fig8SimPkg26` for `dummyFig8SmRed` (`xI = xS = xF = 0`). -/
noncomputable def dummyFig8SmRed_fig8SimPkg26 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)))}
    (hfin : GsuppFiniteAll (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))) Ans)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (Q_in : (Fig8G Pt ℓ).Domain → Prop)
    (hQinVal : ∀ t, Q_in t →
      ValFitsW w (aEnc ℓ Pt) (fig8SmCodec ℓ Pt).Q ((fig8SmCodec ℓ Pt).qenc t))
    (qFuel : ℕ) :
    Fig8SimPkg26 C K Dh encPt encT decT lam I w (by omega) n q Ans qc Q_in qFuel 0 0 0
      (dummyFig8SmRed ℓ C Dh encPt encT lam (withAtomicSmp I)) :=
  Fig8SimPkg26.of_tight
    (dummyFig8SmRed_fig8SimPkg hw64 hw192 C K Dh encPt encT decT lam I n q hfin qc Q_in hQinVal
      qFuel)

end SimPkgHelpers

/-! ## §2. `t`-dependent `compileFsMultiAtomic` guard split -/

section CompileFsMultiGuard

/-- Under the standard `#47` guards (`ℓ < 10 ^ 6`, `t ∈ Ico (healEpoch tL) (qep' + 2)`,
`j < q + 1`), the internal `compileFsMultiAtomic` router guard holds unconditionally for
`sIdx = (q + 1) * (t - healEpoch tL) + j`, `qR = min (2 * q) (q + 2)`, and
`B0 = (q + 1) * (maxForwardJumps + 1)`. -/
theorem compileFsMultiAtomic_guard_holds {ℓ q qep' j t : ℕ} {tL : Option ℕ}
    (hℓ : ℓ < 10 ^ 6) (ht : t ∈ Finset.Ico (healEpoch tL) (qep' + 2)) (hj : j < q + 1) :
    let B0 := (q + 1) * (maxForwardJumps + 1)
    ℓ < 10 ^ 6 ∧
      (q + 1) * (t - healEpoch tL) + j ≤ (qep' + 2) * B0 + B0 * B0 ∧
      min (2 * q) (q + 2) ≤ B0 := by
  intro B0
  have htLt : t < qep' + 2 := (Finset.mem_Ico.mp ht).2
  have hmJ : maxForwardJumps = 25000 := rfl
  have hqB : q + 1 ≤ B0 := by dsimp only [B0]; rw [hmJ]; omega
  have h1 : (q + 1) * (t - healEpoch tL) + j ≤ (q + 1) * (qep' + 2) := by
    have hsub : t - healEpoch tL ≤ qep' + 1 := by omega
    have hm := Nat.mul_le_mul_left (q + 1) hsub
    have hmul : (q + 1) * (qep' + 2) = (q + 1) * (qep' + 1) + (q + 1) := by ring
    omega
  have h2 : (q + 1) * (qep' + 2) ≤ (qep' + 2) * B0 := by
    rw [Nat.mul_comm (q + 1) (qep' + 2)]
    exact Nat.mul_le_mul_left (qep' + 2) hqB
  have h3 : min (2 * q) (q + 2) ≤ B0 := by
    refine le_trans (Nat.min_le_right _ _) ?_
    dsimp only [B0]; rw [hmJ]; omega
  exact ⟨hℓ, h1.trans (h2.trans (Nat.le_add_right _ _)), h3⟩

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {idOf : Party → IdentityKey}

/-- **Query-dependent guard split** for `compileFsMultiAtomic`: generalizes
`RouterSessOK.kitSessTriple_compileFsMultiAtomic` to a query-dependent output postcondition
`OutP : (Fig8G Pt ℓ).Domain → (fig8SmCodec ℓ Pt).R.denote → Prop` (so `Fig8RMatch t r` flows
directly through). -/
theorem kitSessTriple_compileFsMultiAtomic_dep {hw64 : 64 ≤ w} {hw192 : w ≤ 192}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt))
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w
        (by omega)))}
    {hfin : GsuppFiniteAll (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt))
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w
        (by omega))) Ans}
    {qc : QueryCode (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt))}
    (stage la : Bool) (j qep qR B0 : ℕ) (R : _)
    {Q_in : (Fig8G Pt ℓ).Domain → Prop}
    {OutP : (Fig8G Pt ℓ).Domain → (fig8SmCodec ℓ Pt).R.denote → Prop}
    {qFuel xI xS xF : ℕ}
    (hpos : (ℓ < 10 ^ 6 ∧ j ≤ (qep + 2) * B0 + B0 * B0 ∧ qR ≤ B0) → ∃ Reach,
      KitSessTriple hw64 hw192 hfin qc
        (substQueryRed
          (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0) (I₂ := fsaeadHeaderIface ℓ Pt)
          (initRouterStExpr ℓ Pt C Dh encPt encT lam)
          (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
          (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR)
          (compilePureAuxRed
            (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ (BitVec 256)))
            (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R))
        Reach Q_in OutP qFuel xI xS xF)
    (hD0 : ∀ t, Q_in t → OutP t (.inl none)) :
    ∃ Reach, KitSessTriple hw64 hw192 hfin qc
      (compileFsMultiAtomic ℓ Pt C Dh encPt encT idOf lam stage la j qep qR B0 R)
      Reach Q_in OutP qFuel xI xS xF := by
  by_cases hP : ℓ < 10 ^ 6 ∧ j ≤ (qep + 2) * B0 + B0 * B0 ∧ qR ≤ B0
  · unfold compileFsMultiAtomic
    rw [ite_eq_left_of_eq_true _ _ (eq_true hP)]
    exact hpos hP
  · unfold compileFsMultiAtomic
    rw [ite_eq_right_of_eq_false _ _ (eq_false hP)]
    exact ⟨fun _ _ => True,
      { reachVal := fun _ _ _ _ => trivial
        init := (SessOK.ret Ans _ (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial)
          (fun _ _ _ => Nat.zero_le xI))
        handle := fun _ _ t ht =>
          (kitDummyHandle_fig8Sm (by omega) Ans _).conseq (fun _ _ => trivial)
            (fun _ v _ hv => by
              change v.1 = .inl none at hv
              refine ⟨trivial, ?_⟩
              rw [hv]
              exact hD0 t ht)
            (Nat.zero_le xS)
        fin := fun _ _ =>
          SessOK.ret Ans _ (fun _ _ _ => trivial) (fun _ _ _ => trivial)
            (fun _ _ _ => Nat.zero_le xF) }⟩

/-- **`Fig8SimPkg26`** for `compileFsMultiAtomic` (widened arm-0 `48 * ℓ + 2 ^ 26`) from a
`KitSessTriple` on the real branch. -/
noncomputable def fig8SimPkg26_compileFsMultiAtomic {hw64 : 64 ≤ w} {hw192 : w ≤ 192}
    {n q : ℕ}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt))
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w
        (by omega)))}
    (hfin : GsuppFiniteAll (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt))
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w
        (by omega))) Ans)
    (qc : QueryCode (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt)))
    (stage la : Bool) (j qep qR B0 : ℕ) (R : _)
    {Q_in : (Fig8G Pt ℓ).Domain → Prop}
    (hQinVal : ∀ t, Q_in t →
      ValFitsW w (aEnc ℓ Pt) (fig8SmCodec ℓ Pt).Q ((fig8SmCodec ℓ Pt).qenc t))
    {qFuel xI xS xF : ℕ}
    (hpos : (ℓ < 10 ^ 6 ∧ j ≤ (qep + 2) * B0 + B0 * B0 ∧ qR ≤ B0) → ∃ Reach,
      KitSessTriple hw64 hw192 hfin qc
        (substQueryRed
          (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0) (I₂ := fsaeadHeaderIface ℓ Pt)
          (initRouterStExpr ℓ Pt C Dh encPt encT lam)
          (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
          (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR)
          (compilePureAuxRed
            (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ (BitVec 256)))
            (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R))
        Reach Q_in
        (fun t r => Fig8RMatch t r ∧ Fig8ROutBound26 (ℓ := ℓ) (Pt := Pt) w n q r)
        qFuel xI xS xF) :
    Fig8SimPkg26 C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w (by omega) n q
      Ans qc Q_in qFuel xI xS xF
      (compileFsMultiAtomic ℓ Pt C Dh encPt encT idOf lam stage la j qep qR B0 R) :=
  fig8SimPkg26_of_kitTripleEx hw64 hw192 hfin qc _
    (redOps_compileFsMultiAtomic idOf stage la j qep qR B0 R) hQinVal
    (kitSessTriple_compileFsMultiAtomic_dep stage la j qep qR B0 R hpos
      fun t _ => ⟨fig8RMatch_inl_none t, fig8ROutBound26_inl_none w n q⟩)

end CompileFsMultiGuard

/-! ## §3. Total clamp peeler (`clampSessionCostedReductionFamily` / `clampFig8CostedReds`) -/

section ClampPeeler

variable {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {idA idB : IdentityKey} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

omit [BitCodec Pt] in
/-- Unfolding `(v1SessionRedsHaltedClamped …).fig8.redFSAuth` when `qep ≤ q + 4`
(note `v1SessionRedsPaper` instantiates `fig8RedsInst` at epoch cap `qep + 1`). -/
theorem clamped_redFSAuth_eq_of_le {qep : ℕ} (hqep : qep ≤ q + 4)
    (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ) :
    (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redFSAuth
      stage la j tL t =
      (fig8RedsInst Dh encPt C protoSignalCodec ℓ encT (idsOf idA idB) lam (qep + 1) q).redFSAuth
        stage la j tL t := by
  rw [v1SessionRedsHaltedClamped_eq]
  unfold clampSessionCostedReductionFamily
  rw [ite_eq_left_of_eq_true _ _ (eq_true hqep), v1SessionRedsHaltedRaw_eq]
  dsimp only
  rw [CryptoVerification.E2E.v1SessionRedsPaper_fig8]

omit [BitCodec Pt] in
/-- Unfolding `(v1SessionRedsHaltedClamped …).fig8.redFSAuth` when `q + 4 < qep` (either
clamped `fig8RedsInst` at `q + 4 + 1`, or `dummyFig8SmRed`). -/
theorem clamped_redFSAuth_eq_of_gt {qep : ℕ} (hqep : q + 4 < qep)
    (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ) :
    (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redFSAuth
      stage la j tL t =
      if tL ∈ admissibleLastLeakGuesses (2 + 1) (q + 4 + 1 + 1) ∧
          t ∈ Finset.Ico (healEpoch tL) (q + 4 + 1 + 2) then
        (fig8RedsInst Dh encPt C protoSignalCodec ℓ encT (idsOf idA idB) lam (q + 4 + 1) q).redFSAuth
          stage la j tL t
      else
        dummyFig8SmRed ℓ C Dh encPt encT lam (fsaeadHeaderIface ℓ Pt) := by
  rw [v1SessionRedsHaltedClamped_eq]
  unfold clampSessionCostedReductionFamily
  rw [ite_eq_right_of_eq_false _ _ (eq_false (Nat.not_le.mpr hqep)), v1SessionRedsHaltedRaw_eq]
  dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds]
  rw [CryptoVerification.E2E.v1SessionRedsPaper_fig8]

/-- **Total clamp peeler (`Fig8SimPkg26`)** for `#47 redFSAuth`: widened arm-0 (`48 * ℓ + 2 ^ 26`)
variant. Exact analogue of `fig8SimPkg_clamped_redFSAuth`. -/
noncomputable def fig8SimPkg26_clamped_redFSAuth
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt))
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w
        (by omega)))}
    (hfin : GsuppFiniteAll (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt))
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w
        (by omega))) Ans)
    (qc : QueryCode (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt)))
    {Q_in : (Fig8G Pt ℓ).Domain → Prop}
    (hQinVal : ∀ t, Q_in t →
      ValFitsW w (aEnc ℓ Pt) (fig8SmCodec ℓ Pt).Q ((fig8SmCodec ℓ Pt).qenc t))
    {qFuel xI xS xF : ℕ}
    (qep : ℕ) (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ)
    (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 1 + 1))
    (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 1 + 2))
    (hBase : ∀ qep' : ℕ, qep' ≤ q + 5 →
      tL ∈ admissibleLastLeakGuesses (2 + 1) (qep' + 1) →
      t ∈ Finset.Ico (healEpoch tL) (qep' + 2) →
      Fig8SimPkg26 C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w (by omega) n q
        Ans qc Q_in qFuel xI xS xF
        ((fig8RedsInst Dh encPt C protoSignalCodec ℓ encT (idsOf idA idB) lam qep' q).redFSAuth
          stage la j tL t)) :
    Fig8SimPkg26 C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w (by omega) n q
      Ans qc Q_in qFuel xI xS xF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redFSAuth
        stage la j tL t) := by
  by_cases hqep : qep ≤ q + 4
  · rw [clamped_redFSAuth_eq_of_le hqep]
    exact hBase (qep + 1) (by omega) htL ht
  · rw [clamped_redFSAuth_eq_of_gt (Nat.lt_of_not_ge hqep)]
    exact Fig8SimPkg26.ite _ (fun hm => hBase (q + 4 + 1) (by omega) hm.1 hm.2) (fun _ =>
      (dummyFig8SmRed_fig8SimPkg26 hw64 hw192 hfin qc Q_in hQinVal qFuel).mono_bounds
        (Nat.zero_le xI) (Nat.zero_le xS) (Nat.zero_le xF))

/-- Concrete clamp peeler specialized directly to the exact `Fig8SimResidualInst.fig8SimInst_redFSAuth`
target signature (`fsCertAns`, `fsQC`, `fig8QinOf`, fuel `q`, **parametric** dynamic budgets
`xI xS xF`). Notice `t ∈ Finset.Ico (healEpoch tL) (qep' + 2)` matches
`compileFsMultiAtomic_guard_holds` with zero slack! -/
noncomputable def fig8SimPkg26_clamped_redFSAuth_std
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hLawfulPt : LawfulBitCodec Pt)
    (qep : ℕ) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {xI xS xF : ℕ} (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ)
    (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 1 + 1))
    (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 1 + 2))
    (hTriple : ∀ qep' : ℕ, qep' ≤ q + 5 →
      tL ∈ admissibleLastLeakGuesses (2 + 1) (qep' + 1) →
      t ∈ Finset.Ico (healEpoch tL) (qep' + 2) →
      let B0 := (q + 1) * (maxForwardJumps + 1)
      let sIdx := (q + 1) * (t - healEpoch tL) + j
      let qR := min (2 * q) (q + 2)
      let R := Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.redFSAuthMultiBucketProg
        (q + 1) B0 1 qep' maxForwardJumps (decide (j = 0)) la tL
        (decide (Party.senderOf t == .A))
      (ℓ < 10 ^ 6 ∧ sIdx ≤ (qep' + 2) * B0 + B0 * B0 ∧ qR ≤ B0) →
      ∃ Reach, KitSessTriple hWin.1 hWin.2
        (Ans := fsCertAns C K Dh encPt encT decT lam w n q)
        (fsCertAns_gsuppFiniteAll (n := n) (q := q) (pos_of_ramWordWindow hWin) hLawfulPt C K Dh
          encPt encT decT lam)
        (fsQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)
        (substQueryRed
          (I₁ := fsaeadMultiAtomicIface ℓ Pt qep' qR B0) (I₂ := fsaeadHeaderIface ℓ Pt)
          (initRouterStExpr ℓ Pt C Dh encPt encT lam)
          (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
          (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idsOf idA idB) (lam := lam) stage la
            sIdx qR)
          (compilePureAuxRed
            (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT (idsOf idA idB) lam qep' qR B0
              ($ᵗ (BitVec 256)))
            (ckaToFig8Adapters ℓ Pt C Dh encPt encT (idsOf idA idB) lam) R))
        Reach (fig8QinOf Pt ℓ w n)
        (fun tq r => Fig8RMatch tq r ∧ Fig8ROutBound26 (ℓ := ℓ) (Pt := Pt) w n q r)
        q xI xS xF) :
    Fig8SimPkg26 C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w
      (pos_of_ramWordWindow hWin) n q (fsCertAns C K Dh encPt encT decT lam w n q)
      (fsQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)
      (fig8QinOf Pt ℓ w n) q xI xS xF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redFSAuth
        stage la j tL t) :=
  fig8SimPkg26_clamped_redFSAuth hWin.1 hWin.2
    (fsCertAns_gsuppFiniteAll (n := n) (q := q) (pos_of_ramWordWindow hWin) hLawfulPt C K Dh encPt
      encT decT lam)
    (fsQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)
    (fig8QinVal_of_slice hWin hℓ hW) qep stage la j tL t htL ht
    fun qep' hqep' htL' ht' =>
      fig8SimPkg26_compileFsMultiAtomic
        (Ans := fsCertAns C K Dh encPt encT decT lam w n q)
        (fsCertAns_gsuppFiniteAll (n := n) (q := q) (pos_of_ramWordWindow hWin) hLawfulPt C K Dh
          encPt encT decT lam)
        (fsQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)
        stage la ((q + 1) * (t - healEpoch tL) + j) qep' (min (2 * q) (q + 2))
        ((q + 1) * (maxForwardJumps + 1)) _
        (fig8QinVal_of_slice hWin hℓ hW)
        (hTriple qep' hqep' htL' ht')

end ClampPeeler

/-! ## §4. `ckaToFig8Adapters` expression certificates (`fig8SplitIn`, `fig8AdaptQ`, `fig8AdaptR`) -/

section AdapterExprs

variable {ℓ w : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
  {ιW : Type} {W : OracleSpec ιW}
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

/-- `fig8AdaptQ` is always `exprFitsW` (no numeric/loop/op nodes). -/
theorem exprFitsW_fig8AdaptQ
    (enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool)
    (q : (fig8SmCodec ℓ Pt).Q.denote) :
    exprFitsW w enc (fig8AdaptQ ℓ Pt C Dh encPt encT lam) (.cons q .nil) := by
  rcases q with q0 | (q1 | (q2 | (q3 | q4))) <;>
    exact ⟨trivial, by
      dsimp only [fig8AdaptQ, exprFitsW, Expr.eval, ReductionDsl.Env.get]
      trivial⟩

/-- `fig8AdaptQ` evaluation matches the 5-arm sum re-association `(fig8SmCodec ℓ Pt).qenc t`. -/
theorem fig8AdaptQ_eval_qenc [BitCodec Pt] (t : (Fig8G Pt ℓ).Domain) :
    match t with
    | .inl (.inl (.inl (.inl x))) =>
        (fig8AdaptQ ℓ Pt C Dh encPt encT lam).eval
          (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil) =
          .inl (.inl (.inl (.inl (ReductionDsl.partyToBool x.1,
            ((ReductionDsl.lpubV x.2.1.1, x.2.1.2), x.2.2)))))
    | .inl (.inl (.inl (.inr x))) =>
        (fig8AdaptQ ℓ Pt C Dh encPt encT lam).eval
          (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil) =
          .inl (.inl (.inl (.inr (ReductionDsl.partyToBool x.1,
            ((ReductionDsl.lpubV x.2.1.1, x.2.1.2),
              ((ReductionDsl.lpubV x.2.2.1.1, x.2.2.1.2), x.2.2.2))))))
    | .inl (.inl (.inr x)) =>
        (fig8AdaptQ ℓ Pt C Dh encPt encT lam).eval
          (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil) =
          .inl (.inl (.inr (ReductionDsl.partyToBool x.1, ReductionDsl.fig8CtV x.2)))
    | .inl (.inr x) =>
        (fig8AdaptQ ℓ Pt C Dh encPt encT lam).eval
          (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil) =
          .inl (.inr (ReductionDsl.partyToBool x.1, ReductionDsl.fig8CtV x.2))
    | .inr p =>
        (fig8AdaptQ ℓ Pt C Dh encPt encT lam).eval
          (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil) =
          .inr (ReductionDsl.partyToBool p) := by
  rcases t with (((⟨p, ⟨pub, m⟩, r⟩ | ⟨p, ⟨pub0, m0⟩, ⟨pub1, m1⟩, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p <;>
    rfl

end AdapterExprs

end Computational.Proofs.WordRAM.Session.RedFSAuthAdapters
