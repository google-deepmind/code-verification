/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.RedFSAuthBody  -- proof-setup: allow-public-import isWireOnly, noOpExpr appear in exported SubstSrcOK combinators
public import Computational.Proofs.WordRAM.Session.RedFSAuthDlIjWire  -- proof-setup: allow-public-import SubstSrcOK combinators are re-wrapped with implicit inference
public import Computational.Proofs.WordRAM.Session.RedFSAuthReach  -- proof-setup: allow-public-import RouterQueryCert and SubstSrcOK.query_router_noOp appear in exported combinators
public import Computational.Proofs.WordRAM.Session.OuterDFPrngOps  -- proof-setup: allow-public-import PrimQueryBnd appears in exported multi-bucket helpers
public import Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK  -- proof-setup: allow-public-import liftReE_foldrB used in multi-bucket helpers
public import Computational.Proofs.WordRAM.Session.RouterSubstExt  -- proof-setup: allow-public-import SubstSrcOK and liftReE appear in exported signatures
import Computational.Proofs.WordRAM.Session.Fig8CkaOpLift
import Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE

/-!
# Shared `#47 redFSAuth` `SubstSrcOK` Combinators, Type Shorthands & Pure-Aux Helpers (`AutoSessRestRedFs`)

**Not trusted.** Eliminates repeated type/signature/combinator boilerplate across
`RedFSAuthInitTrCr`, `RedFSAuthDlIjPure`, `RedFSAuthDlIjMonadicA`, `RedFSAuthDlIjMonadicB`, and
`RedFSAuthDlIj`:

1. Short canonical `abbrev`s for the `FsMulti` signature, ops, state/tuple types, `AnsPred`, `SiteD`,
   and `fsMultiPureAuxBundle`.
2. Goal-inferred `SubstSrcOK` combinators (`sRet`, `sIte`, `sCaseOpt`, `sCaseSum`, `sBind0`,
   `sBindR0`, `sConseq`, `sExPre`, `sFalse`, `sQuery`, `sSampBv`, `sWithFits`) and `wire_env` /
   `aux_eval_simp` tactics.
3. Shared `compilePureAuxExpr` evaluation lemmas (`eval_pair_aux`, `eval_letE_aux`,
   `eval_some_aux`, `eval_cons_aux`, `eval_ite_aux`, `mbHsGetBookAt`/`mbHsSetBookAt`, `cGsMk`)
   and `mkFsBundle` multi-bucket pure helpers (`pbaTableLookupE`, `sessionsMemBucketE`,
   `sessionsIdxOfBucketE`, `sessionsLenBucketE`, `sessionsAppendOneBucketE`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKAOp CKASamp DHFun)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.PRFPRNG (FSHdrTag)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart)
open CryptoGames.SM.Engine (cGsB cGsChall cGsComp cGsEpoch cGsIdx cGsLeaks cGsMaxAcc cGsMk
  cGsSt cGsTL cGsTrans cGsTy cGsWin cRecTy)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (FsG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits RAMWordWindow)
open ReductionDsl (AtomicBaseUnif BV256 Comp Env Expr IdKey Iface Ops Sig Ty UniformSamplerTag
  Var atomicFig8Ops atomicSessionOps atomicSig fsaeadHeaderIface lctT)
open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs (fsMultiBucketCacheEntryTy
  fsMultiBucketHsTy fsMultiBucketSessBookTy fsMultiBucketTransEntryTy fsMultiBucketVpTy mbHsBook
  mbHsCache mbHsGetBookAt mbHsLfWin mbHsMk mbHsSessionsTbl mbHsSetBookAt mbHsTableTbl
  pbaTableEntryTy pbaTableLookupE sessionsAppendOneBucketE sessionsIdxOfBucketE
  sessionsLenBucketE sessionsMemBucketE)
open Computational.Proofs.ReductionDsl.MacroLift (auxVar mapCtx mapTy mapVarAux)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle callPureMacroAux
  compilePureAuxExpr)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (fSortCKA)
open Computational.Proofs.SessionCostedFig8.BundlesCompilers (ckaOpMacro fig8CkaOpsShallow)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (evalEnvMap evalEnvMap_liftEnv1
  evalEnvMap_liftEnvFst exprWk1 fsMultiPureAuxBundle fsaeadMultiAtomicIface liftEnv1 liftEnvFst
  routerQueryMacro routerStTy toFsTag)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8CkaOpLift (valFitsW_bv256)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReE)
open Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE (liftReE_add liftReE_bool
  liftReE_callPureMacroAux liftReE_cons liftReE_fst liftReE_ite liftReE_letE liftReE_nat
  liftReE_nil liftReE_none liftReE_pair liftReE_snd liftReE_some liftReE_var)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOps (PrimQueryBnd eqPtExpr_ok)
open Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK (liftReE_foldrB)
open Computational.Proofs.WordRAM.Session.RedFSAuthBody (isWireOnly isWireOnly_envFst2
  isWireOnly_liftEnv1 isWireOnly_liftEnvFst noOpExpr noOpExpr_of_isWireOnly)
open Computational.Proofs.WordRAM.Session.RedFSAuthDlIjWire (SubstSrcOK.caseOpt_noOp
  SubstSrcOK.caseSum_noOp SubstSrcOK.ite_noOp SubstSrcOK.ret_noOp SubstSrcOK.ret_src
  liftReE_pureAux_noOp)
open Computational.Proofs.WordRAM.Session.RedFSAuthPkg (RouterQueryCert)
open Computational.Proofs.WordRAM.Session.RedFSAuthReach (SubstSrcOK.query_router_noOp
  SubstSrcOK.sample_bv256_fsMulti isWireOnly_envInitTop2 isWireOnly_envTop3)
open Computational.Proofs.WordRAM.Session.RouterSubstExt (SubstSrcOK)

namespace Computational.Proofs.WordRAM.Session.AutoSessRestRedFs

/-! ## §1. Canonical Short `abbrev`s for `FsMulti` Types & Contexts -/

section TypeAbbrevs

abbrev FsSig (ℓ : ℕ) (Pt : Type) : Sig :=
  CryptoGames.PRFPRNG.prngSig (BitVec 256)
    (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256))
    (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

abbrev FsOO (ℓ : ℕ) (Pt : Type) [DecidableEq Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt) (B0 : ℕ) : Ops (FsSig ℓ Pt) :=
  fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0

abbrev FsHsRaw (ℓ : ℕ) (Pt : Type) : Ty (FsSig ℓ Pt) :=
  @fsMultiBucketHsTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256))
    (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

abbrev FsVpRaw (ℓ : ℕ) (Pt : Type) : Ty (FsSig ℓ Pt) :=
  @fsMultiBucketVpTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256))
    (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

abbrev FsGsRaw (ℓ : ℕ) (Pt : Type) : Ty (FsSig ℓ Pt) :=
  cGsTy (FsVpRaw ℓ Pt)

abbrev FsRecRaw (ℓ : ℕ) (Pt : Type) : Ty (FsSig ℓ Pt) :=
  @cRecTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256))
    (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

abbrev FsCacheEntRaw (ℓ : ℕ) (Pt : Type) : Ty (FsSig ℓ Pt) :=
  @fsMultiBucketCacheEntryTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256))
    (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

abbrev FsTblEntRaw (ℓ : ℕ) (Pt : Type) : Ty (FsSig ℓ Pt) :=
  @pbaTableEntryTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256))
    (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

abbrev FsBookEntRaw (ℓ : ℕ) (Pt : Type) : Ty (FsSig ℓ Pt) :=
  @fsMultiBucketSessBookTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256))
    (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

abbrev FsTransEntRaw (ℓ : ℕ) (Pt : Type) : Ty (FsSig ℓ Pt) :=
  @fsMultiBucketTransEntryTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256))
    (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

abbrev FsRecvTupRaw (ℓ : ℕ) (Pt : Type) : Ty (FsSig ℓ Pt) :=
  .prod (FsHsRaw ℓ Pt)
    (.prod (FsGsRaw ℓ Pt)
      (.prod .nat
        (.prod (.sum (.base .rs) .nat)
          (.prod (.prod .nat (.opt (.base .t)))
            (.prod (.base .ct) (.opt (FsRecRaw ℓ Pt)))))))

abbrev FsAnsPred (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) :=
  AnsPred (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt))
    (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))

abbrev FsSiteD (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) :=
  SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))

abbrev fsMultiBnd (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (qep' qR B0 : ℕ) :=
  fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256))

abbrev fsMapSamp (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (lam : Pt) (qep' qR B0 : ℕ) :
    ∀ (s : (fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.Samp)
      {Δ : List (Ty (atomicSig ℓ Pt))},
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ
        ((fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.sDom s) →
        Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
          (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) Δ
          ((fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.sTy s) :=
  fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e

abbrev mkFsBundle {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt) (B0 : ℕ)
    {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface (FsSig ℓ Pt) T₁} {I₂ : Iface (atomicSig ℓ Pt) T₁}
    (sampM : (s : I₁.smp.Samp) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₂
        [mapTy (fSortCKA ℓ Pt) (I₁.smp.sDom s), .prod IdKey IdKey]
        (mapTy (fSortCKA ℓ Pt) (I₁.smp.sTy s)))
    (queryM : (g : I₁.Tag) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₂
        [mapTy (fSortCKA ℓ Pt) (I₁.dom g), .prod IdKey IdKey]
        (mapTy (fSortCKA ℓ Pt) (I₁.cod g))) :
    PureAuxBundle (FsSig ℓ Pt) (atomicSig ℓ Pt)
      (FsOO ℓ Pt C Dh encPt encT idOf lam B0)
      (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁ I₂ (.prod IdKey IdKey) where
  fSort := fSortCKA ℓ Pt
  opMacro := ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0
  sampMacro := sampM
  queryMacro := queryM

end TypeAbbrevs

/-! ## §2. Goal-Inferred `SubstSrcOK` Combinators & Tactics -/

section Combinators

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
  {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type} {T₁ : OracleSpec ι₁}
  {I₁ : Iface S₁ T₁} {I₂ : Iface (atomicSig ℓ Pt) T₁} {auxT rStTy : Ty (atomicSig ℓ Pt)}
  {M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁ I₂ auxT}
  {mapSamp : ∀ (s : I₂.smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))},
    Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (I₂.smp.sDom s) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Δ (I₂.smp.sTy s)}
  {qImpl : (g : I₂.Tag) → Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
    [I₂.dom g, rStTy] (.prod (I₂.cod g) rStTy)}
  {Γ : List (Ty S₁)} {Δ : List (Ty (atomicSig ℓ Pt))}

theorem sRet {t : Ty S₁}
    {envMap : ∀ ⦃u⦄, Var (mapCtx M.fSort auxT Γ) u → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
    {rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ rStTy}
    {P : Env Δ → Prop} {Q : Env Δ → (Ty.prod (mapTy M.fSort t) rStTy).denote → Prop}
    {e : Expr O₁ Γ t} {B : ℕ}
    (henv : ∀ ⦃u⦄ (v : Var (mapCtx M.fSort auxT Γ) u), isWireOnly (envMap v) = true)
    (hr : isWireOnly rExpr = true) (heNo : noOpExpr e = true)
    (hFit : ∀ ρ, P ρ → EnvFitsW w enc ρ →
      exprFitsW w enc (compilePureAuxExpr M e) (evalEnvMap envMap ρ))
    (hPost : ∀ ρ, P ρ → Q ρ ((compilePureAuxExpr M e).eval (evalEnvMap envMap ρ), rExpr.eval ρ)) :
    SubstSrcOK K decT hw0 enc A Wd M mapSamp qImpl envMap rExpr P (.ret e) Q B :=
  (SubstSrcOK.ret_noOp henv hr heNo hFit hPost).conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_le B)

theorem sIte {t : Ty S₁}
    {envMap : ∀ ⦃u⦄, Var (mapCtx M.fSort auxT Γ) u → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
    {rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ rStTy}
    {P : Env Δ → Prop} {Q : Env Δ → (Ty.prod (mapTy M.fSort t) rStTy).denote → Prop}
    {Bc Bd B : ℕ} {b : Expr O₁ Γ .bool} {c d : Comp O₁ I₁ Γ t}
    (henv : ∀ ⦃u⦄ (v : Var (mapCtx M.fSort auxT Γ) u), isWireOnly (envMap v) = true)
    (hbNo : noOpExpr b = true)
    (hFit : ∀ ρ, P ρ → EnvFitsW w enc ρ →
      exprFitsW w enc (compilePureAuxExpr M b) (evalEnvMap envMap ρ))
    (hc : SubstSrcOK K decT hw0 enc A Wd M mapSamp qImpl envMap rExpr
      (fun ρ => P ρ ∧ (compilePureAuxExpr M b).eval (evalEnvMap envMap ρ) = true) c Q Bc)
    (hd : SubstSrcOK K decT hw0 enc A Wd M mapSamp qImpl envMap rExpr
      (fun ρ => P ρ ∧ (compilePureAuxExpr M b).eval (evalEnvMap envMap ρ) = false) d Q Bd)
    (hB : max Bc Bd ≤ B := by omega) :
    SubstSrcOK K decT hw0 enc A Wd M mapSamp qImpl envMap rExpr P (.ite b c d) Q B :=
  (SubstSrcOK.ite_noOp henv hbNo hFit hc hd).conseq (fun _ h => h) (fun _ _ _ h => h) hB

theorem sCaseOpt {a t : Ty S₁}
    {envMap : ∀ ⦃u⦄, Var (mapCtx M.fSort auxT Γ) u → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
    {rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ rStTy}
    {P : Env Δ → Prop} {Q : Env Δ → (Ty.prod (mapTy M.fSort t) rStTy).denote → Prop}
    {Bn Bs B : ℕ} {e : Expr O₁ Γ (.opt a)} {n : Comp O₁ I₁ Γ t} {s : Comp O₁ I₁ (a :: Γ) t}
    (henv : ∀ ⦃u⦄ (v : Var (mapCtx M.fSort auxT Γ) u), isWireOnly (envMap v) = true)
    (heNo : noOpExpr e = true)
    (hFit : ∀ ρ, P ρ → EnvFitsW w enc ρ →
      exprFitsW w enc (compilePureAuxExpr M e) (evalEnvMap envMap ρ))
    (hn : SubstSrcOK K decT hw0 enc A Wd M mapSamp qImpl envMap rExpr
      (fun ρ => P ρ ∧ (compilePureAuxExpr M e).eval (evalEnvMap envMap ρ) = none) n Q Bn)
    (hs : SubstSrcOK K decT hw0 enc A Wd M mapSamp qImpl (Γ := a :: Γ) (liftEnv1 envMap)
      (exprWk1 rExpr)
      (fun ρ' => P (envTl ρ') ∧
        (compilePureAuxExpr M e).eval (evalEnvMap envMap (envTl ρ')) = some (envHd ρ')) s
      (fun ρ' y => Q (envTl ρ') y) Bs)
    (hB : max Bn Bs ≤ B := by omega) :
    SubstSrcOK K decT hw0 enc A Wd M mapSamp qImpl envMap rExpr P (.caseOpt e n s) Q B :=
  (SubstSrcOK.caseOpt_noOp henv heNo hFit hn hs).conseq (fun _ h => h) (fun _ _ _ h => h) hB

theorem sCaseSum {a b t : Ty S₁}
    {envMap : ∀ ⦃u⦄, Var (mapCtx M.fSort auxT Γ) u → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
    {rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ rStTy}
    {P : Env Δ → Prop} {Q : Env Δ → (Ty.prod (mapTy M.fSort t) rStTy).denote → Prop}
    {Bl Br B : ℕ} {e : Expr O₁ Γ (.sum a b)} {l : Comp O₁ I₁ (a :: Γ) t} {r : Comp O₁ I₁ (b :: Γ) t}
    (henv : ∀ ⦃u⦄ (v : Var (mapCtx M.fSort auxT Γ) u), isWireOnly (envMap v) = true)
    (heNo : noOpExpr e = true)
    (hFit : ∀ ρ, P ρ → EnvFitsW w enc ρ →
      exprFitsW w enc (compilePureAuxExpr M e) (evalEnvMap envMap ρ))
    (hl : SubstSrcOK K decT hw0 enc A Wd M mapSamp qImpl (Γ := a :: Γ) (liftEnv1 envMap)
      (exprWk1 rExpr)
      (fun ρ' => P (envTl ρ') ∧
        (compilePureAuxExpr M e).eval (evalEnvMap envMap (envTl ρ')) = .inl (envHd ρ')) l
      (fun ρ' y => Q (envTl ρ') y) Bl)
    (hr : SubstSrcOK K decT hw0 enc A Wd M mapSamp qImpl (Γ := b :: Γ) (liftEnv1 envMap)
      (exprWk1 rExpr)
      (fun ρ' => P (envTl ρ') ∧
        (compilePureAuxExpr M e).eval (evalEnvMap envMap (envTl ρ')) = .inr (envHd ρ')) r
      (fun ρ' y => Q (envTl ρ') y) Br)
    (hB : max Bl Br ≤ B := by omega) :
    SubstSrcOK K decT hw0 enc A Wd M mapSamp qImpl envMap rExpr P (.caseSum e l r) Q B :=
  (SubstSrcOK.caseSum_noOp henv heNo hFit hl hr).conseq (fun _ h => h) (fun _ _ _ h => h) hB

theorem sBind {a b : Ty S₁}
    {envMap : ∀ ⦃u⦄, Var (mapCtx M.fSort auxT Γ) u → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
    {rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ rStTy}
    {P : Env Δ → Prop} {Qc : Env Δ → (Ty.prod (mapTy M.fSort a) rStTy).denote → Prop}
    {Qb : Env Δ → (Ty.prod (mapTy M.fSort b) rStTy).denote → Prop}
    {Bc Bk B : ℕ} {c : Comp O₁ I₁ Γ a} {k : Comp O₁ I₁ (a :: Γ) b}
    (hc : SubstSrcOK K decT hw0 enc A Wd M mapSamp qImpl envMap rExpr P c Qc Bc)
    (hk : SubstSrcOK K decT hw0 enc A Wd M mapSamp qImpl (Γ := a :: Γ)
      (liftEnvFst (a := mapTy M.fSort a) (rStTy := rStTy) envMap) (.snd (.var .zero))
      (fun ρ' => P (envTl ρ') ∧ Qc (envTl ρ') (envHd ρ')) k (fun ρ' y => Qb (envTl ρ') y) Bk)
    (hB : Bc + Bk ≤ B := by omega) :
    SubstSrcOK K decT hw0 enc A Wd M mapSamp qImpl envMap rExpr P (.bind c k) Qb B :=
  (SubstSrcOK.bind Qc hc hk).conseq (fun _ h => h) (fun _ _ _ h => h) hB

theorem sRetSrc {t : Ty S₁}
    {envMap : ∀ ⦃u⦄, Var (mapCtx M.fSort auxT Γ) u → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
    {rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ rStTy}
    {P : Env Δ → Prop} {Pe : Env (mapCtx M.fSort auxT Γ) → Prop}
    {Qe : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort t).denote → Prop}
    {Q : Env Δ → (Ty.prod (mapTy M.fSort t) rStTy).denote → Prop}
    {e : Expr O₁ Γ t} {Be B : ℕ}
    (henv : ∀ ⦃u⦄ (v : Var (mapCtx M.fSort auxT Γ) u), isWireOnly (envMap v) = true)
    (hr : isWireOnly rExpr = true)
    (hpre : ∀ ρ, P ρ → Pe (evalEnvMap envMap ρ))
    (he : SessOK w enc A Wd Pe (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M e)) Qe Be)
    (hPost : ∀ ρ x, P ρ → Qe (evalEnvMap envMap ρ) x → Q ρ (x, rExpr.eval ρ))
    (hB : Be ≤ B := by omega) :
    SubstSrcOK K decT hw0 enc A Wd M mapSamp qImpl envMap rExpr P (.ret e) Q B :=
  (SubstSrcOK.ret_src henv hr he hpre hPost).conseq (fun _ h => h) (fun _ _ _ h => h) hB

theorem sFalse {t : Ty S₁}
    {envMap : ∀ ⦃u⦄, Var (mapCtx M.fSort auxT Γ) u → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
    {rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ rStTy}
    {P : Env Δ → Prop} {c : Comp O₁ I₁ Γ t}
    {Q : Env Δ → (Ty.prod (mapTy M.fSort t) rStTy).denote → Prop} {B : ℕ}
    (h : ∀ ρ, P ρ → False) :
    SubstSrcOK K decT hw0 enc A Wd M mapSamp qImpl envMap rExpr P c Q B :=
  .direct (.direct ⟨fun ρ hp _ => (h ρ hp).elim, fun ρ hp _ _ _ => (h ρ hp).elim,
    fun ρ hp _ => (h ρ hp).elim⟩)

theorem sExPre {t : Ty S₁} {α : Type}
    {envMap : ∀ ⦃u⦄, Var (mapCtx M.fSort auxT Γ) u → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
    {rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ rStTy}
    {P : α → Env Δ → Prop} {c : Comp O₁ I₁ Γ t}
    {Q : Env Δ → (Ty.prod (mapTy M.fSort t) rStTy).denote → Prop} {B : ℕ}
    (h : ∀ a, SubstSrcOK K decT hw0 enc A Wd M mapSamp qImpl envMap rExpr (P a) c Q B) :
    SubstSrcOK K decT hw0 enc A Wd M mapSamp qImpl envMap rExpr (fun ρ => ∃ a, P a ρ) c Q B :=
  .direct (.direct ⟨fun ρ ⟨a, hp⟩ hρ => (h a).sessOK.fits ρ hp hρ,
    fun ρ ⟨a, hp⟩ hρ y hy => (h a).sessOK.post ρ hp hρ y hy,
    fun ρ ⟨a, hp⟩ hρ => (h a).sessOK.dyn ρ hp hρ⟩)

theorem sWithFits {t : Ty S₁}
    {envMap : ∀ ⦃u⦄, Var (mapCtx M.fSort auxT Γ) u → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
    {rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ rStTy}
    {P : Env Δ → Prop} {c : Comp O₁ I₁ Γ t}
    {Q : Env Δ → (Ty.prod (mapTy M.fSort t) rStTy).denote → Prop} {B : ℕ}
    (h : SubstSrcOK K decT hw0 enc A Wd M mapSamp qImpl envMap rExpr P c Q B) :
    SubstSrcOK K decT hw0 enc A Wd M mapSamp qImpl envMap rExpr P c
      (fun ρ v => Q ρ v ∧ ValFitsW w enc (.prod (mapTy M.fSort t) rStTy) v) B :=
  .direct (.direct ⟨h.sessOK.fits, fun ρ hp hρ y hy =>
    ⟨h.sessOK.post ρ hp hρ y hy, h.sessOK.valFitsW hp hρ hy⟩, h.sessOK.dyn⟩)

theorem sWithFitsConseq {t : Ty S₁}
    {envMap : ∀ ⦃u⦄, Var (mapCtx M.fSort auxT Γ) u → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
    {rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ rStTy}
    {P : Env Δ → Prop} {c : Comp O₁ I₁ Γ t}
    {Qraw Q' : (Ty.prod (mapTy M.fSort t) rStTy).denote → Prop} {B : ℕ}
    (h : SubstSrcOK K decT hw0 enc A Wd M mapSamp qImpl envMap rExpr P c (fun _ v => Qraw v) B)
    (hQ : ∀ v, Qraw v → ValFitsW w enc (.prod (mapTy M.fSort t) rStTy) v → Q' v) :
    SubstSrcOK K decT hw0 enc A Wd M mapSamp qImpl envMap rExpr P c (fun _ v => Q' v) B :=
  (sWithFits h).conseq (fun _ hp => hp) (fun _ v _ ⟨hq, hf⟩ => hQ v hq hf) le_rfl

theorem sNoOp {t : Ty S₁} {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {Q : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort t).denote → Prop}
    (e : Expr O₁ Γ t) (heNo : noOpExpr e = true := by rfl)
    (hFit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M e) ρ)
    (hPost : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Q ρ ((compilePureAuxExpr M e).eval ρ)) :
    SessOK w (aEnc ℓ Pt) A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M e)) Q 0 :=
  liftReE_pureAux_noOp M e heNo hFit hPost

end Combinators

/-! ## §3. Pure-Aux Eval, `mbHs*`, & `cGsMk` Helpers -/

section PureAuxHelpers

theorem fits_const_le {w k : ℕ} (hw64 : 64 ≤ w) (hk : k < 2 ^ 64) : Fits w k :=
  lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide) hw64)

theorem eval_pair_aux {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂} {ι : Type} {T : OracleSpec ι}
    {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) {Γ : List (Ty S₁)} {u v : Ty S₁}
    (a : Expr O₁ Γ u) (b : Expr O₁ Γ v) (ρ : Env (mapCtx M.fSort auxT Γ)) :
    (compilePureAuxExpr M (.pair a b)).eval ρ =
      ((compilePureAuxExpr M a).eval ρ, (compilePureAuxExpr M b).eval ρ) := rfl

theorem eval_letE_aux {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂} {ι : Type} {T : OracleSpec ι}
    {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) {Γ : List (Ty S₁)} {u t : Ty S₁}
    (a : Expr O₁ Γ u) (b : Expr O₁ (u :: Γ) t) (ρ : Env (mapCtx M.fSort auxT Γ)) :
    (compilePureAuxExpr M (.letE a b)).eval ρ =
      (compilePureAuxExpr M b).eval
        (Env.cons (t := mapTy M.fSort u) ((compilePureAuxExpr M a).eval ρ) ρ) := rfl

theorem eval_some_aux {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂} {ι : Type} {T : OracleSpec ι}
    {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) {Γ : List (Ty S₁)} {t : Ty S₁}
    (e : Expr O₁ Γ t) (ρ : Env (mapCtx M.fSort auxT Γ)) :
    (compilePureAuxExpr M (.some e)).eval ρ = some ((compilePureAuxExpr M e).eval ρ) := rfl

theorem eval_cons_aux {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂} {ι : Type} {T : OracleSpec ι}
    {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) {Γ : List (Ty S₁)} {t : Ty S₁}
    (x : Expr O₁ Γ t) (xs : Expr O₁ Γ (.list t)) (ρ : Env (mapCtx M.fSort auxT Γ)) :
    (compilePureAuxExpr M (.cons x xs)).eval ρ =
      (compilePureAuxExpr M x).eval ρ :: (compilePureAuxExpr M xs).eval ρ := rfl

theorem eval_ite_aux {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂} {ι : Type} {T : OracleSpec ι}
    {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) {Γ : List (Ty S₁)} {t : Ty S₁}
    (c : Expr O₁ Γ .bool) (a b : Expr O₁ Γ t) (ρ : Env (mapCtx M.fSort auxT Γ)) :
    (compilePureAuxExpr M (.ite c a b)).eval ρ =
      if (compilePureAuxExpr M c).eval ρ = true
      then (compilePureAuxExpr M a).eval ρ
      else (compilePureAuxExpr M b).eval ρ := rfl

theorem exprFitsW_mbHsGetBookAt {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {O₁ : Ops (FsSig ℓ Pt)} {O₂ : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {I₁ : Iface (FsSig ℓ Pt) T} {I₂ : Iface (atomicSig ℓ Pt) T} {auxT : Ty (atomicSig ℓ Pt)}
    (M : PureAuxBundle (FsSig ℓ Pt) (atomicSig ℓ Pt) O₁ O₂ I₁ I₂ auxT)
    {Γ : List (Ty (FsSig ℓ Pt))} (h0Fit : Fits w 0)
    (hE : Expr O₁ Γ (FsHsRaw ℓ Pt)) (iE : Expr O₁ Γ .nat)
    (ρ : Env (mapCtx M.fSort auxT Γ))
    (hh : exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M hE) ρ)
    (hi : exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M iE) ρ) :
    exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M (mbHsGetBookAt hE iE)) ρ := by
  dsimp only [mbHsGetBookAt, mbHsBook, compilePureAuxExpr, exprFitsW, Expr.eval, Expr.v0, mapVarAux]
  refine ⟨⟨hh, hi⟩, ?_⟩
  cases ((compilePureAuxExpr M hE).eval ρ).2.2.2.1 ((compilePureAuxExpr M iE).eval ρ) <;>
    [exact ⟨trivial, h0Fit, trivial⟩; exact trivial]

theorem eval_mbHsGetBookAt_none {ℓ : ℕ} {Pt : Type}
    {O₁ : Ops (FsSig ℓ Pt)} {O₂ : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {I₁ : Iface (FsSig ℓ Pt) T} {I₂ : Iface (atomicSig ℓ Pt) T} {auxT : Ty (atomicSig ℓ Pt)}
    (M : PureAuxBundle (FsSig ℓ Pt) (atomicSig ℓ Pt) O₁ O₂ I₁ I₂ auxT)
    {Γ : List (Ty (FsSig ℓ Pt))}
    (hE : Expr O₁ Γ (FsHsRaw ℓ Pt)) (iE : Expr O₁ Γ .nat)
    (ρ : Env (mapCtx M.fSort auxT Γ))
    (hNone : ((compilePureAuxExpr M hE).eval ρ).2.2.2.1 ((compilePureAuxExpr M iE).eval ρ) = none) :
    (compilePureAuxExpr M (mbHsGetBookAt hE iE)).eval ρ = (false, 0, []) := by
  dsimp only [mbHsGetBookAt, mbHsBook, compilePureAuxExpr, Expr.eval, Expr.v0, mapVarAux]
  rw [hNone]

theorem eval_mbHsGetBookAt_some {ℓ : ℕ} {Pt : Type}
    {O₁ : Ops (FsSig ℓ Pt)} {O₂ : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {I₁ : Iface (FsSig ℓ Pt) T} {I₂ : Iface (atomicSig ℓ Pt) T} {auxT : Ty (atomicSig ℓ Pt)}
    (M : PureAuxBundle (FsSig ℓ Pt) (atomicSig ℓ Pt) O₁ O₂ I₁ I₂ auxT)
    {Γ : List (Ty (FsSig ℓ Pt))}
    (hE : Expr O₁ Γ (FsHsRaw ℓ Pt)) (iE : Expr O₁ Γ .nat)
    (ρ : Env (mapCtx M.fSort auxT Γ)) {b : _}
    (hSome : ((compilePureAuxExpr M hE).eval ρ).2.2.2.1 ((compilePureAuxExpr M iE).eval ρ) = some b) :
    (compilePureAuxExpr M (mbHsGetBookAt hE iE)).eval ρ = b := by
  dsimp only [mbHsGetBookAt, mbHsBook, compilePureAuxExpr, Expr.eval, Expr.v0, mapVarAux]
  rw [hSome]; rfl

theorem eval_mbHsSetBookAt {ℓ : ℕ} {Pt : Type}
    {O₁ : Ops (FsSig ℓ Pt)} {O₂ : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {I₁ : Iface (FsSig ℓ Pt) T} {I₂ : Iface (atomicSig ℓ Pt) T} {auxT : Ty (atomicSig ℓ Pt)}
    (M : PureAuxBundle (FsSig ℓ Pt) (atomicSig ℓ Pt) O₁ O₂ I₁ I₂ auxT)
    {Γ : List (Ty (FsSig ℓ Pt))}
    (hE : Expr O₁ Γ (FsHsRaw ℓ Pt)) (iE : Expr O₁ Γ .nat)
    (bE : Expr O₁ Γ (FsBookEntRaw ℓ Pt))
    (ρ : Env (mapCtx M.fSort auxT Γ)) :
    (compilePureAuxExpr M (mbHsSetBookAt hE iE bE)).eval ρ =
      (let h := (compilePureAuxExpr M hE).eval ρ
       let sIdx' := (compilePureAuxExpr M iE).eval ρ
       let entry := (compilePureAuxExpr M bE).eval ρ
       (h.1, h.2.1, h.2.2.1, Function.update h.2.2.2.1 sIdx' (some entry), h.2.2.2.2)) := by
  dsimp only [mbHsSetBookAt, mbHsMk, mbHsCache, mbHsTableTbl, mbHsSessionsTbl, mbHsBook,
    mbHsLfWin, compilePureAuxExpr, Expr.eval, Expr.v0, Expr.v1, Expr.v2, mapVarAux]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl)))
  funext j
  by_cases hj : j = (compilePureAuxExpr M iE).eval ρ <;> simp [hj, Function.update]

theorem exprFitsW_cGsMk {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {O₁ : Ops (FsSig ℓ Pt)} {O₂ : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {I₁ : Iface (FsSig ℓ Pt) T} {I₂ : Iface (atomicSig ℓ Pt) T} {auxT : Ty (atomicSig ℓ Pt)}
    (M : PureAuxBundle (FsSig ℓ Pt) (atomicSig ℓ Pt) O₁ O₂ I₁ I₂ auxT)
    {Γ : List (Ty (FsSig ℓ Pt))}
    (e1 : Expr O₁ Γ (.prod (FsVpRaw ℓ Pt) (FsVpRaw ℓ Pt)))
    (e2 e3 : Expr O₁ Γ .bool) (e4 e5 : Expr O₁ Γ (.prod .nat .nat))
    (e6 : Expr O₁ Γ (.opt .nat)) (e7 : Expr O₁ Γ (.list (FsRecRaw ℓ Pt)))
    (e8 : Expr O₁ Γ (.list CryptoGames.SM.posTy))
    (e9 : Expr O₁ Γ (.prod (.tbl (.tbl .bool)) (.tbl (.tbl .bool))))
    (e10 : Expr O₁ Γ (.prod (.tbl .nat) (.tbl .nat)))
    (e11 : Expr O₁ Γ (.list .nat)) (e12 : Expr O₁ Γ (.list (.prod .bool .nat)))
    (ρ : Env (mapCtx M.fSort auxT Γ))
    (h1 : exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M e1) ρ)
    (h2 : exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M e2) ρ)
    (h3 : exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M e3) ρ)
    (h4 : exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M e4) ρ)
    (h5 : exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M e5) ρ)
    (h6 : exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M e6) ρ)
    (h7 : exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M e7) ρ)
    (h8 : exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M e8) ρ)
    (h9 : exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M e9) ρ)
    (h10 : exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M e10) ρ)
    (h11 : exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M e11) ρ)
    (h12 : exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M e12) ρ) :
    exprFitsW w (aEnc ℓ Pt)
      (compilePureAuxExpr M (cGsMk e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12)) ρ :=
  ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

theorem eval_cGsMk {ℓ : ℕ} {Pt : Type}
    {O₁ : Ops (FsSig ℓ Pt)} {O₂ : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {I₁ : Iface (FsSig ℓ Pt) T} {I₂ : Iface (atomicSig ℓ Pt) T} {auxT : Ty (atomicSig ℓ Pt)}
    (M : PureAuxBundle (FsSig ℓ Pt) (atomicSig ℓ Pt) O₁ O₂ I₁ I₂ auxT)
    {Γ : List (Ty (FsSig ℓ Pt))}
    (e1 : Expr O₁ Γ (.prod (FsVpRaw ℓ Pt) (FsVpRaw ℓ Pt)))
    (e2 e3 : Expr O₁ Γ .bool) (e4 e5 : Expr O₁ Γ (.prod .nat .nat))
    (e6 : Expr O₁ Γ (.opt .nat)) (e7 : Expr O₁ Γ (.list (FsRecRaw ℓ Pt)))
    (e8 : Expr O₁ Γ (.list CryptoGames.SM.posTy))
    (e9 : Expr O₁ Γ (.prod (.tbl (.tbl .bool)) (.tbl (.tbl .bool))))
    (e10 : Expr O₁ Γ (.prod (.tbl .nat) (.tbl .nat)))
    (e11 : Expr O₁ Γ (.list .nat)) (e12 : Expr O₁ Γ (.list (.prod .bool .nat)))
    (ρ : Env (mapCtx M.fSort auxT Γ)) :
    (compilePureAuxExpr M (cGsMk e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12)).eval ρ =
      ((compilePureAuxExpr M e1).eval ρ, (compilePureAuxExpr M e2).eval ρ,
       (compilePureAuxExpr M e3).eval ρ, (compilePureAuxExpr M e4).eval ρ,
       (compilePureAuxExpr M e5).eval ρ, (compilePureAuxExpr M e6).eval ρ,
       (compilePureAuxExpr M e7).eval ρ, (compilePureAuxExpr M e8).eval ρ,
       (compilePureAuxExpr M e9).eval ρ, (compilePureAuxExpr M e10).eval ρ,
       (compilePureAuxExpr M e11).eval ρ, (compilePureAuxExpr M e12).eval ρ) := rfl

theorem eval_cGsMk_fields {ℓ : ℕ} {Pt : Type}
    {O₁ : Ops (FsSig ℓ Pt)} {O₂ : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {I₁ : Iface (FsSig ℓ Pt) T} {I₂ : Iface (atomicSig ℓ Pt) T} {auxT : Ty (atomicSig ℓ Pt)}
    (M : PureAuxBundle (FsSig ℓ Pt) (atomicSig ℓ Pt) O₁ O₂ I₁ I₂ auxT)
    {Γ : List (Ty (FsSig ℓ Pt))} (e : Expr O₁ Γ (FsGsRaw ℓ Pt))
    (e12 : Expr O₁ Γ (.list (.prod .bool .nat))) (ρ : Env (mapCtx M.fSort auxT Γ)) :
    (compilePureAuxExpr M (cGsMk (cGsSt e) (cGsB e) (cGsWin e) (cGsEpoch e) (cGsIdx e)
      (cGsTL e) (cGsTrans e) (cGsChall e) (cGsComp e) (cGsMaxAcc e) (cGsLeaks e) e12)).eval ρ =
      (let v := (compilePureAuxExpr M e).eval ρ
       (v.1, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2.1, v.2.2.2.2.2.1,
        v.2.2.2.2.2.2.1, v.2.2.2.2.2.2.2.1, v.2.2.2.2.2.2.2.2.1, v.2.2.2.2.2.2.2.2.2.1,
        v.2.2.2.2.2.2.2.2.2.2.1, (compilePureAuxExpr M e12).eval ρ)) := rfl

end PureAuxHelpers

/-! ## §4. Shared Multi-Bucket Pure `SessOK` Certificates -/

section MultiBucketPure

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {idOf : Party → IdentityKey} {hw0 : 0 < w}
  {Ans : FsAnsPred ℓ w Pt C K Dh encPt encT decT lam hw0}
  {Wd : FsSiteD ℓ w Pt C K Dh encPt encT decT lam hw0}

theorem liftReE_pureAux_op {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface S₁ T₁} {I₂ : Iface (atomicSig ℓ Pt) T₁} {auxT : Ty (atomicSig ℓ Pt)}
    (M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁ I₂ auxT)
    {Γ : List (Ty S₁)} (o : O₁.Op) {a : Expr O₁ Γ (O₁.dom o)}
    {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {Qa : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort (O₁.dom o)).denote → Prop}
    {Pop : Env [mapTy M.fSort (O₁.dom o), auxT] → Prop}
    {Qop : Env [mapTy M.fSort (O₁.dom o), auxT] → (mapTy M.fSort (O₁.cod o)).denote → Prop}
    {Ba Bop : ℕ}
    (ha : SessOK w (aEnc ℓ Pt) Ans Wd P
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr M a))
      Qa Ba)
    (hpre : ∀ ρ x, P ρ → Qa ρ x →
      Pop (.cons x (.cons (ρ.get (auxVar M.fSort auxT Γ)) .nil)))
    (hop : SessOK w (aEnc ℓ Pt) Ans Wd Pop
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (M.opMacro o))
      Qop Bop) :
    SessOK w (aEnc ℓ Pt) Ans Wd P
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr M (.op o a)))
      (fun ρ y => ∃ x, Qa ρ x ∧
        Qop (.cons x (.cons (ρ.get (auxVar M.fSort auxT Γ)) .nil)) y)
      (Ba + Bop) := by
  change SessOK w (aEnc ℓ Pt) Ans Wd P
    (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      (.letE (compilePureAuxExpr M a) (callPureMacroAux M.fSort auxT Γ (M.opMacro o)))) _ _
  exact liftReE_letE ha
    ((liftReE_callPureMacroAux M.fSort auxT Γ hop).conseq
      (fun ρ' h => hpre (envTl ρ') (envHd ρ') h.1 h.2)
      (fun ρ' y h hy => ⟨envHd ρ', h.2, hy⟩) le_rfl)

theorem pbaTableLookupE_ok {B0 L : ℕ} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface (FsSig ℓ Pt) T₁} {I₂ : Iface (atomicSig ℓ Pt) T₁}
    {sampM : (s : I₁.smp.Samp) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₂
        [mapTy (fSortCKA ℓ Pt) (I₁.smp.sDom s), .prod IdKey IdKey]
        (mapTy (fSortCKA ℓ Pt) (I₁.smp.sTy s))}
    {queryM : (g : I₁.Tag) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₂
        [mapTy (fSortCKA ℓ Pt) (I₁.dom g), .prod IdKey IdKey]
        (mapTy (fSortCKA ℓ Pt) (I₁.cod g))}
    (hL : Fits w L)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 Wd)
    {Γ : List (Ty (FsSig ℓ Pt))}
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    (tblE : Expr (FsOO ℓ Pt C Dh encPt encT idOf lam B0) Γ (.list (.prod (.base .i) (.base .k))))
    (ikE : Expr (FsOO ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .i))
    (htbl : SessOK w (aEnc ℓ Pt) Ans Wd P
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM) tblE))
      (fun _ _ => True) 0)
    (hik : SessOK w (aEnc ℓ Pt) Ans Wd P
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM) ikE))
      (fun _ _ => True) 0) :
    let M := mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM
    SessOK w (aEnc ℓ Pt) Ans Wd P
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr M (pbaTableLookupE L tblE ikE)))
      (fun _ _ => True) (L * qb.qPtEq) := by
  intro M
  have hArg := (liftReE_pair htbl hik).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add 0).le
  dsimp only [pbaTableLookupE, compilePureAuxExpr]
  refine (liftReE_letE (Qb := fun _ _ => True) hArg ?_).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le
  refine (liftReE_foldrB (A := Ans) (Wd := Wd) L (el := .fst (.var .zero)) (ez := .none)
    (Bl := 0) (Bz := 0) (Bf := qb.qPtEq) (ElemOK := fun _ _ => True) (Inv := fun _ _ _ => True)
    hL (fun j hj => fits_mono hj hL)
    ((liftReE_fst (liftReE_var _ .zero)).conseq (fun _ h => h) (fun _ _ _ _ _ _ => trivial) le_rfl)
    ((liftReE_none _).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
    fun j _ => ?_).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
  let Pstep : Env (mapCtx M.fSort (.prod IdKey IdKey)
      (.prod (.base .i) (.base .k) :: .opt (.base .k) ::
        .prod (.list (.prod (.base .i) (.base .k))) (.base .i) :: Γ)) → Prop :=
    fun ρ => (P (envTl (envTl (envTl ρ))) ∧ True) ∧ True ∧ True
  exact (liftReE_ite (P := Pstep) (Q := fun _ _ => True) (Bbody := 0)
    ((liftReE_pureAux_op M CKAOp.eqI (a := Expr.pair (.snd .v2) (.fst .v0))
      (Qa := fun _ _ => True) (Pop := fun _ => True) (Qop := fun _ _ => True)
      ((liftReE_pair (liftReE_snd (liftReE_var Pstep (.succ (.succ .zero))))
        (liftReE_fst (liftReE_var Pstep .zero))).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add 0).le)
      (fun _ _ _ _ => trivial) (eqPtExpr_ok (A := Ans) qb _)).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le)
    ((liftReE_some (liftReE_snd (liftReE_var Pstep .zero))).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
    ((liftReE_var Pstep (.succ .zero)).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.add_zero _).le

theorem sessionsMemBucketE_ok {B0 L : ℕ} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface (FsSig ℓ Pt) T₁} {I₂ : Iface (atomicSig ℓ Pt) T₁}
    {sampM : (s : I₁.smp.Samp) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₂
        [mapTy (fSortCKA ℓ Pt) (I₁.smp.sDom s), .prod IdKey IdKey]
        (mapTy (fSortCKA ℓ Pt) (I₁.smp.sTy s))}
    {queryM : (g : I₁.Tag) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₂
        [mapTy (fSortCKA ℓ Pt) (I₁.dom g), .prod IdKey IdKey]
        (mapTy (fSortCKA ℓ Pt) (I₁.cod g))}
    (hL : Fits w L)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 Wd)
    {Γ : List (Ty (FsSig ℓ Pt))}
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    (sesE : Expr (FsOO ℓ Pt C Dh encPt encT idOf lam B0) Γ (.list (.base .i)))
    (ikE : Expr (FsOO ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .i))
    (hses : SessOK w (aEnc ℓ Pt) Ans Wd P
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM) sesE))
      (fun _ _ => True) 0)
    (hik : SessOK w (aEnc ℓ Pt) Ans Wd P
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM) ikE))
      (fun _ _ => True) 0) :
    let M := mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM
    SessOK w (aEnc ℓ Pt) Ans Wd P
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr M (sessionsMemBucketE L sesE ikE)))
      (fun _ _ => True) (L * qb.qPtEq) := by
  intro M
  have hArg := (liftReE_pair hses hik).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add 0).le
  dsimp only [sessionsMemBucketE, compilePureAuxExpr]
  refine (liftReE_letE (Qb := fun _ _ => True) hArg ?_).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le
  refine (liftReE_foldrB (A := Ans) (Wd := Wd) L (el := .fst (.var .zero)) (ez := .bool false)
    (Bl := 0) (Bz := 0) (Bf := qb.qPtEq) (ElemOK := fun _ _ => True) (Inv := fun _ _ _ => True)
    hL (fun j hj => fits_mono hj hL)
    ((liftReE_fst (liftReE_var _ .zero)).conseq (fun _ h => h) (fun _ _ _ _ _ _ => trivial) le_rfl)
    ((liftReE_bool _ false).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
    fun j _ => ?_).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
  let Pstep : Env (mapCtx M.fSort (.prod IdKey IdKey)
      (.base .i :: .bool :: .prod (.list (.base .i)) (.base .i) :: Γ)) → Prop :=
    fun ρ => (P (envTl (envTl (envTl ρ))) ∧ True) ∧ True ∧ True
  exact (liftReE_ite (P := Pstep) (Q := fun _ _ => True) (Bbody := 0)
    ((liftReE_pureAux_op M CKAOp.eqI (a := Expr.pair .v0 (.snd .v2))
      (Qa := fun _ _ => True) (Pop := fun _ => True) (Qop := fun _ _ => True)
      ((liftReE_pair (liftReE_var Pstep .zero)
        (liftReE_snd (liftReE_var Pstep (.succ (.succ .zero))))).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add 0).le)
      (fun _ _ _ _ => trivial) (eqPtExpr_ok (A := Ans) qb _)).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le)
    ((liftReE_bool Pstep true).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
    ((liftReE_var Pstep (.succ .zero)).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.add_zero _).le

theorem sessionsIdxOfBucketE_ok {B0 L : ℕ} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface (FsSig ℓ Pt) T₁} {I₂ : Iface (atomicSig ℓ Pt) T₁}
    {sampM : (s : I₁.smp.Samp) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₂
        [mapTy (fSortCKA ℓ Pt) (I₁.smp.sDom s), .prod IdKey IdKey]
        (mapTy (fSortCKA ℓ Pt) (I₁.smp.sTy s))}
    {queryM : (g : I₁.Tag) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₂
        [mapTy (fSortCKA ℓ Pt) (I₁.dom g), .prod IdKey IdKey]
        (mapTy (fSortCKA ℓ Pt) (I₁.cod g))}
    (hL : Fits w L)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 Wd)
    {Γ : List (Ty (FsSig ℓ Pt))}
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    (sesE : Expr (FsOO ℓ Pt C Dh encPt encT idOf lam B0) Γ (.list (.base .i)))
    (ikE : Expr (FsOO ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .i))
    (hses : SessOK w (aEnc ℓ Pt) Ans Wd P
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM) sesE))
      (fun _ _ => True) 0)
    (hik : SessOK w (aEnc ℓ Pt) Ans Wd P
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM) ikE))
      (fun _ _ => True) 0) :
    let M := mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM
    SessOK w (aEnc ℓ Pt) Ans Wd P
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr M (sessionsIdxOfBucketE L sesE ikE)))
      (fun _ (y : ℕ) => y ≤ L) (L * qb.qPtEq) := by
  intro M
  have h0 : Fits w 0 := fits_mono (Nat.zero_le L) hL
  have hArg := (liftReE_pair hses hik).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add 0).le
  dsimp only [sessionsIdxOfBucketE, compilePureAuxExpr]
  refine (liftReE_letE (Qb := fun _ y => y ≤ L) hArg ?_).conseq
    (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le
  refine (liftReE_foldrB (A := Ans) (Wd := Wd) L (el := .fst (.var .zero)) (ez := .nat 0)
    (Bl := 0) (Bz := 0) (Bf := qb.qPtEq) (ElemOK := fun _ _ => True)
    (Inv := fun _ k acc => acc ≤ k)
    hL (fun j hj => fits_mono hj hL)
    ((liftReE_fst (liftReE_var _ .zero)).conseq (fun _ h => h) (fun _ _ _ _ _ _ => trivial) le_rfl)
    (liftReE_nat (A := Ans) (Wd := Wd) _ 0 h0 |>.conseq (fun _ h => h) (fun _ _ _ h => h ▸ le_rfl) le_rfl)
    fun j hj => ?_).conseq (fun _ h => h) (fun _ _ _ ⟨k, hk, hacc⟩ => hacc.trans hk) (by omega)
  have h1 : Fits w 1 := fits_mono (by omega : 1 ≤ L) hL
  let Pstep : Env (mapCtx M.fSort (.prod IdKey IdKey)
      (.base .i :: .nat :: .prod (.list (.base .i)) (.base .i) :: Γ)) → Prop :=
    fun ρ => (P (envTl (envTl (envTl ρ))) ∧ True) ∧ True ∧ envHd (envTl ρ) ≤ j
  exact (liftReE_ite (P := Pstep) (Q := fun _ y => y ≤ j + 1) (Bbody := 0)
    ((liftReE_pureAux_op M CKAOp.eqI (a := Expr.pair .v0 (.snd .v2))
      (Qa := fun _ _ => True) (Pop := fun _ => True) (Qop := fun _ _ => True)
      ((liftReE_pair (liftReE_var Pstep .zero)
        (liftReE_snd (liftReE_var Pstep (.succ (.succ .zero))))).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add 0).le)
      (fun _ _ _ _ => trivial) (eqPtExpr_ok (A := Ans) qb _)).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le)
    (liftReE_nat (A := Ans) (Wd := Wd) Pstep 0 h0 |>.conseq (fun _ h => h) (fun _ _ _ h => h ▸ Nat.zero_le _) le_rfl)
    ((liftReE_add
      (liftReE_var Pstep (.succ .zero))
      (liftReE_nat (A := Ans) (Wd := Wd) Pstep 1 h1)
      (fun ρ x y hp hx hy => by
        have hle : (envHd (envTl ρ) : ℕ) ≤ j := hp.2.2
        have hx' : x = (envHd (envTl ρ) : ℕ) := by
          cases ρ with | cons _ ρ' => cases ρ' with | cons _ _ => exact hx
        have hy' : y = 1 := hy
        subst hx' hy'
        exact fits_mono ((Nat.add_le_add_right hle 1).trans hj) hL)).conseq
      (fun _ h => h)
      (fun ρ _ hp ⟨x, y, hx, hy, hxy⟩ => by
        have hle : (envHd (envTl ρ) : ℕ) ≤ j := hp.2.2
        have hx' : x = (envHd (envTl ρ) : ℕ) := by
          cases ρ with | cons _ ρ' => cases ρ' with | cons _ _ => exact hx
        have hy' : y = 1 := hy
        subst hx' hy' hxy
        exact Nat.add_le_add_right hle 1)
      (Nat.zero_add 0).le)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (Nat.add_zero _).le

theorem sessionsLenBucketE_ok {B0 L : ℕ} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface (FsSig ℓ Pt) T₁} {I₂ : Iface (atomicSig ℓ Pt) T₁}
    {sampM : (s : I₁.smp.Samp) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₂
        [mapTy (fSortCKA ℓ Pt) (I₁.smp.sDom s), .prod IdKey IdKey]
        (mapTy (fSortCKA ℓ Pt) (I₁.smp.sTy s))}
    {queryM : (g : I₁.Tag) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₂
        [mapTy (fSortCKA ℓ Pt) (I₁.dom g), .prod IdKey IdKey]
        (mapTy (fSortCKA ℓ Pt) (I₁.cod g))}
    (hL1 : Fits w (L + 1))
    {Γ : List (Ty (FsSig ℓ Pt))}
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    (sesE : Expr (FsOO ℓ Pt C Dh encPt encT idOf lam B0) Γ (.list (.base .i)))
    (hses : SessOK w (aEnc ℓ Pt) Ans Wd P
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM) sesE))
      (fun _ _ => True) 0) :
    let M := mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM
    SessOK w (aEnc ℓ Pt) Ans Wd P
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr M (sessionsLenBucketE L sesE)))
      (fun _ (y : ℕ) => y ≤ L) 0 := by
  intro M
  have hL : Fits w L := fits_mono (Nat.le_succ L) hL1
  have h0 : Fits w 0 := fits_mono (Nat.zero_le _) hL1
  have h1 : Fits w 1 := fits_mono (by omega : 1 ≤ L + 1) hL1
  dsimp only [sessionsLenBucketE, compilePureAuxExpr]
  refine (liftReE_foldrB (A := Ans) (Wd := Wd) L
    (el := compilePureAuxExpr M sesE) (ez := .nat 0)
    (Bl := 0) (Bz := 0) (Bf := 0) (ElemOK := fun _ _ => True) (Inv := fun _ k acc => acc ≤ k)
    hL (fun j hj => fits_mono hj hL)
    (hses.conseq (fun _ h => h) (fun _ _ _ _ _ _ => trivial) le_rfl)
    (liftReE_nat (A := Ans) (Wd := Wd) _ 0 h0 |>.conseq (fun _ h => h) (fun _ _ _ h => h ▸ le_rfl) le_rfl)
    fun j hj => ?_).conseq (fun _ h => h) (fun _ _ _ ⟨k, hk, hacc⟩ => hacc.trans hk) (by omega)
  let Pstep : Env (mapCtx M.fSort (.prod IdKey IdKey) (.base .i :: .nat :: Γ)) → Prop :=
    fun ρ => P (envTl (envTl ρ)) ∧ True ∧ envHd (envTl ρ) ≤ j
  exact (liftReE_add
    (liftReE_var Pstep (.succ .zero)) (liftReE_nat (A := Ans) (Wd := Wd) Pstep 1 h1)
    (fun ρ x y hp hx hy => by
      have hle : (envHd (envTl ρ) : ℕ) ≤ j := hp.2.2
      have hx' : x = (envHd (envTl ρ) : ℕ) := by
        cases ρ with | cons _ ρ' => cases ρ' with | cons _ _ => exact hx
      have hy' : y = 1 := hy
      subst hx' hy'
      exact fits_mono ((Nat.add_le_add_right hle 1).trans (Nat.le_trans hj (Nat.le_succ L))) hL1)).conseq
    (fun _ h => h)
    (fun ρ _ hp ⟨x, y, hx, hy, hxy⟩ => by
      have hle : (envHd (envTl ρ) : ℕ) ≤ j := hp.2.2
      have hx' : x = (envHd (envTl ρ) : ℕ) := by
        cases ρ with | cons _ ρ' => cases ρ' with | cons _ _ => exact hx
      have hy' : y = 1 := hy
      subst hx' hy' hxy
      exact Nat.add_le_add_right hle 1)
    (Nat.zero_add 0).le

theorem sessionsAppendOneBucketE_ok {B0 L : ℕ} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface (FsSig ℓ Pt) T₁} {I₂ : Iface (atomicSig ℓ Pt) T₁}
    {sampM : (s : I₁.smp.Samp) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₂
        [mapTy (fSortCKA ℓ Pt) (I₁.smp.sDom s), .prod IdKey IdKey]
        (mapTy (fSortCKA ℓ Pt) (I₁.smp.sTy s))}
    {queryM : (g : I₁.Tag) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₂
        [mapTy (fSortCKA ℓ Pt) (I₁.dom g), .prod IdKey IdKey]
        (mapTy (fSortCKA ℓ Pt) (I₁.cod g))}
    (hL1 : Fits w (L + 1))
    {Γ : List (Ty (FsSig ℓ Pt))}
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    (sesE : Expr (FsOO ℓ Pt C Dh encPt encT idOf lam B0) Γ (.list (.base .i)))
    (ikE : Expr (FsOO ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .i))
    (hsNo : noOpExpr sesE = true) (hiNo : noOpExpr ikE = true)
    (hFit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt)
        (compilePureAuxExpr (mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM) sesE) ρ ∧
      exprFitsW w (aEnc ℓ Pt)
        (compilePureAuxExpr (mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM) ikE) ρ) :
    let M := mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM
    SessOK w (aEnc ℓ Pt) Ans Wd P
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr M (sessionsAppendOneBucketE L sesE ikE)))
      (fun ρ (y : List Pt) => y.length ≤ ((compilePureAuxExpr M sesE).eval ρ).length + 1) 0 := by
  intro M
  have hL : Fits w L := fits_mono (Nat.le_succ L) hL1
  have h1 : Fits w 1 := fits_mono (by omega : 1 ≤ L + 1) hL1
  have hfold_len : ∀ (xs z : List Pt),
      (xs.foldr (fun (x : Pt) (acc : List Pt) => x :: acc) z).length = xs.length + z.length := by
    intro xs z; induction xs with
    | nil => simp
    | cons _ tl ih => simp only [List.foldr_cons, List.length_cons, ih]; omega
  refine liftReE_pureAux_noOp M (sessionsAppendOneBucketE L sesE ikE)
    (by simp [sessionsAppendOneBucketE, noOpExpr, Expr.v0, Expr.v1, hsNo, hiNo])
    (fun ρ hp hρ => ⟨hL, (hFit ρ hp hρ).1, ⟨(hFit ρ hp hρ).2, trivial, h1⟩,
      fun j _ hget => ⟨trivial, trivial, ?_⟩⟩)
    (fun ρ _ _ => ?_)
  · have hjlt : j < (((compilePureAuxExpr M sesE).eval ρ).take L).length :=
      (List.getElem?_eq_some_iff.mp hget).1
    have hstep := hfold_len
      (List.drop (j + 1) (((compilePureAuxExpr M sesE).eval ρ).take L))
      [(compilePureAuxExpr M ikE).eval ρ]
    change Fits w
      (((List.drop (j + 1) (((compilePureAuxExpr M sesE).eval ρ).take L)).foldr
        (fun (x : Pt) (acc : List Pt) => x :: acc) [(compilePureAuxExpr M ikE).eval ρ]).length + 1)
    rw [hstep]
    have hle : (List.drop (j + 1) (((compilePureAuxExpr M sesE).eval ρ).take L)).length +
        [(compilePureAuxExpr M ikE).eval ρ].length + 1 ≤ L + 1 := by
      simp only [List.length_drop, List.length_take, List.length_singleton] at hjlt ⊢
      omega
    exact fits_mono hle hL1
  · have htot := hfold_len (((compilePureAuxExpr M sesE).eval ρ).take L)
      [(compilePureAuxExpr M ikE).eval ρ]
    change (((compilePureAuxExpr M sesE).eval ρ).take L |>.foldr
      (fun (x : Pt) (acc : List Pt) => x :: acc) [(compilePureAuxExpr M ikE).eval ρ]).length ≤ _
    rw [htot, List.length_singleton, List.length_take]
    omega

end MultiBucketPure

/-! ## §5. Tactic Macros -/

macro "wire_env" : tactic =>
  `(tactic| repeat first
    | exact isWireOnly_liftEnv1 _
    | exact isWireOnly_liftEnvFst _
    | exact isWireOnly_envInitTop2
    | exact isWireOnly_envTop3
    | exact isWireOnly_envFst2
    | assumption)

macro "aux_eval_simp" : tactic =>
  `(tactic| simp only [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst, compilePureAuxExpr,
    Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, mapVarAux, Env.get])

end Computational.Proofs.WordRAM.Session.AutoSessRestRedFs
