/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.NatRange  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDBase  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDShp  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixSOKBase
import Computational.Proofs.E2E.Dsl.E2EStateRepr
import Computational.Proofs.E2E.Dsl.FreshnessSim
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux
import Computational.Proofs.E2E.Dsl.LocalSessionStep
import Computational.Proofs.E2E.Dsl.LocalSessionStepAux
import Computational.Proofs.E2E.Dsl.M2Interfaces
import Computational.Proofs.E2E.Dsl.M3Interfaces
import Computational.Proofs.E2E.Dsl.PqxdhSim
import Computational.Proofs.E2E.Dsl.PqxdhSimBranches
import Computational.Proofs.E2E.Dsl.PqxdhSimTypes
import Computational.Proofs.E2E.Dsl.StartAndExtSm
import Computational.Proofs.E2E.Dsl.StartAndExtSmAux
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.ReductionDsl.IoCapTables
import Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.NatRangeHooks
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Native.DesSlope
import Computational.Proofs.WordRAM.Native.DesTag
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.SessLay
import Computational.Proofs.WordRAM.Session.OuterDFSimHooks
import Computational.Proofs.WordRAM.Session.SessLiftSOK

/-!
# Freshness, Promotion, External-SM, & PQXDH Helper `SOKPre` Proofs (`HaltedPrefixReachSOKDSubA2`)

Untrusted, proofs only (`Computational/Proofs/`). Part A2 of the `#67` (`COMP-SESS-1`) non-DR
subprogram `SOKPre` proofs: combinators, driver/promotion/freshness/external-SM subprograms, and
shared PQXDH lookup/partner helpers.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDSubA2

open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (E2EPqxdhHooks Ext anyMV beRev beSpkPk bindV bndIkB
  bndPqB bndSpkB caseOptV caseSumV checkProvCFuel e2eInitiatorEntryTy e2eKeyIndStateTy e2eOpkEntryTy
  e2ePrincipalEntryTy e2eRespEntryTy e2eSpkBundleEntryTy eAny eCaseOpt eCaseSum eLet findHonestCFuel
  findMV hdrIkA honestPeerCFuel ieFresh ieOpkHon iePeerIk iePeerSpk ieRev ieSpkHon ieTested
  isAdvRegC isGameOpkCFuel isGameSpkCFuel isNoneE isSomeE koskBundleOkCFuel koskSenderOkCFuel letV
  mkStepAPqxdhHooks optEqByE optMapE optPb32EqE optPow8C orE partnerC partnerRandKeyCFuel peCorr
  peIkPk reRev reSendHon resolveSigPkCFuel sBytes32C sDrKey96C sKemKeyGenC sRandom64C)
open Computational.Proofs.E2E.Dsl.E2EStateRepr (bhBaseMirrorE bhDrvAcceptIkOkE bhDrvInitiateIkOkE
  bhDrvKiQueryOkE bhE2EMirrorE bhNoOpkRespPromotedE bhOpkRespPromotedE drvConsumedOpks drvRevSpks
  e2eInstMetaTy e2eMirrorBaseTy e2eMirrorBundleEntryTy e2eMirrorOpkEntryTy e2eModelInstTy
  kiQueryOkE kqAcceptHdr? kqAsAcceptNoOPK? kqAsAcceptOPK? kqAsCorruptIK? kqAsGenOPK? kqAsGenSPK?
  kqAsInitPrin? kqAsInitiateNoOPK? kqAsInitiateOPK? kqAsRevealDhSecrets? kqAsRevealSpkSk?
  kqAsTestSession? kqInitSend? kqR1 kqR10 kqR11 kqR12 kqR2 kqR3 kqR4 kqR5 kqR6 kqR7 kqR8 kqR9
  krAsAcceptFreshResp? krAsBundleResp? krAsCorrResp? krAsDrKeyResp? krAsHdrResp?
  krAsInitPrinResp? krAsPkResp? krAsSpkSkResp? krR1 krR2 krR3 krR4 krR5 krR6 krR7 krR8 krR9
  mbBundles mbOpks mbPrins optSumLeft? optSumRight? optZipE sumRight?)
open Computational.Proofs.E2E.Dsl.StartAndExtSmAux (bhDrvSessionInitPrinE bhInitRegIdE
  drvSetInstMetaE drvSetInstsAndPausedE hdrEqE miSetGsE optPu32EqE)
open Computational.Proofs.E2E.Dsl.StartAndExtSm (bhE2EDrvInstCleanE bhE2EInstIkACorrE extSmStepC
  filterDeliverE filterInjectE filterSmQueryE forwardExtSmC isBobAcceptSmRE isBobRecvSmQE
  mkDeliverSmQE mkInjectSmQE promoteSlotKC promoteSlotKE)
open Computational.Proofs.E2E.Dsl.M3Interfaces (defaultPrefixCtxE drvSetStE e2eDrvStateTy
  respNotRevealedE)
open Computational.Proofs.E2E.Dsl.M2Interfaces (e2eGsTy)
open Computational.Proofs.E2E.Dsl.FreshnessSim (boolEqE boolXorE drvWonE finishPrefixClampedC gsB
  gsWin isHonestUncorruptedPeerSomeE isKeyIndInitStillFreshE isSpkRevealedE keyIndInitCorrClauseE
  keyIndPartnerE optPow8EqE testedInitSessionsFreshE)
open Computational.Proofs.E2E.Dsl.TablesHonest (e2eCryptoOp e2ePureOp)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixSOKBase (E2EExprS extSmRShp
  pnat1568_val pnat3168_val pnat32_val pnat64_val pqxdhHk sokPre_e2e_and sokPre_e2e_anyB
  sokPre_e2e_boolXorE sokPre_e2e_caseOpt sokPre_e2e_caseSum sokPre_e2e_inl sokPre_e2e_inr
  sokPre_e2e_ite sokPre_e2e_letE sokPre_e2e_not sokPre_e2e_or sokPre_e2e_pair sokPre_e2e_some
  sokPre_projExpr sokPre_sess_anyM sokPre_sess_bind sokPre_sess_caseOpt sokPre_sess_caseSum
  sokPre_sess_findM sokPre_sess_ite wireTightBaseShp_mono wireTightShp_mono)

open scoped BigOperators ENNReal
open _root_.MainSecurity (BitCodec Fits)
open _root_.SignalPqxdh (QueryBudget Setup)
open CryptoVerification.E2E.Costed (e2eOps e2eSig)
open CryptoVerification.E2E.Abstract (sessionIOBound)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (Expr PB Ty atomicE2EOps atomicSig keyIndQT prefixCtxT sidT smQT)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs (drvTy)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux (liftE2EExpr liftSessionComp)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftTy)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv Shp le_refl)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDBase (SOKPre
  sokPre_lift1Comp sokPre_mono sokPre_ret_pair sokPre_sample_e2e_aux)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDShp (PrefixHeadroom
  aExprLin aExprShp drvStepShp e2eCryptoOpShp gsStepShp gsStepShp_mono initEntryStepShp
  instElStepShp kiRespShp mirSendElShp mirStepShp prinEntryStepShp respEntryStepShp shp_zero_le
  sokPre_corrTblE sokPre_filterFoldrB sokPre_listGetOptE sokPre_listSetE sokPre_ret_fst stStepShp
  wireTightBaseShp wireTightShp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD (prefixPauseShp)

section SOKHeadroom
variable {S : Setup} {ℓ qep w n capS : ℕ} {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ}
  {Pt : Type} [BitCodec Pt] [Zero Pt]
  (MP : ModelPrimArgs ℓ Pt) (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt)
  (hcap8ℓ : 18 * ℓ + 2 ^ 26 ≤ capS) (hcapFit : Fits w capS)
include MP H hcap8ℓ hcapFit

private theorem sokPre_e2e_none
    {Γ : List (Ty (e2eSig ℓ))} {a : Ty (e2eSig ℓ)} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {Sa : Shp (liftTy (Pt := Pt) a)} :
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (liftE2EExpr (Pt := Pt)
        (Expr.none (O := e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (Γ := Γ) (t := a))))
      Sa :=
  H.sokPre_e2e MP hcap8ℓ hcapFit trivial (shp_zero_le _ _)

private theorem sokPre_e2e_sumRight?
    {Γ : List (Ty (e2eSig ℓ))} {a c : Ty (e2eSig ℓ)} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {e : E2EExprS ℓ MP Γ (.sum a c)}
    {Sa : Shp (liftTy (Pt := Pt) a)} {Sc : Shp (liftTy (Pt := Pt) c)}
    (he : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) e)) (Sa, Sc)) :
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (liftE2EExpr (Pt := Pt) (sumRight? e)))
      Sc := by
  unfold sumRight?
  exact sokPre_e2e_caseSum he
    (sokPre_e2e_none MP H hcap8ℓ hcapFit)
    (sokPre_e2e_some (sokPre_projExpr rfl (le_refl _ _)))

private theorem sokPre_e2e_optSumLeft?
    {Γ : List (Ty (e2eSig ℓ))} {a c : Ty (e2eSig ℓ)} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {e : E2EExprS ℓ MP Γ (.opt (.sum a c))}
    {Sa : Shp (liftTy (Pt := Pt) a)} {Sc : Shp (liftTy (Pt := Pt) c)}
    (he : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) e)) (Sa, Sc)) :
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (liftE2EExpr (Pt := Pt) (optSumLeft? e)))
      Sa := by
  unfold optSumLeft?
  exact sokPre_e2e_caseOpt he
    (sokPre_e2e_none MP H hcap8ℓ hcapFit)
    (sokPre_e2e_caseSum (sokPre_projExpr rfl (le_refl _ _))
      (sokPre_e2e_some (sokPre_projExpr rfl (le_refl _ _)))
      (sokPre_e2e_none MP H hcap8ℓ hcapFit))

private theorem sokPre_e2e_optSumRight?
    {Γ : List (Ty (e2eSig ℓ))} {a c : Ty (e2eSig ℓ)} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {e : E2EExprS ℓ MP Γ (.opt (.sum a c))}
    {Sa : Shp (liftTy (Pt := Pt) a)} {Sc : Shp (liftTy (Pt := Pt) c)}
    (he : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) e)) (Sa, Sc)) :
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (liftE2EExpr (Pt := Pt) (optSumRight? e)))
      Sc := by
  unfold optSumRight?
  exact sokPre_e2e_caseOpt he
    (sokPre_e2e_none MP H hcap8ℓ hcapFit)
    (sokPre_e2e_caseSum (sokPre_projExpr rfl (le_refl _ _))
      (sokPre_e2e_none MP H hcap8ℓ hcapFit)
      (sokPre_e2e_some (sokPre_projExpr rfl (le_refl _ _))))

private theorem sokPre_e2e_optZipE
    {Γ : List (Ty (e2eSig ℓ))} {a c : Ty (e2eSig ℓ)} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {ea : E2EExprS ℓ MP Γ (.opt a)}
    {ec : E2EExprS ℓ MP Γ (.opt c)}
    {Sa : Shp (liftTy (Pt := Pt) a)} {Sc : Shp (liftTy (Pt := Pt) c)}
    (ha : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) ea)) Sa)
    (hc : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) ec)) Sc) :
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (liftE2EExpr (Pt := Pt) (optZipE ea ec)))
      (Sa, Sc) := by
  unfold optZipE
  dsimp only [eLet, eCaseOpt, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Ext.wk]
  refine sokPre_e2e_letE (sokPre_e2e_pair ha hc) ?_
  refine sokPre_e2e_caseOpt (Sa := Sa) (sokPre_projExpr rfl (le_refl _ _))
    (sokPre_e2e_none MP H hcap8ℓ hcapFit) ?_
  refine sokPre_e2e_caseOpt (Sa := Sc) (sokPre_projExpr rfl (le_refl _ _))
    (sokPre_e2e_none MP H hcap8ℓ hcapFit) ?_
  exact sokPre_e2e_some (sokPre_e2e_pair (sokPre_projExpr rfl (le_refl _ _))
    (sokPre_projExpr rfl (le_refl _ _)))

theorem sokPre_miSetGsE
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)} {u u' : ℕ}
    {dE : E2EExprS ℓ MP Γ
      (e2eModelInstTy S ℓ)}
    {gsE : E2EExprS ℓ MP Γ
      (.opt (e2eGsTy ℓ))}
    (_hu' : u ≤ u')
    (hd : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) dE))
      (instElStepShp S ℓ u Pt))
    (hgs : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) gsE))
      (show Shp (.opt (liftTy (Pt := Pt) (e2eGsTy ℓ)))
        from gsStepShp ℓ u' Pt)) :
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (liftE2EExpr (Pt := Pt)
        (miSetGsE dE gsE)))
      (instElStepShp S ℓ u' Pt) := by
  have hd' : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) dE))
      (instElStepShp S ℓ u' Pt) :=
    sokPre_mono
      (by
        dsimp only [instElStepShp]
        exact ⟨le_refl _ _, ⟨le_refl _ _, ⟨⟨le_rfl, le_rfl⟩,
          ⟨⟨le_rfl, le_rfl⟩, ⟨⟨le_rfl, le_rfl⟩, gsStepShp_mono _hu'⟩⟩⟩⟩⟩)
      hd
  unfold miSetGsE
  dsimp only [eLet, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Ext.wk]
  refine sokPre_e2e_letE (sokPre_e2e_pair hd' hgs) ?_
  exact H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac)
    (by e2e_dsimp_walk; dsimp only [instElStepShp]; exact le_refl _ _)

private theorem sokPre_drvSetInstsAndPausedE
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)} {u : ℕ}
    {σE : E2EExprS ℓ MP Γ
      (e2eDrvStateTy S ℓ)}
    {instsE : E2EExprS ℓ MP Γ
      (.list (e2eModelInstTy S ℓ))}
    {pausedE : E2EExprS ℓ MP Γ .bool}
    (hσ : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) σE))
      (drvStepShp S ℓ Pt qStart (sessionIOBound ℓ qep n) u))
    (hinsts : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) instsE))
      (min (qStart + 1) u, instElStepShp S ℓ u Pt))
    (hpaused : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) pausedE)) ()) :
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (liftE2EExpr (Pt := Pt)
        (drvSetInstsAndPausedE σE instsE pausedE)))
      (drvStepShp S ℓ Pt qStart (sessionIOBound ℓ qep n) u) := by
  unfold drvSetInstsAndPausedE
  dsimp only [eLet, Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvRevAndConsumed,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Ext.wk]
  refine sokPre_e2e_letE
    (Sa := (drvStepShp S ℓ Pt qStart (sessionIOBound ℓ qep n) u,
      ((min (qStart + 1) u, instElStepShp S ℓ u Pt), ())))
    (sokPre_e2e_pair hσ (sokPre_e2e_pair hinsts hpaused)) ?_
  exact H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) (by e2e_dsimp_walk; dsimp only [drvStepShp]; exact le_refl _ _)

private theorem sokPre_drvSetInstMetaE
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)} {u : ℕ}
    {σE : E2EExprS ℓ MP Γ
      (e2eDrvStateTy S ℓ)}
    {metaE : E2EExprS ℓ MP Γ
      (.list (e2eInstMetaTy S ℓ))}
    (hσ : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) σE))
      (drvStepShp S ℓ Pt qStart (sessionIOBound ℓ qep n) u))
    (hmeta : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) metaE))
      (min (qStart + 1) u, wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17)
        (liftTy (Pt := Pt) (e2eInstMetaTy S ℓ)))) :
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (liftE2EExpr (Pt := Pt)
        (drvSetInstMetaE σE metaE)))
      (drvStepShp S ℓ Pt qStart (sessionIOBound ℓ qep n) u) := by
  unfold drvSetInstMetaE
  dsimp only [eLet, Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvRevAndConsumed,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Ext.wk]
  refine sokPre_e2e_letE
    (Sa := (drvStepShp S ℓ Pt qStart (sessionIOBound ℓ qep n) u,
      (min (qStart + 1) u, wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17)
        (liftTy (Pt := Pt) (e2eInstMetaTy S ℓ)))))
    (sokPre_e2e_pair hσ hmeta) ?_
  exact H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) (by e2e_dsimp_walk; dsimp only [drvStepShp]; exact le_refl _ _)

private theorem sokPre_defaultPrefixCtxE
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)} :
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (liftE2EExpr (Pt := Pt)
        (defaultPrefixCtxE
          (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
          (decT := MP.sp.decT) (encT := MP.sp.encT) (Γ := Γ))))
      ((2, 256), ((2, 256), (1, 256))) :=
  H.sokPre_e2e MP hcap8ℓ hcapFit
    (by unfold defaultPrefixCtxE; e2e_lin_tac)
    (by unfold defaultPrefixCtxE; e2e_shp_tac)

theorem sokPre_promoteSlotKHaltedC
    {Γ : List (Ty (atomicSig ℓ Pt))} {ε : AEnv Γ} {qSt u Sk : ℕ}
    {kE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ .nat}
    {idxOptE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.opt .nat)}
    {σE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (drvTy S ℓ Pt)}
    (hqSt : qSt ≤ qStart) (hSk : Sk ≤ qStart)
    (hk : SOKPre w ℓ capS MP H.hw0 ε (.ret kE) Sk)
    (hidx : SOKPre w ℓ capS MP H.hw0 ε (.ret idxOptE) (prefixPauseShp qStart))
    (hσ : SOKPre w ℓ capS MP H.hw0 ε (.ret σE)
      (drvStepShp S ℓ Pt qStart (sessionIOBound ℓ qep n) u)) :
    let drvS := drvStepShp S ℓ Pt qStart (sessionIOBound ℓ qep n) u
    let ctxS : Shp (prefixCtxT (ℓ := ℓ) (Pt := Pt)) := ((2, 256), ((2, 256), (1, 256)))
    SOKPre w ℓ capS MP H.hw0 ε
      (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.promoteSlotKHaltedC qSt kE idxOptE σE)
      ((prefixPauseShp qStart, drvS), (ctxS, (prefixPauseShp qStart, drvS))) := by
  intro drvS ctxS
  dsimp only [drvS, ctxS]
  have hFitIdx : Fits w (Sk + qSt + 1) := H.fits_linear (by omega)
  have hnIO18 := H.hnIO_18
  unfold Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.promoteSlotKHaltedC
    promoteSlotKC
    promoteSlotKE
  refine sokPre_lift1Comp (sokPre_ret_pair hk (sokPre_ret_pair hidx hσ)) ?_
  dsimp only [liftSessionComp, eLet, eCaseOpt, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Ext.wk, Expr.v0]
  refine sokPre_e2e_letE (by e2e_proj_tac) ?_
  refine sokPre_e2e_ite
    (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial)
    ?_
    (sokPre_e2e_inl (by e2e_proj_tac))
  refine sokPre_e2e_caseOpt
    (sokPre_listGetOptE (L := min (qStart + 1) u) (Sel := instElStepShp S ℓ u Pt)
      MP H.hw64 H.hw192 H.hPt512 hcap8ℓ hcapFit hFitIdx
      (by e2e_proj_tac)
      (by e2e_proj_tac))
    ?_ ?_
  · exact sokPre_e2e_inr (sokPre_e2e_pair
      (sokPre_defaultPrefixCtxE MP H hcap8ℓ hcapFit)
      (sokPre_e2e_pair
        (by e2e_proj_tac)
        (sokPre_drvSetInstsAndPausedE MP H hcap8ℓ hcapFit
          (by e2e_proj_tac)
          (by e2e_proj_tac)
          (H.sokPre_e2e MP hcap8ℓ hcapFit trivial trivial))))
  · exact sokPre_e2e_inr (sokPre_e2e_pair
      (by e2e_proj_tac)
      (sokPre_e2e_pair
        (by e2e_proj_tac)
        (sokPre_drvSetInstsAndPausedE MP H hcap8ℓ hcapFit
          (by e2e_proj_tac)
          (sokPre_listSetE (L := min (qStart + 1) u) (Sel := instElStepShp S ℓ u Pt)
            MP H.hw64 H.hw192 H.hPt512 hcap8ℓ hcapFit hFitIdx
            (by e2e_proj_tac)
            (by e2e_proj_tac)
            (sokPre_miSetGsE MP H hcap8ℓ hcapFit le_rfl
              (by e2e_proj_tac)
              (H.sokPre_e2e MP hcap8ℓ hcapFit trivial (shp_zero_le _ _))))
          (H.sokPre_e2e MP hcap8ℓ hcapFit trivial trivial))))

private theorem sokPre_optPow8EqE
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {b₁ b₂ : ℕ}
    {xE yE : E2EExprS ℓ MP Γ
      (.opt (CryptoVerification.E2E.Costed.PB 32))}
    (hx : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) xE))
      (show Shp (.opt (PB 32)) from wireTightBaseShp ℓ b₁ (.pbytes 32)))
    (hy : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) yE))
      (show Shp (.opt (PB 32)) from wireTightBaseShp ℓ b₂ (.pbytes 32)))
    (_hb₁ : b₁ ≤ 9 * sessionIOBound ℓ qep n + 2 ^ 17)
    (_hb₂ : b₂ ≤ 9 * sessionIOBound ℓ qep n + 2 ^ 17) :
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (liftE2EExpr (Pt := Pt)
        (optPow8EqE xE yE)))
      () := by
  have hnIO18 := H.hnIO_18
  unfold optPow8EqE
  dsimp only [eLet, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Ext.wk]
  refine sokPre_e2e_letE (sokPre_e2e_pair hx hy) ?_
  exact H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial

private theorem sokPre_optPu32EqE
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {xE yE : E2EExprS ℓ MP Γ
      (.opt CryptoVerification.E2E.Costed.PU32)}
    (hx : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) xE))
      (show Shp (.opt (_root_.ReductionDsl.PU32 (ℓ := ℓ) (Pt := Pt))) from (1, 32)))
    (hy : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) yE))
      (show Shp (.opt (_root_.ReductionDsl.PU32 (ℓ := ℓ) (Pt := Pt))) from (1, 32))) :
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (liftE2EExpr (Pt := Pt)
        (optPu32EqE xE yE)))
      () := by
  have _hnIO18 := H.hnIO_18
  unfold optPu32EqE
  dsimp only [eLet, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Ext.wk]
  refine sokPre_e2e_letE (sokPre_e2e_pair hx hy) ?_
  exact H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial

private theorem sokPre_keyIndPartnerE
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {sE : E2EExprS ℓ MP Γ
      (e2eInitiatorEntryTy ℓ S)}
    {rE : E2EExprS ℓ MP Γ
      (e2eRespEntryTy ℓ S)}
    (hs : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) sE))
      (initEntryStepShp S ℓ (sessionIOBound ℓ qep n) Pt))
    (hr : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) rE))
      (respEntryStepShp S ℓ (sessionIOBound ℓ qep n) Pt)) :
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (liftE2EExpr (Pt := Pt)
        (keyIndPartnerE sE rE)))
      () := by
  have hnIO18 := H.hnIO_18
  unfold keyIndPartnerE
  dsimp only [eLet, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Ext.wk]
  refine sokPre_e2e_letE (sokPre_e2e_pair hs hr) ?_
  refine sokPre_e2e_and
    (sokPre_e2e_and
      (sokPre_e2e_and
        (sokPre_e2e_and
          (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial)
          (sokPre_optPow8EqE MP H hcap8ℓ hcapFit
            (by e2e_proj_tac) (by e2e_proj_tac) (by omega) (by omega)))
        (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial))
      (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial))
    (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial)

private theorem sokPre_keyIndInitCorrClauseE
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {nId nSpk L₁ L₂ : ℕ}
    {principalsE : E2EExprS ℓ MP Γ
      (.list (.prod .nat e2ePrincipalEntryTy))}
    {spkBundlesE : E2EExprS ℓ MP Γ
      (.list (.prod (.prod .nat .nat) e2eSpkBundleEntryTy))}
    {sE : E2EExprS ℓ MP Γ
      (e2eInitiatorEntryTy ℓ S)}
    (hnId : nId ≤ b.q_total) (hnSpk : nSpk ≤ b.q_total)
    (hp : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) principalsE))
      (L₁, (2 ^ 32, prinEntryStepShp ℓ (sessionIOBound ℓ qep n) Pt)))
    (hbnd : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) spkBundlesE))
      (L₂, ((2 ^ 32, 2 ^ 32), wireTightShp ℓ (2 ^ 32) 0 (9 * sessionIOBound ℓ qep n + 2 ^ 17)
        (liftTy (ℓ := ℓ) (Pt := Pt) e2eSpkBundleEntryTy))))
    (hs : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) sE))
      (initEntryStepShp S ℓ (sessionIOBound ℓ qep n) Pt)) :
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (liftE2EExpr (Pt := Pt)
        (keyIndInitCorrClauseE nId nSpk
          principalsE spkBundlesE sE)))
      () := by
  have hnIO18 := H.hnIO_18
  unfold keyIndInitCorrClauseE
  dsimp only [eLet, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Ext.wk]
  refine sokPre_e2e_letE (sokPre_e2e_pair hp (sokPre_e2e_pair hbnd hs)) ?_
  refine H.sokPre_e2e MP hcap8ℓ hcapFit ?_ trivial
  unfold isHonestUncorruptedPeerSomeE
    isSpkRevealedE
    peIkPk
    peCorr
    beRev
    beSpkPk
    ieFresh
    iePeerIk
    iePeerSpk
    ieSpkHon
    ieOpkHon
  e2e_lin_tac

private theorem sokPre_isKeyIndInitStillFreshE
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {nId nSpk nResp L₁ L₂ L₃ : ℕ}
    {principalsE : E2EExprS ℓ MP Γ
      (.list (.prod .nat e2ePrincipalEntryTy))}
    {spkBundlesE : E2EExprS ℓ MP Γ
      (.list (.prod (.prod .nat .nat) e2eSpkBundleEntryTy))}
    {respE : E2EExprS ℓ MP Γ
      (.list (e2eRespEntryTy ℓ S))}
    {sE : E2EExprS ℓ MP Γ
      (e2eInitiatorEntryTy ℓ S)}
    (hnId : nId ≤ b.q_total) (hnSpk : nSpk ≤ b.q_total) (hnResp : nResp ≤ b.q_total)
    (hp : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) principalsE))
      (L₁, (2 ^ 32, prinEntryStepShp ℓ (sessionIOBound ℓ qep n) Pt)))
    (hbnd : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) spkBundlesE))
      (L₂, ((2 ^ 32, 2 ^ 32), wireTightShp ℓ (2 ^ 32) 0 (9 * sessionIOBound ℓ qep n + 2 ^ 17)
        (liftTy (ℓ := ℓ) (Pt := Pt) e2eSpkBundleEntryTy))))
    (hresp : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) respE))
      (L₃, respEntryStepShp S ℓ (sessionIOBound ℓ qep n) Pt))
    (hs : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) sE))
      (initEntryStepShp S ℓ (sessionIOBound ℓ qep n) Pt)) :
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (liftE2EExpr (Pt := Pt)
        (isKeyIndInitStillFreshE nId nSpk nResp
          principalsE spkBundlesE respE sE)))
      () := by
  have hnRespFit : Fits w nResp := H.fits_linear (by omega)
  unfold isKeyIndInitStillFreshE
  dsimp only [eLet, eAny, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Ext.wk, Ext.refl, Ext.step]
  refine sokPre_e2e_letE (sokPre_e2e_pair hp (sokPre_e2e_pair hbnd (sokPre_e2e_pair hresp hs))) ?_
  refine sokPre_e2e_and
    (sokPre_e2e_and
      (sokPre_keyIndInitCorrClauseE MP H hcap8ℓ hcapFit hnId hnSpk
        (by e2e_proj_tac)
        (by e2e_proj_tac)
        (by e2e_proj_tac))
      (H.sokPre_e2e MP hcap8ℓ hcapFit
        (by unfold ieRev; e2e_lin_tac) trivial))
    (sokPre_e2e_not
      (sokPre_e2e_anyB hnRespFit
        (by e2e_proj_tac)
        (sokPre_e2e_not
          (sokPre_e2e_or
            (sokPre_e2e_not
              (sokPre_keyIndPartnerE MP H hcap8ℓ hcapFit
                (by e2e_proj_tac)
                (by e2e_proj_tac)))
            (H.sokPre_e2e MP hcap8ℓ hcapFit
              (by unfold reSendHon
                    reRev; e2e_lin_tac) trivial)))))

private theorem sokPre_drvWonE
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)} {nInst u : ℕ}
    {σE : E2EExprS ℓ MP Γ
      (e2eDrvStateTy S ℓ)}
    {bE : E2EExprS ℓ MP Γ .bool}
    (hnInstFit : Fits w nInst)
    (hσ : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) σE))
      (drvStepShp S ℓ Pt qStart (sessionIOBound ℓ qep n) u))
    (hbE : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) bE)) ()) :
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (liftE2EExpr (Pt := Pt)
        (drvWonE nInst σE bE)))
      () := by
  unfold drvWonE
  dsimp only [eLet, eAny, eCaseOpt, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Ext.wk, Ext.refl, Ext.step]
  refine sokPre_e2e_letE (sokPre_e2e_pair hσ hbE) ?_
  refine sokPre_e2e_anyB hnInstFit
    (by e2e_proj_tac) ?_
  refine sokPre_e2e_caseOpt
    (by e2e_proj_tac)
    (H.sokPre_e2e MP hcap8ℓ hcapFit trivial trivial)
    (H.sokPre_e2e MP hcap8ℓ hcapFit
      (by unfold boolEqE
            gsB
            gsWin; e2e_lin_tac) trivial)

theorem sokPre_finishPrefixHaltedClampedC {b' : QueryBudget}
    {Γ : List (Ty (atomicSig ℓ Pt))} {ε : AEnv Γ} {u : ℕ}
    {σE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (drvTy S ℓ Pt)}
    {bOutE flipE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ .bool}
    (hb' : b'.q_total ≤ b.q_total)
    (_hu : u ≤ 2 * (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i) + 2)
    (hσ : SOKPre w ℓ capS MP H.hw0 ε (.ret σE)
      (drvStepShp S ℓ Pt qStart (sessionIOBound ℓ qep n) u))
    (hbOut : SOKPre w ℓ capS MP H.hw0 ε (.ret bOutE) ())
    (hflip : SOKPre w ℓ capS MP H.hw0 ε (.ret flipE) ()) :
    SOKPre w ℓ capS MP H.hw0 ε
      (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.finishPrefixHaltedClampedC b' qStart σE bOutE flipE)
      () := by
  have hnSend : Fits w (min b'.q_total S.N_send_tot) := H.fits_linear (by have := Nat.min_le_left b'.q_total S.N_send_tot; omega)
  have hnInst : Fits w (min qStart (min b'.q_total S.N_send_tot)) :=
    H.fits_linear (by have := Nat.min_le_left qStart (min b'.q_total S.N_send_tot); omega)
  have hnIdLe : min b'.q_total S.N_id ≤ b.q_total := (Nat.min_le_left _ _).trans hb'
  have hnSpkLe : min b'.q_total S.N_spk_tot ≤ b.q_total := (Nat.min_le_left _ _).trans hb'
  have hnRecvLe : min b'.q_total S.N_recv_tot ≤ b.q_total := (Nat.min_le_left _ _).trans hb'
  have hnIO18 := H.hnIO_18
  unfold Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.finishPrefixHaltedClampedC
    finishPrefixClampedC
  refine sokPre_lift1Comp (sokPre_ret_pair hσ (sokPre_ret_pair hbOut hflip)) ?_
  dsimp only [Expr.v0, Expr.v1]
  refine sokPre_sess_bind (by e2e_proj_tac) ?_
  refine sokPre_sess_ite
    (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial)
    (H.sokPre_e2e MP hcap8ℓ hcapFit trivial trivial)
    ?_
  refine sokPre_sess_ite ?_ ?_ ?_
  · refine sokPre_e2e_not ?_
    unfold testedInitSessionsFreshE
    dsimp only [eLet, eAny, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Ext.wk, Ext.refl, Ext.step]
    refine sokPre_e2e_letE (by e2e_proj_tac) ?_
    refine sokPre_e2e_not
      (sokPre_e2e_anyB
        (Sl := (min (min b'.q_total S.N_send_tot) (4 * u),
          initEntryStepShp S ℓ (sessionIOBound ℓ qep n) Pt)) hnInst ?_ ?_)
    · exact sokPre_filterFoldrB (L := 4 * u)
        (Sel := initEntryStepShp S ℓ (sessionIOBound ℓ qep n) Pt)
        MP H.hw64 H.hw192 H.hPt512 hcap8ℓ hcapFit (by rfl) (by rfl) hnSend
        (by e2e_proj_tac)
        (fun _ _ => H.sokPre_e2e (Γ := _ :: _ :: _) MP hcap8ℓ hcapFit
          (by unfold ieTested; e2e_lin_tac)
          trivial)
    · exact sokPre_e2e_not
        (sokPre_isKeyIndInitStillFreshE MP H hcap8ℓ hcapFit hnIdLe hnSpkLe hnRecvLe
          (by e2e_proj_tac)
          (by e2e_proj_tac)
          (by e2e_proj_tac)
          (by e2e_proj_tac))
  · refine sokPre_sess_bind (Sa := ())
      (sokPre_sample_e2e_aux MP H.hw64 H.hw192 H.hPt512 hcap8ℓ hcapFit .bool .unit
        trivial trivial trivial) ?_
    exact H.sokPre_e2e MP hcap8ℓ hcapFit
      (by unfold boolXorE; e2e_lin_tac)
      trivial
  · dsimp only [liftSessionComp]
    exact sokPre_e2e_boolXorE
      (sokPre_e2e_ite
        (sokPre_drvWonE MP H hcap8ℓ hcapFit hnInst
          (by e2e_proj_tac)
          (H.sokPre_e2e MP hcap8ℓ hcapFit trivial trivial))
        (H.sokPre_e2e MP hcap8ℓ hcapFit trivial trivial)
        (sokPre_e2e_ite
          (sokPre_drvWonE MP H hcap8ℓ hcapFit hnInst
            (by e2e_proj_tac)
            (H.sokPre_e2e MP hcap8ℓ hcapFit trivial trivial))
          (H.sokPre_e2e MP hcap8ℓ hcapFit trivial trivial)
          (by e2e_proj_tac)))
      (by e2e_proj_tac)

theorem sokPre_bhE2EDrvInstCleanE
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {qSt u Sk nCorr : ℕ}
    {σE : E2EExprS ℓ MP Γ
      (e2eDrvStateTy S ℓ)}
    {kE : E2EExprS ℓ MP Γ .nat}
    (hqSt : qSt ≤ qStart) (hSk : Sk ≤ qStart) (hnCorr : nCorr ≤ b.q_total)
    (hσ : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) σE))
      (drvStepShp S ℓ Pt qStart (sessionIOBound ℓ qep n) u))
    (hk : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) kE)) Sk) :
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (liftE2EExpr (Pt := Pt)
        (bhE2EDrvInstCleanE qSt nCorr σE kE)))
      () := by
  have hFitIdx : Fits w (Sk + qSt + 1) := H.fits_linear (by omega)
  have hSid := H.hS_id; have hSrecv := H.hS_recv; have hnIO18 := H.hnIO_18
  unfold bhE2EDrvInstCleanE
  dsimp only [eLet, eCaseOpt, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Ext.wk]
  refine sokPre_e2e_letE (sokPre_e2e_pair hσ hk) ?_
  refine sokPre_e2e_caseOpt
    (sokPre_listGetOptE (L := min (qStart + 1) u) (Sel := instElStepShp S ℓ u Pt)
      MP H.hw64 H.hw192 H.hPt512 hcap8ℓ hcapFit hFitIdx
      (by e2e_proj_tac)
      (by e2e_proj_tac))
    (H.sokPre_e2e MP hcap8ℓ hcapFit trivial trivial) ?_
  refine sokPre_e2e_caseOpt
    (sokPre_listGetOptE (L := min (qStart + 1) u)
      (Sel := wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17)
        (liftTy (Pt := Pt) (e2eInstMetaTy S ℓ)))
      MP H.hw64 H.hw192 H.hPt512 hcap8ℓ hcapFit hFitIdx
      (by e2e_proj_tac)
      (by e2e_proj_tac))
    (H.sokPre_e2e MP hcap8ℓ hcapFit trivial trivial) ?_
  refine H.sokPre_e2e MP hcap8ℓ hcapFit ?_ trivial
  unfold respNotRevealedE
    bhDrvSessionInitPrinE
  e2e_lin_tac

theorem sokPre_bhE2EInstIkACorrE
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {u nCorr nPrins : ℕ}
    {σE : E2EExprS ℓ MP Γ
      (e2eDrvStateTy S ℓ)}
    {dE : E2EExprS ℓ MP Γ
      (e2eModelInstTy S ℓ)}
    (hnCorr : nCorr ≤ b.q_total) (hnPrins : nPrins ≤ b.q_total)
    (hσ : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) σE))
      (drvStepShp S ℓ Pt qStart (sessionIOBound ℓ qep n) u))
    (hd : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) dE))
      (instElStepShp S ℓ u Pt)) :
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (liftE2EExpr (Pt := Pt)
        (bhE2EInstIkACorrE nCorr nPrins σE dE)))
      () := by
  have hnCorrFit : Fits w nCorr := H.fits_linear (by omega)
  have hnPrinsFit : Fits w nPrins := H.fits_linear (by omega)
  have hSid := H.hS_id; have hnIO18 := H.hnIO_18
  unfold bhE2EInstIkACorrE
  dsimp only [eLet, eAny, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Ext.wk, Ext.refl, Ext.step]
  refine sokPre_e2e_letE (sokPre_e2e_pair hσ hd) ?_
  refine sokPre_e2e_letE
    (sokPre_corrTblE (L := 2 * u) MP H hcap8ℓ hcapFit (by rfl) hnCorrFit
      (by e2e_proj_tac)) ?_
  refine sokPre_e2e_or
    (H.sokPre_e2e MP hcap8ℓ hcapFit
      (by unfold bhDrvSessionInitPrinE; e2e_lin_tac)
      trivial)
    (sokPre_e2e_anyB hnPrinsFit
      (by e2e_proj_tac)
      (H.sokPre_e2e MP hcap8ℓ hcapFit
        (by unfold hdrIkA; e2e_lin_tac) trivial))

private theorem sokPre_hdrEqE
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {b₁ b₂ : ℕ}
    {aE bE : E2EExprS ℓ MP Γ
      CryptoVerification.E2E.Costed.hdrT}
    (ha : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) aE))
      (wireTightShp ℓ (2 ^ 32) 0 b₁ (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.hdrT)))
    (hb : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) bE))
      (wireTightShp ℓ (2 ^ 32) 0 b₂ (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.hdrT)))
    (_hb₁ : b₁ ≤ 9 * sessionIOBound ℓ qep n + 2 ^ 17)
    (_hb₂ : b₂ ≤ 9 * sessionIOBound ℓ qep n + 2 ^ 17) :
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (liftE2EExpr (Pt := Pt)
        (hdrEqE aE bE)))
      () := by
  have hnIO18 := H.hnIO_18
  unfold hdrEqE
  dsimp only [eLet, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Ext.wk]
  refine sokPre_e2e_letE (sokPre_e2e_pair ha hb) ?_
  refine sokPre_e2e_and
    (sokPre_e2e_and
      (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial)
      (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial))
    (sokPre_e2e_and
      (sokPre_e2e_and
        (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial)
        (sokPre_optPu32EqE MP H hcap8ℓ hcapFit (by e2e_proj_tac) (by e2e_proj_tac)))
      (sokPre_e2e_and
        (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial)
        (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial)))

end SOKHeadroom

private theorem sokPre_mkDeliverSmQE {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)} {bCap : ℕ}
    {pE : E2EExprS ℓ MP Γ .bool}
    {cE : E2EExprS ℓ MP Γ
      (CryptoVerification.E2E.Costed.B 32)}
    (hp : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) pE)) ())
    (hc : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) cE))
      (wireTightBaseShp ℓ bCap (.bytes 32))) :
    SOKPre w ℓ capS MP hw0 ε
      (.ret (liftE2EExpr (Pt := Pt)
        (mkDeliverSmQE pE cE)))
      (wireTightShp ℓ (2 ^ 32) 0 bCap (smQT (ℓ := ℓ) (Pt := Pt))) :=
  sokPre_e2e_inr (sokPre_e2e_inr (sokPre_e2e_inl (sokPre_e2e_pair hp hc)))

private theorem sokPre_mkInjectSmQE {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)} {bCap : ℕ}
    {pE : E2EExprS ℓ MP Γ .bool}
    {cE : E2EExprS ℓ MP Γ
      (CryptoVerification.E2E.Costed.B 32)}
    (hp : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) pE)) ())
    (hc : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) cE))
      (wireTightBaseShp ℓ bCap (.bytes 32))) :
    SOKPre w ℓ capS MP hw0 ε
      (.ret (liftE2EExpr (Pt := Pt)
        (mkInjectSmQE pE cE)))
      (wireTightShp ℓ (2 ^ 32) 0 bCap (smQT (ℓ := ℓ) (Pt := Pt))) :=
  sokPre_e2e_inr (sokPre_e2e_inr (sokPre_e2e_inr (sokPre_e2e_inl (sokPre_e2e_pair hp hc))))

private theorem sokPre_parsePreKeyWireE {S : Setup} {ℓ qep w n capS : ℕ}
    {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (MP : ModelPrimArgs ℓ Pt)
    (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt)
    (hcap8ℓ : 18 * ℓ + 2 ^ 26 ≤ capS) (hcapFit : Fits w capS)
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)} {u : ℕ} :
    SOKPre w ℓ capS MP H.hw0
      (show AEnv (liftCtx (Pt := Pt)
        (.prod (e2eModelInstTy S ℓ)
          (.prod (e2eInstMetaTy S ℓ)
            (.prod .bool (CryptoVerification.E2E.Costed.B 32))) :: Γ)) from
        .cons (instElStepShp S ℓ u Pt,
          (wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17)
            (liftTy (Pt := Pt) (e2eInstMetaTy S ℓ)),
           ((), wireTightBaseShp ℓ (sessionIOBound ℓ qep n) (.bytes 32)))) ε)
      (.ret (liftE2EExpr (Pt := Pt)
        (e2ePureOp
          (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
          (Γ := .prod (e2eModelInstTy S ℓ)
            (.prod (e2eInstMetaTy S ℓ)
              (.prod .bool (CryptoVerification.E2E.Costed.B 32))) :: Γ)
          .parsePreKeyWire (.snd (.snd (.snd .v0))))))
      (show Shp (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.E2EPureOp.parsePreKeyWire.cod ℓ)) from
        ((1, 32), (wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17)
          (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.hdrT),
          wireTightBaseShp ℓ (sessionIOBound ℓ qep n) (.bytes 32)))) := by
  have hnIO18 := H.hnIO_18
  exact H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) (by e2e_shp_tac)

private theorem sokPre_isSomeParsePreKeyWireE {S : Setup} {ℓ qep w n capS : ℕ}
    {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (MP : ModelPrimArgs ℓ Pt)
    (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt)
    (hcap8ℓ : 18 * ℓ + 2 ^ 26 ≤ capS) (hcapFit : Fits w capS)
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)} {u : ℕ} :
    SOKPre w ℓ capS MP H.hw0
      (show AEnv (liftCtx (Pt := Pt)
        (.prod (e2eModelInstTy S ℓ)
          (.prod (e2eInstMetaTy S ℓ)
            (.prod .bool (CryptoVerification.E2E.Costed.B 32))) :: Γ)) from
        .cons (instElStepShp S ℓ u Pt,
          (wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17)
            (liftTy (Pt := Pt) (e2eInstMetaTy S ℓ)),
           ((), wireTightBaseShp ℓ (sessionIOBound ℓ qep n) (.bytes 32)))) ε)
      (.ret (liftE2EExpr (Pt := Pt)
        (isSomeE
          (e2ePureOp
            (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
            (Γ := .prod (e2eModelInstTy S ℓ)
              (.prod (e2eInstMetaTy S ℓ)
                (.prod .bool (CryptoVerification.E2E.Costed.B 32))) :: Γ)
            .parsePreKeyWire (.snd (.snd (.snd .v0)))))))
      (show Shp (liftTy (Pt := Pt) .bool) from ()) := by
  unfold isSomeE
  dsimp only [eCaseOpt]
  exact sokPre_e2e_caseOpt (sokPre_parsePreKeyWireE (u := u) MP H hcap8ℓ hcapFit)
    (H.sokPre_e2e MP hcap8ℓ hcapFit trivial trivial)
    (H.sokPre_e2e MP hcap8ℓ hcapFit trivial trivial)

section SOKHeadroom
variable {S : Setup} {ℓ qep w n capS : ℕ} {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ}
  {Pt : Type} [BitCodec Pt] [Zero Pt]
  (MP : ModelPrimArgs ℓ Pt) (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt)
  (hcap8ℓ : 18 * ℓ + 2 ^ 26 ≤ capS) (hcapFit : Fits w capS)
include MP H hcap8ℓ hcapFit

private theorem sokPre_filterDeliverE
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)} {u : ℕ}
    {dE : E2EExprS ℓ MP Γ
      (e2eModelInstTy S ℓ)}
    {imE : E2EExprS ℓ MP Γ
      (e2eInstMetaTy S ℓ)}
    {pcE : E2EExprS ℓ MP Γ
      (.prod .bool (CryptoVerification.E2E.Costed.B 32))}
    (hd : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) dE))
      (instElStepShp S ℓ u Pt))
    (him : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) imE))
      (wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17)
        (liftTy (Pt := Pt) (e2eInstMetaTy S ℓ))))
    (hpc : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) pcE))
      ((), wireTightBaseShp ℓ (sessionIOBound ℓ qep n) (.bytes 32))) :
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (liftE2EExpr (Pt := Pt)
        (filterDeliverE dE imE pcE)))
      (wireTightShp ℓ (2 ^ 32) 0 (sessionIOBound ℓ qep n) (smQT (ℓ := ℓ) (Pt := Pt))) := by
  have hSid := H.hS_id; have hnIO18 := H.hnIO_18
  unfold filterDeliverE
  dsimp only [eLet, eCaseOpt, optMapE, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Ext.wk]
  refine sokPre_e2e_letE (sokPre_e2e_pair hd (sokPre_e2e_pair him hpc)) ?_
  refine sokPre_e2e_ite
    (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial)
    (sokPre_e2e_ite
      (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial)
      (sokPre_e2e_caseOpt (Sa := wireTightBaseShp ℓ (sessionIOBound ℓ qep n) (.bytes 32))
        (H.sokPre_e2e MP hcap8ℓ hcapFit
          (by unfold bhInitRegIdE
                bhDrvSessionInitPrinE; e2e_lin_tac)
          (by e2e_shp_tac))
        (H.sokPre_e2e MP hcap8ℓ hcapFit trivial (shp_zero_le _ _))
        (sokPre_e2e_some (sokPre_mkDeliverSmQE
          (H.sokPre_e2e MP hcap8ℓ hcapFit trivial trivial) (by e2e_proj_tac))))
      (sokPre_e2e_caseOpt
        (Sa := ((1, 32), (wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17)
          (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.hdrT),
          wireTightBaseShp ℓ (sessionIOBound ℓ qep n) (.bytes 32))))
        (sokPre_parsePreKeyWireE (u := u) MP H hcap8ℓ hcapFit)
        (sokPre_e2e_some (sokPre_mkDeliverSmQE
          (H.sokPre_e2e MP hcap8ℓ hcapFit trivial trivial) (by e2e_proj_tac)))
        (sokPre_e2e_ite
          (sokPre_hdrEqE (b₁ := 2 ^ 17) (b₂ := 2 ^ 17) MP H hcap8ℓ hcapFit
            (by e2e_proj_tac)
            (by e2e_proj_tac)
            (by omega) (by omega))
          (sokPre_e2e_some (sokPre_mkDeliverSmQE
            (H.sokPre_e2e MP hcap8ℓ hcapFit trivial trivial) (by e2e_proj_tac)))
          (H.sokPre_e2e MP hcap8ℓ hcapFit trivial (shp_zero_le _ _)))))
    (sokPre_e2e_ite
      (sokPre_isSomeParsePreKeyWireE (u := u) MP H hcap8ℓ hcapFit)
      (H.sokPre_e2e MP hcap8ℓ hcapFit trivial (shp_zero_le _ _))
      (sokPre_e2e_some (sokPre_mkDeliverSmQE
        (H.sokPre_e2e MP hcap8ℓ hcapFit trivial trivial) (by e2e_proj_tac))))

private theorem sokPre_filterInjectE
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)} {u : ℕ}
    {dE : E2EExprS ℓ MP Γ
      (e2eModelInstTy S ℓ)}
    {imE : E2EExprS ℓ MP Γ
      (e2eInstMetaTy S ℓ)}
    {pcE : E2EExprS ℓ MP Γ
      (.prod .bool (CryptoVerification.E2E.Costed.B 32))}
    (hd : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) dE))
      (instElStepShp S ℓ u Pt))
    (him : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) imE))
      (wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17)
        (liftTy (Pt := Pt) (e2eInstMetaTy S ℓ))))
    (hpc : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) pcE))
      ((), wireTightBaseShp ℓ (sessionIOBound ℓ qep n) (.bytes 32))) :
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (liftE2EExpr (Pt := Pt)
        (filterInjectE dE imE pcE)))
      (wireTightShp ℓ (2 ^ 32) 0 (sessionIOBound ℓ qep n) (smQT (ℓ := ℓ) (Pt := Pt))) := by
  have hnIO18 := H.hnIO_18
  unfold filterInjectE
  dsimp only [eLet, eCaseOpt, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Ext.wk]
  refine sokPre_e2e_letE (sokPre_e2e_pair hd (sokPre_e2e_pair him hpc)) ?_
  refine sokPre_e2e_ite
    (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial)
    (sokPre_e2e_ite
      (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial)
      (H.sokPre_e2e MP hcap8ℓ hcapFit trivial (shp_zero_le _ _))
      (sokPre_e2e_caseOpt
        (Sa := ((1, 32), (wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17)
          (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.hdrT),
          wireTightBaseShp ℓ (sessionIOBound ℓ qep n) (.bytes 32))))
        (sokPre_parsePreKeyWireE (u := u) MP H hcap8ℓ hcapFit)
        (sokPre_e2e_some (sokPre_mkInjectSmQE
          (H.sokPre_e2e MP hcap8ℓ hcapFit trivial trivial) (by e2e_proj_tac)))
        (sokPre_e2e_ite
          (sokPre_e2e_and
            (sokPre_hdrEqE (b₁ := 2 ^ 17) (b₂ := 2 ^ 17) MP H hcap8ℓ hcapFit
              (by e2e_proj_tac)
              (by e2e_proj_tac)
              (by omega) (by omega))
            (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial))
          (sokPre_e2e_some (sokPre_mkInjectSmQE
            (H.sokPre_e2e MP hcap8ℓ hcapFit trivial trivial) (by e2e_proj_tac)))
          (H.sokPre_e2e MP hcap8ℓ hcapFit trivial (shp_zero_le _ _)))))
    (sokPre_e2e_ite
      (sokPre_isSomeParsePreKeyWireE (u := u) MP H hcap8ℓ hcapFit)
      (H.sokPre_e2e MP hcap8ℓ hcapFit trivial (shp_zero_le _ _))
      (sokPre_e2e_some (sokPre_mkInjectSmQE
        (H.sokPre_e2e MP hcap8ℓ hcapFit trivial trivial) (by e2e_proj_tac))))

theorem sokPre_filterSmQueryE
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)} {u : ℕ}
    {dE : E2EExprS ℓ MP Γ
      (e2eModelInstTy S ℓ)}
    {imE : E2EExprS ℓ MP Γ
      (e2eInstMetaTy S ℓ)}
    {sqE : E2EExprS ℓ MP Γ
      CryptoVerification.E2E.Costed.smQT}
    (hd : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) dE))
      (instElStepShp S ℓ u Pt))
    (him : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) imE))
      (wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17)
        (liftTy (Pt := Pt) (e2eInstMetaTy S ℓ))))
    (hsq : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) sqE))
      (wireTightShp ℓ (2 ^ 32) 0 (sessionIOBound ℓ qep n) (smQT (ℓ := ℓ) (Pt := Pt)))) :
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (liftE2EExpr (Pt := Pt)
        (filterSmQueryE dE imE sqE)))
      (wireTightShp ℓ (2 ^ 32) 0 (sessionIOBound ℓ qep n) (smQT (ℓ := ℓ) (Pt := Pt))) := by
  unfold filterSmQueryE
  dsimp only [eLet, eCaseSum, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Ext.wk]
  refine sokPre_e2e_letE (sokPre_e2e_pair hd (sokPre_e2e_pair him hsq)) ?_
  refine sokPre_e2e_caseSum
    (by e2e_proj_tac)
    (sokPre_e2e_some (by e2e_proj_tac))
    (sokPre_e2e_caseSum
      (by e2e_proj_tac)
      (sokPre_e2e_some (by e2e_proj_tac))
      (sokPre_e2e_caseSum
        (by e2e_proj_tac)
        (sokPre_filterDeliverE (u := u) MP H hcap8ℓ hcapFit
          (by e2e_proj_tac)
          (by e2e_proj_tac)
          (by e2e_proj_tac))
        (sokPre_e2e_caseSum
          (by e2e_proj_tac)
          (sokPre_filterInjectE (u := u) MP H hcap8ℓ hcapFit
            (by e2e_proj_tac)
            (by e2e_proj_tac)
            (by e2e_proj_tac))
          (sokPre_e2e_some (by e2e_proj_tac)))))

theorem sokPre_forwardExtSmC
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {sqE : E2EExprS ℓ MP Γ
      CryptoVerification.E2E.Costed.smQT}
    (hsq : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) sqE))
      (wireTightShp ℓ (2 ^ 32) 0 (sessionIOBound ℓ qep n) (smQT (ℓ := ℓ) (Pt := Pt)))) :
    SOKPre w ℓ capS MP H.hw0 ε
      (liftSessionComp (Pt := Pt) (forwardExtSmC sqE))
      (extSmRShp w ℓ capS Pt) := by
  unfold forwardExtSmC
  dsimp only [caseSumV, bindV, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Ext.wk]
  refine sokPre_sess_caseSum hsq ?_ ?_
  · refine H.sokPre_sess MP hcap8ℓ hcapFit (by e2e_lin_tac) ?_
    dsimp only [extSmRShp]
    e2e_shp_tac
  · refine H.sokPre_sess MP hcap8ℓ hcapFit (by e2e_lin_tac) ?_
    dsimp only [extSmRShp]
    e2e_shp_tac

theorem sokPre_extSmStepHaltedC {b' : QueryBudget}
    {Γ : List (Ty (atomicSig ℓ Pt))} {ε : AEnv Γ} {qSt u Sk : ℕ}
    {kE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ .nat}
    {σE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (drvTy S ℓ Pt)}
    {sqE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (smQT (ℓ := ℓ) (Pt := Pt))}
    (hb' : b'.q_total ≤ b.q_total) (hqSt : qSt ≤ qStart) (hSk : Sk ≤ qStart)
    (hk : SOKPre w ℓ capS MP H.hw0 ε (.ret kE) Sk)
    (hσ : SOKPre w ℓ capS MP H.hw0 ε (.ret σE)
      (drvStepShp S ℓ Pt qStart (sessionIOBound ℓ qep n) u))
    (hsq : SOKPre w ℓ capS MP H.hw0 ε (.ret sqE)
      (wireTightShp ℓ (2 ^ 32) 0 (sessionIOBound ℓ qep n) (smQT (ℓ := ℓ) (Pt := Pt)))) :
    SOKPre w ℓ capS MP H.hw0 ε
      (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.extSmStepHaltedC b' qSt kE σE sqE)
      (extSmRShp w ℓ capS Pt, drvStepShp S ℓ Pt qStart (sessionIOBound ℓ qep n) u) := by
  have hFitIdx : Fits w (Sk + qSt + 1) := H.fits_linear (by omega)
  have hNoneR : ∀ {Γ' : List (Ty (e2eSig ℓ))} (ε' : AEnv (liftCtx (Pt := Pt) Γ')),
      SOKPre w ℓ capS MP H.hw0 ε'
        (.ret (liftE2EExpr (Pt := Pt)
          (.pair .none (.pair .none .none) :
            E2EExprS ℓ MP Γ'
              (CryptoVerification.E2E.Costed.smRT CryptoVerification.E2E.Costed.GhostStT))))
        (extSmRShp w ℓ capS Pt) := fun ε' =>
    H.sokPre_e2e MP hcap8ℓ hcapFit ⟨trivial, trivial, trivial⟩
      (shp_zero_le _ (extSmRShp w ℓ capS Pt))
  unfold Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.extSmStepHaltedC
    extSmStepC
  refine sokPre_lift1Comp (sokPre_ret_pair hk (sokPre_ret_pair hσ hsq)) ?_
  dsimp only [letV, caseOptV, bindV, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Ext.wk, Expr.v0]
  refine sokPre_sess_bind (by e2e_proj_tac) ?_
  refine sokPre_sess_ite
    (sokPre_e2e_not (sokPre_bhE2EDrvInstCleanE MP H hcap8ℓ hcapFit hqSt hSk hb'
      (by e2e_proj_tac)
      (by e2e_proj_tac)))
    (sokPre_e2e_pair (hNoneR _) (by e2e_proj_tac))
    ?_
  refine sokPre_sess_caseOpt
    (sokPre_listGetOptE (L := min (qStart + 1) u) (Sel := instElStepShp S ℓ u Pt)
      MP H.hw64 H.hw192 H.hPt512 hcap8ℓ hcapFit hFitIdx
      (by e2e_proj_tac)
      (by e2e_proj_tac))
    (sokPre_e2e_pair (hNoneR _) (by e2e_proj_tac))
    ?_
  refine sokPre_sess_caseOpt
    (sokPre_listGetOptE (L := min (qStart + 1) u)
      (Sel := wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17)
        (liftTy (Pt := Pt) (e2eInstMetaTy S ℓ)))
      MP H.hw64 H.hw192 H.hPt512 hcap8ℓ hcapFit hFitIdx
      (by e2e_proj_tac)
      (by e2e_proj_tac))
    (sokPre_e2e_pair (hNoneR _) (by e2e_proj_tac))
    ?_
  refine sokPre_sess_ite
    (sokPre_e2e_and
      (H.sokPre_e2e MP hcap8ℓ hcapFit
        (by unfold isBobRecvSmQE; e2e_lin_tac)
        trivial)
      (sokPre_bhE2EInstIkACorrE MP H hcap8ℓ hcapFit hb' hb'
        (by e2e_proj_tac)
        (by e2e_proj_tac)))
    ?_ ?_
  · exact sokPre_e2e_pair (hNoneR _)
      (sokPre_drvSetInstMetaE MP H hcap8ℓ hcapFit
        (by e2e_proj_tac)
        (sokPre_listSetE (L := min (qStart + 1) u)
          (Sel := wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17)
            (liftTy (Pt := Pt) (e2eInstMetaTy S ℓ)))
          MP H.hw64 H.hw192 H.hPt512 hcap8ℓ hcapFit hFitIdx
          (by e2e_proj_tac)
          (by e2e_proj_tac)
          (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) (by e2e_shp_tac))))
  · refine sokPre_sess_caseOpt
      (sokPre_filterSmQueryE (u := u) MP H hcap8ℓ hcapFit
        (by e2e_proj_tac)
        (by e2e_proj_tac)
        (by e2e_proj_tac))
      (sokPre_e2e_pair (hNoneR _) (by e2e_proj_tac))
      ?_
    refine sokPre_sess_bind
      (sokPre_forwardExtSmC MP H hcap8ℓ hcapFit (by e2e_proj_tac))
      ?_
    exact sokPre_e2e_pair (by e2e_proj_tac)
      (sokPre_drvSetInstMetaE MP H hcap8ℓ hcapFit
        (by e2e_proj_tac)
        (sokPre_listSetE (L := min (qStart + 1) u)
          (Sel := wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17)
            (liftTy (Pt := Pt) (e2eInstMetaTy S ℓ)))
          MP H.hw64 H.hw192 H.hPt512 hcap8ℓ hcapFit hFitIdx
          (by e2e_proj_tac)
          (by e2e_proj_tac)
          (sokPre_e2e_ite
            (H.sokPre_e2e MP hcap8ℓ hcapFit
              (by
                unfold isBobAcceptSmRE
                  isBobRecvSmQE
                e2e_lin_tac)
              trivial)
            (sokPre_e2e_pair (H.sokPre_e2e MP hcap8ℓ hcapFit trivial trivial)
              (sokPre_e2e_pair
                (sokPre_bhE2EInstIkACorrE MP H hcap8ℓ hcapFit hb' hb'
                  (by e2e_proj_tac)
                  (by e2e_proj_tac))
                (by e2e_proj_tac)))
            (by e2e_proj_tac))))

private theorem sokPre_bhDrvAcceptIkOkE
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {u nPrins bHdr : ℕ}
    {dsE : E2EExprS ℓ MP Γ
      (e2eMirrorBaseTy S ℓ)}
    {hdrE : E2EExprS ℓ MP Γ
      CryptoVerification.E2E.Costed.hdrT}
    (hnPrins : nPrins ≤ b.q_total)
    (_hbHdr : bHdr ≤ 9 * sessionIOBound ℓ qep n + 2 ^ 17)
    (hds : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) dsE))
      (mirStepShp S ℓ (sessionIOBound ℓ qep n) u Pt))
    (hhdr : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) hdrE))
      (wireTightShp ℓ (2 ^ 32) 0 bHdr (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.hdrT))) :
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (liftE2EExpr (Pt := Pt)
        (bhDrvAcceptIkOkE nPrins dsE hdrE)))
      () := by
  have hnFit : Fits w nPrins := H.fits_linear (by omega)
  have _hnIO18 := H.hnIO_18
  unfold bhDrvAcceptIkOkE
    mbPrins
    hdrIkA
  dsimp only [eLet, eAny, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Ext.wk]
  refine sokPre_e2e_letE (sokPre_e2e_pair (sokPre_ret_fst hds) (sokPre_ret_fst hhdr)) ?_
  exact sokPre_e2e_anyB hnFit (by e2e_proj_tac)
    (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial)

private theorem sokPre_bhDrvInitiateIkOkE
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {u nPrins bBnd : ℕ}
    {dsE : E2EExprS ℓ MP Γ
      (e2eMirrorBaseTy S ℓ)}
    {bndE : E2EExprS ℓ MP Γ
      CryptoVerification.E2E.Costed.bundleT}
    (hnPrins : nPrins ≤ b.q_total)
    (_hbBnd : bBnd ≤ 9 * sessionIOBound ℓ qep n + 2 ^ 17)
    (hds : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) dsE))
      (mirStepShp S ℓ (sessionIOBound ℓ qep n) u Pt))
    (hbnd : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) bndE))
      (wireTightShp ℓ (2 ^ 32) 0 bBnd (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.bundleT)))
    (hbndLin : aExprLin w ℓ H.linCap H.ioLinCap MP ε
      (bndIkB bndE)) :
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (liftE2EExpr (Pt := Pt)
        (bhDrvInitiateIkOkE nPrins dsE bndE)))
      () := by
  have hnFit : Fits w nPrins := H.fits_linear (by omega)
  have _hnIO18 := H.hnIO_18
  unfold bhDrvInitiateIkOkE
    mbPrins
  dsimp only [eLet, eAny, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Ext.wk]
  refine sokPre_e2e_letE
    (sokPre_e2e_pair (sokPre_ret_fst hds)
      (sokPre_e2e_pair (sokPre_ret_fst hbnd)
        (H.sokPre_e2e (U := wireTightBaseShp ℓ (2 ^ 17) (.pbytes 32)) MP hcap8ℓ hcapFit
          hbndLin
          (by dsimp only [e2eCryptoOp,
                aExprShp, e2eCryptoOpShp, wireTightBaseShp, Shp.Le]; decide)))) ?_
  refine sokPre_e2e_not (sokPre_e2e_anyB hnFit (by e2e_proj_tac) ?_)
  exact sokPre_e2e_and
    (H.sokPre_e2e MP hcap8ℓ hcapFit
      (by unfold e2eCryptoOp; e2e_lin_tac) trivial)
    (sokPre_e2e_not (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial))

private theorem sokPre_bhNoOpkRespPromotedE
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {L nInst bU : ℕ}
    {metaE : E2EExprS ℓ MP Γ
      (.list (e2eInstMetaTy S ℓ))}
    {uE : E2EExprS ℓ MP Γ
      (CryptoVerification.E2E.Costed.FinT S.N_id)}
    (hnInst : nInst ≤ qStart)
    (_hbU : bU ≤ 9 * sessionIOBound ℓ qep n + 2 ^ 17)
    (hm : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) metaE))
      (L, wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17)
        (liftTy (Pt := Pt) (e2eInstMetaTy S ℓ))))
    (hu : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) uE))
      (wireTightBaseShp ℓ bU (.fin S.N_id))) :
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (liftE2EExpr (Pt := Pt)
        (bhNoOpkRespPromotedE nInst metaE uE)))
      () := by
  have hnFit : Fits w nInst := H.fits_linear (by omega)
  have _hSid := H.hS_id; have _hnIO18 := H.hnIO_18
  unfold bhNoOpkRespPromotedE
  dsimp only [eLet, eAny, eCaseOpt, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Ext.wk]
  refine sokPre_e2e_letE (sokPre_e2e_pair hm hu) ?_
  exact sokPre_e2e_anyB hnFit (by e2e_proj_tac)
    (sokPre_e2e_and
      (sokPre_e2e_caseOpt (Sa := wireTightBaseShp ℓ (2 ^ 17) (.fin S.N_id))
        (by e2e_proj_tac)
        (H.sokPre_e2e MP hcap8ℓ hcapFit trivial trivial)
        (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial))
      (H.sokPre_e2e MP hcap8ℓ hcapFit
        (by unfold isNoneE; e2e_lin_tac) trivial))

omit [Zero Pt] hcap8ℓ hcapFit in
private theorem sokPre_e2e_finVal {N : ℕ} (hN : N ≤ 2 ^ 32)
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {oE : E2EExprS ℓ MP Γ (CryptoVerification.E2E.Costed.FinT N)}
    {bO : ℕ}
    (hqf : Computational.Proofs.ReductionDsl.OpQuery.qFree
      (Computational.Proofs.ReductionDsl.OpQueryE2EBij.modelRawTbl ℓ Pt
        (CryptoVerification.E2E.RAM.SessG ℓ) MP)
      (liftE2EExpr (Pt := Pt) oE) = true)
    (ho : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) oE))
      (wireTightBaseShp ℓ bO (.fin N))) :
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (liftE2EExpr (Pt := Pt) (e2ePureOp (.finVal N) oE)))
      (2 ^ 32) := by
  refine Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDBase.sokPre_of_qFree_ret
    (by
      dsimp only [e2ePureOp, liftE2EExpr]
      exact (Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDBase.qFree_castExpr _ _ _).trans
        (by
          dsimp only [Computational.Proofs.ReductionDsl.OpQuery.qFree,
            Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EOp,
            Computational.Proofs.ReductionDsl.OpQueryE2EBij.modelRawTbl]
          exact (Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDBase.qFree_castExpr _ _ _).trans hqf))
    fun ρ hF hS => ?_
  obtain ⟨fo, _⟩ :=
    Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDBase.sokPre_qFree_ret
      hqf ho hF hS
  let a : Fin N := (liftE2EExpr (Pt := Pt) oE).eval ρ
  have haLt : a.val < 2 ^ 32 := Nat.lt_of_lt_of_le a.isLt hN
  have hw64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) H.hw64
  have hw192 : w ≤ 192 := H.hw192
  have hbits : _root_.ReductionDsl.bits a.val / 256 = 0 := by
    have h1 : Nat.log 2 a.val ≤ Nat.log 2 (2 ^ 32) := Nat.log_mono_right (by omega)
    rw [Nat.log_pow (by omega)] at h1
    simp only [_root_.ReductionDsl.bits]
    omega
  have hIo : (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).ioW
      (.inl (.inl (.finVal N))) a = 2 := by
    change (_root_.ReductionDsl.bits a.val / 256 + 1) +
      (_root_.ReductionDsl.bits a.val / 256 + 1) = 2
    rw [hbits]
  refine ⟨⟨fo, ?_, ?_⟩, Nat.le_of_lt haLt⟩
  · change Fits w a.val
    exact Nat.lt_of_lt_of_le (by omega) hw64
  · change Fits w (16 * w * ((atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).ioW
        (.inl (.inl (.finVal N))) a + 1))
    rw [hIo]
    exact Nat.lt_of_lt_of_le (by omega) hw64

private theorem sokPre_bhOpkRespPromotedE
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {L nInst bU : ℕ}
    {metaE : E2EExprS ℓ MP Γ
      (.list (e2eInstMetaTy S ℓ))}
    {uE : E2EExprS ℓ MP Γ
      (CryptoVerification.E2E.Costed.FinT S.N_id)}
    {jE : E2EExprS ℓ MP Γ
      (CryptoVerification.E2E.Costed.FinT S.N_recv)}
    {oE : E2EExprS ℓ MP Γ
      (CryptoVerification.E2E.Costed.FinT S.N_opk)}
    (hnInst : nInst ≤ qStart)
    (_hbU : bU ≤ 9 * sessionIOBound ℓ qep n + 2 ^ 17)
    (hm : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) metaE))
      (L, wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17)
        (liftTy (Pt := Pt) (e2eInstMetaTy S ℓ))))
    (hu : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) uE))
      (wireTightBaseShp ℓ bU (.fin S.N_id)))
    (hj : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) jE))
      (wireTightBaseShp ℓ bU (.fin S.N_recv)))
    (hFinVal : SOKPre w ℓ capS MP H.hw0 ε
      (.ret (liftE2EExpr (Pt := Pt) (e2ePureOp (.finVal S.N_opk) oE)))
      (2 ^ 32)) :
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (liftE2EExpr (Pt := Pt)
        (bhOpkRespPromotedE nInst metaE uE jE oE)))
      () := by
  have hnFit : Fits w nInst := H.fits_linear (by omega)
  have _hSid := H.hS_id; have _hSrecv := H.hS_recv; have _hSopk := H.hS_opk
  have _hnIO18 := H.hnIO_18
  unfold bhOpkRespPromotedE
  dsimp only [eLet, eAny, eCaseOpt, Computational.Proofs.E2E.Dsl.E2EStateRepr.imRespSpkIdx,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Ext.wk]
  refine sokPre_e2e_letE
    (sokPre_e2e_pair hm (sokPre_e2e_pair hu (sokPre_e2e_pair hj hFinVal))) ?_
  exact sokPre_e2e_anyB hnFit (by e2e_proj_tac)
    (sokPre_e2e_and
      (sokPre_e2e_and
        (sokPre_e2e_caseOpt (Sa := wireTightBaseShp ℓ (2 ^ 17) (.fin S.N_id))
          (by e2e_proj_tac)
          (H.sokPre_e2e MP hcap8ℓ hcapFit trivial trivial)
          (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial))
        (sokPre_e2e_caseOpt (Sa := wireTightBaseShp ℓ (2 ^ 17) (.fin S.N_recv))
          (by e2e_proj_tac)
          (H.sokPre_e2e MP hcap8ℓ hcapFit trivial trivial)
          (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial)))
      (sokPre_e2e_caseOpt (Sa := wireTightBaseShp ℓ (2 ^ 17) .pu32)
        (by e2e_proj_tac)
        (H.sokPre_e2e MP hcap8ℓ hcapFit trivial trivial)
        (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial)))

private theorem sokPre_kqAsInitiateOPKE
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {kqE : E2EExprS ℓ MP Γ
      (CryptoVerification.E2E.Costed.keyIndQT S)}
    (hkq : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) kqE))
      (wireTightShp ℓ (2 ^ 32) 0 (sessionIOBound ℓ qep n)
        (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.keyIndQT S)))) :
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (liftE2EExpr (Pt := Pt)
        (kqAsInitiateOPK? kqE)))
      (show Shp (.opt (.prod (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.FinT S.N_id))
        (.prod (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.FinT S.N_send_opk))
          (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.bundleT)))) from
        (wireTightBaseShp ℓ (sessionIOBound ℓ qep n) (.fin S.N_id),
         (wireTightBaseShp ℓ (sessionIOBound ℓ qep n) (.fin S.N_send_opk),
          wireTightShp ℓ (2 ^ 32) 0 (sessionIOBound ℓ qep n)
            (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.bundleT)))) := by
  unfold kqAsInitiateOPK?
    kqR4
    kqR3
    kqR2
    kqR1
  exact sokPre_e2e_optSumLeft? MP H hcap8ℓ hcapFit
    (sokPre_e2e_optSumRight? MP H hcap8ℓ hcapFit
    (sokPre_e2e_optSumRight? MP H hcap8ℓ hcapFit
    (sokPre_e2e_optSumRight? MP H hcap8ℓ hcapFit
    (sokPre_e2e_sumRight? MP H hcap8ℓ hcapFit hkq))))

private theorem sokPre_kqAsInitiateNoOPKE
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {kqE : E2EExprS ℓ MP Γ
      (CryptoVerification.E2E.Costed.keyIndQT S)}
    (hkq : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) kqE))
      (wireTightShp ℓ (2 ^ 32) 0 (sessionIOBound ℓ qep n)
        (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.keyIndQT S)))) :
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (liftE2EExpr (Pt := Pt)
        (kqAsInitiateNoOPK? kqE)))
      (show Shp (.opt (.prod (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.FinT S.N_id))
        (.prod (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.FinT S.N_send_no_opk))
          (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.bundleT)))) from
        (wireTightBaseShp ℓ (sessionIOBound ℓ qep n) (.fin S.N_id),
         (wireTightBaseShp ℓ (sessionIOBound ℓ qep n) (.fin S.N_send_no_opk),
          wireTightShp ℓ (2 ^ 32) 0 (sessionIOBound ℓ qep n)
            (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.bundleT)))) := by
  unfold kqAsInitiateNoOPK?
    kqR5
    kqR4
    kqR3
    kqR2
    kqR1
  exact sokPre_e2e_optSumLeft? MP H hcap8ℓ hcapFit
    (sokPre_e2e_optSumRight? MP H hcap8ℓ hcapFit
    (sokPre_e2e_optSumRight? MP H hcap8ℓ hcapFit
    (sokPre_e2e_optSumRight? MP H hcap8ℓ hcapFit
    (sokPre_e2e_optSumRight? MP H hcap8ℓ hcapFit
    (sokPre_e2e_sumRight? MP H hcap8ℓ hcapFit hkq)))))

private theorem sokPre_kqAcceptHdrE
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {kqE : E2EExprS ℓ MP Γ
      (CryptoVerification.E2E.Costed.keyIndQT S)}
    (hkq : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) kqE))
      (wireTightShp ℓ (2 ^ 32) 0 (sessionIOBound ℓ qep n)
        (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.keyIndQT S)))) :
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (liftE2EExpr (Pt := Pt)
        (kqAcceptHdr? kqE)))
      (wireTightShp ℓ (2 ^ 32) 0 (sessionIOBound ℓ qep n)
        (liftTy (Pt := Pt) (.opt CryptoVerification.E2E.Costed.hdrT))) := by
  unfold kqAcceptHdr?
  dsimp only [eLet, eCaseOpt, optMapE, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Ext.wk]
  refine sokPre_e2e_letE hkq ?_
  refine sokPre_e2e_caseOpt
    (Sa := (wireTightBaseShp ℓ (sessionIOBound ℓ qep n) (.fin S.N_id),
           (wireTightBaseShp ℓ (sessionIOBound ℓ qep n) (.fin S.N_recv),
           (wireTightBaseShp ℓ (sessionIOBound ℓ qep n) (.fin S.N_opk),
            wireTightShp ℓ (2 ^ 32) 0 (sessionIOBound ℓ qep n)
              (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.hdrT)))))
    ?_
    (sokPre_e2e_caseOpt
      (Sa := (wireTightBaseShp ℓ (sessionIOBound ℓ qep n) (.fin S.N_id),
             (wireTightBaseShp ℓ (sessionIOBound ℓ qep n) (.fin S.N_recv),
             (wireTightBaseShp ℓ (sessionIOBound ℓ qep n) (.fin S.N_no_opk),
              wireTightShp ℓ (2 ^ 32) 0 (sessionIOBound ℓ qep n)
                (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.hdrT)))))
      ?_
      (sokPre_e2e_none MP H hcap8ℓ hcapFit)
      (sokPre_e2e_some (sokPre_projExpr rfl (le_refl _ _))))
    (sokPre_e2e_some (sokPre_projExpr rfl (le_refl _ _)))
  · unfold kqAsAcceptOPK?
      kqR6
      kqR5
      kqR4
      kqR3
      kqR2
      kqR1
    exact sokPre_e2e_optSumLeft? MP H hcap8ℓ hcapFit
      (sokPre_e2e_optSumRight? MP H hcap8ℓ hcapFit
      (sokPre_e2e_optSumRight? MP H hcap8ℓ hcapFit
      (sokPre_e2e_optSumRight? MP H hcap8ℓ hcapFit
      (sokPre_e2e_optSumRight? MP H hcap8ℓ hcapFit
      (sokPre_e2e_optSumRight? MP H hcap8ℓ hcapFit
      (sokPre_e2e_sumRight? MP H hcap8ℓ hcapFit (sokPre_projExpr rfl (le_refl _ _))))))))
  · unfold kqAsAcceptNoOPK?
      kqR7
      kqR6
      kqR5
      kqR4
      kqR3
      kqR2
      kqR1
    exact sokPre_e2e_optSumLeft? MP H hcap8ℓ hcapFit
      (sokPre_e2e_optSumRight? MP H hcap8ℓ hcapFit
      (sokPre_e2e_optSumRight? MP H hcap8ℓ hcapFit
      (sokPre_e2e_optSumRight? MP H hcap8ℓ hcapFit
      (sokPre_e2e_optSumRight? MP H hcap8ℓ hcapFit
      (sokPre_e2e_optSumRight? MP H hcap8ℓ hcapFit
      (sokPre_e2e_optSumRight? MP H hcap8ℓ hcapFit
      (sokPre_e2e_sumRight? MP H hcap8ℓ hcapFit (sokPre_projExpr rfl (le_refl _ _)))))))))

theorem sokPre_kiQueryOkE
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {u nPrins nInst : ℕ}
    {σE : E2EExprS ℓ MP Γ
      (e2eDrvStateTy S ℓ)}
    {kqE : E2EExprS ℓ MP Γ
      (CryptoVerification.E2E.Costed.keyIndQT S)}
    (hnPrins : nPrins ≤ b.q_total) (hnInst : nInst ≤ qStart)
    (hσ : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) σE))
      (drvStepShp S ℓ Pt qStart (sessionIOBound ℓ qep n) u))
    (hkq : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) kqE))
      (wireTightShp ℓ (2 ^ 32) 0 (sessionIOBound ℓ qep n)
        (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.keyIndQT S)))) :
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (liftE2EExpr (Pt := Pt)
        (kiQueryOkE nPrins nInst σE kqE)))
      () := by
  have _hSid := H.hS_id; have _hnIO18 := H.hnIO_18
  unfold kiQueryOkE
    bhDrvKiQueryOkE
  dsimp only [eLet, eCaseOpt, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Ext.wk]
  refine sokPre_e2e_letE (sokPre_e2e_pair hσ hkq) ?_
  refine sokPre_e2e_and ?_ ?_
  · refine sokPre_e2e_letE
      (Sa := (mirStepShp S ℓ (sessionIOBound ℓ qep n) u Pt,
        wireTightShp ℓ (2 ^ 32) 0 (sessionIOBound ℓ qep n)
          (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.keyIndQT S))))
      (sokPre_e2e_pair (by e2e_proj_tac) (by e2e_proj_tac)) ?_
    refine sokPre_e2e_ite
      (H.sokPre_e2e MP hcap8ℓ hcapFit
        (by unfold orE
              isSomeE
              kqAsTestSession?
              kqAsRevealDhSecrets?; e2e_lin_tac)
        trivial)
      (H.sokPre_e2e MP hcap8ℓ hcapFit trivial trivial)
      ?_
    refine sokPre_e2e_caseOpt
      (Sa := (wireTightBaseShp ℓ (sessionIOBound ℓ qep n) (.fin S.N_id),
             (wireTightBaseShp ℓ (sessionIOBound ℓ qep n) (.fin S.N_send_opk),
              wireTightShp ℓ (2 ^ 32) 0 (sessionIOBound ℓ qep n)
                (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.bundleT))))
      (sokPre_kqAsInitiateOPKE MP H hcap8ℓ hcapFit (by e2e_proj_tac))
      ?_
      (sokPre_e2e_and
        (H.sokPre_e2e MP hcap8ℓ hcapFit
          (by unfold isSomeE; e2e_lin_tac) trivial)
        (sokPre_bhDrvInitiateIkOkE (u := u) (bBnd := sessionIOBound ℓ qep n)
          MP H hcap8ℓ hcapFit hnPrins (by omega) (by e2e_proj_tac) (by e2e_proj_tac)
          (by e2e_lin_tac)))
    refine sokPre_e2e_caseOpt
      (Sa := (wireTightBaseShp ℓ (sessionIOBound ℓ qep n) (.fin S.N_id),
             (wireTightBaseShp ℓ (sessionIOBound ℓ qep n) (.fin S.N_send_no_opk),
              wireTightShp ℓ (2 ^ 32) 0 (sessionIOBound ℓ qep n)
                (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.bundleT))))
      (sokPre_kqAsInitiateNoOPKE MP H hcap8ℓ hcapFit (by e2e_proj_tac))
      ?_
      (sokPre_e2e_and
        (H.sokPre_e2e MP hcap8ℓ hcapFit
          (by unfold isNoneE; e2e_lin_tac) trivial)
        (sokPre_bhDrvInitiateIkOkE (u := u) (bBnd := sessionIOBound ℓ qep n)
          MP H hcap8ℓ hcapFit hnPrins (by omega) (by e2e_proj_tac) (by e2e_proj_tac)
          (by e2e_lin_tac)))
    refine sokPre_e2e_caseOpt
      (Sa := wireTightShp ℓ (2 ^ 32) 0 (sessionIOBound ℓ qep n)
        (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.hdrT))
      ?_
      (H.sokPre_e2e MP hcap8ℓ hcapFit trivial trivial)
      (sokPre_bhDrvAcceptIkOkE (u := u) (bHdr := sessionIOBound ℓ qep n)
        MP H hcap8ℓ hcapFit hnPrins (by omega) (by e2e_proj_tac) (by e2e_proj_tac))
    · exact sokPre_kqAcceptHdrE MP H hcap8ℓ hcapFit (by e2e_proj_tac)
  · refine sokPre_e2e_caseOpt
      (Sa := wireTightBaseShp ℓ (sessionIOBound ℓ qep n) (.fin S.N_id))
      (H.sokPre_e2e MP hcap8ℓ hcapFit
        (by unfold kqAsCorruptIK?; e2e_lin_tac)
        (by unfold kqAsCorruptIK?; e2e_shp_tac))
      ?_
      (sokPre_e2e_not
        (sokPre_bhNoOpkRespPromotedE (L := min (qStart + 1) u) (bU := sessionIOBound ℓ qep n)
          MP H hcap8ℓ hcapFit hnInst (by omega) (by e2e_proj_tac) (by e2e_proj_tac)))
    refine sokPre_e2e_caseOpt
      (Sa := (wireTightBaseShp ℓ (sessionIOBound ℓ qep n) (.fin S.N_id),
             (wireTightBaseShp ℓ (sessionIOBound ℓ qep n) (.fin S.N_recv),
             (wireTightBaseShp ℓ (sessionIOBound ℓ qep n) (.fin S.N_opk),
              wireTightShp ℓ (2 ^ 32) 0 (sessionIOBound ℓ qep n)
                (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.hdrT)))))
      ?_
      (H.sokPre_e2e MP hcap8ℓ hcapFit trivial trivial)
      (sokPre_e2e_not
        (sokPre_bhOpkRespPromotedE (L := min (qStart + 1) u) (bU := sessionIOBound ℓ qep n)
          MP H hcap8ℓ hcapFit hnInst (by omega) (by e2e_proj_tac)
          (by e2e_proj_tac) (by e2e_proj_tac)
          (sokPre_e2e_finVal MP H H.hS_opk rfl (by e2e_proj_tac))))
    unfold kqAsAcceptOPK? kqR6 kqR5 kqR4 kqR3 kqR2 kqR1
    exact sokPre_e2e_optSumLeft? MP H hcap8ℓ hcapFit
      (sokPre_e2e_optSumRight? MP H hcap8ℓ hcapFit
      (sokPre_e2e_optSumRight? MP H hcap8ℓ hcapFit
      (sokPre_e2e_optSumRight? MP H hcap8ℓ hcapFit
      (sokPre_e2e_optSumRight? MP H hcap8ℓ hcapFit
      (sokPre_e2e_optSumRight? MP H hcap8ℓ hcapFit
      (sokPre_e2e_sumRight? MP H hcap8ℓ hcapFit (by e2e_proj_tac)))))))

/-! ### 3.9 PQXDH Clamped Step & Local Session-Start `SOKPre` Lemmas -/

theorem sokPre_drvSetStE
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)} {u uSt : ℕ}
    {σE : E2EExprS ℓ MP Γ
      (e2eDrvStateTy S ℓ)}
    {stE : E2EExprS ℓ MP Γ
      (e2eKeyIndStateTy ℓ S)}
    (hσ : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) σE))
      (drvStepShp S ℓ Pt qStart (sessionIOBound ℓ qep n) u))
    (hst : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) stE))
      (stStepShp S ℓ (sessionIOBound ℓ qep n) uSt Pt)) :
    let nIO := sessionIOBound ℓ qep n
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (liftE2EExpr (Pt := Pt) (drvSetStE σE stE)))
      (mirStepShp S ℓ nIO u Pt,
       (wireTightShp ℓ (2 ^ 32) (2 * u) (2 ^ 17)
          (liftTy (Pt := Pt) (.list (CryptoVerification.E2E.Costed.FinT S.N_id))),
        ((wireTightShp ℓ (2 ^ 32) (2 * u) (2 ^ 17)
            (liftTy (Pt := Pt) (.list (.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
              (CryptoVerification.E2E.Costed.FinT S.N_recv)))),
          wireTightShp ℓ (2 ^ 32) (2 * u) (2 ^ 17)
            (liftTy (Pt := Pt) (.list (.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
              (.prod (CryptoVerification.E2E.Costed.FinT S.N_recv)
                (CryptoVerification.E2E.Costed.FinT S.N_opk)))))),
         ((min (qStart + 1) u, instElStepShp S ℓ u Pt),
          ((min (qStart + 1) u, wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17)
             (liftTy (Pt := Pt) (e2eInstMetaTy S ℓ))),
           (stStepShp S ℓ nIO uSt Pt, ((), ()))))))) := by
  intro nIO
  unfold drvSetStE
  dsimp only [eLet, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Ext.wk]
  refine sokPre_e2e_letE (sokPre_e2e_pair hσ hst) ?_
  exact H.sokPre_e2e MP hcap8ℓ hcapFit
    (by e2e_lin_tac)
    (by e2e_dsimp_walk; dsimp only [drvStepShp]; exact le_refl _ _)

private theorem sokPre_bhBaseMirror_bundlesE
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)} {u : ℕ}
    (hu : u ≤ 2 * (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i) + 2) :
    SOKPre w ℓ capS MP H.hw0
      (show AEnv (liftCtx (Pt := Pt)
        (.prod (e2eMirrorBaseTy S ℓ)
          (.prod (CryptoVerification.E2E.Costed.keyIndQT S) CryptoVerification.E2E.Costed.keyIndRT) :: Γ)) from
        .cons (mirStepShp S ℓ (sessionIOBound ℓ qep n) u Pt,
         (wireTightShp ℓ (2 ^ 32) 0 (sessionIOBound ℓ qep n)
            (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.keyIndQT S)),
          kiRespShp ℓ (sessionIOBound ℓ qep n) Pt)) ε)
      (.ret (liftE2EExpr (Pt := Pt)
        (eCaseOpt
          (O := e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
          (Γ := .prod (e2eMirrorBaseTy S ℓ)
            (.prod (CryptoVerification.E2E.Costed.keyIndQT S) CryptoVerification.E2E.Costed.keyIndRT) :: Γ)
          (optZipE
            (kqAsGenSPK? (.fst (.snd .v0)))
            (krAsBundleResp? (.snd (.snd .v0))))
          (mbBundles (.fst .v0))
          (fun ujb => .cons (.pair (.fst (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v ujb))
            (.pair (bndSpkB
              (.snd (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v ujb)))
              (bndPqB
                (.snd (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v ujb)))))
            (mbBundles (.fst .v1))))))
      (2 * (u + 1), wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17)
        (liftTy (Pt := Pt) (e2eMirrorBundleEntryTy (ℓ := ℓ) S))) := by
  have hnIO18 := H.hnIO_18
  refine H.sokPre_e2e MP hcap8ℓ hcapFit ?_ ?_
  · unfold kqAsGenSPK?
      krAsBundleResp?
      bndSpkB
      bndPqB
    e2e_lin_tac
  · unfold kqAsGenSPK?
      krAsBundleResp?
      bndSpkB
      bndPqB
    e2e_shp_tac

private theorem sokPre_bhBaseMirror_opksE
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)} {u : ℕ}
    (hu : u ≤ 2 * (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i) + 2) :
    SOKPre w ℓ capS MP H.hw0
      (show AEnv (liftCtx (Pt := Pt)
        (.prod (e2eMirrorBaseTy S ℓ)
          (.prod (CryptoVerification.E2E.Costed.keyIndQT S) CryptoVerification.E2E.Costed.keyIndRT) :: Γ)) from
        .cons (mirStepShp S ℓ (sessionIOBound ℓ qep n) u Pt,
         (wireTightShp ℓ (2 ^ 32) 0 (sessionIOBound ℓ qep n)
            (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.keyIndQT S)),
          kiRespShp ℓ (sessionIOBound ℓ qep n) Pt)) ε)
      (.ret (liftE2EExpr (Pt := Pt)
        (eCaseOpt
          (O := e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
          (Γ := .prod (e2eMirrorBaseTy S ℓ)
            (.prod (CryptoVerification.E2E.Costed.keyIndQT S) CryptoVerification.E2E.Costed.keyIndRT) :: Γ)
          (optZipE
            (kqAsGenOPK? (.fst (.snd .v0)))
            (krAsPkResp? (.snd (.snd .v0))))
          (mbOpks (.fst .v0))
          (fun ujo => .cons (.pair (.fst (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v ujo))
            (.snd (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v ujo)))
            (mbOpks (.fst .v1))))))
      (2 * (u + 1), wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17)
        (liftTy (Pt := Pt) (e2eMirrorOpkEntryTy (ℓ := ℓ) S))) := by
  have hnIO18 := H.hnIO_18
  refine H.sokPre_e2e MP hcap8ℓ hcapFit ?_ ?_
  · unfold kqAsGenOPK?
      krAsPkResp?
    e2e_lin_tac
  · unfold kqAsGenOPK?
      krAsPkResp?
    e2e_shp_tac

private theorem sokPre_kqInitSendE
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {kqE : E2EExprS ℓ MP Γ
      (CryptoVerification.E2E.Costed.keyIndQT S)}
    (hkq : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) kqE))
      (wireTightShp ℓ (2 ^ 32) 0 (sessionIOBound ℓ qep n)
        (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.keyIndQT S)))) :
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (liftE2EExpr (Pt := Pt)
        (kqInitSend? kqE)))
      (show Shp (.opt (.prod (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.sidT S))
        (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.bundleT))) from
        (wireTightShp ℓ (2 ^ 32) 0 (sessionIOBound ℓ qep n)
           (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.sidT S)),
         wireTightShp ℓ (2 ^ 32) 0 (sessionIOBound ℓ qep n)
           (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.bundleT))) := by
  have _hnIO18 := H.hnIO_18
  unfold kqInitSend?
  dsimp only [eLet, eCaseOpt, optMapE, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Ext.wk]
  refine sokPre_e2e_letE hkq ?_
  refine sokPre_e2e_caseOpt
    (Sa := (wireTightBaseShp ℓ (sessionIOBound ℓ qep n) (.fin S.N_id),
           (wireTightBaseShp ℓ (sessionIOBound ℓ qep n) (.fin S.N_send_opk),
            wireTightShp ℓ (2 ^ 32) 0 (sessionIOBound ℓ qep n)
              (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.bundleT))))
    (sokPre_kqAsInitiateOPKE MP H hcap8ℓ hcapFit (sokPre_projExpr rfl (le_refl _ _)))
    (sokPre_e2e_caseOpt
      (Sa := (wireTightBaseShp ℓ (sessionIOBound ℓ qep n) (.fin S.N_id),
             (wireTightBaseShp ℓ (sessionIOBound ℓ qep n) (.fin S.N_send_no_opk),
              wireTightShp ℓ (2 ^ 32) 0 (sessionIOBound ℓ qep n)
                (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.bundleT))))
      (sokPre_kqAsInitiateNoOPKE MP H hcap8ℓ hcapFit (sokPre_projExpr rfl (le_refl _ _)))
      (sokPre_e2e_none MP H hcap8ℓ hcapFit)
      (sokPre_e2e_some (sokPre_e2e_pair
        (sokPre_e2e_inr (sokPre_e2e_inl (sokPre_e2e_pair (sokPre_projExpr rfl (le_refl _ _))
          (sokPre_projExpr rfl (le_refl _ _)))))
        (sokPre_projExpr rfl (le_refl _ _)))))
    (sokPre_e2e_some (sokPre_e2e_pair
      (sokPre_e2e_inl (sokPre_e2e_pair (sokPre_projExpr rfl (le_refl _ _))
        (sokPre_projExpr rfl (le_refl _ _))))
      (sokPre_projExpr rfl (le_refl _ _))))

theorem sokPre_bhBaseMirrorE
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)} {u : ℕ}
    {dsE : E2EExprS ℓ MP Γ
      (e2eMirrorBaseTy S ℓ)}
    {kqE : E2EExprS ℓ MP Γ
      (CryptoVerification.E2E.Costed.keyIndQT S)}
    {krE : E2EExprS ℓ MP Γ
      CryptoVerification.E2E.Costed.keyIndRT}
    (hu : u ≤ 2 * (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i) + 2)
    (hds : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) dsE))
      (mirStepShp S ℓ (sessionIOBound ℓ qep n) u Pt))
    (hkq : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) kqE))
      (wireTightShp ℓ (2 ^ 32) 0 (sessionIOBound ℓ qep n)
        (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.keyIndQT S))))
    (hkr : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) krE))
      (kiRespShp ℓ (sessionIOBound ℓ qep n) Pt)) :
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (liftE2EExpr (Pt := Pt)
        (bhBaseMirrorE dsE kqE krE)))
      (mirStepShp S ℓ (sessionIOBound ℓ qep n) (u + 1) Pt) := by
  have hnIO18 := H.hnIO_18
  unfold bhBaseMirrorE
  dsimp only [eLet, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Ext.wk, mirStepShp]
  refine sokPre_e2e_letE (sokPre_e2e_pair hds (sokPre_e2e_pair hkq hkr)) ?_
  refine sokPre_e2e_pair ?_ (sokPre_e2e_pair ?_ (sokPre_e2e_pair ?_ ?_))
  · refine H.sokPre_e2e MP hcap8ℓ hcapFit ?_ ?_
    · unfold kqAsInitPrin? krAsInitPrinResp?
      e2e_lin_tac
    · unfold kqAsInitPrin? krAsInitPrinResp?
      e2e_shp_tac
  · exact sokPre_bhBaseMirror_bundlesE (u := u) MP H hcap8ℓ hcapFit hu
  · exact sokPre_bhBaseMirror_opksE (u := u) MP H hcap8ℓ hcapFit hu
  · dsimp only [eCaseOpt,
      optZipE,
      eLet,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v,
      Ext.wk]
    refine sokPre_e2e_caseOpt
      (Sa := ((wireTightShp ℓ (2 ^ 32) 0 (sessionIOBound ℓ qep n)
                 (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.sidT S)),
               wireTightShp ℓ (2 ^ 32) 0 (sessionIOBound ℓ qep n)
                 (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.bundleT)),
              wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17)
                (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.hdrT)))
      ?_
      (by e2e_proj_tac)
      (AutoCompHaltedPrefixSOKBase.sokPre_e2e_cons (L := 2 * u)
        (H.fits_linear (by omega)) (by omega)
        (sokPre_e2e_pair (by e2e_proj_tac) (sokPre_e2e_pair (by e2e_proj_tac) (by e2e_proj_tac)))
        (by e2e_proj_tac)
        (by dsimp only [mirSendElShp]
            exact ⟨by dsimp only [wireTightShp, wireTightBaseShp,
              CryptoVerification.E2E.Costed.sidT, CryptoVerification.E2E.Costed.FinT, liftTy,
              Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftSort]
                      exact le_refl _ _,
              wireTightShp_mono le_rfl le_rfl (by omega) _, le_refl _ _⟩))
    refine sokPre_e2e_letE
      (Sa := ((wireTightShp ℓ (2 ^ 32) 0 (sessionIOBound ℓ qep n)
                 (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.sidT S)),
               wireTightShp ℓ (2 ^ 32) 0 (sessionIOBound ℓ qep n)
                 (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.bundleT)),
              wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17)
                (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.hdrT)))
      (sokPre_e2e_pair ?_ ?_)
      (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) (by e2e_shp_tac))
    · exact sokPre_kqInitSendE MP H hcap8ℓ hcapFit (by e2e_proj_tac)
    · unfold krAsHdrResp?
        krR5
        krR4
        krR3
        krR2
        krR1
      exact sokPre_e2e_optSumLeft? MP H hcap8ℓ hcapFit
        (sokPre_e2e_optSumRight? MP H hcap8ℓ hcapFit
        (sokPre_e2e_optSumRight? MP H hcap8ℓ hcapFit
        (sokPre_e2e_optSumRight? MP H hcap8ℓ hcapFit
        (sokPre_e2e_optSumRight? MP H hcap8ℓ hcapFit
        (sokPre_e2e_sumRight? MP H hcap8ℓ hcapFit (by e2e_proj_tac))))))

private theorem sokPre_bhE2EMirror_revSpksE
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)} {u : ℕ}
    (hu : u ≤ 2 * (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i) + 2) :
    SOKPre w ℓ capS MP H.hw0
      (show AEnv (liftCtx (Pt := Pt)
        (.prod (e2eDrvStateTy S ℓ)
          (.prod (CryptoVerification.E2E.Costed.keyIndQT S) CryptoVerification.E2E.Costed.keyIndRT) :: Γ)) from
        .cons ((mirStepShp S ℓ (sessionIOBound ℓ qep n) u Pt,
          (wireTightShp ℓ (2 ^ 32) (2 * u) (2 ^ 17)
             (liftTy (Pt := Pt) (.list (CryptoVerification.E2E.Costed.FinT S.N_id))),
           ((wireTightShp ℓ (2 ^ 32) (2 * u) (2 ^ 17)
               (liftTy (Pt := Pt) (.list (.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
                 (CryptoVerification.E2E.Costed.FinT S.N_recv)))),
             wireTightShp ℓ (2 ^ 32) (2 * u) (2 ^ 17)
               (liftTy (Pt := Pt) (.list (.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
                 (.prod (CryptoVerification.E2E.Costed.FinT S.N_recv)
                   (CryptoVerification.E2E.Costed.FinT S.N_opk)))))),
            ((min (qStart + 1) u, instElStepShp S ℓ u Pt),
             ((min (qStart + 1) u, wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17)
                (liftTy (Pt := Pt) (e2eInstMetaTy S ℓ))),
              (stStepShp S ℓ (sessionIOBound ℓ qep n) (u + 1) Pt, ((), ()))))))),
         (wireTightShp ℓ (2 ^ 32) 0 (sessionIOBound ℓ qep n)
            (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.keyIndQT S)),
          kiRespShp ℓ (sessionIOBound ℓ qep n) Pt)) ε)
      (.ret (liftE2EExpr (Pt := Pt)
        (eCaseOpt
          (O := e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
          (Γ := .prod (e2eDrvStateTy S ℓ)
            (.prod (CryptoVerification.E2E.Costed.keyIndQT S) CryptoVerification.E2E.Costed.keyIndRT) :: Γ)
          (optZipE
            (kqAsRevealSpkSk? (.fst (.snd .v0)))
            (krAsSpkSkResp? (.snd (.snd .v0))))
          (drvRevSpks (.fst .v0))
          (fun us => .cons (.fst (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v us))
            (drvRevSpks (.fst .v1))))))
      (wireTightShp ℓ (2 ^ 32) (2 * (u + 1)) (2 ^ 17)
        (liftTy (Pt := Pt) (.list (.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
          (CryptoVerification.E2E.Costed.FinT S.N_recv))))) := by
  dsimp only [eCaseOpt, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v]
  refine sokPre_e2e_caseOpt
    (Sa := (wireTightShp ℓ (2 ^ 32) 0 (sessionIOBound ℓ qep n)
      (liftTy (Pt := Pt) (.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
        (CryptoVerification.E2E.Costed.FinT S.N_recv))),
      wireTightBaseShp ℓ (9 * sessionIOBound ℓ qep n + 2 ^ 17) (.pbytes 32)))
    (sokPre_e2e_optZipE MP H hcap8ℓ hcapFit ?hkq ?hkr)
    (by e2e_proj_tac)
    (AutoCompHaltedPrefixSOKBase.sokPre_e2e_cons (L := 2 * u)
      (H.fits_linear (by omega)) (by omega)
      (by e2e_proj_tac) (by e2e_proj_tac)
      (by dsimp only [wireTightShp, wireTightBaseShp, CryptoVerification.E2E.Costed.FinT, liftTy,
            Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftSort]
          exact le_refl _ _))
  case hkq =>
    unfold kqAsRevealSpkSk?
      kqR12
      kqR11
      kqR10
      kqR9
      kqR8
      kqR7
      kqR6
      kqR5
      kqR4
      kqR3
      kqR2
      kqR1
    exact sokPre_e2e_optSumRight? MP H hcap8ℓ hcapFit
      (sokPre_e2e_optSumRight? MP H hcap8ℓ hcapFit
      (sokPre_e2e_optSumRight? MP H hcap8ℓ hcapFit
      (sokPre_e2e_optSumRight? MP H hcap8ℓ hcapFit
      (sokPre_e2e_optSumRight? MP H hcap8ℓ hcapFit
      (sokPre_e2e_optSumRight? MP H hcap8ℓ hcapFit
      (sokPre_e2e_optSumRight? MP H hcap8ℓ hcapFit
      (sokPre_e2e_optSumRight? MP H hcap8ℓ hcapFit
      (sokPre_e2e_optSumRight? MP H hcap8ℓ hcapFit
      (sokPre_e2e_optSumRight? MP H hcap8ℓ hcapFit
      (sokPre_e2e_optSumRight? MP H hcap8ℓ hcapFit
      (sokPre_e2e_optSumRight? MP H hcap8ℓ hcapFit
      (sokPre_e2e_sumRight? MP H hcap8ℓ hcapFit (by e2e_proj_tac)))))))))))))
  case hkr =>
    unfold krAsSpkSkResp?
      krR9
      krR8
      krR7
      krR6
      krR5
      krR4
      krR3
      krR2
      krR1
    exact sokPre_e2e_optSumRight? MP H hcap8ℓ hcapFit
      (sokPre_e2e_optSumRight? MP H hcap8ℓ hcapFit
      (sokPre_e2e_optSumRight? MP H hcap8ℓ hcapFit
      (sokPre_e2e_optSumRight? MP H hcap8ℓ hcapFit
      (sokPre_e2e_optSumRight? MP H hcap8ℓ hcapFit
      (sokPre_e2e_optSumRight? MP H hcap8ℓ hcapFit
      (sokPre_e2e_optSumRight? MP H hcap8ℓ hcapFit
      (sokPre_e2e_optSumRight? MP H hcap8ℓ hcapFit
      (sokPre_e2e_optSumRight? MP H hcap8ℓ hcapFit
      (sokPre_e2e_sumRight? MP H hcap8ℓ hcapFit (by e2e_proj_tac))))))))))

private theorem sokPre_bhE2EMirror_consumedOpksE
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)} {u : ℕ}
    (hu : u ≤ 2 * (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i) + 2) :
    SOKPre w ℓ capS MP H.hw0
      (show AEnv (liftCtx (Pt := Pt)
        (.prod (e2eDrvStateTy S ℓ)
          (.prod (CryptoVerification.E2E.Costed.keyIndQT S) CryptoVerification.E2E.Costed.keyIndRT) :: Γ)) from
        .cons ((mirStepShp S ℓ (sessionIOBound ℓ qep n) u Pt,
          (wireTightShp ℓ (2 ^ 32) (2 * u) (2 ^ 17)
             (liftTy (Pt := Pt) (.list (CryptoVerification.E2E.Costed.FinT S.N_id))),
           ((wireTightShp ℓ (2 ^ 32) (2 * u) (2 ^ 17)
               (liftTy (Pt := Pt) (.list (.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
                 (CryptoVerification.E2E.Costed.FinT S.N_recv)))),
             wireTightShp ℓ (2 ^ 32) (2 * u) (2 ^ 17)
               (liftTy (Pt := Pt) (.list (.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
                 (.prod (CryptoVerification.E2E.Costed.FinT S.N_recv)
                   (CryptoVerification.E2E.Costed.FinT S.N_opk)))))),
            ((min (qStart + 1) u, instElStepShp S ℓ u Pt),
             ((min (qStart + 1) u, wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17)
                (liftTy (Pt := Pt) (e2eInstMetaTy S ℓ))),
              (stStepShp S ℓ (sessionIOBound ℓ qep n) (u + 1) Pt, ((), ()))))))),
         (wireTightShp ℓ (2 ^ 32) 0 (sessionIOBound ℓ qep n)
            (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.keyIndQT S)),
          kiRespShp ℓ (sessionIOBound ℓ qep n) Pt)) ε)
      (.ret (liftE2EExpr (Pt := Pt)
        (eCaseOpt
          (O := e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
          (Γ := .prod (e2eDrvStateTy S ℓ)
            (.prod (CryptoVerification.E2E.Costed.keyIndQT S) CryptoVerification.E2E.Costed.keyIndRT) :: Γ)
          (kqAsAcceptOPK? (.fst (.snd .v0)))
          (drvConsumedOpks (.fst .v0))
          (fun ujoh =>
            .ite (orE (isSomeE (krAsAcceptFreshResp? (.snd (.snd .v1))))
                      (isSomeE (krAsDrKeyResp? (.snd (.snd .v1)))))
              (.cons (.pair (.fst (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v ujoh))
                       (.pair (.fst (.snd (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v ujoh)))
                              (.fst (.snd (.snd (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v ujoh))))))
                     (drvConsumedOpks (.fst .v1)))
              (drvConsumedOpks (.fst .v1))))))
      (wireTightShp ℓ (2 ^ 32) (2 * (u + 1)) (2 ^ 17)
        (liftTy (Pt := Pt) (.list (.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
          (.prod (CryptoVerification.E2E.Costed.FinT S.N_recv)
            (CryptoVerification.E2E.Costed.FinT S.N_opk)))))) := by
  dsimp only [eCaseOpt, drvConsumedOpks, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v]
  refine sokPre_e2e_caseOpt
    (Sa := (wireTightBaseShp ℓ (sessionIOBound ℓ qep n) (.fin S.N_id),
           (wireTightBaseShp ℓ (sessionIOBound ℓ qep n) (.fin S.N_recv),
           (wireTightBaseShp ℓ (sessionIOBound ℓ qep n) (.fin S.N_opk),
            wireTightShp ℓ (2 ^ 32) 0 (sessionIOBound ℓ qep n)
              (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.hdrT)))))
    ?hkq
    (by e2e_proj_tac)
    (sokPre_e2e_ite
      (sokPre_e2e_or
        (H.sokPre_e2e MP hcap8ℓ hcapFit
          (by unfold isSomeE krAsAcceptFreshResp? krR7 krR6 krR5 krR4 krR3 krR2 krR1; e2e_lin_tac) trivial)
        (H.sokPre_e2e MP hcap8ℓ hcapFit
          (by unfold isSomeE krAsDrKeyResp? krR8 krR7 krR6 krR5 krR4 krR3 krR2 krR1; e2e_lin_tac) trivial))
      (AutoCompHaltedPrefixSOKBase.sokPre_e2e_cons (L := 2 * u)
        (H.fits_linear (by omega)) (by omega)
        (sokPre_e2e_pair (by e2e_proj_tac) (sokPre_e2e_pair (by e2e_proj_tac) (by e2e_proj_tac)))
        (by e2e_proj_tac)
        (by dsimp only [wireTightShp, wireTightBaseShp, CryptoVerification.E2E.Costed.FinT, liftTy,
              Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftSort]
            exact le_refl _ _))
      (by e2e_proj_tac))
  case hkq =>
    unfold kqAsAcceptOPK? kqR6 kqR5 kqR4 kqR3 kqR2 kqR1
    exact sokPre_e2e_optSumLeft? MP H hcap8ℓ hcapFit
      (sokPre_e2e_optSumRight? MP H hcap8ℓ hcapFit
      (sokPre_e2e_optSumRight? MP H hcap8ℓ hcapFit
      (sokPre_e2e_optSumRight? MP H hcap8ℓ hcapFit
      (sokPre_e2e_optSumRight? MP H hcap8ℓ hcapFit
      (sokPre_e2e_optSumRight? MP H hcap8ℓ hcapFit
      (sokPre_e2e_sumRight? MP H hcap8ℓ hcapFit (by e2e_proj_tac)))))))

theorem sokPre_bhE2EMirrorE
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)} {u : ℕ}
    {σE : E2EExprS ℓ MP Γ
      (e2eDrvStateTy S ℓ)}
    {kqE : E2EExprS ℓ MP Γ
      (CryptoVerification.E2E.Costed.keyIndQT S)}
    {krE : E2EExprS ℓ MP Γ
      CryptoVerification.E2E.Costed.keyIndRT}
    (hu : u ≤ 2 * (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i) + 2)
    (hσ : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) σE))
      ((mirStepShp S ℓ (sessionIOBound ℓ qep n) u Pt,
        (wireTightShp ℓ (2 ^ 32) (2 * u) (2 ^ 17)
           (liftTy (Pt := Pt) (.list (CryptoVerification.E2E.Costed.FinT S.N_id))),
         ((wireTightShp ℓ (2 ^ 32) (2 * u) (2 ^ 17)
             (liftTy (Pt := Pt) (.list (.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
               (CryptoVerification.E2E.Costed.FinT S.N_recv)))),
           wireTightShp ℓ (2 ^ 32) (2 * u) (2 ^ 17)
             (liftTy (Pt := Pt) (.list (.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
               (.prod (CryptoVerification.E2E.Costed.FinT S.N_recv)
                 (CryptoVerification.E2E.Costed.FinT S.N_opk)))))),
          ((min (qStart + 1) u, instElStepShp S ℓ u Pt),
           ((min (qStart + 1) u, wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17)
              (liftTy (Pt := Pt) (e2eInstMetaTy S ℓ))),
            (stStepShp S ℓ (sessionIOBound ℓ qep n) (u + 1) Pt, ((), ())))))))))
    (hkq : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) kqE))
      (wireTightShp ℓ (2 ^ 32) 0 (sessionIOBound ℓ qep n)
        (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.keyIndQT S))))
    (hkr : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) krE))
      (kiRespShp ℓ (sessionIOBound ℓ qep n) Pt)) :
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (liftE2EExpr (Pt := Pt)
        (bhE2EMirrorE σE kqE krE)))
      (drvStepShp S ℓ Pt qStart (sessionIOBound ℓ qep n) (u + 1)) := by
  have hnIO18 := H.hnIO_18
  unfold bhE2EMirrorE
  dsimp only [eLet, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Ext.wk, drvStepShp]
  refine sokPre_e2e_letE (sokPre_e2e_pair hσ (sokPre_e2e_pair hkq hkr)) ?_
  refine sokPre_e2e_pair
    (sokPre_bhBaseMirrorE MP H hcap8ℓ hcapFit hu
      (by e2e_proj_tac)
      (by e2e_proj_tac)
      (by e2e_proj_tac))
    (sokPre_e2e_pair ?_ (sokPre_e2e_pair (sokPre_e2e_pair ?_ ?_) ?_))
  · refine H.sokPre_e2e MP hcap8ℓ hcapFit ?_ ?_
    · unfold kqAsCorruptIK? krAsCorrResp?
      e2e_lin_tac
    · unfold kqAsCorruptIK? krAsCorrResp?
      e2e_shp_tac
  · exact sokPre_bhE2EMirror_revSpksE (u := u) MP H hcap8ℓ hcapFit hu
  · exact sokPre_bhE2EMirror_consumedOpksE (u := u) MP H hcap8ℓ hcapFit hu
  · e2e_proj_tac

theorem sokPre_pqxdhCallPrim
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    (o : CryptoVerification.E2E.Costed.E2ECryptoOp)
    {e : E2EExprS ℓ MP Γ (o.dom ℓ)}
    (ho : o = .pow8 ∨ o = .x25519Base ∨ o = .x25519 ∨ o = .sigSign ∨ o = .sigVerify ∨
          o = .kemKeyGen ∨ o = .kemEncaps ∨ o = .kemDecaps ∨ o = .hkdfDerive96 ∨
          o = .isCanonical)
    (hlin : aExprLin w ℓ H.linCap H.ioLinCap MP ε e) :
    SOKPre w ℓ capS MP H.hw0 ε
      (liftSessionComp (Pt := Pt) ((pqxdhHk ℓ MP).callPrim o e))
      (wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17) (liftTy (Pt := Pt) (o.cod ℓ))) := by
  dsimp only [pqxdhHk, mkStepAPqxdhHooks, E2EPqxdhHooks.callPrim, e2eCryptoOp, liftSessionComp]
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact H.sokPre_e2e MP hcap8ℓ hcapFit hlin (by
      dsimp only [aExprShp, e2eCryptoOpShp, wireTightShp, wireTightBaseShp, liftTy,
        Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftSort,
        CryptoVerification.E2E.Costed.E2ECryptoOp.cod, CryptoVerification.E2E.Costed.PB,
        CryptoVerification.E2E.Costed.drKeyT, Shp.Le, pnat32_val, pnat64_val, pnat1568_val,
        pnat3168_val]
      try decide)

theorem sokPre_sBytes32C
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)} :
    SOKPre w ℓ capS MP H.hw0 ε
      (liftSessionComp (Pt := Pt)
        (sBytes32C (pqxdhHk ℓ MP)))
      (2, 577) := by
  have hnIO18 := H.hnIO_18
  exact H.sokPre_sess MP hcap8ℓ hcapFit (by e2e_lin_tac) (by e2e_shp_tac)

theorem sokPre_sRandom64C
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)} :
    SOKPre w ℓ capS MP H.hw0 ε
      (liftSessionComp (Pt := Pt)
        (sRandom64C (pqxdhHk ℓ MP)))
      (wireTightBaseShp ℓ (2 ^ 17) (.pbytes 64)) := by
  have hnIO18 := H.hnIO_18
  unfold sRandom64C
  dsimp only [bindV]
  refine sokPre_sess_bind (sokPre_sBytes32C MP H hcap8ℓ hcapFit) ?_
  refine sokPre_sess_bind (sokPre_sBytes32C MP H hcap8ℓ hcapFit) ?_
  exact H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) (by e2e_shp_tac)

theorem sokPre_sDrKey96C
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)} :
    SOKPre w ℓ capS MP H.hw0 ε
      (liftSessionComp (Pt := Pt)
        (sDrKey96C (pqxdhHk ℓ MP)))
      (wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17) (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.drKeyT)) := by
  unfold sDrKey96C
  dsimp only [bindV]
  refine sokPre_sess_bind (sokPre_sBytes32C MP H hcap8ℓ hcapFit) ?_
  refine sokPre_sess_bind (sokPre_sBytes32C MP H hcap8ℓ hcapFit) ?_
  refine sokPre_sess_bind (sokPre_sBytes32C MP H hcap8ℓ hcapFit) ?_
  exact H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) (by e2e_shp_tac)

theorem sokPre_sKemKeyGenC
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)} :
    SOKPre w ℓ capS MP H.hw0 ε
      (liftSessionComp (Pt := Pt)
        (sKemKeyGenC (pqxdhHk ℓ MP)))
      (wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17)
        (liftTy (Pt := Pt) (.prod (CryptoVerification.E2E.Costed.PB 1568)
          (CryptoVerification.E2E.Costed.PB 3168)))) := by
  unfold sKemKeyGenC
  dsimp only [bindV]
  refine sokPre_sess_bind (sokPre_sRandom64C MP H hcap8ℓ hcapFit) ?_
  exact sokPre_pqxdhCallPrim MP H hcap8ℓ hcapFit .kemKeyGen (by simp) (by e2e_lin_tac)

theorem sokPre_findHonestCFuel
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {nFuel L bCap : ℕ}
    {prinsE : E2EExprS ℓ MP Γ
      (.list (.prod .nat e2ePrincipalEntryTy))}
    {ikBE : E2EExprS ℓ MP Γ
      (CryptoVerification.E2E.Costed.PB 32)}
    (hnFuel : nFuel ≤ b.q_total)
    (hp : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) prinsE))
      (L, (2 ^ 32, prinEntryStepShp ℓ (sessionIOBound ℓ qep n) Pt)))
    (hik : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) ikBE))
      (wireTightBaseShp ℓ bCap (.pbytes 32)))
    (_hbCap : bCap ≤ 9 * sessionIOBound ℓ qep n + 2 ^ 17) :
    SOKPre w ℓ capS MP H.hw0 ε
      (liftSessionComp (Pt := Pt)
        (findHonestCFuel (S := S) (pqxdhHk ℓ MP) nFuel
          prinsE ikBE))
      (show Shp (.opt (liftTy (Pt := Pt)
          (.prod .nat e2ePrincipalEntryTy)))
        from (2 ^ 32, prinEntryStepShp ℓ (sessionIOBound ℓ qep n) Pt)) := by
  have hnIO18 := H.hnIO_18
  have hK : Fits w (min nFuel S.N_id) :=
    H.fits_linear (by have := Nat.min_le_left nFuel S.N_id; omega)
  unfold findHonestCFuel
  dsimp only [letV, bindV, findMV, pqxdhHk, mkStepAPqxdhHooks, E2EPqxdhHooks.pureOp, e2ePureOp]
  refine sokPre_sess_bind (sokPre_e2e_pair hp hik) ?_
  refine sokPre_sess_bind
    (sokPre_pqxdhCallPrim MP H hcap8ℓ hcapFit .pow8 (by simp) (by e2e_lin_tac)) ?_
  refine sokPre_sess_findM
    (Sl := (L, (2 ^ 32, prinEntryStepShp ℓ (sessionIOBound ℓ qep n) Pt))) hK
    (by e2e_proj_tac) ?_ (le_refl _ _)
  refine sokPre_sess_bind
    (sokPre_pqxdhCallPrim MP H hcap8ℓ hcapFit .pow8 (by simp) (by e2e_lin_tac)) ?_
  exact H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial

theorem sokPre_isAdvRegC
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {nAdv L bCap : ℕ}
    {advE : E2EExprS ℓ MP Γ
      (.list (.prod (CryptoVerification.E2E.Costed.PB 32) (CryptoVerification.E2E.Costed.PB 32)))}
    {pkE : E2EExprS ℓ MP Γ
      (CryptoVerification.E2E.Costed.PB 32)}
    (hnAdv : nAdv ≤ b.q_total)
    (ha : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) advE))
      (L, (wireTightBaseShp ℓ (9 * sessionIOBound ℓ qep n + 2 ^ 17) (.pbytes 32),
           wireTightBaseShp ℓ (9 * sessionIOBound ℓ qep n + 2 ^ 17) (.pbytes 32))))
    (hpk : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) pkE))
      (wireTightBaseShp ℓ bCap (.pbytes 32)))
    (_hbCap : bCap ≤ 9 * sessionIOBound ℓ qep n + 2 ^ 17) :
    SOKPre w ℓ capS MP H.hw0 ε
      (liftSessionComp (Pt := Pt)
        (isAdvRegC (pqxdhHk ℓ MP) nAdv advE pkE))
      () := by
  have hnIO18 := H.hnIO_18
  have hK : Fits w nAdv := H.fits_linear (by omega)
  unfold isAdvRegC
  dsimp only [letV, bindV, anyMV, pqxdhHk, mkStepAPqxdhHooks, E2EPqxdhHooks.pureOp, e2ePureOp]
  refine sokPre_sess_bind (sokPre_e2e_pair ha hpk) ?_
  refine sokPre_sess_bind
    (sokPre_pqxdhCallPrim MP H hcap8ℓ hcapFit .pow8 (by simp) (by e2e_lin_tac)) ?_
  refine sokPre_sess_anyM hK (by e2e_proj_tac) ?_
  refine sokPre_sess_bind
    (sokPre_pqxdhCallPrim MP H hcap8ℓ hcapFit .pow8 (by simp) (by e2e_lin_tac)) ?_
  exact H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial

theorem sokPre_isGameSpkCFuel
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {nFuel L bCap : ℕ}
    {spkE : E2EExprS ℓ MP Γ
      (.list (.prod (.prod .nat .nat)
        e2eSpkBundleEntryTy))}
    {pkE : E2EExprS ℓ MP Γ
      (CryptoVerification.E2E.Costed.PB 32)}
    (hnFuel : nFuel ≤ b.q_total)
    (hs : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) spkE))
      (L, ((2 ^ 32, 2 ^ 32), wireTightShp ℓ (2 ^ 32) 0 (9 * sessionIOBound ℓ qep n + 2 ^ 17) (liftTy (ℓ := ℓ) (Pt := Pt) e2eSpkBundleEntryTy))))
    (hpk : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) pkE))
      (wireTightBaseShp ℓ bCap (.pbytes 32)))
    (_hbCap : bCap ≤ 9 * sessionIOBound ℓ qep n + 2 ^ 17) :
    SOKPre w ℓ capS MP H.hw0 ε
      (liftSessionComp (Pt := Pt)
        (isGameSpkCFuel (S := S) (pqxdhHk ℓ MP) nFuel
          spkE pkE))
      () := by
  have hnIO18 := H.hnIO_18
  have hK : Fits w (min nFuel S.N_spk_tot) :=
    H.fits_linear (by have := Nat.min_le_left nFuel S.N_spk_tot; omega)
  unfold isGameSpkCFuel
  dsimp only [letV, bindV, anyMV]
  refine sokPre_sess_bind (sokPre_e2e_pair hs hpk) ?_
  refine sokPre_sess_bind
    (sokPre_pqxdhCallPrim MP H hcap8ℓ hcapFit .pow8 (by simp) (by e2e_lin_tac)) ?_
  refine sokPre_sess_anyM hK (by e2e_proj_tac) ?_
  refine sokPre_sess_bind
    (sokPre_pqxdhCallPrim MP H hcap8ℓ hcapFit .pow8 (by simp) (by e2e_lin_tac)) ?_
  exact H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial

theorem sokPre_isGameOpkCFuel
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {nFuel L bCap : ℕ}
    {opkE : E2EExprS ℓ MP Γ
      (.list (.prod (.prod .nat (.prod .nat .nat))
        e2eOpkEntryTy))}
    {pkE : E2EExprS ℓ MP Γ
      (CryptoVerification.E2E.Costed.PB 32)}
    (hnFuel : nFuel ≤ b.q_total)
    (ho : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) opkE))
      (L, ((2 ^ 32, (2 ^ 32, 2 ^ 32)), wireTightShp ℓ (2 ^ 32) 0 (9 * sessionIOBound ℓ qep n + 2 ^ 17) (liftTy (ℓ := ℓ) (Pt := Pt) e2eOpkEntryTy))))
    (hpk : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) pkE))
      (wireTightBaseShp ℓ bCap (.pbytes 32)))
    (_hbCap : bCap ≤ 9 * sessionIOBound ℓ qep n + 2 ^ 17) :
    SOKPre w ℓ capS MP H.hw0 ε
      (liftSessionComp (Pt := Pt)
        (isGameOpkCFuel (S := S) (pqxdhHk ℓ MP) nFuel
          opkE pkE))
      () := by
  have hnIO18 := H.hnIO_18
  have hK : Fits w (min nFuel S.N_opk_tot) :=
    H.fits_linear (by have := Nat.min_le_left nFuel S.N_opk_tot; omega)
  unfold isGameOpkCFuel
  dsimp only [letV, bindV, anyMV, pqxdhHk, mkStepAPqxdhHooks, E2EPqxdhHooks.pureOp, e2ePureOp]
  refine sokPre_sess_bind (sokPre_e2e_pair ho hpk) ?_
  refine sokPre_sess_bind
    (sokPre_pqxdhCallPrim MP H hcap8ℓ hcapFit .pow8 (by simp) (by e2e_lin_tac)) ?_
  refine sokPre_sess_anyM hK (by e2e_proj_tac) ?_
  refine sokPre_sess_bind
    (sokPre_pqxdhCallPrim MP H hcap8ℓ hcapFit .pow8 (by simp) (by e2e_lin_tac)) ?_
  exact H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial

theorem sokPre_koskBundleOkCFuel
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {nFuel u : ℕ}
    {stE : E2EExprS ℓ MP Γ
      (e2eKeyIndStateTy ℓ S)}
    {bndE : E2EExprS ℓ MP Γ
      CryptoVerification.E2E.Costed.bundleT}
    (hnFuel : nFuel ≤ b.q_total)
    (hst : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) stE))
      (stStepShp S ℓ (sessionIOBound ℓ qep n) u Pt))
    (hbnd : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) bndE))
      (wireTightShp ℓ (2 ^ 32) 0 (sessionIOBound ℓ qep n)
        (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.bundleT))) :
    SOKPre w ℓ capS MP H.hw0 ε
      (liftSessionComp (Pt := Pt)
        (koskBundleOkCFuel (pqxdhHk ℓ MP) nFuel
          stE bndE))
      () := by
  have hnIO18 := H.hnIO_18
  unfold koskBundleOkCFuel
  dsimp only [letV, bindV, caseOptV]
  refine sokPre_sess_bind (sokPre_e2e_pair hst hbnd) ?_
  refine sokPre_sess_bind
    (sokPre_findHonestCFuel MP H hcap8ℓ hcapFit hnFuel
      (by e2e_proj_tac)
      (by e2e_proj_tac) (by omega)) ?_
  refine sokPre_sess_bind
    (sokPre_isAdvRegC MP H hcap8ℓ hcapFit hnFuel
      (by e2e_proj_tac)
      (by e2e_proj_tac) (by omega)) ?_
  refine sokPre_sess_bind
    (sokPre_isGameSpkCFuel MP H hcap8ℓ hcapFit hnFuel
      (by e2e_proj_tac)
      (by e2e_proj_tac) (by omega)) ?_
  refine sokPre_sess_bind
    (sokPre_isAdvRegC MP H hcap8ℓ hcapFit hnFuel
      (by e2e_proj_tac)
      (by e2e_proj_tac) (by omega)) ?_
  refine sokPre_sess_bind (Sa := ())
    (sokPre_sess_caseOpt
      (Sa := (wireTightBaseShp ℓ (sessionIOBound ℓ qep n) .pu32,
        wireTightBaseShp ℓ (sessionIOBound ℓ qep n) (.pbytes 32)))
      (by e2e_proj_tac)
      (H.sokPre_e2e MP hcap8ℓ hcapFit trivial trivial)
      (sokPre_sess_bind
        (sokPre_isGameOpkCFuel MP H hcap8ℓ hcapFit hnFuel
          (by e2e_proj_tac)
          (by e2e_proj_tac) (by omega))
        (sokPre_sess_bind
          (sokPre_isAdvRegC MP H hcap8ℓ hcapFit hnFuel
            (by e2e_proj_tac)
            (by e2e_proj_tac) (by omega))
          (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial)))) ?_
  exact H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial

theorem sokPre_koskSenderOkCFuel
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {nFuel u : ℕ}
    {stE : E2EExprS ℓ MP Γ
      (e2eKeyIndStateTy ℓ S)}
    {ikE : E2EExprS ℓ MP Γ
      (CryptoVerification.E2E.Costed.PB 32)}
    (hnFuel : nFuel ≤ b.q_total)
    (hst : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) stE))
      (stStepShp S ℓ (sessionIOBound ℓ qep n) u Pt))
    (hik : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) ikE))
      (wireTightBaseShp ℓ (sessionIOBound ℓ qep n) (.pbytes 32))) :
    SOKPre w ℓ capS MP H.hw0 ε
      (liftSessionComp (Pt := Pt)
        (koskSenderOkCFuel (pqxdhHk ℓ MP) nFuel
          stE ikE))
      () := by
  have hnIO18 := H.hnIO_18
  unfold koskSenderOkCFuel
  dsimp only [letV, bindV]
  refine sokPre_sess_bind (sokPre_e2e_pair hst hik) ?_
  refine sokPre_sess_bind
    (sokPre_findHonestCFuel MP H hcap8ℓ hcapFit hnFuel
      (by e2e_proj_tac)
      (by e2e_proj_tac) (by omega)) ?_
  refine sokPre_sess_bind
    (sokPre_isAdvRegC MP H hcap8ℓ hcapFit hnFuel
      (by e2e_proj_tac)
      (by e2e_proj_tac) (by omega)) ?_
  exact H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial

theorem sokPre_resolveSigPkCFuel
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {nFuel L : ℕ}
    {prinsE : E2EExprS ℓ MP Γ
      (.list (.prod .nat e2ePrincipalEntryTy))}
    {ikBE : E2EExprS ℓ MP Γ
      (CryptoVerification.E2E.Costed.PB 32)}
    (hnFuel : nFuel ≤ b.q_total)
    (hp : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) prinsE))
      (L, (2 ^ 32, prinEntryStepShp ℓ (sessionIOBound ℓ qep n) Pt)))
    (hik : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) ikBE))
      (wireTightBaseShp ℓ (sessionIOBound ℓ qep n) (.pbytes 32))) :
    SOKPre w ℓ capS MP H.hw0 ε
      (liftSessionComp (Pt := Pt)
        (resolveSigPkCFuel (S := S) (pqxdhHk ℓ MP) nFuel
          prinsE ikBE))
      (wireTightBaseShp ℓ (9 * sessionIOBound ℓ qep n + 2 ^ 17) (.pbytes 32)) := by
  have hnIO18 := H.hnIO_18
  unfold resolveSigPkCFuel
  dsimp only [letV, bindV, eCaseOpt]
  refine sokPre_sess_bind (sokPre_e2e_pair hp hik) ?_
  refine sokPre_sess_bind
    (sokPre_findHonestCFuel MP H hcap8ℓ hcapFit hnFuel
      (by e2e_proj_tac)
      (by e2e_proj_tac) (by omega)) ?_
  refine sokPre_e2e_caseOpt
    (Sa := (2 ^ 32, prinEntryStepShp ℓ (sessionIOBound ℓ qep n) Pt))
    (by e2e_proj_tac)
    (sokPre_mono (wireTightBaseShp_mono (b₁ := sessionIOBound ℓ qep n)
      (b₂ := 9 * sessionIOBound ℓ qep n + 2 ^ 17) (.pbytes 32) (by omega)) (by e2e_proj_tac))
    (by e2e_proj_tac)

theorem sokPre_honestPeerCFuel
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {nFuel L : ℕ}
    {prinsE : E2EExprS ℓ MP Γ
      (.list (.prod .nat e2ePrincipalEntryTy))}
    {ikBE : E2EExprS ℓ MP Γ
      (CryptoVerification.E2E.Costed.PB 32)}
    (hnFuel : nFuel ≤ b.q_total)
    (hp : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) prinsE))
      (L, (2 ^ 32, prinEntryStepShp ℓ (sessionIOBound ℓ qep n) Pt)))
    (hik : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) ikBE))
      (wireTightBaseShp ℓ (sessionIOBound ℓ qep n) (.pbytes 32))) :
    SOKPre w ℓ capS MP H.hw0 ε
      (liftSessionComp (Pt := Pt)
        (honestPeerCFuel (S := S) (pqxdhHk ℓ MP) nFuel
          prinsE ikBE))
      (show Shp (.opt .nat) from (2 ^ 32 : ℕ)) := by
  have hnIO18 := H.hnIO_18
  unfold honestPeerCFuel
  dsimp only [bindV, eCaseOpt]
  refine sokPre_sess_bind (sokPre_findHonestCFuel MP H hcap8ℓ hcapFit hnFuel hp hik (by omega)) ?_
  refine sokPre_e2e_caseOpt
    (Sa := (2 ^ 32, prinEntryStepShp ℓ (sessionIOBound ℓ qep n) Pt))
    (by e2e_proj_tac)
    (H.sokPre_e2e MP hcap8ℓ hcapFit trivial (Nat.zero_le _))
    (sokPre_e2e_ite
      (sokPre_e2e_not (by e2e_proj_tac))
      (sokPre_e2e_some (by e2e_proj_tac))
      (H.sokPre_e2e MP hcap8ℓ hcapFit trivial (Nat.zero_le _)))

theorem sokPre_checkProvCFuel
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {nFuel u : ℕ}
    {stE : E2EExprS ℓ MP Γ
      (e2eKeyIndStateTy ℓ S)}
    {bndE : E2EExprS ℓ MP Γ
      CryptoVerification.E2E.Costed.bundleT}
    (hnFuel : nFuel ≤ b.q_total)
    (hst : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) stE))
      (stStepShp S ℓ (sessionIOBound ℓ qep n) u Pt))
    (hbnd : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) bndE))
      (wireTightShp ℓ (2 ^ 32) 0 (sessionIOBound ℓ qep n)
        (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.bundleT))) :
    SOKPre w ℓ capS MP H.hw0 ε
      (liftSessionComp (Pt := Pt)
        (checkProvCFuel (pqxdhHk ℓ MP) nFuel
          stE bndE))
      ((), ((), ())) := by
  have hnIO18 := H.hnIO_18
  have hKSpk : Fits w (min nFuel S.N_spk_tot) :=
    H.fits_linear (by have := Nat.min_le_left nFuel S.N_spk_tot; omega)
  have hKOpk : Fits w (min nFuel S.N_opk_tot) :=
    H.fits_linear (by have := Nat.min_le_left nFuel S.N_opk_tot; omega)
  unfold checkProvCFuel
  dsimp only [letV, bindV, caseOptV, anyMV, pqxdhHk, mkStepAPqxdhHooks, E2EPqxdhHooks.pureOp,
    e2ePureOp]
  refine sokPre_sess_bind (sokPre_e2e_pair hst hbnd) ?_
  refine sokPre_sess_bind
    (sokPre_findHonestCFuel MP H hcap8ℓ hcapFit hnFuel
      (by e2e_proj_tac)
      (by e2e_proj_tac) (by omega)) ?_
  refine sokPre_sess_caseOpt
    (by e2e_proj_tac)
    (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) ⟨trivial, trivial, trivial⟩) ?_
  refine sokPre_sess_bind
    (sokPre_pqxdhCallPrim MP H hcap8ℓ hcapFit .pow8 (by simp) (by e2e_lin_tac)) ?_
  refine sokPre_sess_bind
    (sokPre_sess_anyM hKSpk
      (by e2e_proj_tac)
      (sokPre_sess_bind
        (sokPre_pqxdhCallPrim MP H hcap8ℓ hcapFit .pow8 (by simp) (by e2e_lin_tac))
        (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial))) ?_
  refine sokPre_sess_bind
    (sokPre_e2e_anyB hKSpk
      (by e2e_proj_tac)
      (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial)) ?_
  refine sokPre_sess_bind (Sa := ())
    (sokPre_sess_caseOpt
      (Sa := (wireTightBaseShp ℓ (sessionIOBound ℓ qep n) .pu32,
        wireTightBaseShp ℓ (sessionIOBound ℓ qep n) (.pbytes 32)))
      (by e2e_proj_tac)
      (H.sokPre_e2e MP hcap8ℓ hcapFit trivial trivial)
      (sokPre_sess_bind
        (sokPre_pqxdhCallPrim MP H hcap8ℓ hcapFit .pow8 (by simp) (by e2e_lin_tac))
        (sokPre_sess_anyM hKOpk
          (by e2e_proj_tac)
          (sokPre_sess_bind
            (sokPre_pqxdhCallPrim MP H hcap8ℓ hcapFit .pow8 (by simp) (by e2e_lin_tac))
            (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial))))) ?_
  exact H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) ⟨trivial, trivial, trivial⟩

theorem sokPre_optPow8C
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {bCap : ℕ}
    {pkOptE : E2EExprS ℓ MP Γ
      (.opt (CryptoVerification.E2E.Costed.PB 32))}
    (hpk : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) pkOptE))
      (show Shp (.opt (PB 32)) from wireTightBaseShp ℓ bCap (.pbytes 32)))
    (_hbCap : bCap ≤ 9 * sessionIOBound ℓ qep n + 2 ^ 17) :
    SOKPre w ℓ capS MP H.hw0 ε
      (liftSessionComp (Pt := Pt)
        (optPow8C (pqxdhHk ℓ MP) pkOptE))
      (show Shp (.opt (PB 32)) from wireTightBaseShp ℓ (2 ^ 17) (.pbytes 32)) := by
  unfold optPow8C
  dsimp only [caseOptV, bindV]
  refine sokPre_sess_caseOpt hpk
    (H.sokPre_e2e MP hcap8ℓ hcapFit trivial (shp_zero_le _ _)) ?_
  refine sokPre_sess_bind
    (sokPre_pqxdhCallPrim MP H hcap8ℓ hcapFit .pow8 (by simp) (by e2e_lin_tac)) ?_
  e2e_proj_tac

private theorem sokPre_optPb32EqE
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {xE yE : E2EExprS ℓ MP Γ
      (.opt (CryptoVerification.E2E.Costed.PB 32))}
    (hx : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) xE))
      (show Shp (.opt (PB 32)) from wireTightBaseShp ℓ (2 ^ 17) (.pbytes 32)))
    (hy : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) yE))
      (show Shp (.opt (PB 32)) from wireTightBaseShp ℓ (2 ^ 17) (.pbytes 32))) :
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (liftE2EExpr (Pt := Pt)
        (optPb32EqE (pqxdhHk ℓ MP) xE yE)))
      () := by
  have _hnIO18 := H.hnIO_18
  unfold optPb32EqE
    optEqByE
  dsimp only [eLet, eCaseOpt, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Ext.wk, pqxdhHk,
    mkStepAPqxdhHooks, E2EPqxdhHooks.pureOp, e2ePureOp]
  refine sokPre_e2e_letE (sokPre_e2e_pair hx hy) ?_
  refine sokPre_e2e_caseOpt
    (Sa := wireTightBaseShp ℓ (2 ^ 17) (.pbytes 32))
    (by e2e_proj_tac)
    (sokPre_e2e_caseOpt (Sa := wireTightBaseShp ℓ (2 ^ 17) (.pbytes 32))
      (by e2e_proj_tac)
      (H.sokPre_e2e MP hcap8ℓ hcapFit trivial trivial)
      (H.sokPre_e2e MP hcap8ℓ hcapFit trivial trivial))
    (sokPre_e2e_caseOpt (Sa := wireTightBaseShp ℓ (2 ^ 17) (.pbytes 32))
      (by e2e_proj_tac)
      (H.sokPre_e2e MP hcap8ℓ hcapFit trivial trivial)
      (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial))

theorem sokPre_partnerC
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {sE : E2EExprS ℓ MP Γ
      (e2eInitiatorEntryTy ℓ S)}
    {rE : E2EExprS ℓ MP Γ
      (e2eRespEntryTy ℓ S)}
    (hs : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) sE))
      (initEntryStepShp S ℓ (sessionIOBound ℓ qep n) Pt))
    (hr : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) rE))
      (respEntryStepShp S ℓ (sessionIOBound ℓ qep n) Pt)) :
    SOKPre w ℓ capS MP H.hw0 ε
      (liftSessionComp (Pt := Pt)
        (partnerC (pqxdhHk ℓ MP) sE rE))
      () := by
  have hnIO18 := H.hnIO_18
  unfold partnerC
  dsimp only [letV, bindV, pqxdhHk, mkStepAPqxdhHooks, E2EPqxdhHooks.pureOp, e2ePureOp]
  refine sokPre_sess_bind (sokPre_e2e_pair hs hr) ?_
  refine sokPre_sess_bind
    (sokPre_pqxdhCallPrim MP H hcap8ℓ hcapFit .pow8 (by simp) (by e2e_lin_tac)) ?_
  refine sokPre_sess_bind
    (sokPre_pqxdhCallPrim MP H hcap8ℓ hcapFit .pow8 (by simp) (by e2e_lin_tac)) ?_
  refine sokPre_sess_bind
    (sokPre_pqxdhCallPrim MP H hcap8ℓ hcapFit .pow8 (by simp) (by e2e_lin_tac)) ?_
  refine sokPre_sess_bind
    (sokPre_pqxdhCallPrim MP H hcap8ℓ hcapFit .pow8 (by simp) (by e2e_lin_tac)) ?_
  refine sokPre_sess_bind
    (sokPre_pqxdhCallPrim MP H hcap8ℓ hcapFit .pow8 (by simp) (by e2e_lin_tac)) ?_
  refine sokPre_sess_bind
    (sokPre_pqxdhCallPrim MP H hcap8ℓ hcapFit .pow8 (by simp) (by e2e_lin_tac)) ?_
  refine sokPre_sess_bind
    (sokPre_optPow8C MP H hcap8ℓ hcapFit (by e2e_proj_tac) le_rfl) ?_
  refine sokPre_sess_bind
    (sokPre_optPow8C MP H hcap8ℓ hcapFit (by e2e_proj_tac) (by omega)) ?_
  refine sokPre_e2e_and
    (sokPre_e2e_and
      (sokPre_e2e_and
        (sokPre_e2e_and
          (sokPre_e2e_and
            (sokPre_e2e_and
              (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial)
              (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial))
            (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial))
          (sokPre_optPb32EqE MP H hcap8ℓ hcapFit (by e2e_proj_tac) (by e2e_proj_tac)))
        (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial))
      (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial))
    (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial)

theorem sokPre_partnerRandKeyCFuel
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {nFuel L : ℕ}
    {respE : E2EExprS ℓ MP Γ
      (.list (e2eRespEntryTy ℓ S))}
    {sE : E2EExprS ℓ MP Γ
      (e2eInitiatorEntryTy ℓ S)}
    (hnFuel : nFuel ≤ b.q_total)
    (hresp : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) respE))
      (L, respEntryStepShp S ℓ (sessionIOBound ℓ qep n) Pt))
    (hs : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) sE))
      (initEntryStepShp S ℓ (sessionIOBound ℓ qep n) Pt)) :
    SOKPre w ℓ capS MP H.hw0 ε
      (liftSessionComp (Pt := Pt)
        (partnerRandKeyCFuel (pqxdhHk ℓ MP) nFuel
          respE sE))
      (show Shp (.opt (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.drKeyT))
        from wireTightShp ℓ (2 ^ 32) 0 (9 * sessionIOBound ℓ qep n + 2 ^ 17)
          (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.drKeyT)) := by
  have hK : Fits w (min nFuel S.N_recv_tot) :=
    H.fits_linear (by have := Nat.min_le_left nFuel S.N_recv_tot; omega)
  unfold partnerRandKeyCFuel
  dsimp only [letV, bindV, findMV]
  refine sokPre_sess_bind (sokPre_e2e_pair hresp hs) ?_
  refine sokPre_sess_bind
    (sokPre_sess_findM (Sl := (L, respEntryStepShp S ℓ (sessionIOBound ℓ qep n) Pt)) hK
      (by e2e_proj_tac)
      (sokPre_partnerC MP H hcap8ℓ hcapFit (by e2e_proj_tac) (by e2e_proj_tac))
      (le_refl _ _)) ?_
  exact H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) (by e2e_shp_tac)

end SOKHeadroom

end Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDSubA2
