/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.PqxdhSim  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.PqxdhSimTypes  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.NatRange  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDBase  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDShp  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixSOKBase
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDSubA2
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDSubB
import Computational.Proofs.E2E.Dsl.E2EStateRepr
import Computational.Proofs.E2E.Dsl.FreshnessSim
import Computational.Proofs.E2E.Dsl.LocalSessionStep
import Computational.Proofs.E2E.Dsl.LocalSessionStepAux
import Computational.Proofs.E2E.Dsl.M2Interfaces
import Computational.Proofs.E2E.Dsl.M3Interfaces
import Computational.Proofs.E2E.Dsl.PqxdhSimBranches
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
# PQXDH Branches, `kiStepHaltedClampedC`, & `localStartHaltedClampedC` `SOKPre` Proofs (`HaltedPrefixReachSOKDSubB2`)

Untrusted, proofs only (`Computational/Proofs/`). Part B of the `#67` (`COMP-SESS-1`) non-DR
subprogram `SOKPre` proofs: all 14 PQXDH 1-key-real branches, `kiStepHaltedClampedC`, and
`localStartHaltedClampedC`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDSubB2

open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (Ext bindV bndPqB bndSpkB caseOptV e2eKeyIndStateTy
  e2eOpkEntryTy e2eSpkBundleEntryTy eAny eCaseOpt eFind eLet eMap encECWideE encKEME ext_refl_wk
  ext_step_wk finValE hdrEkA hdrIkA hdrOpkId hdrPqId hdrSpkId ieTested isSomeE isTestableEFuel letV
  oeCons optMapE peIkPk peSecSign rNoneE reTested rsE stAdv stOpk stPrin stResp stSecb stSeen stSess
  stSpk stUsedNoOpk stUsedOpk v)
open Computational.Proofs.E2E.Dsl.PqxdhSimBranches (acceptNoOpkBFuel acceptOpkBFuel corruptBFuel
  genOpkBFuel genSpkBFuel initPrin1KeyBFuel initiateCFuel initiateNoOpkBFuel initiateOpkBFuel
  registerB revealBFuel revealDh1KeyRealB revealSpkBFuel ro1KeyRealB testBFuel)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixSOKBase (E2EExprS
  aenv_get_succ aenv_get_zero extSmRShp liftVar_succ liftVar_zero pnat_subtype_val pqxdhHk
  sokPre_e2e_anyB sokPre_e2e_caseOpt sokPre_e2e_cons sokPre_e2e_findB sokPre_e2e_fst sokPre_e2e_inl
  sokPre_e2e_inr sokPre_e2e_ite sokPre_e2e_letE sokPre_e2e_mapB sokPre_e2e_not sokPre_e2e_pair
  sokPre_e2e_snd sokPre_e2e_some sokPre_e2e_var_eq sokPre_sess_bind sokPre_sess_caseOpt
  sokPre_sess_caseSum sokPre_sess_ite sokPre_var wireTightBaseShp_mono wireTightShp_mono)

open scoped BigOperators ENNReal
open _root_.MainSecurity (BitCodec Fits)
open _root_.SignalPqxdh (QueryBudget Setup)
open CryptoVerification.E2E (e2eTargetGameCodec)
open CryptoVerification.E2E.Costed (e2eSig)
open CryptoVerification.E2E.Abstract (sessionIOBound)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (Expr PB Ty Var atomicE2EOps atomicSig e2eSessionTargetIface keyIndQT sidT)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs (drvTy)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux (liftE2EExpr liftSessionComp)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftTy)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv Shp le_refl)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDBase (SOKPre sokPre_bind
  sokPre_lift1Comp sokPre_mono sokPre_ret_pair)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDShp (PrefixHeadroom
  aExprLin drvStepShp drvStepShp_mono initEntryStepShp kiRespShp prinEntryStepShp respEntryStepShp
  shp_zero_le sokPre_ret_fst sokPre_ret_inl sokPre_ret_snd stStepShp stStepShp_mono wireTightBaseShp
  wireTightShp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD (prefixPauseShp)

open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDSubA2 (sokPre_bhE2EMirrorE
  sokPre_checkProvCFuel sokPre_drvSetStE sokPre_findHonestCFuel sokPre_honestPeerCFuel
  sokPre_kiQueryOkE sokPre_koskBundleOkCFuel sokPre_koskSenderOkCFuel sokPre_partnerRandKeyCFuel
  sokPre_pqxdhCallPrim sokPre_resolveSigPkCFuel sokPre_sBytes32C sokPre_sDrKey96C sokPre_sKemKeyGenC
  sokPre_sRandom64C)

open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDSubB (aExprLin_buildSecretsE
  aExprLin_encECWideE aExprLin_encKEME sokPre_acceptKeysC sokPre_beSetRevE sokPre_checkSeenEFuel
  sokPre_e2e_bool sokPre_finValE sokPre_ieSetRandE sokPre_ieSetRevE sokPre_ieSetTestedE
  sokPre_nat2EqE sokPre_nat3EqE sokPre_natEqE sokPre_oeSetConsE sokPre_peSetCorrE
  sokPre_rAcceptFreshE sokPre_rBundleE sokPre_rCorrE sokPre_rDrKeyE sokPre_rHdrE sokPre_rInitPrinE
  sokPre_rInitUnfreshE sokPre_rPkE sokPre_rSpkSkE sokPre_reSetRevE sokPre_reSetTestedE
  sokPre_recordRespCFuel sokPre_setAcceptNoOpkE sokPre_setAcceptOpkE sokPre_setAdvE sokPre_setOpkE
  sokPre_setPrinE sokPre_setRespE sokPre_setSessE sokPre_setSpkE sokPre_sidEqE sokPre_stAdv
  sokPre_stOpk sokPre_stPrin sokPre_stResp sokPre_stSess sokPre_stSpk sokPre_stUsedNoOpk
  sokPre_stUsedOpk sokPre_stVar)

section SOKHeadroom
variable {S : Setup} {ℓ qep w n capS : ℕ} {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ}
  {Pt : Type} [BitCodec Pt] [Zero Pt]
  (MP : ModelPrimArgs ℓ Pt) (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt)
  (hcap8ℓ : 18 * ℓ + 2 ^ 26 ≤ capS) (hcapFit : Fits w capS)
include MP H hcap8ℓ hcapFit

private theorem sokPre_rNoneSt
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {u uOut : ℕ}
    {st : Var Γ (e2eKeyIndStateTy ℓ S)}
    (_huOut : u ≤ uOut)
    (hst : ε.get (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar st) =
      stStepShp S ℓ (sessionIOBound ℓ qep n) u Pt) :
    SOKPre w ℓ capS MP H.hw0 ε
      (liftSessionComp (Pt := Pt)
        (.ret (rsE
          rNoneE
          (v st))))
      (kiRespShp ℓ (sessionIOBound ℓ qep n) Pt, stStepShp S ℓ (sessionIOBound ℓ qep n) uOut Pt) := by
  dsimp only [liftSessionComp, rsE]
  exact sokPre_e2e_pair
    (H.sokPre_e2e MP hcap8ℓ hcapFit
      (by unfold rNoneE; e2e_lin_tac)
      (by unfold rNoneE; e2e_shp_tac))
    (sokPre_mono (stStepShp_mono S ℓ (sessionIOBound ℓ qep n) Pt _huOut)
      (sokPre_e2e_var_eq (Pt := Pt) hst))

private theorem sokPre_isTestableEFuel
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {nFuel u : ℕ}
    {stE : E2EExprS ℓ MP Γ
      (e2eKeyIndStateTy ℓ S)}
    {sidE : E2EExprS ℓ MP Γ
      (CryptoVerification.E2E.Costed.sidT S)}
    (hnFuel : nFuel ≤ b.q_total)
    (hst : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) stE))
      (stStepShp S ℓ (sessionIOBound ℓ qep n) u Pt))
    (hsid : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) sidE))
      (wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17) (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.sidT S)))) :
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (liftE2EExpr (Pt := Pt)
        (isTestableEFuel (pqxdhHk ℓ MP) nFuel stE sidE)))
      () := by
  have hSid := H.hS_id; have hSrecv := H.hS_recv; have hSopk := H.hS_opk
  have hSno := H.hS_noopk; have hSsopk := H.hS_sopk; have hSsno := H.hS_snoopk
  have hnIO18 := H.hnIO_18
  have hKSend : Fits w (min nFuel S.N_send_tot) :=
    H.fits_linear (by have := Nat.min_le_left nFuel S.N_send_tot; omega)
  have hKRecv : Fits w (min nFuel S.N_recv_tot) :=
    H.fits_linear (by have := Nat.min_le_left nFuel S.N_recv_tot; omega)
  unfold isTestableEFuel
  dsimp only [eLet, eCaseOpt, eFind, v, Ext.wk]
  refine sokPre_e2e_letE (sokPre_e2e_pair hst hsid) ?_
  refine sokPre_e2e_caseOpt
    (sokPre_e2e_findB (Sl := (4 * u, initEntryStepShp S ℓ (sessionIOBound ℓ qep n) Pt)) hKSend
      (by e2e_proj_tac)
      (sokPre_sidEqE MP H hcap8ℓ hcapFit (by e2e_proj_tac) (by e2e_proj_tac))
      (le_refl _ _))
    (sokPre_e2e_caseOpt
      (sokPre_e2e_findB (Sl := (4 * u, respEntryStepShp S ℓ (sessionIOBound ℓ qep n) Pt)) hKRecv
        (by e2e_proj_tac)
        (sokPre_sidEqE MP H hcap8ℓ hcapFit (by e2e_proj_tac) (by e2e_proj_tac))
        (le_refl _ _))
      (H.sokPre_e2e MP hcap8ℓ hcapFit trivial trivial)
      (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial))
    (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial)

set_option maxHeartbeats 800000 in
private theorem sokPre_initPrin1KeyBFuel
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {nFuel u : ℕ}
    (st : Var Γ (e2eKeyIndStateTy ℓ S))
    {uE : E2EExprS ℓ MP Γ
      (CryptoVerification.E2E.Costed.FinT S.N_id)}
    (hnFuel : nFuel ≤ b.q_total)
    (hu : u ≤ 2 * (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i) + 2)
    (hst : ε.get (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar st) =
      stStepShp S ℓ (sessionIOBound ℓ qep n) u Pt)
    (huE : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) uE)) (32, 66)) :
    SOKPre w ℓ capS MP H.hw0 ε
      (liftSessionComp (Pt := Pt)
        (initPrin1KeyBFuel (pqxdhHk ℓ MP) nFuel st uE))
      (kiRespShp ℓ (sessionIOBound ℓ qep n) Pt, stStepShp S ℓ (sessionIOBound ℓ qep n) (u + 1) Pt) := by
  have hSid := H.hS_id; have hnIO18 := H.hnIO_18
  have hFuelLe : min nFuel S.N_id ≤ b.q_total := (Nat.min_le_left _ _).trans hnFuel
  unfold initPrin1KeyBFuel
  dsimp only [letV, bindV]
  refine sokPre_sess_bind (Sa := (2 ^ 32 : ℕ))
    (show SOKPre w ℓ capS MP H.hw0 ε
        (liftSessionComp (Pt := Pt)
          (.ret (finValE (pqxdhHk ℓ MP) uE)))
        (2 ^ 32 : ℕ) from
      sokPre_finValE MP H hcap8ℓ hcapFit hSid huE) ?_
  refine sokPre_sess_ite
    (by
      dsimp only [eAny, stPrin, Ext.wk, Ext.refl, Ext.step, ext_refl_wk, ext_step_wk]
      refine sokPre_e2e_anyB
        (Sl := (4 * u, (2 ^ 32, prinEntryStepShp ℓ (sessionIOBound ℓ qep n) Pt)))
        (H.fits_linear (by omega)) ?_ ?_
      · refine sokPre_stPrin (u := u) MP H _ ?_; dsimp only [liftVar_zero, liftVar_succ, aenv_get_zero, aenv_get_succ]; exact hst
      · exact sokPre_natEqE (Sa := 2 ^ 32) (by e2e_proj_tac) (sokPre_var MP H.hw0 _ (.succ .zero)))
    (sokPre_rNoneSt MP H hcap8ℓ hcapFit (Nat.le_succ u) (by sok_ext_dsimp; exact hst)) ?_
  refine sokPre_sess_bind (sokPre_sBytes32C MP H hcap8ℓ hcapFit) ?_
  refine sokPre_sess_bind
    (sokPre_pqxdhCallPrim MP H hcap8ℓ hcapFit .x25519Base (Or.inr (Or.inl rfl)) trivial) ?_
  dsimp only [liftSessionComp, rsE, stPrin, Ext.wk, Ext.refl, Ext.step, ext_refl_wk, ext_step_wk]
  have hPbMono : Shp.Le (S := atomicSig ℓ Pt) (.base (.pbytes 32))
      (wireTightBaseShp ℓ (2 ^ 17) (.pbytes 32))
      (wireTightBaseShp ℓ (9 * sessionIOBound ℓ qep n + 2 ^ 17) (.pbytes 32)) :=
    wireTightBaseShp_mono (.pbytes 32) (by omega)
  have hSecMono : Shp.Le (S := atomicSig ℓ Pt) (.base (.pbytes 32))
      (2, 577)
      (wireTightBaseShp ℓ (9 * sessionIOBound ℓ qep n + 2 ^ 17) (.pbytes 32)) := by
    dsimp only [wireTightBaseShp, Shp.Le, pnat_subtype_val, AutoCompHaltedPrefixSOKBase.pnat32_val]
    refine ⟨?_, by omega⟩
    rw [Nat.div_div_eq_div_mul]; omega
  refine sokPre_e2e_pair
    (sokPre_rInitPrinE
      (sokPre_e2e_var_eq (Pt := Pt) rfl)
      (sokPre_e2e_var_eq (Pt := Pt) rfl))
    (sokPre_setPrinE (Nat.le_succ u) ?_ ?_)
  · refine sokPre_stVar (u := u) MP H _ ?_; dsimp only [liftVar_zero, liftVar_succ, aenv_get_zero, aenv_get_succ]; exact hst
  · refine sokPre_e2e_cons (L := 4 * u) (H.fits_linear (by omega)) (by omega)
      (sokPre_e2e_pair (sokPre_var MP H.hw0 _ (.succ (.succ .zero)))
        (sokPre_e2e_pair (sokPre_mono hSecMono (sokPre_e2e_var_eq (Pt := Pt) rfl))
          (sokPre_e2e_pair (sokPre_e2e_var_eq (Pt := Pt) rfl)
            (sokPre_e2e_pair (sokPre_mono hSecMono (sokPre_e2e_var_eq (Pt := Pt) rfl))
              (sokPre_e2e_pair (sokPre_mono hPbMono (sokPre_e2e_var_eq (Pt := Pt) rfl))
                (sokPre_e2e_bool false)))))) ?_
      ⟨by dsimp only [Shp.Le]; rw [aenv_get_succ, aenv_get_succ, aenv_get_zero],
       ⟨le_refl _ _, ⟨le_refl _ _, ⟨le_refl _ _, ⟨le_refl _ _, trivial⟩⟩⟩⟩⟩
    refine sokPre_stPrin (u := u) MP H _ ?_
    dsimp only [liftVar_zero, liftVar_succ, aenv_get_zero, aenv_get_succ]
    exact hst

set_option maxHeartbeats 800000 in
private theorem sokPre_corruptBFuel
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {nFuel u : ℕ}
    (st : Var Γ (e2eKeyIndStateTy ℓ S))
    {uE : E2EExprS ℓ MP Γ
      (CryptoVerification.E2E.Costed.FinT S.N_id)}
    (hnFuel : nFuel ≤ b.q_total)
    (hst : ε.get (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar st) =
      stStepShp S ℓ (sessionIOBound ℓ qep n) u Pt)
    (huE : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) uE)) (32, 66)) :
    SOKPre w ℓ capS MP H.hw0 ε
      (liftSessionComp (Pt := Pt)
        (corruptBFuel (pqxdhHk ℓ MP) nFuel st uE))
      (kiRespShp ℓ (sessionIOBound ℓ qep n) Pt, stStepShp S ℓ (sessionIOBound ℓ qep n) (u + 1) Pt) := by
  have hSid := H.hS_id; have hnIO18 := H.hnIO_18
  have hFuelLe : min nFuel S.N_id ≤ b.q_total := (Nat.min_le_left _ _).trans hnFuel
  unfold corruptBFuel
  dsimp only [letV, caseOptV]
  refine sokPre_sess_bind (Sa := (2 ^ 32 : ℕ))
    (show SOKPre w ℓ capS MP H.hw0 ε
        (liftSessionComp (Pt := Pt)
          (.ret (finValE (pqxdhHk ℓ MP) uE)))
        (2 ^ 32 : ℕ) from
      sokPre_finValE MP H hcap8ℓ hcapFit hSid huE) ?_
  refine sokPre_sess_caseOpt
    (Sa := (2 ^ 32, prinEntryStepShp ℓ (sessionIOBound ℓ qep n) Pt))
    (by
      dsimp only [eFind, stPrin]
      refine sokPre_e2e_findB
        (Sl := (4 * u, (2 ^ 32, prinEntryStepShp ℓ (sessionIOBound ℓ qep n) Pt)))
        (H.fits_linear (by omega)) ?_ ?_ (le_refl _ _)
      · refine sokPre_stPrin (u := u) MP H _ ?_; sok_ext_dsimp; exact hst
      · dsimp only [v, Ext.wk, Ext.refl, Ext.step, ext_refl_wk, ext_step_wk]
        exact sokPre_natEqE (Sa := 2 ^ 32) (by e2e_proj_tac) (sokPre_var MP H.hw0 _ (.succ .zero)))
    (sokPre_rNoneSt MP H hcap8ℓ hcapFit (Nat.le_succ u) (by sok_ext_dsimp; exact hst)) ?_
  dsimp only [liftSessionComp, rsE, eMap, stPrin]
  exact sokPre_e2e_pair
    (sokPre_rCorrE (by e2e_proj_tac) (by e2e_proj_tac))
    (sokPre_setPrinE (Nat.le_succ u)
      (by refine sokPre_stVar (u := u) MP H _ ?_; sok_ext_dsimp; exact hst)
      (sokPre_e2e_mapB (Sl := (4 * u, (2 ^ 32, prinEntryStepShp ℓ (sessionIOBound ℓ qep n) Pt)))
        (H.fits_linear (by omega))
        (by refine sokPre_stPrin (u := u) MP H _ ?_; sok_ext_dsimp; exact hst)
        (sokPre_e2e_ite
          (by
            dsimp only [v, Ext.wk, Ext.refl, Ext.step, ext_refl_wk, ext_step_wk]
            exact sokPre_natEqE (Sa := 2 ^ 32) (by e2e_proj_tac) (sokPre_var MP H.hw0 _ (.succ (.succ .zero))))
          (sokPre_e2e_pair (by e2e_proj_tac) (sokPre_peSetCorrE (by e2e_proj_tac)))
          (by e2e_proj_tac))
        ⟨(Nat.min_le_right _ _).trans (show 4 * u ≤ 4 * (u + 1) by omega), le_refl _ _⟩))

set_option maxHeartbeats 800000 in
private theorem sokPre_genSpkBFuel
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {nFuel u : ℕ}
    (st : Var Γ (e2eKeyIndStateTy ℓ S))
    {uE : E2EExprS ℓ MP Γ
      (CryptoVerification.E2E.Costed.FinT S.N_id)}
    {jE : E2EExprS ℓ MP Γ
      (CryptoVerification.E2E.Costed.FinT S.N_recv)}
    (hnFuel : nFuel ≤ b.q_total)
    (hu : u ≤ 2 * (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i) + 2)
    (hst : ε.get (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar st) =
      stStepShp S ℓ (sessionIOBound ℓ qep n) u Pt)
    (huE : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) uE)) (32, 66))
    (hjE : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) jE)) (32, 66)) :
    SOKPre w ℓ capS MP H.hw0 ε
      (liftSessionComp (Pt := Pt)
        (genSpkBFuel (pqxdhHk ℓ MP) nFuel st uE jE))
      (kiRespShp ℓ (sessionIOBound ℓ qep n) Pt, stStepShp S ℓ (sessionIOBound ℓ qep n) (u + 1) Pt) := by
  have hSid := H.hS_id; have hSrecv := H.hS_recv; have hnIO18 := H.hnIO_18
  have hFuelSpk : min nFuel S.N_spk_tot ≤ b.q_total := (Nat.min_le_left _ _).trans hnFuel
  have hFuelId : min nFuel S.N_id ≤ b.q_total := (Nat.min_le_left _ _).trans hnFuel
  unfold genSpkBFuel
  dsimp only [letV, bindV, caseOptV]
  refine sokPre_sess_bind (Sa := (2 ^ 32, 2 ^ 32))
    (sokPre_e2e_pair
      (sokPre_finValE MP H hcap8ℓ hcapFit hSid huE)
      (sokPre_finValE MP H hcap8ℓ hcapFit hSrecv hjE)) ?_
  refine sokPre_sess_ite
    (by
      dsimp only [eAny, stSpk]
      refine sokPre_e2e_anyB
        (Sl := (4 * u, ((2 ^ 32, 2 ^ 32), wireTightShp ℓ (2 ^ 32) 0 (9 * sessionIOBound ℓ qep n + 2 ^ 17)
          (liftTy (ℓ := ℓ) (Pt := Pt) e2eSpkBundleEntryTy))))
        (H.fits_linear (by omega)) ?_ ?_
      · refine sokPre_stSpk (u := u) MP H _ ?_; sok_ext_dsimp; exact hst
      · exact (sokPre_nat2EqE (Sa := (2 ^ 32, 2 ^ 32)) (Sb := (2 ^ 32, 2 ^ 32)) (by e2e_proj_tac) (by e2e_proj_tac)))
    (sokPre_rNoneSt MP H hcap8ℓ hcapFit (Nat.le_succ u) (by sok_ext_dsimp; exact hst)) ?_
  refine sokPre_sess_caseOpt
    (Sa := (2 ^ 32, prinEntryStepShp ℓ (sessionIOBound ℓ qep n) Pt))
    (by
      dsimp only [eFind, stPrin]
      refine sokPre_e2e_findB
        (Sl := (4 * u, (2 ^ 32, prinEntryStepShp ℓ (sessionIOBound ℓ qep n) Pt)))
        (H.fits_linear (by omega)) ?_ ?_ (le_refl _ _)
      · refine sokPre_stPrin (u := u) MP H _ ?_; sok_ext_dsimp; exact hst
      · exact (sokPre_natEqE (Sa := 2 ^ 32) (Sb := 2 ^ 32) (by e2e_proj_tac) (by e2e_proj_tac)))
    (sokPre_rNoneSt MP H hcap8ℓ hcapFit (Nat.le_succ u) (by sok_ext_dsimp; exact hst)) ?_
  refine sokPre_sess_bind (sokPre_sBytes32C MP H hcap8ℓ hcapFit) ?_
  refine sokPre_sess_bind
    (sokPre_pqxdhCallPrim MP H hcap8ℓ hcapFit .x25519Base (Or.inr (Or.inl rfl)) (by e2e_lin_tac)) ?_
  refine sokPre_sess_bind (sokPre_sRandom64C MP H hcap8ℓ hcapFit) ?_
  refine sokPre_sess_bind
    (sokPre_pqxdhCallPrim MP H hcap8ℓ hcapFit .sigSign (by simp)
      (by unfold peSecSign encECWideE; e2e_lin_tac)) ?_
  refine sokPre_sess_bind (sokPre_sKemKeyGenC MP H hcap8ℓ hcapFit) ?_
  refine sokPre_sess_bind (sokPre_sRandom64C MP H hcap8ℓ hcapFit) ?_
  refine sokPre_sess_bind
    (sokPre_pqxdhCallPrim MP H hcap8ℓ hcapFit .sigSign (by simp)
      (by unfold peSecSign encKEME; e2e_lin_tac)) ?_
  dsimp only [liftSessionComp, rsE, stSpk]
  exact sokPre_e2e_pair
    (sokPre_rBundleE (H.sokPre_e2e MP hcap8ℓ hcapFit
      (by unfold peIkPk; e2e_lin_tac)
      (by unfold peIkPk; e2e_shp_tac)))
    (sokPre_setSpkE (Nat.le_succ u)
      (by refine sokPre_stVar (u := u) MP H _ ?_; sok_ext_dsimp; exact hst)
      (sokPre_e2e_cons (L := 4 * u) (H.fits_linear (by omega)) (by omega)
        (sokPre_e2e_pair (by e2e_proj_tac)
          (sokPre_e2e_pair (by e2e_proj_tac)
            (sokPre_e2e_pair (by e2e_proj_tac)
              (sokPre_e2e_pair (by e2e_proj_tac)
                (sokPre_e2e_pair (by e2e_proj_tac)
                  (sokPre_e2e_pair (by e2e_proj_tac)
                    (sokPre_e2e_pair (by e2e_proj_tac) (sokPre_e2e_bool false))))))))
        (by refine sokPre_stSpk (u := u) MP H _ ?_; sok_ext_dsimp; exact hst)
        (le_refl _ _)))

set_option maxHeartbeats 800000 in
private theorem sokPre_genOpkBFuel
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {nFuel u : ℕ}
    (st : Var Γ (e2eKeyIndStateTy ℓ S))
    {uE : E2EExprS ℓ MP Γ
      (CryptoVerification.E2E.Costed.FinT S.N_id)}
    {jE : E2EExprS ℓ MP Γ
      (CryptoVerification.E2E.Costed.FinT S.N_recv)}
    {oE : E2EExprS ℓ MP Γ
      (CryptoVerification.E2E.Costed.FinT S.N_opk)}
    (hnFuel : nFuel ≤ b.q_total)
    (hu : u ≤ 2 * (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i) + 2)
    (hst : ε.get (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar st) =
      stStepShp S ℓ (sessionIOBound ℓ qep n) u Pt)
    (huE : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) uE)) (32, 66))
    (hjE : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) jE)) (32, 66))
    (hoE : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) oE)) (32, 66)) :
    SOKPre w ℓ capS MP H.hw0 ε
      (liftSessionComp (Pt := Pt)
        (genOpkBFuel (pqxdhHk ℓ MP) nFuel st uE jE oE))
      (kiRespShp ℓ (sessionIOBound ℓ qep n) Pt, stStepShp S ℓ (sessionIOBound ℓ qep n) (u + 1) Pt) := by
  have hSid := H.hS_id; have hSrecv := H.hS_recv; have hSopk := H.hS_opk; have hnIO18 := H.hnIO_18
  have hFuelOpk : min nFuel S.N_opk_tot ≤ b.q_total := (Nat.min_le_left _ _).trans hnFuel
  unfold genOpkBFuel
  dsimp only [letV, bindV]
  refine sokPre_sess_bind (Sa := (2 ^ 32, (2 ^ 32, 2 ^ 32)))
    (sokPre_e2e_pair
      (sokPre_finValE MP H hcap8ℓ hcapFit hSid huE)
      (sokPre_e2e_pair
        (sokPre_finValE MP H hcap8ℓ hcapFit hSrecv hjE)
        (sokPre_finValE MP H hcap8ℓ hcapFit hSopk hoE))) ?_
  refine sokPre_sess_ite
    (by
      dsimp only [eAny, stOpk]
      refine sokPre_e2e_anyB
        (Sl := (4 * u, ((2 ^ 32, (2 ^ 32, 2 ^ 32)), wireTightShp ℓ (2 ^ 32) 0 (9 * sessionIOBound ℓ qep n + 2 ^ 17)
          (liftTy (ℓ := ℓ) (Pt := Pt) e2eOpkEntryTy))))
        (H.fits_linear (by omega)) ?_ ?_
      · refine sokPre_stOpk (u := u) MP H _ ?_; sok_ext_dsimp; exact hst
      · exact (sokPre_nat3EqE (Sa := (2 ^ 32, (2 ^ 32, 2 ^ 32))) (Sb := (2 ^ 32, (2 ^ 32, 2 ^ 32)))
          (by e2e_proj_tac) (by e2e_proj_tac)))
    (sokPre_rNoneSt MP H hcap8ℓ hcapFit (Nat.le_succ u) (by sok_ext_dsimp; exact hst)) ?_
  refine sokPre_sess_bind (sokPre_sBytes32C MP H hcap8ℓ hcapFit) ?_
  refine sokPre_sess_bind
    (sokPre_pqxdhCallPrim MP H hcap8ℓ hcapFit .x25519Base (Or.inr (Or.inl rfl)) (by e2e_lin_tac)) ?_
  dsimp only [liftSessionComp, rsE, stOpk]
  exact sokPre_e2e_pair
    (sokPre_rPkE (by e2e_proj_tac))
    (sokPre_setOpkE (Nat.le_succ u)
      (by refine sokPre_stVar (u := u) MP H _ ?_; sok_ext_dsimp; exact hst)
      (sokPre_e2e_cons (L := 4 * u) (H.fits_linear (by omega)) (by omega)
        (sokPre_e2e_pair (by e2e_proj_tac)
          (sokPre_e2e_pair (by e2e_proj_tac)
            (sokPre_e2e_pair (by e2e_proj_tac) (sokPre_e2e_bool false))))
        (by refine sokPre_stOpk (u := u) MP H _ ?_; sok_ext_dsimp; exact hst)
        (le_refl _ _)))

set_option maxHeartbeats 800000 in
private theorem sokPre_initiateCFuel
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {nFuel u : ℕ}
    (st : Var Γ (e2eKeyIndStateTy ℓ S))
    {sidE : E2EExprS ℓ MP Γ
      (CryptoVerification.E2E.Costed.sidT S)}
    {uE : E2EExprS ℓ MP Γ
      (CryptoVerification.E2E.Costed.FinT S.N_id)}
    {bndE : E2EExprS ℓ MP Γ
      CryptoVerification.E2E.Costed.bundleT}
    (hnFuel : nFuel ≤ b.q_total)
    (hu : u ≤ 2 * (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i) + 2)
    (hst : ε.get (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar st) =
      stStepShp S ℓ (sessionIOBound ℓ qep n) u Pt)
    (hsid : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) sidE))
      (wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17) (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.sidT S))))
    (huE : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) uE)) (32, 66))
    (hbnd : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) bndE))
      (wireTightShp ℓ (2 ^ 32) 0 (sessionIOBound ℓ qep n)
        (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.bundleT))) :
    SOKPre w ℓ capS MP H.hw0 ε
      (liftSessionComp (Pt := Pt)
        (initiateCFuel (pqxdhHk ℓ MP) nFuel
          st sidE uE bndE))
      (kiRespShp ℓ (sessionIOBound ℓ qep n) Pt, stStepShp S ℓ (sessionIOBound ℓ qep n) (u + 1) Pt) := by
  have hSid := H.hS_id; have hSrecv := H.hS_recv; have hSopk := H.hS_opk
  have hSno := H.hS_noopk; have hSsopk := H.hS_sopk; have hSsno := H.hS_snoopk
  have hnIO18 := H.hnIO_18; have hFX : SignalPqxdh.F_X25519.length = 32 := rfl
  have hFuelSend : min nFuel S.N_send_tot ≤ b.q_total := (Nat.min_le_left _ _).trans hnFuel
  have hFuelId : min nFuel S.N_id ≤ b.q_total := (Nat.min_le_left _ _).trans hnFuel
  unfold initiateCFuel
  dsimp only [letV, bindV, caseOptV]
  refine sokPre_sess_bind
    (Sa := (wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17) (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.sidT S)),
      (2 ^ 32, wireTightShp ℓ (2 ^ 32) 0 (sessionIOBound ℓ qep n)
        (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.bundleT))))
    (sokPre_e2e_pair hsid (sokPre_e2e_pair
      (sokPre_finValE MP H hcap8ℓ hcapFit hSid huE)
      hbnd)) ?_
  refine sokPre_sess_ite
    (by
      dsimp only [eAny, stSess]
      refine sokPre_e2e_anyB (Sl := (4 * u, initEntryStepShp S ℓ (sessionIOBound ℓ qep n) Pt))
        (H.fits_linear (by omega)) ?_ ?_
      · refine sokPre_stSess (u := u) MP H _ ?_; sok_ext_dsimp; exact hst
      · exact (sokPre_sidEqE MP H hcap8ℓ hcapFit (by e2e_proj_tac) (by e2e_proj_tac)))
    (sokPre_rNoneSt MP H hcap8ℓ hcapFit (Nat.le_succ u) (by sok_ext_dsimp; exact hst)) ?_
  refine sokPre_sess_caseOpt
    (Sa := (2 ^ 32, prinEntryStepShp ℓ (sessionIOBound ℓ qep n) Pt))
    (by
      dsimp only [eFind, stPrin]
      refine sokPre_e2e_findB
        (Sl := (4 * u, (2 ^ 32, prinEntryStepShp ℓ (sessionIOBound ℓ qep n) Pt)))
        (H.fits_linear (by omega)) ?_ ?_ (le_refl _ _)
      · refine sokPre_stPrin (u := u) MP H _ ?_; sok_ext_dsimp; exact hst
      · dsimp only [v, Ext.wk, Ext.refl, Ext.step, ext_refl_wk, ext_step_wk]
        exact sokPre_natEqE (Sa := 2 ^ 32) (by e2e_proj_tac)
          (sokPre_e2e_fst (sokPre_e2e_snd (sokPre_var MP H.hw0 _ (.succ .zero)))))
    (sokPre_rNoneSt MP H hcap8ℓ hcapFit (Nat.le_succ u) (by sok_ext_dsimp; exact hst)) ?_
  refine sokPre_sess_bind
    (sokPre_koskBundleOkCFuel MP H hcap8ℓ hcapFit hnFuel
      (by refine sokPre_stVar (u := u) MP H _ ?_; sok_ext_dsimp; exact hst)
      (by e2e_proj_tac)) ?_
  refine sokPre_sess_ite
    (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial)
    (sokPre_rNoneSt MP H hcap8ℓ hcapFit (Nat.le_succ u) (by sok_ext_dsimp; exact hst)) ?_
  refine sokPre_sess_bind (sokPre_sBytes32C MP H hcap8ℓ hcapFit) ?_
  refine sokPre_sess_bind (sokPre_sBytes32C MP H hcap8ℓ hcapFit) ?_
  refine sokPre_sess_bind
    (sokPre_resolveSigPkCFuel MP H hcap8ℓ hcapFit hnFuel
      (by refine sokPre_stPrin (u := u) MP H _ ?_; sok_ext_dsimp; exact hst)
      (by e2e_proj_tac)) ?_
  refine sokPre_sess_bind
    (sokPre_pqxdhCallPrim MP H hcap8ℓ hcapFit .sigVerify (by simp)
      (by
        dsimp only [aExprLin]
        exact ⟨trivial, aExprLin_encECWideE MP H (by dsimp only [aExprLin, bndSpkB]; trivial)
          (by unfold bndSpkB; e2e_dsimp_walk; rfl), trivial⟩)) ?_
  refine sokPre_sess_bind
    (sokPre_pqxdhCallPrim MP H hcap8ℓ hcapFit .sigVerify (by simp)
      (by
        dsimp only [aExprLin]
        exact ⟨trivial, aExprLin_encKEME MP H (by dsimp only [aExprLin, bndPqB]; trivial)
          (by unfold bndPqB; e2e_dsimp_walk; rfl), trivial⟩)) ?_
  refine sokPre_sess_ite
    (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial)
    (sokPre_rNoneSt MP H hcap8ℓ hcapFit (Nat.le_succ u) (by sok_ext_dsimp; exact hst)) ?_
  refine sokPre_sess_bind
    (sokPre_pqxdhCallPrim MP H hcap8ℓ hcapFit .kemEncaps (by simp) (by e2e_lin_tac)) ?_
  refine sokPre_sess_caseOpt
    (by e2e_proj_tac)
    (sokPre_rNoneSt MP H hcap8ℓ hcapFit (Nat.le_succ u) (by sok_ext_dsimp; exact hst)) ?_
  refine sokPre_sess_bind
    (sokPre_pqxdhCallPrim MP H hcap8ℓ hcapFit .x25519Base (Or.inr (Or.inl rfl)) (by e2e_lin_tac)) ?_
  refine sokPre_sess_bind
    (sokPre_pqxdhCallPrim MP H hcap8ℓ hcapFit .x25519 (by simp) (by e2e_lin_tac)) ?_
  refine sokPre_sess_bind
    (sokPre_pqxdhCallPrim MP H hcap8ℓ hcapFit .x25519 (by simp) (by e2e_lin_tac)) ?_
  refine sokPre_sess_bind
    (sokPre_pqxdhCallPrim MP H hcap8ℓ hcapFit .x25519 (by simp) (by e2e_lin_tac)) ?_
  refine sokPre_sess_bind (Sa := show Shp (.opt (PB 32)) from wireTightBaseShp ℓ (2 ^ 17) (.pbytes 32))
    (sokPre_sess_caseOpt
      (by e2e_proj_tac)
      (H.sokPre_e2e MP hcap8ℓ hcapFit trivial (shp_zero_le _ _))
      (sokPre_sess_bind
        (sokPre_pqxdhCallPrim MP H hcap8ℓ hcapFit .x25519 (by simp) (by e2e_lin_tac))
        (by e2e_proj_tac))) ?_
  refine sokPre_sess_bind
    (sokPre_pqxdhCallPrim MP H hcap8ℓ hcapFit .hkdfDerive96 (by simp)
      (aExprLin_buildSecretsE MP H trivial trivial trivial trivial trivial rfl rfl rfl rfl rfl)) ?_
  refine sokPre_sess_bind
    (sokPre_honestPeerCFuel MP H hcap8ℓ hcapFit hnFuel
      (by refine sokPre_stPrin (u := u) MP H _ ?_; sok_ext_dsimp; exact hst)
      (by e2e_proj_tac)) ?_
  refine sokPre_sess_bind
    (sokPre_checkProvCFuel MP H hcap8ℓ hcapFit hnFuel
      (by refine sokPre_stVar (u := u) MP H _ ?_; sok_ext_dsimp; exact hst)
      (by e2e_proj_tac)) ?_
  refine sokPre_sess_bind
    (Sa := wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17) (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.hdrT))
    (by
      dsimp only [liftSessionComp, optMapE, eCaseOpt]
      exact sokPre_e2e_pair (by e2e_proj_tac)
        (sokPre_e2e_pair (by e2e_proj_tac)
          (sokPre_e2e_pair (by e2e_proj_tac)
            (sokPre_e2e_pair
              (sokPre_e2e_caseOpt
                (Sa := (wireTightBaseShp ℓ (sessionIOBound ℓ qep n) .pu32,
                  wireTightBaseShp ℓ (sessionIOBound ℓ qep n) (.pbytes 32)))
                (by e2e_proj_tac)
                (H.sokPre_e2e MP hcap8ℓ hcapFit trivial (shp_zero_le _ _))
                (sokPre_e2e_some (by e2e_proj_tac)))
              (sokPre_e2e_pair (by e2e_proj_tac) (by e2e_proj_tac)))))) ?_
  refine sokPre_sess_bind
    (Sa := initEntryStepShp S ℓ (sessionIOBound ℓ qep n) Pt)
    (by
      dsimp only [liftSessionComp, optMapE, isSomeE, eCaseOpt, v, Ext.wk, Ext.refl, Ext.step,
        ext_refl_wk, ext_step_wk]
      exact sokPre_e2e_pair
        (sokPre_mono (wireTightShp_mono (b₁ := 2 ^ 17) le_rfl le_rfl (by omega) _) (by e2e_proj_tac))
        (sokPre_e2e_pair
          (sokPre_mono
            (by dsimp only [Shp.Le, initEntryStepShp, wireTightShp]; rw [aenv_get_succ, aenv_get_succ, aenv_get_zero])
            (sokPre_var MP H.hw0 _ (.succ (.succ .zero))))
          (sokPre_e2e_pair
            (sokPre_mono (wireTightBaseShp_mono (b₁ := sessionIOBound ℓ qep n) (.pbytes 32) (by omega)) (by e2e_proj_tac))
            (sokPre_e2e_pair
              (sokPre_mono (wireTightBaseShp_mono (b₁ := sessionIOBound ℓ qep n) (.pbytes 32) (by omega)) (by e2e_proj_tac))
              (sokPre_e2e_pair
                (sokPre_e2e_caseOpt
                  (Sa := (wireTightBaseShp ℓ (sessionIOBound ℓ qep n) .pu32,
                    wireTightBaseShp ℓ (sessionIOBound ℓ qep n) (.pbytes 32)))
                  (by e2e_proj_tac)
                  (H.sokPre_e2e MP hcap8ℓ hcapFit trivial (shp_zero_le _ _))
                  (sokPre_e2e_some
                    (sokPre_mono (wireTightBaseShp_mono (b₁ := sessionIOBound ℓ qep n) (.pbytes 32) (by omega))
                      (by e2e_proj_tac))))
                (sokPre_e2e_pair
                  (sokPre_mono (wireTightBaseShp_mono (b₁ := sessionIOBound ℓ qep n) (.pbytes 1568) (by omega)) (by e2e_proj_tac))
                  (sokPre_e2e_pair (by e2e_proj_tac)
                    (sokPre_e2e_pair (by e2e_proj_tac)
                      (sokPre_e2e_pair (by e2e_proj_tac)
                        (sokPre_e2e_pair
                          (sokPre_mono (wireTightBaseShp_mono (b₁ := 2 ^ 17) (.pbytes 32) (by omega)) (by e2e_proj_tac))
                          (sokPre_e2e_pair
                            (sokPre_e2e_caseOpt (sokPre_var MP H.hw0 _ (.succ (.succ .zero)))
                              (sokPre_e2e_bool false) (sokPre_e2e_bool true))
                            (sokPre_e2e_pair
                              (sokPre_mono (wireTightShp_mono (b₁ := 2 ^ 17) le_rfl le_rfl (by omega) _) (by e2e_proj_tac))
                              (sokPre_e2e_pair
                                (sokPre_mono (wireTightShp_mono (b₁ := 2 ^ 17) le_rfl le_rfl (by omega) _) (by e2e_proj_tac))
                                (sokPre_e2e_pair
                                  (sokPre_mono (wireTightShp_mono (b₁ := 2 ^ 17) le_rfl le_rfl (by omega) _) (by e2e_proj_tac))
                                  (sokPre_e2e_pair (sokPre_e2e_bool false) (sokPre_e2e_bool false)))))))))))))))) ?_
  refine sokPre_sess_bind
    (sokPre_partnerRandKeyCFuel MP H hcap8ℓ hcapFit hnFuel
      (by refine sokPre_stResp (u := u) MP H _ ?_; sok_ext_dsimp; exact hst)
      (by e2e_proj_tac)) ?_
  refine sokPre_sess_bind
    (Sa := wireTightShp ℓ (2 ^ 32) 0 (9 * sessionIOBound ℓ qep n + 2 ^ 17)
      (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.drKeyT))
    (sokPre_sess_caseOpt
      (Sa := wireTightShp ℓ (2 ^ 32) 0 (9 * sessionIOBound ℓ qep n + 2 ^ 17)
        (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.drKeyT))
      (by e2e_proj_tac)
      (sokPre_mono
        (HaltedPrefixReachSOKDShp.wireTightShp_mono le_rfl le_rfl (by omega)
          (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.drKeyT))
        (sokPre_sDrKey96C MP H hcap8ℓ hcapFit))
      (by e2e_proj_tac)) ?_
  refine sokPre_sess_bind
    (sokPre_findHonestCFuel MP H hcap8ℓ hcapFit hnFuel
      (by refine sokPre_stPrin (u := u) MP H _ ?_; sok_ext_dsimp; exact hst)
      (by e2e_proj_tac)
      (by have := H.hnIO_18; omega)) ?_
  dsimp only [liftSessionComp, rsE, eCaseOpt, stSess]
  exact sokPre_e2e_pair
    (sokPre_e2e_caseOpt (Sa := (2 ^ 32, prinEntryStepShp ℓ (sessionIOBound ℓ qep n) Pt))
      (by e2e_proj_tac)
      (sokPre_rInitUnfreshE
        (sokPre_mono (wireTightShp_mono (b₁ := 2 ^ 17) le_rfl le_rfl (by omega) _) (by e2e_proj_tac))
        (by e2e_proj_tac))
      (sokPre_rHdrE (by e2e_proj_tac)))
    (sokPre_setSessE (Nat.le_succ u)
      (by refine sokPre_stVar (u := u) MP H _ ?_; sok_ext_dsimp; exact hst)
      (sokPre_e2e_cons (L := 4 * u) (H.fits_linear (by omega)) (by omega)
        (sokPre_ieSetRandE (by e2e_proj_tac) (by e2e_proj_tac))
        (by refine sokPre_stSess (u := u) MP H _ ?_; sok_ext_dsimp; exact hst)
        (le_refl _ _)))

set_option maxHeartbeats 800000 in
set_option maxRecDepth 2000 in
private theorem sokPre_acceptOpkBFuel
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {nFuel u : ℕ}
    (st : Var Γ (e2eKeyIndStateTy ℓ S))
    {kE : E2EExprS ℓ MP Γ
      (CryptoVerification.E2E.Costed.FinT S.N_id)}
    {jE : E2EExprS ℓ MP Γ
      (CryptoVerification.E2E.Costed.FinT S.N_recv)}
    {oE : E2EExprS ℓ MP Γ
      (CryptoVerification.E2E.Costed.FinT S.N_opk)}
    {hdrE : E2EExprS ℓ MP Γ
      CryptoVerification.E2E.Costed.hdrT}
    (hnFuel : nFuel ≤ b.q_total)
    (hu : u ≤ 2 * (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i) + 2)
    (hst : ε.get (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar st) =
      stStepShp S ℓ (sessionIOBound ℓ qep n) u Pt)
    (hkE : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) kE)) (32, 66))
    (hjE : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) jE)) (32, 66))
    (hoE : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) oE)) (32, 66))
    (hhdr : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) hdrE))
      (wireTightShp ℓ (2 ^ 32) 0 (sessionIOBound ℓ qep n)
        (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.hdrT))) :
    SOKPre w ℓ capS MP H.hw0 ε
      (liftSessionComp (Pt := Pt)
        (acceptOpkBFuel (pqxdhHk ℓ MP) nFuel
          st kE jE oE hdrE))
      (kiRespShp ℓ (sessionIOBound ℓ qep n) Pt, stStepShp S ℓ (sessionIOBound ℓ qep n) (u + 1) Pt) := by
  have hSid := H.hS_id; have hSrecv := H.hS_recv; have hSopk := H.hS_opk; have hnIO18 := H.hnIO_18
  have hFuelId : min nFuel S.N_id ≤ b.q_total := (Nat.min_le_left _ _).trans hnFuel
  have hFuelSpk : min nFuel S.N_spk_tot ≤ b.q_total := (Nat.min_le_left _ _).trans hnFuel
  have hFuelOpk : min nFuel S.N_opk_tot ≤ b.q_total := (Nat.min_le_left _ _).trans hnFuel
  have hFuelRecv : min nFuel S.N_recv_tot ≤ b.q_total := (Nat.min_le_left _ _).trans hnFuel
  unfold acceptOpkBFuel
  dsimp only [letV, bindV, caseOptV]
  refine sokPre_sess_bind
    (sokPre_e2e_pair (sokPre_e2e_pair hkE (sokPre_e2e_pair hjE hoE)) hhdr) ?_
  refine sokPre_sess_ite
    (H.sokPre_e2e MP hcap8ℓ hcapFit
      (by unfold hdrSpkId hdrPqId hdrOpkId hdrIkA hdrEkA; e2e_lin_tac) trivial)
    (sokPre_rNoneSt MP H hcap8ℓ hcapFit (Nat.le_succ u) (by sok_ext_dsimp; exact hst)) ?_
  refine sokPre_sess_ite
    (by
      dsimp only [eAny, stUsedOpk]
      refine sokPre_e2e_anyB (Sl := (4 * u, (2 ^ 32, (2 ^ 32, 2 ^ 32))))
        (H.fits_linear (by omega)) ?_ ?_
      · refine sokPre_stUsedOpk (u := u) MP H _ ?_; sok_ext_dsimp; exact hst
      · exact (sokPre_nat3EqE (by e2e_proj_tac)
          (sokPre_e2e_pair (sokPre_finValE MP H hcap8ℓ hcapFit hSid (by e2e_proj_tac))
            (sokPre_e2e_pair (sokPre_finValE MP H hcap8ℓ hcapFit hSrecv (by e2e_proj_tac))
              (sokPre_finValE MP H hcap8ℓ hcapFit hSopk (by e2e_proj_tac))))))
    (sokPre_rNoneSt MP H hcap8ℓ hcapFit (Nat.le_succ u) (by sok_ext_dsimp; exact hst)) ?_
  refine sokPre_sess_bind
    (sokPre_koskSenderOkCFuel MP H hcap8ℓ hcapFit hnFuel
      (by refine sokPre_stVar (u := u) MP H _ ?_; sok_ext_dsimp; exact hst)
      (by e2e_proj_tac)) ?_
  refine sokPre_sess_ite
    (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial)
    (sokPre_rNoneSt MP H hcap8ℓ hcapFit (Nat.le_succ u) (by sok_ext_dsimp; exact hst)) ?_
  refine sokPre_sess_caseOpt
    (Sa := (2 ^ 32, prinEntryStepShp ℓ (sessionIOBound ℓ qep n) Pt))
    (by
      dsimp only [eFind, stPrin]
      refine sokPre_e2e_findB
        (Sl := (4 * u, (2 ^ 32, prinEntryStepShp ℓ (sessionIOBound ℓ qep n) Pt)))
        (H.fits_linear (by omega)) ?_ ?_ (le_refl _ _)
      · refine sokPre_stPrin (u := u) MP H _ ?_; sok_ext_dsimp; exact hst
      · exact (sokPre_natEqE (Sa := 2 ^ 32) (Sb := 2 ^ 32)
          (by e2e_proj_tac) (sokPre_finValE MP H hcap8ℓ hcapFit hSid (by e2e_proj_tac))))
    (sokPre_rNoneSt MP H hcap8ℓ hcapFit (Nat.le_succ u) (by sok_ext_dsimp; exact hst)) ?_
  refine sokPre_sess_caseOpt
    (Sa := ((2 ^ 32, 2 ^ 32), wireTightShp ℓ (2 ^ 32) 0 (9 * sessionIOBound ℓ qep n + 2 ^ 17) (liftTy (ℓ := ℓ) (Pt := Pt) e2eSpkBundleEntryTy)))
    (by
      dsimp only [eFind, stSpk]
      refine sokPre_e2e_findB
        (Sl := (4 * u, ((2 ^ 32, 2 ^ 32), wireTightShp ℓ (2 ^ 32) 0 (9 * sessionIOBound ℓ qep n + 2 ^ 17)
          (liftTy (ℓ := ℓ) (Pt := Pt) e2eSpkBundleEntryTy))))
        (H.fits_linear (by omega)) ?_ ?_ (le_refl _ _)
      · refine sokPre_stSpk (u := u) MP H _ ?_; sok_ext_dsimp; exact hst
      · exact (sokPre_nat2EqE (Sa := (2 ^ 32, 2 ^ 32)) (Sb := (2 ^ 32, 2 ^ 32))
          (by e2e_proj_tac)
          (sokPre_e2e_pair (sokPre_finValE MP H hcap8ℓ hcapFit hSid (by e2e_proj_tac))
            (sokPre_finValE MP H hcap8ℓ hcapFit hSrecv (by e2e_proj_tac)))))
    (sokPre_rNoneSt MP H hcap8ℓ hcapFit (Nat.le_succ u) (by sok_ext_dsimp; exact hst)) ?_
  refine sokPre_sess_caseOpt
    (Sa := ((2 ^ 32, (2 ^ 32, 2 ^ 32)), wireTightShp ℓ (2 ^ 32) 0 (9 * sessionIOBound ℓ qep n + 2 ^ 17) (liftTy (ℓ := ℓ) (Pt := Pt) e2eOpkEntryTy)))
    (by
      dsimp only [eFind, stOpk]
      refine sokPre_e2e_findB
        (Sl := (4 * u, ((2 ^ 32, (2 ^ 32, 2 ^ 32)), wireTightShp ℓ (2 ^ 32) 0 (9 * sessionIOBound ℓ qep n + 2 ^ 17)
          (liftTy (ℓ := ℓ) (Pt := Pt) e2eOpkEntryTy))))
        (H.fits_linear (by omega)) ?_ ?_ (le_refl _ _)
      · refine sokPre_stOpk (u := u) MP H _ ?_; sok_ext_dsimp; exact hst
      · exact (sokPre_nat3EqE (Sa := (2 ^ 32, (2 ^ 32, 2 ^ 32))) (Sb := (2 ^ 32, (2 ^ 32, 2 ^ 32)))
          (by e2e_proj_tac)
          (sokPre_e2e_pair (sokPre_finValE MP H hcap8ℓ hcapFit hSid (by e2e_proj_tac))
            (sokPre_e2e_pair (sokPre_finValE MP H hcap8ℓ hcapFit hSrecv (by e2e_proj_tac))
              (sokPre_finValE MP H hcap8ℓ hcapFit hSopk (by e2e_proj_tac))))))
    (sokPre_rNoneSt MP H hcap8ℓ hcapFit (Nat.le_succ u) (by sok_ext_dsimp; exact hst)) ?_
  refine sokPre_sess_ite
    (H.sokPre_e2e MP hcap8ℓ hcapFit
      (by unfold oeCons; e2e_lin_tac) trivial)
    (sokPre_rNoneSt MP H hcap8ℓ hcapFit (Nat.le_succ u) (by sok_ext_dsimp; exact hst)) ?_
  refine sokPre_sess_bind
    (Sa := ((), wireTightShp ℓ (2 ^ 32) (4 * (u + 1)) (9 * sessionIOBound ℓ qep n + 2 ^ 17)
      (liftTy (Pt := Pt) (.list (.prod .nat (.prod CryptoVerification.E2E.Costed.PU32
        (.prod CryptoVerification.E2E.Costed.PU32 (CryptoVerification.E2E.Costed.PB 32))))))))
    (by
      dsimp only [liftSessionComp]
      exact sokPre_checkSeenEFuel MP H hcap8ℓ hcapFit hnFuel hu
        (by
          dsimp only [stSeen]
          exact sokPre_e2e_fst (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd
            (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd
              (by refine sokPre_stVar (u := u) MP H _ ?_; sok_ext_dsimp; exact hst))))))))))
        (sokPre_finValE MP H hcap8ℓ hcapFit hSid (by e2e_proj_tac))
        (by e2e_proj_tac) (by e2e_proj_tac) (by e2e_proj_tac)) ?_
  refine sokPre_sess_bind
    (sokPre_acceptKeysC MP H hcap8ℓ hcapFit
      (by e2e_proj_tac)
      (by e2e_proj_tac)
      (by e2e_proj_tac)
      (by e2e_proj_tac)
      (H.sokPre_e2e MP hcap8ℓ hcapFit trivial trivial)
      (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial)
      (by e2e_proj_tac)) ?_
  refine sokPre_sess_caseOpt
    (by e2e_proj_tac)
    (sokPre_rNoneSt MP H hcap8ℓ hcapFit (Nat.le_succ u) (by sok_ext_dsimp; exact hst)) ?_
  refine sokPre_sess_bind
    (sokPre_findHonestCFuel MP H hcap8ℓ hcapFit hnFuel
      (by refine sokPre_stPrin (u := u) MP H _ ?_; sok_ext_dsimp; exact hst)
      (by e2e_proj_tac) (by omega)) ?_
  refine sokPre_sess_bind
    (sokPre_recordRespCFuel MP H hcap8ℓ hcapFit hnFuel hu le_rfl
      (by
        dsimp only [eMap, stOpk, stUsedOpk]
        exact sokPre_setAcceptOpkE (Nat.le_succ u)
          (by refine sokPre_stVar (u := u) MP H _ ?_; sok_ext_dsimp; exact hst)
          (sokPre_e2e_mapB
            (Sl := (4 * u, ((2 ^ 32, (2 ^ 32, 2 ^ 32)), wireTightShp ℓ (2 ^ 32) 0 (9 * sessionIOBound ℓ qep n + 2 ^ 17)
              (liftTy (ℓ := ℓ) (Pt := Pt) e2eOpkEntryTy))))
            (H.fits_linear (by omega))
            (by refine sokPre_stOpk (u := u) MP H _ ?_; sok_ext_dsimp; exact hst)
            (sokPre_e2e_ite
              (sokPre_nat3EqE (Sa := (2 ^ 32, (2 ^ 32, 2 ^ 32))) (Sb := (2 ^ 32, (2 ^ 32, 2 ^ 32)))
                (by e2e_proj_tac)
                (sokPre_e2e_pair (sokPre_finValE MP H hcap8ℓ hcapFit hSid (by e2e_proj_tac))
                  (sokPre_e2e_pair (sokPre_finValE MP H hcap8ℓ hcapFit hSrecv (by e2e_proj_tac))
                    (sokPre_finValE MP H hcap8ℓ hcapFit hSopk (by e2e_proj_tac)))))
              (sokPre_e2e_pair (by e2e_proj_tac) (sokPre_oeSetConsE (by e2e_proj_tac)))
              (by e2e_proj_tac))
            ⟨(Nat.min_le_right _ _).trans (show 4 * u ≤ 4 * (u + 1) by omega), le_refl _ _⟩)
          (sokPre_e2e_cons (L := 4 * u) (H.fits_linear (by omega)) (by omega)
            (sokPre_e2e_pair (sokPre_finValE MP H hcap8ℓ hcapFit hSid (by e2e_proj_tac))
              (sokPre_e2e_pair (sokPre_finValE MP H hcap8ℓ hcapFit hSrecv (by e2e_proj_tac))
                (sokPre_finValE MP H hcap8ℓ hcapFit hSopk (by e2e_proj_tac))))
            (by refine sokPre_stUsedOpk (u := u) MP H _ ?_; sok_ext_dsimp; exact hst)
            (le_refl _ _))
          (by e2e_proj_tac))
      (by
        dsimp only [isSomeE, eCaseOpt, v, Ext.wk, Ext.refl, Ext.step, ext_refl_wk, ext_step_wk]
        exact sokPre_e2e_pair
          (sokPre_e2e_inr (sokPre_e2e_inr (sokPre_e2e_inl (by e2e_proj_tac))))
          (sokPre_e2e_pair
            (sokPre_mono (wireTightBaseShp_mono (b₁ := 2 ^ 17) (.pbytes 32) (by omega)) (by e2e_proj_tac))
            (sokPre_e2e_pair (by e2e_proj_tac)
              (sokPre_e2e_pair (sokPre_e2e_some (by e2e_proj_tac))
                (sokPre_e2e_pair (by e2e_proj_tac)
                  (sokPre_e2e_pair
                    (sokPre_mono (wireTightShp_mono (b₁ := sessionIOBound ℓ qep n) le_rfl le_rfl (by omega) _) (by e2e_proj_tac))
                    (sokPre_e2e_pair
                      (sokPre_e2e_caseOpt (sokPre_var MP H.hw0 _ .zero)
                        (sokPre_e2e_bool false) (sokPre_e2e_bool true))
                      (sokPre_e2e_pair
                        (sokPre_mono (wireTightShp_mono (b₁ := 2 ^ 17) le_rfl le_rfl (by omega) _) (by e2e_proj_tac))
                        (sokPre_e2e_pair
                          (sokPre_mono (wireTightShp_mono (b₁ := 2 ^ 17) le_rfl le_rfl (by omega) _) (by e2e_proj_tac))
                          (sokPre_e2e_pair (sokPre_e2e_bool false) (sokPre_e2e_bool false)))))))))))) ?_
  exact sokPre_e2e_pair
    (sokPre_e2e_caseOpt (Sa := (2 ^ 32, prinEntryStepShp ℓ (sessionIOBound ℓ qep n) Pt))
      (by e2e_proj_tac)
      (sokPre_rDrKeyE (sokPre_mono (wireTightShp_mono (b₁ := 2 ^ 17) le_rfl le_rfl (by omega) _) (by e2e_proj_tac)))
      (sokPre_rAcceptFreshE MP H hcap8ℓ hcapFit))
    (by e2e_proj_tac)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 2000 in
private theorem sokPre_acceptNoOpkBFuel
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {nFuel u : ℕ}
    (st : Var Γ (e2eKeyIndStateTy ℓ S))
    {kE : E2EExprS ℓ MP Γ
      (CryptoVerification.E2E.Costed.FinT S.N_id)}
    {jE : E2EExprS ℓ MP Γ
      (CryptoVerification.E2E.Costed.FinT S.N_recv)}
    {lE : E2EExprS ℓ MP Γ
      (CryptoVerification.E2E.Costed.FinT S.N_no_opk)}
    {hdrE : E2EExprS ℓ MP Γ
      CryptoVerification.E2E.Costed.hdrT}
    (hnFuel : nFuel ≤ b.q_total)
    (hu : u ≤ 2 * (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i) + 2)
    (hst : ε.get (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar st) =
      stStepShp S ℓ (sessionIOBound ℓ qep n) u Pt)
    (hkE : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) kE)) (32, 66))
    (hjE : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) jE)) (32, 66))
    (hlE : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) lE)) (32, 66))
    (hhdr : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) hdrE))
      (wireTightShp ℓ (2 ^ 32) 0 (sessionIOBound ℓ qep n)
        (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.hdrT))) :
    SOKPre w ℓ capS MP H.hw0 ε
      (liftSessionComp (Pt := Pt)
        (acceptNoOpkBFuel (pqxdhHk ℓ MP) nFuel
          st kE jE lE hdrE))
      (kiRespShp ℓ (sessionIOBound ℓ qep n) Pt, stStepShp S ℓ (sessionIOBound ℓ qep n) (u + 1) Pt) := by
  have hSid := H.hS_id; have hSrecv := H.hS_recv; have hSno := H.hS_noopk; have hnIO18 := H.hnIO_18
  have hFuelId : min nFuel S.N_id ≤ b.q_total := (Nat.min_le_left _ _).trans hnFuel
  have hFuelSpk : min nFuel S.N_spk_tot ≤ b.q_total := (Nat.min_le_left _ _).trans hnFuel
  have hFuelNoOpk : min nFuel S.N_no_opk_tot ≤ b.q_total := (Nat.min_le_left _ _).trans hnFuel
  have hFuelRecv : min nFuel S.N_recv_tot ≤ b.q_total := (Nat.min_le_left _ _).trans hnFuel
  unfold acceptNoOpkBFuel
  dsimp only [letV, bindV, caseOptV]
  refine sokPre_sess_bind
    (sokPre_e2e_pair (sokPre_e2e_pair hkE (sokPre_e2e_pair hjE hlE)) hhdr) ?_
  refine sokPre_sess_ite
    (H.sokPre_e2e MP hcap8ℓ hcapFit
      (by unfold hdrSpkId hdrPqId hdrOpkId hdrIkA hdrEkA; e2e_lin_tac) trivial)
    (sokPre_rNoneSt MP H hcap8ℓ hcapFit (Nat.le_succ u) (by sok_ext_dsimp; exact hst)) ?_
  refine sokPre_sess_ite
    (by
      dsimp only [eAny, stUsedNoOpk]
      refine sokPre_e2e_anyB (Sl := (4 * u, (2 ^ 32, (2 ^ 32, 2 ^ 32))))
        (H.fits_linear (by omega)) ?_ ?_
      · refine sokPre_stUsedNoOpk (u := u) MP H _ ?_; sok_ext_dsimp; exact hst
      · exact (sokPre_nat3EqE (by e2e_proj_tac)
          (sokPre_e2e_pair (sokPre_finValE MP H hcap8ℓ hcapFit hSid (by e2e_proj_tac))
            (sokPre_e2e_pair (sokPre_finValE MP H hcap8ℓ hcapFit hSrecv (by e2e_proj_tac))
              (sokPre_finValE MP H hcap8ℓ hcapFit hSno (by e2e_proj_tac))))))
    (sokPre_rNoneSt MP H hcap8ℓ hcapFit (Nat.le_succ u) (by sok_ext_dsimp; exact hst)) ?_
  refine sokPre_sess_bind
    (sokPre_koskSenderOkCFuel MP H hcap8ℓ hcapFit hnFuel
      (by refine sokPre_stVar (u := u) MP H _ ?_; sok_ext_dsimp; exact hst)
      (by e2e_proj_tac)) ?_
  refine sokPre_sess_ite
    (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial)
    (sokPre_rNoneSt MP H hcap8ℓ hcapFit (Nat.le_succ u) (by sok_ext_dsimp; exact hst)) ?_
  refine sokPre_sess_caseOpt
    (Sa := (2 ^ 32, prinEntryStepShp ℓ (sessionIOBound ℓ qep n) Pt))
    (by
      dsimp only [eFind, stPrin]
      refine sokPre_e2e_findB
        (Sl := (4 * u, (2 ^ 32, prinEntryStepShp ℓ (sessionIOBound ℓ qep n) Pt)))
        (H.fits_linear (by omega)) ?_ ?_ (le_refl _ _)
      · refine sokPre_stPrin (u := u) MP H _ ?_; sok_ext_dsimp; exact hst
      · exact (sokPre_natEqE (Sa := 2 ^ 32) (Sb := 2 ^ 32)
          (by e2e_proj_tac) (sokPre_finValE MP H hcap8ℓ hcapFit hSid (by e2e_proj_tac))))
    (sokPre_rNoneSt MP H hcap8ℓ hcapFit (Nat.le_succ u) (by sok_ext_dsimp; exact hst)) ?_
  refine sokPre_sess_caseOpt
    (Sa := ((2 ^ 32, 2 ^ 32), wireTightShp ℓ (2 ^ 32) 0 (9 * sessionIOBound ℓ qep n + 2 ^ 17) (liftTy (ℓ := ℓ) (Pt := Pt) e2eSpkBundleEntryTy)))
    (by
      dsimp only [eFind, stSpk]
      refine sokPre_e2e_findB
        (Sl := (4 * u, ((2 ^ 32, 2 ^ 32), wireTightShp ℓ (2 ^ 32) 0 (9 * sessionIOBound ℓ qep n + 2 ^ 17)
          (liftTy (ℓ := ℓ) (Pt := Pt) e2eSpkBundleEntryTy))))
        (H.fits_linear (by omega)) ?_ ?_ (le_refl _ _)
      · refine sokPre_stSpk (u := u) MP H _ ?_; sok_ext_dsimp; exact hst
      · exact (sokPre_nat2EqE (Sa := (2 ^ 32, 2 ^ 32)) (Sb := (2 ^ 32, 2 ^ 32))
          (by e2e_proj_tac)
          (sokPre_e2e_pair (sokPre_finValE MP H hcap8ℓ hcapFit hSid (by e2e_proj_tac))
            (sokPre_finValE MP H hcap8ℓ hcapFit hSrecv (by e2e_proj_tac)))))
    (sokPre_rNoneSt MP H hcap8ℓ hcapFit (Nat.le_succ u) (by sok_ext_dsimp; exact hst)) ?_
  refine sokPre_sess_bind
    (Sa := ((), wireTightShp ℓ (2 ^ 32) (4 * (u + 1)) (9 * sessionIOBound ℓ qep n + 2 ^ 17)
      (liftTy (Pt := Pt) (.list (.prod .nat (.prod CryptoVerification.E2E.Costed.PU32
        (.prod CryptoVerification.E2E.Costed.PU32 (CryptoVerification.E2E.Costed.PB 32))))))))
    (by
      dsimp only [liftSessionComp]
      exact sokPre_checkSeenEFuel MP H hcap8ℓ hcapFit hnFuel hu
        (by
          dsimp only [stSeen]
          exact sokPre_e2e_fst (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd
            (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd
              (by refine sokPre_stVar (u := u) MP H _ ?_; sok_ext_dsimp; exact hst))))))))))
        (sokPre_finValE MP H hcap8ℓ hcapFit hSid (by e2e_proj_tac))
        (by e2e_proj_tac) (by e2e_proj_tac) (by e2e_proj_tac)) ?_
  refine sokPre_sess_bind
    (sokPre_acceptKeysC MP H hcap8ℓ hcapFit
      (by e2e_proj_tac)
      (by e2e_proj_tac)
      (H.sokPre_e2e MP hcap8ℓ hcapFit trivial (shp_zero_le _ _))
      (by e2e_proj_tac)
      (H.sokPre_e2e MP hcap8ℓ hcapFit trivial trivial)
      (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial)
      (by e2e_proj_tac)) ?_
  refine sokPre_sess_caseOpt
    (by e2e_proj_tac)
    (sokPre_rNoneSt MP H hcap8ℓ hcapFit (Nat.le_succ u) (by sok_ext_dsimp; exact hst)) ?_
  refine sokPre_sess_bind
    (sokPre_findHonestCFuel MP H hcap8ℓ hcapFit hnFuel
      (by refine sokPre_stPrin (u := u) MP H _ ?_; sok_ext_dsimp; exact hst)
      (by e2e_proj_tac) (by omega)) ?_
  refine sokPre_sess_bind
    (sokPre_recordRespCFuel MP H hcap8ℓ hcapFit hnFuel hu le_rfl
      (by
        dsimp only [stUsedNoOpk]
        exact sokPre_setAcceptNoOpkE (Nat.le_succ u)
          (by refine sokPre_stVar (u := u) MP H _ ?_; sok_ext_dsimp; exact hst)
          (sokPre_e2e_cons (L := 4 * u) (H.fits_linear (by omega)) (by omega)
            (sokPre_e2e_pair (sokPre_finValE MP H hcap8ℓ hcapFit hSid (by e2e_proj_tac))
              (sokPre_e2e_pair (sokPre_finValE MP H hcap8ℓ hcapFit hSrecv (by e2e_proj_tac))
                (sokPre_finValE MP H hcap8ℓ hcapFit hSno (by e2e_proj_tac))))
            (by refine sokPre_stUsedNoOpk (u := u) MP H _ ?_; sok_ext_dsimp; exact hst)
            (le_refl _ _))
          (by e2e_proj_tac))
      (by
        dsimp only [isSomeE, eCaseOpt, v, Ext.wk, Ext.refl, Ext.step, ext_refl_wk, ext_step_wk]
        exact sokPre_e2e_pair
          (sokPre_e2e_inr (sokPre_e2e_inr (sokPre_e2e_inr (by e2e_proj_tac))))
          (sokPre_e2e_pair
            (sokPre_mono (wireTightBaseShp_mono (b₁ := 2 ^ 17) (.pbytes 32) (by omega)) (by e2e_proj_tac))
            (sokPre_e2e_pair (by e2e_proj_tac)
              (sokPre_e2e_pair (H.sokPre_e2e MP hcap8ℓ hcapFit trivial (shp_zero_le _ _))
                (sokPre_e2e_pair (by e2e_proj_tac)
                  (sokPre_e2e_pair
                    (sokPre_mono (wireTightShp_mono (b₁ := sessionIOBound ℓ qep n) le_rfl le_rfl (by omega) _) (by e2e_proj_tac))
                    (sokPre_e2e_pair
                      (sokPre_e2e_caseOpt (sokPre_var MP H.hw0 _ .zero)
                        (sokPre_e2e_bool false) (sokPre_e2e_bool true))
                      (sokPre_e2e_pair
                        (sokPre_mono (wireTightShp_mono (b₁ := 2 ^ 17) le_rfl le_rfl (by omega) _) (by e2e_proj_tac))
                        (sokPre_e2e_pair
                          (sokPre_mono (wireTightShp_mono (b₁ := 2 ^ 17) le_rfl le_rfl (by omega) _) (by e2e_proj_tac))
                          (sokPre_e2e_pair (sokPre_e2e_bool false) (sokPre_e2e_bool false)))))))))))) ?_
  exact sokPre_e2e_pair
    (sokPre_e2e_caseOpt (Sa := (2 ^ 32, prinEntryStepShp ℓ (sessionIOBound ℓ qep n) Pt))
      (by e2e_proj_tac)
      (sokPre_rDrKeyE (sokPre_mono (wireTightShp_mono (b₁ := 2 ^ 17) le_rfl le_rfl (by omega) _) (by e2e_proj_tac)))
      (sokPre_rAcceptFreshE MP H hcap8ℓ hcapFit))
    (by e2e_proj_tac)

set_option maxHeartbeats 800000 in
private theorem sokPre_testBFuel
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {nFuel u uOut : ℕ}
    (st : Var Γ (e2eKeyIndStateTy ℓ S))
    {sidE : E2EExprS ℓ MP Γ
      (CryptoVerification.E2E.Costed.sidT S)}
    (hnFuel : nFuel ≤ b.q_total) (huOut : u ≤ uOut)
    (hst : ε.get (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar st) =
      stStepShp S ℓ (sessionIOBound ℓ qep n) u Pt)
    (hsid : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) sidE))
      (wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17) (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.sidT S)))) :
    SOKPre w ℓ capS MP H.hw0 ε
      (liftSessionComp (Pt := Pt)
        (testBFuel (pqxdhHk ℓ MP) nFuel st sidE))
      (kiRespShp ℓ (sessionIOBound ℓ qep n) Pt, stStepShp S ℓ (sessionIOBound ℓ qep n) uOut Pt) := by
  have hSid := H.hS_id; have hSrecv := H.hS_recv; have hSopk := H.hS_opk
  have hSno := H.hS_noopk; have hSsopk := H.hS_sopk; have hSsno := H.hS_snoopk
  have hnIO18 := H.hnIO_18
  have hFuelSend : min nFuel S.N_send_tot ≤ b.q_total := (Nat.min_le_left _ _).trans hnFuel
  have hFuelRecv : min nFuel S.N_recv_tot ≤ b.q_total := (Nat.min_le_left _ _).trans hnFuel
  unfold testBFuel
  dsimp only [letV, caseOptV]
  refine sokPre_sess_bind hsid ?_
  refine sokPre_sess_ite
    (sokPre_e2e_not
      (sokPre_isTestableEFuel MP H hcap8ℓ hcapFit hnFuel
        (by refine sokPre_stVar (u := u) MP H _ ?_; sok_ext_dsimp; exact hst)
        (by e2e_proj_tac)))
    (sokPre_rNoneSt MP H hcap8ℓ hcapFit huOut (by sok_ext_dsimp; exact hst)) ?_
  refine sokPre_sess_caseOpt
    (Sa := initEntryStepShp S ℓ (sessionIOBound ℓ qep n) Pt)
    (by
      dsimp only [eFind, stSess]
      refine sokPre_e2e_findB (Sl := (4 * u, initEntryStepShp S ℓ (sessionIOBound ℓ qep n) Pt))
        (H.fits_linear (by omega)) ?_ ?_ (le_refl _ _)
      · refine sokPre_stSess (u := u) MP H _ ?_; sok_ext_dsimp; exact hst
      · exact (sokPre_sidEqE MP H hcap8ℓ hcapFit (by e2e_proj_tac) (by e2e_proj_tac)))
    (sokPre_sess_caseOpt
      (Sa := respEntryStepShp S ℓ (sessionIOBound ℓ qep n) Pt)
      (by
        dsimp only [eFind, stResp]
        refine sokPre_e2e_findB (Sl := (4 * u, respEntryStepShp S ℓ (sessionIOBound ℓ qep n) Pt))
          (H.fits_linear (by omega)) ?_ ?_ (le_refl _ _)
        · refine sokPre_stResp (u := u) MP H _ ?_; sok_ext_dsimp; exact hst
        · exact (sokPre_sidEqE MP H hcap8ℓ hcapFit (by e2e_proj_tac) (by e2e_proj_tac)))
      (sokPre_rNoneSt MP H hcap8ℓ hcapFit huOut (by sok_ext_dsimp; exact hst))
      (by
        dsimp only [liftSessionComp, rsE, eMap, stSecb, stResp]
        exact sokPre_e2e_pair
          (sokPre_rDrKeyE (sokPre_e2e_ite
            (sokPre_e2e_fst (by refine sokPre_stVar (u := u) MP H _ ?_; sok_ext_dsimp; exact hst))
            (by e2e_proj_tac) (by e2e_proj_tac)))
          (sokPre_setRespE huOut
            (by refine sokPre_stVar (u := u) MP H _ ?_; sok_ext_dsimp; exact hst)
            (sokPre_e2e_mapB (Sl := (4 * u, respEntryStepShp S ℓ (sessionIOBound ℓ qep n) Pt))
              (H.fits_linear (by omega))
              (by refine sokPre_stResp (u := u) MP H _ ?_; sok_ext_dsimp; exact hst)
              (sokPre_e2e_ite
                (sokPre_sidEqE MP H hcap8ℓ hcapFit (by e2e_proj_tac) (by e2e_proj_tac))
                (sokPre_reSetTestedE (by e2e_proj_tac))
                (by e2e_proj_tac))
              ⟨(Nat.min_le_right _ _).trans (Nat.mul_le_mul_left 4 huOut), le_refl _ _⟩))))
    (by
      dsimp only [liftSessionComp, rsE, eMap, stSecb, stSess]
      exact sokPre_e2e_pair
        (sokPre_rDrKeyE (sokPre_e2e_ite
          (sokPre_e2e_fst (by refine sokPre_stVar (u := u) MP H _ ?_; sok_ext_dsimp; exact hst))
          (by e2e_proj_tac) (by e2e_proj_tac)))
        (sokPre_setSessE huOut
          (by refine sokPre_stVar (u := u) MP H _ ?_; sok_ext_dsimp; exact hst)
          (sokPre_e2e_mapB (Sl := (4 * u, initEntryStepShp S ℓ (sessionIOBound ℓ qep n) Pt))
            (H.fits_linear (by omega))
            (by refine sokPre_stSess (u := u) MP H _ ?_; sok_ext_dsimp; exact hst)
            (sokPre_e2e_ite
              (sokPre_sidEqE MP H hcap8ℓ hcapFit (by e2e_proj_tac) (by e2e_proj_tac))
              (sokPre_ieSetTestedE (by e2e_proj_tac))
              (by e2e_proj_tac))
            ⟨(Nat.min_le_right _ _).trans (Nat.mul_le_mul_left 4 huOut), le_refl _ _⟩)))

private theorem sokPre_ro1KeyRealB
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {u : ℕ}
    (st : Var Γ (e2eKeyIndStateTy ℓ S))
    {secE : E2EExprS ℓ MP Γ
      (CryptoVerification.E2E.Costed.PB 192)}
    (hst : ε.get (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar st) =
      stStepShp S ℓ (sessionIOBound ℓ qep n) u Pt)
    (hsec : aExprLin w ℓ H.linCap H.ioLinCap MP ε secE) :
    SOKPre w ℓ capS MP H.hw0 ε
      (liftSessionComp (Pt := Pt)
        (ro1KeyRealB (pqxdhHk ℓ MP) st secE))
      (kiRespShp ℓ (sessionIOBound ℓ qep n) Pt, stStepShp S ℓ (sessionIOBound ℓ qep n) (u + 1) Pt) := by
  have hnIO18 := H.hnIO_18
  unfold ro1KeyRealB
  dsimp only [bindV]
  refine sokPre_sess_bind
    (sokPre_pqxdhCallPrim MP H hcap8ℓ hcapFit .hkdfDerive96 (by simp) hsec) ?_
  exact sokPre_e2e_pair
    (sokPre_rDrKeyE (sokPre_mono (wireTightShp_mono (b₁ := 2 ^ 17) le_rfl le_rfl (by omega) _) (by e2e_proj_tac)))
    (sokPre_mono (stStepShp_mono S ℓ (sessionIOBound ℓ qep n) Pt (Nat.le_succ u))
      (sokPre_e2e_var_eq (Pt := Pt) (by sok_ext_dsimp; exact hst)))

private theorem sokPre_revealBFuel
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {nFuel u : ℕ}
    (st : Var Γ (e2eKeyIndStateTy ℓ S))
    {sidE : E2EExprS ℓ MP Γ
      (CryptoVerification.E2E.Costed.sidT S)}
    (hnFuel : nFuel ≤ b.q_total)
    (hst : ε.get (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar st) =
      stStepShp S ℓ (sessionIOBound ℓ qep n) u Pt)
    (hsid : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) sidE))
      (wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17) (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.sidT S)))) :
    SOKPre w ℓ capS MP H.hw0 ε
      (liftSessionComp (Pt := Pt)
        (revealBFuel (pqxdhHk ℓ MP) nFuel st sidE))
      (kiRespShp ℓ (sessionIOBound ℓ qep n) Pt, stStepShp S ℓ (sessionIOBound ℓ qep n) (u + 1) Pt) := by
  have hSid := H.hS_id; have hSrecv := H.hS_recv; have hSopk := H.hS_opk
  have hSno := H.hS_noopk; have hSsopk := H.hS_sopk; have hSsno := H.hS_snoopk
  have hnIO18 := H.hnIO_18
  have hFuelSend : min nFuel S.N_send_tot ≤ b.q_total := (Nat.min_le_left _ _).trans hnFuel
  have hFuelRecv : min nFuel S.N_recv_tot ≤ b.q_total := (Nat.min_le_left _ _).trans hnFuel
  unfold revealBFuel
  dsimp only [letV, caseOptV]
  refine sokPre_sess_bind hsid ?_
  refine sokPre_sess_caseOpt
    (Sa := initEntryStepShp S ℓ (sessionIOBound ℓ qep n) Pt)
    (by
      dsimp only [eFind, stSess]
      refine sokPre_e2e_findB (Sl := (4 * u, initEntryStepShp S ℓ (sessionIOBound ℓ qep n) Pt))
        (H.fits_linear (by omega)) ?_ ?_ (le_refl _ _)
      · refine sokPre_stSess (u := u) MP H _ ?_; sok_ext_dsimp; exact hst
      · exact (sokPre_sidEqE MP H hcap8ℓ hcapFit (by e2e_proj_tac) (by e2e_proj_tac)))
    (sokPre_sess_caseOpt
      (Sa := respEntryStepShp S ℓ (sessionIOBound ℓ qep n) Pt)
      (by
        dsimp only [eFind, stResp]
        refine sokPre_e2e_findB (Sl := (4 * u, respEntryStepShp S ℓ (sessionIOBound ℓ qep n) Pt))
          (H.fits_linear (by omega)) ?_ ?_ (le_refl _ _)
        · refine sokPre_stResp (u := u) MP H _ ?_; sok_ext_dsimp; exact hst
        · exact (sokPre_sidEqE MP H hcap8ℓ hcapFit (by e2e_proj_tac) (by e2e_proj_tac)))
      (sokPre_rNoneSt MP H hcap8ℓ hcapFit (Nat.le_succ u) (by sok_ext_dsimp; exact hst))
      (sokPre_sess_ite
        (H.sokPre_e2e MP hcap8ℓ hcapFit
          (by unfold reTested; e2e_lin_tac) trivial)
        (sokPre_rNoneSt MP H hcap8ℓ hcapFit (Nat.le_succ u) (by sok_ext_dsimp; exact hst))
        (by
          dsimp only [liftSessionComp, rsE, eMap, stResp]
          exact sokPre_e2e_pair
            (sokPre_rDrKeyE (by e2e_proj_tac))
            (sokPre_setRespE (Nat.le_succ u)
              (by refine sokPre_stVar (u := u) MP H _ ?_; sok_ext_dsimp; exact hst)
              (sokPre_e2e_mapB (Sl := (4 * u, respEntryStepShp S ℓ (sessionIOBound ℓ qep n) Pt))
                (H.fits_linear (by omega))
                (by refine sokPre_stResp (u := u) MP H _ ?_; sok_ext_dsimp; exact hst)
                (sokPre_e2e_ite
                  (sokPre_sidEqE MP H hcap8ℓ hcapFit (by e2e_proj_tac) (by e2e_proj_tac))
                  (sokPre_reSetRevE (by e2e_proj_tac))
                  (by e2e_proj_tac))
                ⟨(Nat.min_le_right _ _).trans (show 4 * u ≤ 4 * (u + 1) by omega), le_refl _ _⟩)))))
    (sokPre_sess_ite
      (H.sokPre_e2e MP hcap8ℓ hcapFit
        (by unfold ieTested; e2e_lin_tac) trivial)
      (sokPre_rNoneSt MP H hcap8ℓ hcapFit (Nat.le_succ u) (by sok_ext_dsimp; exact hst))
      (by
        dsimp only [liftSessionComp, rsE, eMap, stSess]
        exact sokPre_e2e_pair
          (sokPre_rDrKeyE (by e2e_proj_tac))
          (sokPre_setSessE (Nat.le_succ u)
            (by refine sokPre_stVar (u := u) MP H _ ?_; sok_ext_dsimp; exact hst)
            (sokPre_e2e_mapB (Sl := (4 * u, initEntryStepShp S ℓ (sessionIOBound ℓ qep n) Pt))
              (H.fits_linear (by omega))
              (by refine sokPre_stSess (u := u) MP H _ ?_; sok_ext_dsimp; exact hst)
              (sokPre_e2e_ite
                (sokPre_sidEqE MP H hcap8ℓ hcapFit (by e2e_proj_tac) (by e2e_proj_tac))
                (sokPre_ieSetRevE (by e2e_proj_tac))
                (by e2e_proj_tac))
              ⟨(Nat.min_le_right _ _).trans (show 4 * u ≤ 4 * (u + 1) by omega), le_refl _ _⟩))))

set_option maxHeartbeats 800000 in
private theorem sokPre_registerB
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {u : ℕ}
    (st : Var Γ (e2eKeyIndStateTy ℓ S))
    {skE : E2EExprS ℓ MP Γ
      (CryptoVerification.E2E.Costed.PB 32)}
    (hu : u ≤ 2 * (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i) + 2)
    (hst : ε.get (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar st) =
      stStepShp S ℓ (sessionIOBound ℓ qep n) u Pt)
    (hsk : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) skE))
      (wireTightBaseShp ℓ (sessionIOBound ℓ qep n) (.pbytes 32))) :
    SOKPre w ℓ capS MP H.hw0 ε
      (liftSessionComp (Pt := Pt)
        (registerB (pqxdhHk ℓ MP) st skE))
      (kiRespShp ℓ (sessionIOBound ℓ qep n) Pt, stStepShp S ℓ (sessionIOBound ℓ qep n) (u + 1) Pt) := by
  have hnIO18 := H.hnIO_18
  unfold registerB
  dsimp only [letV, bindV]
  refine sokPre_sess_bind hsk ?_
  refine sokPre_sess_ite
    (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial)
    (sokPre_rNoneSt MP H hcap8ℓ hcapFit (Nat.le_succ u) (by sok_ext_dsimp; exact hst)) ?_
  refine sokPre_sess_bind
    (sokPre_pqxdhCallPrim MP H hcap8ℓ hcapFit .x25519Base (Or.inr (Or.inl rfl)) (by e2e_lin_tac)) ?_
  dsimp only [liftSessionComp, rsE, stAdv]
  exact sokPre_e2e_pair
    (sokPre_rPkE (by e2e_proj_tac))
    (sokPre_setAdvE (Nat.le_succ u)
      (by refine sokPre_stVar (u := u) MP H _ ?_; sok_ext_dsimp; exact hst)
      (sokPre_e2e_cons (L := 4 * u) (H.fits_linear (by omega)) (by omega)
        (sokPre_e2e_pair (by e2e_proj_tac) (by e2e_proj_tac))
        (by refine sokPre_stAdv (u := u) MP H _ ?_; sok_ext_dsimp; exact hst)
        (le_refl _ _)))

set_option maxHeartbeats 800000 in
private theorem sokPre_revealSpkBFuel
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {nFuel u uOut : ℕ}
    (st : Var Γ (e2eKeyIndStateTy ℓ S))
    {uE : E2EExprS ℓ MP Γ
      (CryptoVerification.E2E.Costed.FinT S.N_id)}
    {jE : E2EExprS ℓ MP Γ
      (CryptoVerification.E2E.Costed.FinT S.N_recv)}
    (hnFuel : nFuel ≤ b.q_total) (huOut : u ≤ uOut)
    (hst : ε.get (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar st) =
      stStepShp S ℓ (sessionIOBound ℓ qep n) u Pt)
    (huE : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) uE)) (32, 66))
    (hjE : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) jE)) (32, 66)) :
    SOKPre w ℓ capS MP H.hw0 ε
      (liftSessionComp (Pt := Pt)
        (revealSpkBFuel (pqxdhHk ℓ MP) nFuel st uE jE))
      (kiRespShp ℓ (sessionIOBound ℓ qep n) Pt, stStepShp S ℓ (sessionIOBound ℓ qep n) uOut Pt) := by
  have hSid := H.hS_id; have hSrecv := H.hS_recv; have hnIO18 := H.hnIO_18
  have hFuelSpk : min nFuel S.N_spk_tot ≤ b.q_total := (Nat.min_le_left _ _).trans hnFuel
  unfold revealSpkBFuel
  dsimp only [letV, caseOptV]
  refine sokPre_sess_bind (Sa := (2 ^ 32, 2 ^ 32))
    (sokPre_e2e_pair
      (sokPre_finValE MP H hcap8ℓ hcapFit hSid huE)
      (sokPre_finValE MP H hcap8ℓ hcapFit hSrecv hjE)) ?_
  refine sokPre_sess_caseOpt
    (Sa := ((2 ^ 32, 2 ^ 32), wireTightShp ℓ (2 ^ 32) 0 (9 * sessionIOBound ℓ qep n + 2 ^ 17) (liftTy (ℓ := ℓ) (Pt := Pt) e2eSpkBundleEntryTy)))
    (by
      dsimp only [eFind, stSpk]
      refine sokPre_e2e_findB
        (Sl := (4 * u, ((2 ^ 32, 2 ^ 32), wireTightShp ℓ (2 ^ 32) 0 (9 * sessionIOBound ℓ qep n + 2 ^ 17)
          (liftTy (ℓ := ℓ) (Pt := Pt) e2eSpkBundleEntryTy))))
        (H.fits_linear (by omega)) ?_ ?_ (le_refl _ _)
      · refine sokPre_stSpk (u := u) MP H _ ?_; sok_ext_dsimp; exact hst
      · exact (sokPre_nat2EqE (Sa := (2 ^ 32, 2 ^ 32)) (Sb := (2 ^ 32, 2 ^ 32)) (by e2e_proj_tac) (by e2e_proj_tac)))
    (sokPre_rNoneSt MP H hcap8ℓ hcapFit huOut (by sok_ext_dsimp; exact hst)) ?_
  dsimp only [liftSessionComp, rsE, eMap, stSpk]
  exact sokPre_e2e_pair
    (sokPre_rSpkSkE (by e2e_proj_tac))
    (sokPre_setSpkE huOut
      (by refine sokPre_stVar (u := u) MP H _ ?_; sok_ext_dsimp; exact hst)
      (sokPre_e2e_mapB
        (Sl := (4 * u, ((2 ^ 32, 2 ^ 32), wireTightShp ℓ (2 ^ 32) 0 (9 * sessionIOBound ℓ qep n + 2 ^ 17)
          (liftTy (ℓ := ℓ) (Pt := Pt) e2eSpkBundleEntryTy))))
        (H.fits_linear (by omega))
        (by refine sokPre_stSpk (u := u) MP H _ ?_; sok_ext_dsimp; exact hst)
        (sokPre_e2e_ite
          (sokPre_nat2EqE (Sa := (2 ^ 32, 2 ^ 32)) (Sb := (2 ^ 32, 2 ^ 32)) (by e2e_proj_tac) (by e2e_proj_tac))
          (sokPre_e2e_pair (by e2e_proj_tac) (sokPre_beSetRevE (by e2e_proj_tac)))
          (by e2e_proj_tac))
        ⟨(Nat.min_le_right _ _).trans (Nat.mul_le_mul_left 4 huOut), le_refl _ _⟩))

private theorem sokPre_pqxdh1KeyRealStepClampedC
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {nAdv u : ℕ}
    {stE : E2EExprS ℓ MP Γ
      (e2eKeyIndStateTy ℓ S)}
    {qE : E2EExprS ℓ MP Γ
      (CryptoVerification.E2E.Costed.keyIndQT S)}
    (hnAdv : nAdv ≤ b.q_total)
    (hu : u ≤ 2 * (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i) + 2)
    (hst : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) stE))
      (stStepShp S ℓ (sessionIOBound ℓ qep n) u Pt))
    (hq : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) qE))
      (wireTightShp ℓ (2 ^ 32) 0 (sessionIOBound ℓ qep n)
        (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.keyIndQT S)))) :
    SOKPre w ℓ capS MP H.hw0 ε
      (liftSessionComp (Pt := Pt)
        (Computational.Proofs.E2E.Dsl.PqxdhSim.pqxdh1KeyRealStepClampedC (Pt := Pt) ℓ S
          MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
          (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) nAdv stE qE))
      (kiRespShp ℓ (sessionIOBound ℓ qep n) Pt, stStepShp S ℓ (sessionIOBound ℓ qep n) (u + 1) Pt) := by
  unfold Computational.Proofs.E2E.Dsl.PqxdhSim.pqxdh1KeyRealStepClampedC
    Computational.Proofs.E2E.Dsl.PqxdhSim.pqxdh1KeyRealStepClampedG
    Computational.Proofs.E2E.Dsl.PqxdhSim.pqxdh1KeyRealBodyClampedG
  have hqFlat : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) qE))
      (let pb32 := wireTightBaseShp ℓ (sessionIOBound ℓ qep n) (.pbytes 32)
       let pb192 := wireTightBaseShp ℓ (sessionIOBound ℓ qep n) (.pbytes 192)
       let finId : Shp (S := atomicSig ℓ Pt) (.base (.fin S.N_id)) := (32, 66)
       let finRecv : Shp (S := atomicSig ℓ Pt) (.base (.fin S.N_recv)) := (32, 66)
       let finOpk : Shp (S := atomicSig ℓ Pt) (.base (.fin S.N_opk)) := (32, 66)
       let finNoOpk : Shp (S := atomicSig ℓ Pt) (.base (.fin S.N_no_opk)) := (32, 66)
       let finSOpk : Shp (S := atomicSig ℓ Pt) (.base (.fin S.N_send_opk)) := (32, 66)
       let finSNoOpk : Shp (S := atomicSig ℓ Pt) (.base (.fin S.N_send_no_opk)) := (32, 66)
       let bndS := wireTightShp ℓ (2 ^ 32) 0 (sessionIOBound ℓ qep n) (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.bundleT)
       let hdrS := wireTightShp ℓ (2 ^ 32) 0 (sessionIOBound ℓ qep n) (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.hdrT)
       let sidS := wireTightShp ℓ (2 ^ 32) 0 (sessionIOBound ℓ qep n) (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.sidT S))
       (finId, (finId, ((finId, finRecv), ((finId, (finRecv, finOpk)),
        ((finId, (finSOpk, bndS)), ((finId, (finSNoOpk, bndS)),
        ((finId, (finRecv, (finOpk, hdrS))), ((finId, (finRecv, (finNoOpk, hdrS))),
        (sidS, (pb192, ((), (sidS, (pb32, (finId, finRecv))))))))))))))) :=
    hq
  refine sokPre_sess_bind (sokPre_e2e_pair hst hqFlat) ?_
  refine sokPre_sess_bind (by e2e_proj_tac) ?_
  refine sokPre_sess_caseSum
    (by e2e_proj_tac)
    (sokPre_initPrin1KeyBFuel MP H hcap8ℓ hcapFit _ hnAdv hu rfl
      (by e2e_proj_tac)) ?_
  refine sokPre_sess_caseSum
    (by e2e_proj_tac)
    (sokPre_corruptBFuel MP H hcap8ℓ hcapFit _ hnAdv rfl
      (by e2e_proj_tac)) ?_
  refine sokPre_sess_caseSum
    (by e2e_proj_tac)
    (sokPre_genSpkBFuel MP H hcap8ℓ hcapFit _ hnAdv hu rfl
      (by e2e_proj_tac)
      (by e2e_proj_tac)) ?_
  refine sokPre_sess_caseSum
    (by e2e_proj_tac)
    (sokPre_genOpkBFuel MP H hcap8ℓ hcapFit _ hnAdv hu rfl
      (by e2e_proj_tac)
      (by e2e_proj_tac)
      (by e2e_proj_tac)) ?_
  refine sokPre_sess_caseSum
    (by e2e_proj_tac)
    (by
      unfold initiateOpkBFuel
      exact sokPre_sess_ite
        (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial)
        (sokPre_rNoneSt MP H hcap8ℓ hcapFit (Nat.le_succ u) rfl)
        (sokPre_initiateCFuel MP H hcap8ℓ hcapFit _ hnAdv hu rfl
          (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) (by e2e_shp_tac))
          (by e2e_proj_tac)
          (by e2e_proj_tac))) ?_
  refine sokPre_sess_caseSum
    (by e2e_proj_tac)
    (by
      unfold initiateNoOpkBFuel
      exact sokPre_sess_ite
        (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial)
        (sokPre_rNoneSt MP H hcap8ℓ hcapFit (Nat.le_succ u) rfl)
        (sokPre_initiateCFuel MP H hcap8ℓ hcapFit _ hnAdv hu rfl
          (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) (by e2e_shp_tac))
          (by e2e_proj_tac)
          (by e2e_proj_tac))) ?_
  refine sokPre_sess_caseSum
    (by e2e_proj_tac)
    (sokPre_acceptOpkBFuel MP H hcap8ℓ hcapFit _ hnAdv hu rfl
      (by e2e_proj_tac)
      (by e2e_proj_tac)
      (by e2e_proj_tac)
      (by e2e_proj_tac)) ?_
  refine sokPre_sess_caseSum
    (by e2e_proj_tac)
    (sokPre_acceptNoOpkBFuel MP H hcap8ℓ hcapFit _ hnAdv hu rfl
      (by e2e_proj_tac)
      (by e2e_proj_tac)
      (by e2e_proj_tac)
      (by e2e_proj_tac)) ?_
  refine sokPre_sess_caseSum
    (by e2e_proj_tac)
    (sokPre_testBFuel MP H hcap8ℓ hcapFit _ hnAdv (Nat.le_succ u) rfl
      (by e2e_proj_tac)) ?_
  refine sokPre_sess_caseSum
    (by e2e_proj_tac)
    (sokPre_ro1KeyRealB MP H hcap8ℓ hcapFit _ rfl
      (by e2e_lin_tac)) ?_
  refine sokPre_sess_caseSum
    (by e2e_proj_tac)
    (by
      unfold revealDh1KeyRealB
      exact sokPre_rNoneSt MP H hcap8ℓ hcapFit (Nat.le_succ u) rfl) ?_
  refine sokPre_sess_caseSum
    (by e2e_proj_tac)
    (sokPre_revealBFuel MP H hcap8ℓ hcapFit _ hnAdv rfl
      (by e2e_proj_tac)) ?_
  exact sokPre_sess_caseSum
    (by e2e_proj_tac)
    (sokPre_registerB MP H hcap8ℓ hcapFit _ hu rfl
      (by e2e_proj_tac))
    (sokPre_revealSpkBFuel MP H hcap8ℓ hcapFit _ hnAdv (Nat.le_succ u) rfl
      (by e2e_proj_tac)
      (by e2e_proj_tac))

theorem sokPre_pqxdhTestStepC
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {nFuel u : ℕ}
    {stE : E2EExprS ℓ MP Γ
      (e2eKeyIndStateTy ℓ S)}
    {sidE : E2EExprS ℓ MP Γ
      (CryptoVerification.E2E.Costed.sidT S)}
    (hnFuel : nFuel ≤ b.q_total)
    (hst : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) stE))
      (stStepShp S ℓ (sessionIOBound ℓ qep n) u Pt))
    (hsid : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) sidE))
      (wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17) (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.sidT S)))) :
    SOKPre w ℓ capS MP H.hw0 ε
      (liftSessionComp (Pt := Pt)
        (Computational.Proofs.E2E.Dsl.PqxdhSim.pqxdhTestStepC (Pt := Pt) ℓ S
          MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
          (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) nFuel stE sidE))
      (kiRespShp ℓ (sessionIOBound ℓ qep n) Pt, stStepShp S ℓ (sessionIOBound ℓ qep n) u Pt) := by
  unfold Computational.Proofs.E2E.Dsl.PqxdhSim.pqxdhTestStepC
    Computational.Proofs.E2E.Dsl.PqxdhSim.pqxdhTestStepG
  refine sokPre_sess_bind (sokPre_e2e_pair hst hsid) ?_
  refine sokPre_sess_bind (by e2e_proj_tac) ?_
  exact sokPre_testBFuel MP H hcap8ℓ hcapFit _ hnFuel le_rfl rfl
    (by e2e_proj_tac)

theorem sokPre_pqxdhRevealSpkStepC
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {nFuel u : ℕ}
    {stE : E2EExprS ℓ MP Γ
      (e2eKeyIndStateTy ℓ S)}
    {uE : E2EExprS ℓ MP Γ
      (CryptoVerification.E2E.Costed.FinT S.N_id)}
    {jE : E2EExprS ℓ MP Γ
      (CryptoVerification.E2E.Costed.FinT S.N_recv)}
    (hnFuel : nFuel ≤ b.q_total)
    (hst : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) stE))
      (stStepShp S ℓ (sessionIOBound ℓ qep n) u Pt))
    (huE : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) uE)) (32, 66))
    (hjE : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) jE)) (32, 66)) :
    SOKPre w ℓ capS MP H.hw0 ε
      (liftSessionComp (Pt := Pt)
        (Computational.Proofs.E2E.Dsl.PqxdhSim.pqxdhRevealSpkStepC (Pt := Pt) ℓ S
          MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
          (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) nFuel stE uE jE))
      (kiRespShp ℓ (sessionIOBound ℓ qep n) Pt, stStepShp S ℓ (sessionIOBound ℓ qep n) u Pt) := by
  unfold Computational.Proofs.E2E.Dsl.PqxdhSim.pqxdhRevealSpkStepC
    Computational.Proofs.E2E.Dsl.PqxdhSim.pqxdhRevealSpkStepG
  refine sokPre_sess_bind (sokPre_e2e_pair hst (sokPre_e2e_pair huE hjE)) ?_
  refine sokPre_sess_bind (by e2e_proj_tac) ?_
  exact sokPre_revealSpkBFuel MP H hcap8ℓ hcapFit _ hnFuel le_rfl rfl
    (by e2e_proj_tac)
    (by e2e_proj_tac)

@[expose] def prefixRespShp (w ℓ qStart nIO capS : ℕ) (S : Setup) (Pt : Type) :
    Shp (e2eTargetGameCodec S ℓ Pt).R :=
  ((kiRespShp ℓ nIO Pt, prefixPauseShp qStart), extSmRShp w ℓ capS Pt)

theorem sokPre_kiStepHaltedClampedC {b' : QueryBudget}
    {Γ : List (Ty (atomicSig ℓ Pt))} {ε : AEnv Γ} {u : ℕ}
    {σE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (drvTy S ℓ Pt)}
    {kqE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (keyIndQT (ℓ := ℓ) (Pt := Pt) S)}
    (hb' : b'.q_total ≤ b.q_total)
    (hu : u ≤ 2 * (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i) + 2)
    (hσ : SOKPre w ℓ capS MP H.hw0 ε (.ret σE)
      (drvStepShp S ℓ Pt qStart (sessionIOBound ℓ qep n) u))
    (hkq : SOKPre w ℓ capS MP H.hw0 ε (.ret kqE)
      (wireTightShp ℓ (2 ^ 32) 0 (sessionIOBound ℓ qep n)
        (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.keyIndQT S)))) :
    SOKPre w ℓ capS MP H.hw0 ε
      (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.kiStepHaltedClampedC qStart b' σE kqE)
      (prefixRespShp w ℓ qStart (sessionIOBound ℓ qep n) capS S Pt,
       drvStepShp S ℓ Pt qStart (sessionIOBound ℓ qep n) (u + 1)) := by
  have hnInst : min qStart (min b'.q_total S.N_send_tot) ≤ qStart := Nat.min_le_left _ _
  unfold Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.kiStepHaltedClampedC
    Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.kiStepBodyClampedC
  refine sokPre_bind
    (U₁ := (kiRespShp ℓ (sessionIOBound ℓ qep n) Pt, drvStepShp S ℓ Pt qStart (sessionIOBound ℓ qep n) (u + 1))) ?_ ?_
  · refine sokPre_lift1Comp (sokPre_ret_pair hσ hkq) ?_
    dsimp only [Expr.v0]
    refine sokPre_sess_ite
      (sokPre_kiQueryOkE MP H hcap8ℓ hcapFit hb' hnInst
        (by e2e_proj_tac)
        (by e2e_proj_tac))
      ?_
      (sokPre_e2e_pair
        (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) (shp_zero_le _ (kiRespShp ℓ (sessionIOBound ℓ qep n) Pt)))
        (sokPre_mono (drvStepShp_mono S ℓ qStart (sessionIOBound ℓ qep n) Pt (Nat.le_succ u))
          (by e2e_proj_tac)))
    refine sokPre_sess_bind
      (sokPre_pqxdh1KeyRealStepClampedC MP H hcap8ℓ hcapFit hb' hu
        (by e2e_proj_tac)
        (by e2e_proj_tac)) ?_
    exact sokPre_e2e_pair
      (by e2e_proj_tac)
      (sokPre_bhE2EMirrorE MP H hcap8ℓ hcapFit hu
        (sokPre_drvSetStE MP H hcap8ℓ hcapFit
          (by e2e_proj_tac)
          (by e2e_proj_tac))
        (by e2e_proj_tac)
        (by e2e_proj_tac))
  · dsimp only [Expr.v0, prefixRespShp]
    exact sokPre_ret_pair
      (sokPre_ret_inl (sokPre_ret_inl
        (sokPre_ret_fst (sokPre_var MP H.hw0 _ .zero))))
      (sokPre_ret_snd (sokPre_var MP H.hw0 _ .zero))

end SOKHeadroom

end Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDSubB2
