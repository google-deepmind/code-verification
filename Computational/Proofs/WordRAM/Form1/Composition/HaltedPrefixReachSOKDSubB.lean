/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.Dsl.E2EStateRepr  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.FreshnessSim  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.PqxdhSimBranches  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.PqxdhSimTypes  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.StartAndExtSmAux  -- proof-setup: allow-public-import
public import Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.NatRange  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDBase  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDShp  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixSOKBase
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDSubA2
import Computational.Proofs.E2E.Dsl.LocalSessionStep
import Computational.Proofs.E2E.Dsl.LocalSessionStepAux
import Computational.Proofs.E2E.Dsl.M2Interfaces
import Computational.Proofs.E2E.Dsl.M3Interfaces
import Computational.Proofs.E2E.Dsl.PqxdhSim
import Computational.Proofs.E2E.Dsl.StartAndExtSm
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.ReductionDsl.IoCapTables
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
# PQXDH Branches, `kiStepHaltedClampedC`, & `localStartHaltedClampedC` `SOKPre` Proofs (`HaltedPrefixReachSOKDSubB`)

Untrusted, proofs only (`Computational/Proofs/`). Part B of the `#67` (`COMP-SESS-1`) non-DR
subprogram `SOKPre` proofs: all 14 PQXDH 1-key-real branches, `kiStepHaltedClampedC`, and
`localStartHaltedClampedC`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDSubB

open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (E2EPqxdhHooks Ext accHdr accIkSk accRp accSpkSk
  accTp acceptKeysC bePqPk bePqSig bePqSk beSetRevE beSpkPk beSpkSig beSpkSk bindV buildSecretsE
  caseOptV checkSeenEFuel dhNonZeroE dhOptNonZeroE e2eInitiatorEntryTy e2eKeyIndStateTy
  e2eOpkEntryTy e2ePrincipalEntryTy e2eRespEntryTy e2eSpkBundleEntryTy eAny eCaseOpt eCaseSum eLet
  encECWideE encKEME ext_refl_wk ext_step_wk finValE findMV hdrEkA hdrIkA ieEkSk ieFresh ieHdr
  ieHonPeer ieOpkHon iePeerIk iePeerOpk iePeerPq iePeerSpk iePqHon ieRand ieReal ieRev ieSetRandE
  ieSetRevE ieSetTestedE ieSid ieSpkHon ieTested letV mkStepAPqxdhHooks nat2EqE nat3EqE nat4EqE oePk
  oeSetConsE oeSk peIkPk peSec0 peSecSign peSetCorrE peSignPk rAcceptFreshE rBundleE rCorrE rDrKeyE
  rHdrE rInitPrinE rInitUnfreshE rPkE rSpkSkE reHdr reIk reOpk rePq reRand reReal reRev reSendHon
  reSetRandE reSetRevE reSetTestedE reSid reSpk reTested recordRespCFuel setAcceptNoOpkE
  setAcceptOpkE setAdvE setOpkE setPrinE setRespE setSessE setSpkE sidEqE sidKeyE stAdv stOpk stPrin
  stResp stRo stSecb stSeen stSess stSpk stUsedNoOpk stUsedOpk zero32E)
open Computational.Proofs.E2E.Dsl.PqxdhSimBranches (natEqE)
open Computational.Proofs.E2E.Dsl.TablesHonest (e2ePureOp)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixSOKBase (E2EExprS
  aenv_get_succ aenv_get_zero cost_pbytesCat cost_pbytesWiden e2ePureHooksG_eq_fast
  fastE2EPureHooksG fastOuterOpShp fastOuterPureHooks liftVar_succ liftVar_zero
  outerPureHooks_opIo_eq outerPureHooks_opShp_eq_fast pnat_subtype_val pqxdhHk sokPre_e2e_and
  sokPre_e2e_anyB sokPre_e2e_caseOpt sokPre_e2e_caseSum sokPre_e2e_cons sokPre_e2e_fst
  sokPre_e2e_inl sokPre_e2e_inr sokPre_e2e_ite sokPre_e2e_letE sokPre_e2e_not sokPre_e2e_pair
  sokPre_e2e_snd sokPre_e2e_some sokPre_e2e_var_eq sokPre_projExpr sokPre_sess_bind
  sokPre_sess_caseOpt sokPre_sess_findM sokPre_sess_ite wireTightBaseShp_mono wireTightShp_mono)

open scoped BigOperators ENNReal
open _root_.MainSecurity (BitCodec Fits)
open _root_.SignalPqxdh (QueryBudget Setup)
open CryptoVerification.E2E.Costed (e2eSig)
open CryptoVerification.E2E.Abstract (sessionGameAnsBound sessionIOBound)
open CryptoVerification.E2E.RAM (ModelPrimArgs SessG)
open _root_.ReductionDsl (Expr PB Ty Var atomicE2EOps atomicSig sidT)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux (liftE2EExpr liftSessionComp)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftTy)
open Computational.Proofs.ReductionDsl.OpQuery (guardQ liftC liftE qFree)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (modelRawTbl)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv Caps Shp le_refl)
open Computational.Proofs.WordRAM.Compile.NatRangeHooks (fitB genOpHooks ofB)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDBase (SOKPre e2ePreOpObl
  e2ePureHooksG e2eTblOpShp sokG_bind sokG_renameM sokG_ret sokPre_mono sokPre_of_qFree_ret
  sokPre_qFree_ret sokPre_ret_pair tightenShp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDShp (PrefixHeadroom
  aExprLin aExprShp capsLinear e2ePureIoLin e2ePureOpLinOk e2ePureOpShp e2ePureOpShpOf fitBLin
  initEntryStepShp kiRespShp natInputsLe prinEntryStepShp respEntryStepShp shp_zero_le stStepShp
  stStepShp_mono wireTightBaseShp wireTightShp)
open Computational.Proofs.WordRAM.Session.OuterDFSimHooks (isOuterPureExtra)

open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDSubA2 (sokPre_partnerC
  sokPre_pqxdhCallPrim sokPre_sDrKey96C)

private theorem sokPre_ret_eqN {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (atomicSig ℓ Pt))} {ε : AEnv Γ}
    {a b : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ .nat}
    {Sa Sb : ℕ}
    (ha : SOKPre w ℓ capS MP hw0 ε (.ret a) Sa)
    (hb : SOKPre w ℓ capS MP hw0 ε (.ret b) Sb) :
    SOKPre w ℓ capS MP hw0 ε (.ret (.eqN a b)) () := by
  let tbl := modelRawTbl ℓ Pt (SessG ℓ) MP
  by_cases hqf : qFree tbl (.eqN a b) = true
  · obtain ⟨hqa, hqb⟩ := Bool.and_eq_true_iff.1 hqf
    refine sokPre_of_qFree_ret hqf fun ρ hF hS => ?_
    exact ⟨⟨(sokPre_qFree_ret hqa ha hF hS).1, (sokPre_qFree_ret hqb hb hF hS).1⟩, trivial⟩
  · dsimp only [tbl] at hqf
    dsimp only [SOKPre, reSampC, liftC, liftE, guardQ]
    simp only [hqf]
    exact sokG_bind ha (sokG_bind (sokG_renameM (fun _ v => .succ v) (fun _ _ => rfl) hb)
      (sokG_ret fun _ _ _ => ⟨⟨trivial, trivial⟩, trivial⟩))

theorem sokPre_e2e_eqN {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {a b : E2EExprS ℓ MP Γ .nat}
    {Sa Sb : ℕ}
    (ha : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) a)) Sa)
    (hb : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) b)) Sb) :
    SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) (.eqN a b))) () :=
  sokPre_ret_eqN ha hb

theorem sokPre_nat2EqE {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {a b : E2EExprS ℓ MP Γ (.prod .nat .nat)}
    {Sa Sb : ℕ × ℕ}
    (ha : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) a)) Sa)
    (hb : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) b)) Sb) :
    SOKPre w ℓ capS MP hw0 ε
      (.ret (liftE2EExpr (Pt := Pt) (nat2EqE a b))) () :=
  sokPre_e2e_and (sokPre_e2e_eqN (sokPre_e2e_fst ha) (sokPre_e2e_fst hb))
    (sokPre_e2e_eqN (sokPre_e2e_snd ha) (sokPre_e2e_snd hb))

theorem sokPre_nat3EqE {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {a b : E2EExprS ℓ MP Γ (.prod .nat (.prod .nat .nat))}
    {Sa Sb : ℕ × (ℕ × ℕ)}
    (ha : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) a)) Sa)
    (hb : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) b)) Sb) :
    SOKPre w ℓ capS MP hw0 ε
      (.ret (liftE2EExpr (Pt := Pt) (nat3EqE a b))) () :=
  sokPre_e2e_and (sokPre_e2e_eqN (sokPre_e2e_fst ha) (sokPre_e2e_fst hb))
    (sokPre_nat2EqE (sokPre_e2e_snd ha) (sokPre_e2e_snd hb))

private theorem sokPre_nat4EqE {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {a b : E2EExprS ℓ MP Γ
      (.prod .nat (.prod .nat (.prod .nat .nat)))}
    {Sa Sb : ℕ × (ℕ × (ℕ × ℕ))}
    (ha : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) a)) Sa)
    (hb : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) b)) Sb) :
    SOKPre w ℓ capS MP hw0 ε
      (.ret (liftE2EExpr (Pt := Pt) (nat4EqE a b))) () :=
  sokPre_e2e_and (sokPre_e2e_eqN (sokPre_e2e_fst ha) (sokPre_e2e_fst hb))
    (sokPre_nat3EqE (sokPre_e2e_snd ha) (sokPre_e2e_snd hb))

theorem sokPre_finValE {S : Setup} {ℓ qep w n capS N : ℕ}
    {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (MP : ModelPrimArgs ℓ Pt)
    (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt)
    (hcap8ℓ : 18 * ℓ + 2 ^ 26 ≤ capS) (hcapFit : Fits w capS)
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {e : E2EExprS ℓ MP Γ
      (CryptoVerification.E2E.Costed.FinT N)}
    (hN : N ≤ 2 ^ 32)
    (he : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) e)) (32, 66)) :
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (liftE2EExpr (Pt := Pt)
        (finValE (pqxdhHk ℓ MP) e)))
      (2 ^ 32 : ℕ) := by
  have hnIO18 := H.hnIO_18
  have hEq : liftE2EExpr (Pt := Pt)
      (finValE (pqxdhHk ℓ MP) e) =
      Expr.op (O := _root_.ReductionDsl.atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (Sum.inl (Sum.inl (.finVal N))) (liftE2EExpr (Pt := Pt) e) := rfl
  rw [hEq]
  refine AutoCompHaltedPrefixSOKBase.sokPre_op_any MP H.hw64 H.hw192 H.hPt512 hcap8ℓ hcapFit
    (Sum.inl (Sum.inl (.finVal N))) he ?_ ?_
  · dsimp only [e2ePreOpObl, e2ePureHooksG]
    simp only [outerPureHooks_opShp_eq_fast, outerPureHooks_opIo_eq]
    dsimp only [fastOuterOpShp, isOuterPureExtra,
      Computational.Proofs.WordRAM.Session.SessLiftSOK.isSessPureOverride,
      Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureShp,
      Computational.Proofs.WordRAM.Session.SessLiftSOK.sessCap,
      Computational.Proofs.WordRAM.Compile.NatRangeHooks.lenCap, genOpHooks, ofB, tightenShp, fitB,
      _root_.ReductionDsl.atomicE2EOps, _root_.ReductionDsl.atomicAdapterOps,
      _root_.ReductionDsl.Ops.sum, _root_.ReductionDsl.atomicPureOps,
      _root_.ReductionDsl.AtomicPureOp.dom, _root_.ReductionDsl.AtomicPureOp.cod,
      _root_.ReductionDsl.AtomicPureOp.cost, _root_.ReductionDsl.Ty.ioCap, atomicSig,
      _root_.ReductionDsl.AtomicSort.ioCap, _root_.ReductionDsl.FinT, Caps]
    exact ⟨H.fits_const (by omega), H.fits_opIo (by
      dsimp only [PrefixHeadroom.ioLinCap, sessionIOBound, sessionGameAnsBound,
        CryptoVerification.E2E.Abstract.sessionAnsSlack]; omega)⟩
  · dsimp only [e2eTblOpShp, e2ePureHooksG]
    simp only [outerPureHooks_opShp_eq_fast]
    dsimp only [fastOuterOpShp, isOuterPureExtra,
      Computational.Proofs.WordRAM.Session.SessLiftSOK.isSessPureOverride,
      Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureShp, tightenShp,
      _root_.ReductionDsl.atomicE2EOps, _root_.ReductionDsl.atomicAdapterOps,
      _root_.ReductionDsl.Ops.sum, _root_.ReductionDsl.atomicPureOps,
      _root_.ReductionDsl.AtomicPureOp.cod, Shp.Le]
    exact Nat.sub_le_of_le_add (hN.trans (Nat.le_succ _))

private theorem sokPre_sidKeyE {S : Setup} {ℓ qep w n capS : ℕ}
    {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (MP : ModelPrimArgs ℓ Pt)
    (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt)
    (hcap8ℓ : 18 * ℓ + 2 ^ 26 ≤ capS) (hcapFit : Fits w capS)
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {sE : E2EExprS ℓ MP Γ
      (CryptoVerification.E2E.Costed.sidT S)}
    (hs : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) sE))
      (wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17) (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.sidT S)))) :
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (liftE2EExpr (Pt := Pt)
        (sidKeyE (pqxdhHk ℓ MP) sE)))
      (2 ^ 32, (2 ^ 32, (2 ^ 32, 2 ^ 32))) := by
  have hSid := H.hS_id; have hSrecv := H.hS_recv; have hSopk := H.hS_opk
  have hSno := H.hS_noopk; have hSsopk := H.hS_sopk; have hSsno := H.hS_snoopk
  have hnIO18 := H.hnIO_18
  have hNat3 : ∀ (k : ℕ), k ≤ 3 → ∀ {Δ : List (Ty (e2eSig ℓ))} (ε' : AEnv (liftCtx (Pt := Pt) Δ)),
      SOKPre w ℓ capS MP H.hw0 ε' (.ret (liftE2EExpr (Pt := Pt) (.nat k))) (2 ^ 32 : ℕ) :=
    fun k hk _ _ => H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) (by e2e_shp_tac)
  unfold sidKeyE
  dsimp only [eCaseSum, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Ext.wk, Ext.refl]
  refine sokPre_e2e_caseSum hs
    (sokPre_e2e_pair (hNat3 0 (by decide) _)
      (sokPre_e2e_pair (sokPre_finValE MP H hcap8ℓ hcapFit hSid (sokPre_e2e_fst (sokPre_e2e_var_eq (Pt := Pt) rfl)))
        (sokPre_e2e_pair (sokPre_finValE MP H hcap8ℓ hcapFit hSsopk (sokPre_e2e_snd (sokPre_e2e_var_eq (Pt := Pt) rfl)))
          (hNat3 0 (by decide) _)))) ?_
  refine sokPre_e2e_caseSum (sokPre_e2e_var_eq (Pt := Pt) rfl)
    (sokPre_e2e_pair (hNat3 1 (by decide) _)
      (sokPre_e2e_pair (sokPre_finValE MP H hcap8ℓ hcapFit hSid (sokPre_e2e_fst (sokPre_e2e_var_eq (Pt := Pt) rfl)))
        (sokPre_e2e_pair (sokPre_finValE MP H hcap8ℓ hcapFit hSsno (sokPre_e2e_snd (sokPre_e2e_var_eq (Pt := Pt) rfl)))
          (hNat3 0 (by decide) _)))) ?_
  refine sokPre_e2e_caseSum (sokPre_e2e_var_eq (Pt := Pt) rfl)
    (sokPre_e2e_pair (hNat3 2 (by decide) _)
      (sokPre_e2e_pair (sokPre_finValE MP H hcap8ℓ hcapFit hSid (sokPre_e2e_fst (sokPre_e2e_var_eq (Pt := Pt) rfl)))
        (sokPre_e2e_pair (sokPre_finValE MP H hcap8ℓ hcapFit hSrecv (sokPre_e2e_fst (sokPre_e2e_snd (sokPre_e2e_var_eq (Pt := Pt) rfl))))
          (sokPre_finValE MP H hcap8ℓ hcapFit hSopk (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_var_eq (Pt := Pt) rfl)))))))
    (sokPre_e2e_pair (hNat3 3 (by decide) _)
      (sokPre_e2e_pair (sokPre_finValE MP H hcap8ℓ hcapFit hSid (sokPre_e2e_fst (sokPre_e2e_var_eq (Pt := Pt) rfl)))
        (sokPre_e2e_pair (sokPre_finValE MP H hcap8ℓ hcapFit hSrecv (sokPre_e2e_fst (sokPre_e2e_snd (sokPre_e2e_var_eq (Pt := Pt) rfl))))
          (sokPre_finValE MP H hcap8ℓ hcapFit hSno (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_var_eq (Pt := Pt) rfl)))))))

theorem sokPre_sidEqE {S : Setup} {ℓ qep w n capS : ℕ}
    {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (MP : ModelPrimArgs ℓ Pt)
    (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt)
    (hcap8ℓ : 18 * ℓ + 2 ^ 26 ≤ capS) (hcapFit : Fits w capS)
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {aE bE : E2EExprS ℓ MP Γ
      (CryptoVerification.E2E.Costed.sidT S)}
    (ha : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) aE))
      (wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17) (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.sidT S))))
    (hb : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) bE))
      (wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17) (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.sidT S)))) :
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (liftE2EExpr (Pt := Pt)
        (sidEqE (pqxdhHk ℓ MP) aE bE))) () :=
  sokPre_nat4EqE (sokPre_sidKeyE MP H hcap8ℓ hcapFit ha) (sokPre_sidKeyE MP H hcap8ℓ hcapFit hb)

theorem sokPre_reprSidEqE {S : Setup} {ℓ qep w n capS : ℕ}
    {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (MP : ModelPrimArgs ℓ Pt)
    (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt)
    (hcap8ℓ : 18 * ℓ + 2 ^ 26 ≤ capS) (hcapFit : Fits w capS)
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {aE bE : E2EExprS ℓ MP Γ
      (CryptoVerification.E2E.Costed.sidT S)}
    (ha : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) aE))
      (wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17) (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.sidT S))))
    (hb : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) bE))
      (wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17) (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.sidT S)))) :
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (liftE2EExpr (Pt := Pt) (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eSidEqE aE bE))) () := by
  unfold Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eSidEqE
  dsimp only [eLet, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Ext.wk, Ext.refl]
  exact sokPre_e2e_letE (sokPre_e2e_pair ha hb)
    (sokPre_sidEqE MP H hcap8ℓ hcapFit
      (sokPre_e2e_fst (sokPre_e2e_var_eq (Pt := Pt) rfl))
      (sokPre_e2e_snd (sokPre_e2e_var_eq (Pt := Pt) rfl)))

theorem sokPre_auxSidEqE {S : Setup} {ℓ qep w n capS : ℕ}
    {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (MP : ModelPrimArgs ℓ Pt)
    (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt)
    (hcap8ℓ : 18 * ℓ + 2 ^ 26 ≤ capS) (hcapFit : Fits w capS)
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {aE bE : E2EExprS ℓ MP Γ
      (CryptoVerification.E2E.Costed.sidT S)}
    (ha : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) aE))
      (wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17) (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.sidT S))))
    (hb : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) bE))
      (wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17) (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.sidT S)))) :
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (liftE2EExpr (Pt := Pt) (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.e2eSidEqE aE bE))) () := by
  have hnIO18 := H.hnIO_18
  unfold Computational.Proofs.E2E.Dsl.StartAndExtSmAux.e2eSidEqE
  dsimp only [eLet, eCaseSum, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Ext.wk, Ext.refl, Ext.step, ext_refl_wk, ext_step_wk]
  refine sokPre_e2e_letE (sokPre_e2e_pair ha hb) ?_
  refine sokPre_e2e_caseSum (sokPre_e2e_fst (sokPre_e2e_var_eq (Pt := Pt) rfl))
    (sokPre_e2e_caseSum (sokPre_e2e_snd (sokPre_e2e_var_eq (Pt := Pt) rfl))
      (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial)
      (H.sokPre_e2e MP hcap8ℓ hcapFit trivial trivial)) ?_
  refine sokPre_e2e_caseSum (sokPre_e2e_snd (sokPre_e2e_var_eq (Pt := Pt) rfl))
    (H.sokPre_e2e MP hcap8ℓ hcapFit trivial trivial) ?_
  refine sokPre_e2e_caseSum (sokPre_e2e_var_eq (Pt := Pt) rfl)
    (sokPre_e2e_caseSum (sokPre_e2e_var_eq (Pt := Pt) rfl)
      (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial)
      (H.sokPre_e2e MP hcap8ℓ hcapFit trivial trivial)) ?_
  refine sokPre_e2e_caseSum (sokPre_e2e_var_eq (Pt := Pt) rfl)
    (H.sokPre_e2e MP hcap8ℓ hcapFit trivial trivial) ?_
  refine sokPre_e2e_caseSum (sokPre_e2e_var_eq (Pt := Pt) rfl)
    (sokPre_e2e_caseSum (sokPre_e2e_var_eq (Pt := Pt) rfl)
      (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial)
      (H.sokPre_e2e MP hcap8ℓ hcapFit trivial trivial))
    (sokPre_e2e_caseSum (sokPre_e2e_var_eq (Pt := Pt) rfl)
      (H.sokPre_e2e MP hcap8ℓ hcapFit trivial trivial)
      (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial))

private theorem sokPre_dhNonZeroE_v0 {S : Setup} {ℓ qep w n capS : ℕ}
    {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (MP : ModelPrimArgs ℓ Pt)
    (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt)
    (hcap8ℓ : 18 * ℓ + 2 ^ 26 ≤ capS) (hcapFit : Fits w capS)
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) (CryptoVerification.E2E.Costed.PB 32 :: Γ))}
    (h0 : ε.get .zero = wireTightBaseShp ℓ (2 ^ 17) (.pbytes 32)) :
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (liftE2EExpr (Pt := Pt)
        (dhNonZeroE (pqxdhHk ℓ MP) (.var .zero)))) () := by
  have hnIO18 := H.hnIO_18
  exact H.sokPre_e2e MP hcap8ℓ hcapFit
    (by unfold dhNonZeroE
          zero32E
        e2e_dsimp_walk; rw [h0]; e2e_lin_tail) trivial

private theorem sokPre_dhOptNonZeroE_v0 {S : Setup} {ℓ qep w n capS : ℕ}
    {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (MP : ModelPrimArgs ℓ Pt)
    (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt)
    (hcap8ℓ : 18 * ℓ + 2 ^ 26 ≤ capS) (hcapFit : Fits w capS)
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) (.opt (CryptoVerification.E2E.Costed.PB 32) :: Γ))}
    (h0 : ε.get .zero = wireTightBaseShp ℓ (2 ^ 17) (.pbytes 32)) :
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (liftE2EExpr (Pt := Pt)
        (dhOptNonZeroE (pqxdhHk ℓ MP) (.var .zero)))) () := by
  unfold dhOptNonZeroE
  dsimp only [eCaseOpt, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Ext.wk, Ext.refl]
  exact sokPre_e2e_caseOpt (sokPre_e2e_var_eq (Pt := Pt) h0)
    (H.sokPre_e2e MP hcap8ℓ hcapFit trivial trivial)
    (sokPre_dhNonZeroE_v0 MP H hcap8ℓ hcapFit rfl)

theorem sokPre_rInitPrinE {ℓ nIO w capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {ikE sE : E2EExprS ℓ MP Γ
      (CryptoVerification.E2E.Costed.PB 32)}
    (hik : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) ikE))
      (wireTightBaseShp ℓ (2 ^ 17) (.pbytes 32)))
    (hs : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) sE))
      (wireTightBaseShp ℓ (2 ^ 17) (.pbytes 32))) :
    SOKPre w ℓ capS MP hw0 ε
      (.ret (liftE2EExpr (Pt := Pt) (rInitPrinE ikE sE)))
      (kiRespShp ℓ nIO Pt) :=
  sokPre_e2e_inr (sokPre_e2e_inl (sokPre_e2e_pair hik hs))

theorem sokPre_rPkE {ℓ nIO w capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {pkE : E2EExprS ℓ MP Γ
      (CryptoVerification.E2E.Costed.PB 32)}
    (hpk : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) pkE))
      (wireTightBaseShp ℓ (2 ^ 17) (.pbytes 32))) :
    SOKPre w ℓ capS MP hw0 ε
      (.ret (liftE2EExpr (Pt := Pt) (rPkE pkE)))
      (kiRespShp ℓ nIO Pt) :=
  sokPre_e2e_inr (sokPre_e2e_inr (sokPre_e2e_inl hpk))

theorem sokPre_rCorrE {ℓ nIO w capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {ikE sE : E2EExprS ℓ MP Γ
      (CryptoVerification.E2E.Costed.PB 32)}
    (hik : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) ikE))
      (wireTightBaseShp ℓ (9 * nIO + 2 ^ 17) (.pbytes 32)))
    (hs : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) sE))
      (wireTightBaseShp ℓ (9 * nIO + 2 ^ 17) (.pbytes 32))) :
    SOKPre w ℓ capS MP hw0 ε
      (.ret (liftE2EExpr (Pt := Pt) (rCorrE ikE sE)))
      (kiRespShp ℓ nIO Pt) :=
  sokPre_e2e_inr (sokPre_e2e_inr (sokPre_e2e_inr (sokPre_e2e_inl (sokPre_e2e_pair hik hs))))

theorem sokPre_rBundleE {ℓ nIO w capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {bE : E2EExprS ℓ MP Γ
      CryptoVerification.E2E.Costed.bundleT}
    (hb : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) bE))
      (wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17) (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.bundleT))) :
    SOKPre w ℓ capS MP hw0 ε
      (.ret (liftE2EExpr (Pt := Pt) (rBundleE bE)))
      (kiRespShp ℓ nIO Pt) :=
  sokPre_e2e_inr (sokPre_e2e_inr (sokPre_e2e_inr (sokPre_e2e_inr (sokPre_e2e_inl hb))))

theorem sokPre_rHdrE {ℓ nIO w capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {hE : E2EExprS ℓ MP Γ
      CryptoVerification.E2E.Costed.hdrT}
    (hh : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) hE))
      (wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17) (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.hdrT))) :
    SOKPre w ℓ capS MP hw0 ε
      (.ret (liftE2EExpr (Pt := Pt) (rHdrE hE)))
      (kiRespShp ℓ nIO Pt) :=
  sokPre_e2e_inr (sokPre_e2e_inr (sokPre_e2e_inr (sokPre_e2e_inr (sokPre_e2e_inr (sokPre_e2e_inl hh)))))

theorem sokPre_rInitUnfreshE {ℓ nIO w capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {dkE : E2EExprS ℓ MP Γ
      CryptoVerification.E2E.Costed.drKeyT}
    {hE : E2EExprS ℓ MP Γ
      CryptoVerification.E2E.Costed.hdrT}
    (hdk : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) dkE))
      (wireTightShp ℓ (2 ^ 32) 0 (9 * nIO + 2 ^ 17) (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.drKeyT)))
    (hh : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) hE))
      (wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17) (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.hdrT))) :
    SOKPre w ℓ capS MP hw0 ε
      (.ret (liftE2EExpr (Pt := Pt) (rInitUnfreshE dkE hE)))
      (kiRespShp ℓ nIO Pt) :=
  sokPre_e2e_inr (sokPre_e2e_inr (sokPre_e2e_inr (sokPre_e2e_inr (sokPre_e2e_inr (sokPre_e2e_inr
    (sokPre_e2e_inl (sokPre_e2e_pair hdk hh)))))))

theorem sokPre_rAcceptFreshE {S : Setup} {ℓ qep w n capS : ℕ}
    {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (MP : ModelPrimArgs ℓ Pt)
    (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt)
    (hcap8ℓ : 18 * ℓ + 2 ^ 26 ≤ capS) (hcapFit : Fits w capS)
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)} :
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (liftE2EExpr (Pt := Pt) rAcceptFreshE))
      (kiRespShp ℓ (sessionIOBound ℓ qep n) Pt) :=
  sokPre_e2e_inr (sokPre_e2e_inr (sokPre_e2e_inr (sokPre_e2e_inr (sokPre_e2e_inr (sokPre_e2e_inr
    (sokPre_e2e_inr (sokPre_e2e_inl (H.sokPre_e2e MP hcap8ℓ hcapFit trivial trivial))))))))

theorem sokPre_rDrKeyE {ℓ nIO w capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {dkE : E2EExprS ℓ MP Γ
      CryptoVerification.E2E.Costed.drKeyT}
    (hdk : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) dkE))
      (wireTightShp ℓ (2 ^ 32) 0 (9 * nIO + 2 ^ 17) (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.drKeyT))) :
    SOKPre w ℓ capS MP hw0 ε
      (.ret (liftE2EExpr (Pt := Pt) (rDrKeyE dkE)))
      (kiRespShp ℓ nIO Pt) :=
  sokPre_e2e_inr (sokPre_e2e_inr (sokPre_e2e_inr (sokPre_e2e_inr (sokPre_e2e_inr (sokPre_e2e_inr
    (sokPre_e2e_inr (sokPre_e2e_inr (sokPre_e2e_inl hdk))))))))

theorem sokPre_rSpkSkE {ℓ nIO w capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {skE : E2EExprS ℓ MP Γ
      (CryptoVerification.E2E.Costed.PB 32)}
    (hsk : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) skE))
      (wireTightBaseShp ℓ (9 * nIO + 2 ^ 17) (.pbytes 32))) :
    SOKPre w ℓ capS MP hw0 ε
      (.ret (liftE2EExpr (Pt := Pt) (rSpkSkE skE)))
      (kiRespShp ℓ nIO Pt) :=
  sokPre_e2e_inr (sokPre_e2e_inr (sokPre_e2e_inr (sokPre_e2e_inr (sokPre_e2e_inr (sokPre_e2e_inr
    (sokPre_e2e_inr (sokPre_e2e_inr (sokPre_e2e_inr (sokPre_e2e_inr hsk)))))))))

theorem sokPre_e2e_bool {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)} (b : Bool) :
    SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt)
      (.bool b : E2EExprS ℓ MP Γ .bool))) () :=
  sokPre_of_qFree_ret rfl fun _ _ _ => ⟨trivial, trivial⟩

theorem sokPre_natEqE {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {a b : E2EExprS ℓ MP Γ .nat}
    {Sa Sb : ℕ}
    (ha : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) a)) Sa)
    (hb : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) b)) Sb) :
    SOKPre w ℓ capS MP hw0 ε
      (.ret (liftE2EExpr (Pt := Pt) (natEqE a b))) () :=
  sokPre_e2e_eqN ha hb

@[expose] def stPreRespShp (S : Setup) (ℓ nIO u uOut : ℕ) (Pt : Type) :
    Shp (liftTy (Pt := Pt)
      (e2eKeyIndStateTy ℓ S)) :=
  ((),
   ((4 * u,
      (2 ^ 32,
       prinEntryStepShp ℓ nIO Pt)),
    ((4 * u,
       ((2 ^ 32, 2 ^ 32),
        wireTightShp ℓ (2 ^ 32) 0 (9 * nIO + 2 ^ 17)
          (liftTy (ℓ := ℓ) (Pt := Pt) e2eSpkBundleEntryTy))),
     ((4 * uOut,
        ((2 ^ 32, (2 ^ 32, 2 ^ 32)),
         wireTightShp ℓ (2 ^ 32) 0 (9 * nIO + 2 ^ 17)
           (liftTy (ℓ := ℓ) (Pt := Pt) e2eOpkEntryTy))),
      ((4 * u, initEntryStepShp S ℓ nIO Pt),
       ((4 * u, respEntryStepShp S ℓ nIO Pt),
        ((4 * uOut, (2 ^ 32, (2 ^ 32, 2 ^ 32))),
         ((4 * uOut, (2 ^ 32, (2 ^ 32, 2 ^ 32))),
          (wireTightShp ℓ (2 ^ 32) (4 * uOut) (9 * nIO + 2 ^ 17)
             (liftTy (Pt := Pt) (.list (.prod .nat (.prod CryptoVerification.E2E.Costed.PU32
               (.prod CryptoVerification.E2E.Costed.PU32
                 (CryptoVerification.E2E.Costed.PB 32)))))),
           (wireTightShp ℓ (2 ^ 32) (4 * u) (9 * nIO + 2 ^ 17)
              (liftTy (Pt := Pt) (.list (.prod (CryptoVerification.E2E.Costed.PB 192)
                CryptoVerification.E2E.Costed.drKeyT))),
            (4 * u,
             (wireTightBaseShp ℓ (9 * nIO + 2 ^ 17) (.pbytes 32),
              wireTightBaseShp ℓ (9 * nIO + 2 ^ 17) (.pbytes 32)))))))))))))

private theorem stPreRespShp_le_stStepShp (S : Setup) (ℓ nIO : ℕ) (Pt : Type)
    {u uOut : ℕ} (hu : u ≤ uOut) :
    Shp.Le (liftTy (Pt := Pt) (e2eKeyIndStateTy ℓ S))
      (stPreRespShp S ℓ nIO u uOut Pt) (stStepShp S ℓ nIO uOut Pt) := by
  have h4 : 4 * u ≤ 4 * uOut := Nat.mul_le_mul_left 4 hu
  exact ⟨trivial, ⟨⟨h4, le_refl _ _⟩, ⟨⟨h4, le_refl _ _⟩, ⟨le_refl _ _, ⟨⟨h4, le_refl _ _⟩,
    ⟨⟨h4, le_refl _ _⟩, ⟨le_refl _ _, ⟨le_refl _ _, ⟨le_refl _ _,
    ⟨wireTightShp_mono le_rfl h4 le_rfl _, ⟨h4, le_refl _ _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem sokPre_e2e_letE_v0 {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (e2eSig ℓ))} {a b : Ty (e2eSig ℓ)}
    {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {x : E2EExprS ℓ MP Γ a}
    {body : E2EExprS ℓ MP (a :: Γ) b}
    {Sa : Shp (liftTy (Pt := Pt) a)} {U : Shp (liftTy (Pt := Pt) b)}
    (hx : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) x)) Sa)
    (hbody : SOKPre w ℓ capS MP hw0 (Γ := liftCtx (Pt := Pt) (a :: Γ)) (.cons Sa ε)
        (.ret (liftE2EExpr (Pt := Pt) (.var (.zero : Var (a :: Γ) a)))) Sa →
      SOKPre w ℓ capS MP hw0 (Γ := liftCtx (Pt := Pt) (a :: Γ)) (.cons Sa ε)
        (.ret (liftE2EExpr (Pt := Pt) body)) U) :
    SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) (.letE x body))) U :=
  sokPre_e2e_letE hx (hbody (sokPre_e2e_var_eq (Pt := Pt) rfl))

local macro "sok_pair_tac" : tactic => `(tactic| (
  repeat' first
    | apply sokPre_e2e_pair
    | exact sokPre_e2e_bool true
    | exact sokPre_e2e_bool false
    | exact sokPre_projExpr rfl (le_refl _ _)))

theorem sokPre_peSetCorrE {w ℓ capS nIO : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {e : E2EExprS ℓ MP Γ
      e2ePrincipalEntryTy}
    (he : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) e)) (prinEntryStepShp ℓ nIO Pt)) :
    SOKPre w ℓ capS MP hw0 ε
      (.ret (liftE2EExpr (Pt := Pt) (peSetCorrE e)))
      (prinEntryStepShp ℓ nIO Pt) := by
  unfold peSetCorrE
  dsimp only [eLet, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Ext.wk, Ext.refl, ext_refl_wk,
    peSec0, peIkPk, peSecSign, peSignPk]
  exact sokPre_e2e_letE he (by sok_pair_tac)

theorem sokPre_beSetRevE {w ℓ capS nIO : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {e : E2EExprS ℓ MP Γ
      e2eSpkBundleEntryTy}
    (he : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) e))
      (wireTightShp ℓ (2 ^ 32) 0 (9 * nIO + 2 ^ 17)
        (liftTy (ℓ := ℓ) (Pt := Pt) e2eSpkBundleEntryTy))) :
    SOKPre w ℓ capS MP hw0 ε
      (.ret (liftE2EExpr (Pt := Pt) (beSetRevE e)))
      (wireTightShp ℓ (2 ^ 32) 0 (9 * nIO + 2 ^ 17)
        (liftTy (ℓ := ℓ) (Pt := Pt) e2eSpkBundleEntryTy)) := by
  unfold beSetRevE
  dsimp only [eLet, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Ext.wk, Ext.refl, ext_refl_wk,
    beSpkSk, beSpkPk, beSpkSig, bePqSk, bePqPk, bePqSig]
  exact sokPre_e2e_letE he (by sok_pair_tac)

theorem sokPre_oeSetConsE {w ℓ capS nIO : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {e : E2EExprS ℓ MP Γ
      e2eOpkEntryTy}
    (he : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) e))
      (wireTightShp ℓ (2 ^ 32) 0 (9 * nIO + 2 ^ 17)
        (liftTy (ℓ := ℓ) (Pt := Pt) e2eOpkEntryTy))) :
    SOKPre w ℓ capS MP hw0 ε
      (.ret (liftE2EExpr (Pt := Pt) (oeSetConsE e)))
      (wireTightShp ℓ (2 ^ 32) 0 (9 * nIO + 2 ^ 17)
        (liftTy (ℓ := ℓ) (Pt := Pt) e2eOpkEntryTy)) := by
  unfold oeSetConsE
  dsimp only [eLet, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Ext.wk, Ext.refl, ext_refl_wk, oeSk, oePk]
  exact sokPre_e2e_letE he (by sok_pair_tac)

theorem sokPre_ieSetRandE {S : Setup} {w ℓ capS nIO : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {e : E2EExprS ℓ MP Γ
      (e2eInitiatorEntryTy ℓ S)}
    {rk : E2EExprS ℓ MP Γ
      CryptoVerification.E2E.Costed.drKeyT}
    (he : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) e)) (initEntryStepShp S ℓ nIO Pt))
    (hrk : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) rk))
      (wireTightShp ℓ (2 ^ 32) 0 (9 * nIO + 2 ^ 17)
        (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.drKeyT))) :
    SOKPre w ℓ capS MP hw0 ε
      (.ret (liftE2EExpr (Pt := Pt) (ieSetRandE e rk)))
      (initEntryStepShp S ℓ nIO Pt) := by
  unfold ieSetRandE
  dsimp only [eLet, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Ext.wk, Ext.refl, ext_refl_wk,
    ieSid, ieHonPeer, iePeerIk, iePeerSpk, iePeerOpk, iePeerPq, ieSpkHon, ieOpkHon, iePqHon, ieEkSk,
    ieFresh, ieReal, ieHdr, ieTested, ieRev]
  exact sokPre_e2e_letE (sokPre_e2e_pair he hrk) (by sok_pair_tac)

theorem sokPre_ieSetTestedE {S : Setup} {w ℓ capS nIO : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {e : E2EExprS ℓ MP Γ
      (e2eInitiatorEntryTy ℓ S)}
    (he : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) e)) (initEntryStepShp S ℓ nIO Pt)) :
    SOKPre w ℓ capS MP hw0 ε
      (.ret (liftE2EExpr (Pt := Pt) (ieSetTestedE e)))
      (initEntryStepShp S ℓ nIO Pt) := by
  unfold ieSetTestedE
  dsimp only [eLet, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Ext.wk, Ext.refl, ext_refl_wk,
    ieSid, ieHonPeer, iePeerIk, iePeerSpk, iePeerOpk, iePeerPq, ieSpkHon, ieOpkHon, iePqHon, ieEkSk,
    ieFresh, ieReal, ieRand, ieHdr, ieRev]
  exact sokPre_e2e_letE he (by sok_pair_tac)

theorem sokPre_ieSetRevE {S : Setup} {w ℓ capS nIO : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {e : E2EExprS ℓ MP Γ
      (e2eInitiatorEntryTy ℓ S)}
    (he : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) e)) (initEntryStepShp S ℓ nIO Pt)) :
    SOKPre w ℓ capS MP hw0 ε
      (.ret (liftE2EExpr (Pt := Pt) (ieSetRevE e)))
      (initEntryStepShp S ℓ nIO Pt) := by
  unfold ieSetRevE
  dsimp only [eLet, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Ext.wk, Ext.refl, ext_refl_wk,
    ieSid, ieHonPeer, iePeerIk, iePeerSpk, iePeerOpk, iePeerPq, ieSpkHon, ieOpkHon, iePqHon, ieEkSk,
    ieFresh, ieReal, ieRand, ieHdr, ieTested]
  exact sokPre_e2e_letE he (by sok_pair_tac)

private theorem sokPre_reSetRandE {S : Setup} {w ℓ capS nIO : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {e : E2EExprS ℓ MP Γ
      (e2eRespEntryTy ℓ S)}
    {rk : E2EExprS ℓ MP Γ
      CryptoVerification.E2E.Costed.drKeyT}
    (he : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) e)) (respEntryStepShp S ℓ nIO Pt))
    (hrk : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) rk))
      (wireTightShp ℓ (2 ^ 32) 0 (9 * nIO + 2 ^ 17)
        (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.drKeyT))) :
    SOKPre w ℓ capS MP hw0 ε
      (.ret (liftE2EExpr (Pt := Pt) (reSetRandE e rk)))
      (respEntryStepShp S ℓ nIO Pt) := by
  unfold reSetRandE
  dsimp only [eLet, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Ext.wk, Ext.refl, ext_refl_wk,
    reSid, reIk, reSpk, reOpk, rePq, reHdr, reSendHon, reReal, reTested, reRev]
  exact sokPre_e2e_letE (sokPre_e2e_pair he hrk) (by sok_pair_tac)

theorem sokPre_reSetTestedE {S : Setup} {w ℓ capS nIO : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {e : E2EExprS ℓ MP Γ
      (e2eRespEntryTy ℓ S)}
    (he : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) e)) (respEntryStepShp S ℓ nIO Pt)) :
    SOKPre w ℓ capS MP hw0 ε
      (.ret (liftE2EExpr (Pt := Pt) (reSetTestedE e)))
      (respEntryStepShp S ℓ nIO Pt) := by
  unfold reSetTestedE
  dsimp only [eLet, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Ext.wk, Ext.refl, ext_refl_wk,
    reSid, reIk, reSpk, reOpk, rePq, reHdr, reSendHon, reReal, reRand, reRev]
  exact sokPre_e2e_letE he (by sok_pair_tac)

theorem sokPre_reSetRevE {S : Setup} {w ℓ capS nIO : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {e : E2EExprS ℓ MP Γ
      (e2eRespEntryTy ℓ S)}
    (he : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) e)) (respEntryStepShp S ℓ nIO Pt)) :
    SOKPre w ℓ capS MP hw0 ε
      (.ret (liftE2EExpr (Pt := Pt) (reSetRevE e)))
      (respEntryStepShp S ℓ nIO Pt) := by
  unfold reSetRevE
  dsimp only [eLet, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Ext.wk, Ext.refl, ext_refl_wk,
    reSid, reIk, reSpk, reOpk, rePq, reHdr, reSendHon, reReal, reRand, reTested]
  exact sokPre_e2e_letE he (by sok_pair_tac)

theorem sokPre_setPrinE {S : Setup} {w ℓ capS nIO u uOut : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {st : E2EExprS ℓ MP Γ
      (e2eKeyIndStateTy ℓ S)}
    {ps : E2EExprS ℓ MP Γ
      (.list (.prod .nat e2ePrincipalEntryTy))}
    (huOut : u ≤ uOut)
    (hst : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) st)) (stStepShp S ℓ nIO u Pt))
    (hps : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) ps))
      (4 * uOut, (2 ^ 32, prinEntryStepShp ℓ nIO Pt))) :
    SOKPre w ℓ capS MP hw0 ε
      (.ret (liftE2EExpr (Pt := Pt) (setPrinE st ps)))
      (stStepShp S ℓ nIO uOut Pt) := by
  unfold setPrinE
  dsimp only [eLet, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Ext.wk, Ext.refl, ext_refl_wk, stSecb]
  exact sokPre_e2e_letE (sokPre_e2e_pair (sokPre_mono (stStepShp_mono S ℓ nIO Pt huOut) hst) hps) (by sok_pair_tac)

theorem sokPre_setSpkE {S : Setup} {w ℓ capS nIO u uOut : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {st : E2EExprS ℓ MP Γ
      (e2eKeyIndStateTy ℓ S)}
    {bs : E2EExprS ℓ MP Γ
      (.list (.prod (.prod .nat .nat) e2eSpkBundleEntryTy))}
    (huOut : u ≤ uOut)
    (hst : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) st)) (stStepShp S ℓ nIO u Pt))
    (hbs : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) bs))
      (4 * uOut, ((2 ^ 32, 2 ^ 32), wireTightShp ℓ (2 ^ 32) 0 (9 * nIO + 2 ^ 17)
        (liftTy (ℓ := ℓ) (Pt := Pt) e2eSpkBundleEntryTy)))) :
    SOKPre w ℓ capS MP hw0 ε
      (.ret (liftE2EExpr (Pt := Pt) (setSpkE st bs)))
      (stStepShp S ℓ nIO uOut Pt) := by
  unfold setSpkE
  dsimp only [eLet, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Ext.wk, Ext.refl, ext_refl_wk, stSecb, stPrin]
  exact sokPre_e2e_letE (sokPre_e2e_pair (sokPre_mono (stStepShp_mono S ℓ nIO Pt huOut) hst) hbs) (by sok_pair_tac)

theorem sokPre_setOpkE {S : Setup} {w ℓ capS nIO u uOut : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {st : E2EExprS ℓ MP Γ
      (e2eKeyIndStateTy ℓ S)}
    {os : E2EExprS ℓ MP Γ
      (.list (.prod (.prod .nat (.prod .nat .nat)) e2eOpkEntryTy))}
    (huOut : u ≤ uOut)
    (hst : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) st)) (stStepShp S ℓ nIO u Pt))
    (hos : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) os))
      (4 * uOut, ((2 ^ 32, (2 ^ 32, 2 ^ 32)), wireTightShp ℓ (2 ^ 32) 0 (9 * nIO + 2 ^ 17)
        (liftTy (ℓ := ℓ) (Pt := Pt) e2eOpkEntryTy)))) :
    SOKPre w ℓ capS MP hw0 ε
      (.ret (liftE2EExpr (Pt := Pt) (setOpkE st os)))
      (stStepShp S ℓ nIO uOut Pt) := by
  unfold setOpkE
  dsimp only [eLet, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Ext.wk, Ext.refl, ext_refl_wk, stSecb, stPrin, stSpk]
  exact sokPre_e2e_letE (sokPre_e2e_pair (sokPre_mono (stStepShp_mono S ℓ nIO Pt huOut) hst) hos) (by sok_pair_tac)

theorem sokPre_setSessE {S : Setup} {w ℓ capS nIO u uOut : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {st : E2EExprS ℓ MP Γ
      (e2eKeyIndStateTy ℓ S)}
    {ss : E2EExprS ℓ MP Γ
      (.list (e2eInitiatorEntryTy ℓ S))}
    (huOut : u ≤ uOut)
    (hst : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) st)) (stStepShp S ℓ nIO u Pt))
    (hss : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) ss))
      (4 * uOut, initEntryStepShp S ℓ nIO Pt)) :
    SOKPre w ℓ capS MP hw0 ε
      (.ret (liftE2EExpr (Pt := Pt) (setSessE st ss)))
      (stStepShp S ℓ nIO uOut Pt) := by
  unfold setSessE
  dsimp only [eLet, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Ext.wk, Ext.refl, ext_refl_wk, stSecb, stPrin, stSpk, stOpk]
  exact sokPre_e2e_letE (sokPre_e2e_pair (sokPre_mono (stStepShp_mono S ℓ nIO Pt huOut) hst) hss) (by sok_pair_tac)

theorem sokPre_setRespE {S : Setup} {w ℓ capS nIO u uOut : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {st : E2EExprS ℓ MP Γ
      (e2eKeyIndStateTy ℓ S)}
    {rs : E2EExprS ℓ MP Γ
      (.list (e2eRespEntryTy ℓ S))}
    (huOut : u ≤ uOut)
    (hst : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) st)) (stStepShp S ℓ nIO u Pt))
    (hrs : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) rs))
      (4 * uOut, respEntryStepShp S ℓ nIO Pt)) :
    SOKPre w ℓ capS MP hw0 ε
      (.ret (liftE2EExpr (Pt := Pt) (setRespE st rs)))
      (stStepShp S ℓ nIO uOut Pt) := by
  unfold setRespE
  dsimp only [eLet, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Ext.wk, Ext.refl, ext_refl_wk,
    stSecb, stPrin, stSpk, stOpk, stSess]
  exact sokPre_e2e_letE (sokPre_e2e_pair (sokPre_mono (stStepShp_mono S ℓ nIO Pt huOut) hst) hrs) (by sok_pair_tac)

theorem sokPre_setAdvE {S : Setup} {w ℓ capS nIO u uOut : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {st : E2EExprS ℓ MP Γ
      (e2eKeyIndStateTy ℓ S)}
    {ak : E2EExprS ℓ MP Γ
      (.list (.prod (CryptoVerification.E2E.Costed.PB 32) (CryptoVerification.E2E.Costed.PB 32)))}
    (huOut : u ≤ uOut)
    (hst : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) st)) (stStepShp S ℓ nIO u Pt))
    (hak : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) ak))
      (4 * uOut, (wireTightBaseShp ℓ (9 * nIO + 2 ^ 17) (.pbytes 32),
        wireTightBaseShp ℓ (9 * nIO + 2 ^ 17) (.pbytes 32)))) :
    SOKPre w ℓ capS MP hw0 ε
      (.ret (liftE2EExpr (Pt := Pt) (setAdvE st ak)))
      (stStepShp S ℓ nIO uOut Pt) := by
  unfold setAdvE
  dsimp only [eLet, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Ext.wk, Ext.refl, ext_refl_wk,
    stSecb, stPrin, stSpk, stOpk, stSess, stResp, stUsedOpk, stUsedNoOpk, stSeen, stRo]
  exact sokPre_e2e_letE (sokPre_e2e_pair (sokPre_mono (stStepShp_mono S ℓ nIO Pt huOut) hst) hak) (by sok_pair_tac)

private theorem stStepShp_le_stPreRespShp (S : Setup) (ℓ nIO : ℕ) (Pt : Type)
    {u uOut : ℕ} (hu : u ≤ uOut) :
    Shp.Le _ (stStepShp S ℓ nIO u Pt) (stPreRespShp S ℓ nIO u uOut Pt) := by
  have h4 : 4 * u ≤ 4 * uOut := Nat.mul_le_mul_left 4 hu
  dsimp only [stStepShp, stPreRespShp]
  refine ⟨trivial, ?_⟩
  refine ⟨le_refl _ _, ⟨le_refl _ _, ⟨⟨h4, le_refl _ _⟩, ?_⟩⟩⟩
  refine ⟨le_refl _ _, ⟨le_refl _ _, ?_⟩⟩
  refine ⟨⟨h4, ⟨le_rfl, ⟨le_rfl, le_rfl⟩⟩⟩, ⟨⟨h4, ⟨le_rfl, ⟨le_rfl, le_rfl⟩⟩⟩, ?_⟩⟩
  exact ⟨wireTightShp_mono le_rfl h4 le_rfl _, ⟨le_refl _ _, le_refl _ _⟩⟩

theorem sokPre_setAcceptOpkE {S : Setup} {w ℓ capS nIO u uOut : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {st : E2EExprS ℓ MP Γ
      (e2eKeyIndStateTy ℓ S)}
    {os : E2EExprS ℓ MP Γ
      (.list (.prod (.prod .nat (.prod .nat .nat)) e2eOpkEntryTy))}
    {used : E2EExprS ℓ MP Γ
      (.list (.prod .nat (.prod .nat .nat)))}
    {seen : E2EExprS ℓ MP Γ
      (.list (.prod .nat (.prod CryptoVerification.E2E.Costed.PU32
        (.prod CryptoVerification.E2E.Costed.PU32 (CryptoVerification.E2E.Costed.PB 32)))))}
    (huOut : u ≤ uOut)
    (hst : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) st)) (stStepShp S ℓ nIO u Pt))
    (hos : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) os))
      (4 * uOut, ((2 ^ 32, (2 ^ 32, 2 ^ 32)), wireTightShp ℓ (2 ^ 32) 0 (9 * nIO + 2 ^ 17)
        (liftTy (ℓ := ℓ) (Pt := Pt) e2eOpkEntryTy))))
    (hused : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) used))
      (4 * uOut, (2 ^ 32, (2 ^ 32, 2 ^ 32))))
    (hseen : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) seen))
      (wireTightShp ℓ (2 ^ 32) (4 * uOut) (9 * nIO + 2 ^ 17)
        (liftTy (Pt := Pt) (.list (.prod .nat (.prod CryptoVerification.E2E.Costed.PU32
          (.prod CryptoVerification.E2E.Costed.PU32 (CryptoVerification.E2E.Costed.PB 32)))))))) :
    SOKPre w ℓ capS MP hw0 ε
      (.ret (liftE2EExpr (Pt := Pt) (setAcceptOpkE st os used seen)))
      (stPreRespShp S ℓ nIO u uOut Pt) := by
  unfold setAcceptOpkE
  dsimp only [eLet, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Ext.wk, Ext.refl, ext_refl_wk,
    stSecb, stPrin, stSpk, stSess, stResp, stUsedNoOpk, stRo, stAdv]
  refine sokPre_e2e_letE_v0
    (sokPre_e2e_pair (sokPre_mono (stStepShp_le_stPreRespShp S ℓ nIO Pt huOut) hst)
      (sokPre_e2e_pair hos (sokPre_e2e_pair hused hseen))) fun h0 => ?_
  have hx := sokPre_e2e_fst h0
  exact sokPre_e2e_pair (sokPre_e2e_fst hx)
    (sokPre_e2e_pair (sokPre_e2e_fst (sokPre_e2e_snd hx))
      (sokPre_e2e_pair (sokPre_e2e_fst (sokPre_e2e_snd (sokPre_e2e_snd hx)))
        (sokPre_e2e_pair (sokPre_e2e_fst (sokPre_e2e_snd h0))
          (sokPre_e2e_pair (sokPre_e2e_fst (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd hx)))))
            (sokPre_e2e_pair (sokPre_e2e_fst (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd hx))))))
              (sokPre_e2e_pair (sokPre_e2e_fst (sokPre_e2e_snd (sokPre_e2e_snd h0)))
                (sokPre_e2e_pair (sokPre_e2e_fst (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd hx))))))))
                  (sokPre_e2e_pair (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd h0)))
                    (sokPre_e2e_pair (sokPre_e2e_fst (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd hx))))))))))
                      (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd hx)))))))))))))))))))

theorem sokPre_setAcceptNoOpkE {S : Setup} {w ℓ capS nIO u uOut : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {st : E2EExprS ℓ MP Γ
      (e2eKeyIndStateTy ℓ S)}
    {used : E2EExprS ℓ MP Γ
      (.list (.prod .nat (.prod .nat .nat)))}
    {seen : E2EExprS ℓ MP Γ
      (.list (.prod .nat (.prod CryptoVerification.E2E.Costed.PU32
        (.prod CryptoVerification.E2E.Costed.PU32 (CryptoVerification.E2E.Costed.PB 32)))))}
    (huOut : u ≤ uOut)
    (hst : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) st)) (stStepShp S ℓ nIO u Pt))
    (hused : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) used))
      (4 * uOut, (2 ^ 32, (2 ^ 32, 2 ^ 32))))
    (hseen : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) seen))
      (wireTightShp ℓ (2 ^ 32) (4 * uOut) (9 * nIO + 2 ^ 17)
        (liftTy (Pt := Pt) (.list (.prod .nat (.prod CryptoVerification.E2E.Costed.PU32
          (.prod CryptoVerification.E2E.Costed.PU32 (CryptoVerification.E2E.Costed.PB 32)))))))) :
    SOKPre w ℓ capS MP hw0 ε
      (.ret (liftE2EExpr (Pt := Pt) (setAcceptNoOpkE st used seen)))
      (stPreRespShp S ℓ nIO u uOut Pt) := by
  unfold setAcceptNoOpkE
  dsimp only [eLet, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Ext.wk, Ext.refl, ext_refl_wk,
    stSecb, stPrin, stSpk, stOpk, stSess, stResp, stUsedOpk, stRo, stAdv]
  refine sokPre_e2e_letE_v0
    (sokPre_e2e_pair (sokPre_mono (stStepShp_le_stPreRespShp S ℓ nIO Pt huOut) hst)
      (sokPre_e2e_pair hused hseen)) fun h0 => ?_
  have hx := sokPre_e2e_fst h0
  exact sokPre_e2e_pair (sokPre_e2e_fst hx)
    (sokPre_e2e_pair (sokPre_e2e_fst (sokPre_e2e_snd hx))
      (sokPre_e2e_pair (sokPre_e2e_fst (sokPre_e2e_snd (sokPre_e2e_snd hx)))
        (sokPre_e2e_pair (sokPre_e2e_fst (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd hx))))
          (sokPre_e2e_pair (sokPre_e2e_fst (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd hx)))))
            (sokPre_e2e_pair (sokPre_e2e_fst (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd hx))))))
              (sokPre_e2e_pair (sokPre_e2e_fst (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd hx)))))))
                (sokPre_e2e_pair (sokPre_e2e_fst (sokPre_e2e_snd h0))
                  (sokPre_e2e_pair (sokPre_e2e_snd (sokPre_e2e_snd h0))
                    (sokPre_e2e_pair (sokPre_e2e_fst (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd hx))))))))))
                      (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd hx)))))))))))))))))))

private theorem pbytesLit32_lin_shp {S : Setup} {ℓ qep w n : ℕ}
    {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt) :
    e2ePureOpLinOk ℓ H.linCap H.ioLinCap Pt (.pbytesLit 32 SignalPqxdh.F_X25519) () ∧
      e2ePureOpShp ℓ Pt (.pbytesLit 32 SignalPqxdh.F_X25519) () = (1, 289) := by
  have hnIO18 := H.hnIO_18
  have hFX : SignalPqxdh.F_X25519.length = 32 := rfl
  dsimp only [e2ePureOpLinOk, e2ePureOpShp, e2ePureOpShpOf, e2ePureIoLin, natInputsLe, capsLinear,
    fitBLin, Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftPureOp,
    CryptoVerification.E2E.Costed.E2EPureOp.dom, CryptoVerification.E2E.Costed.E2EPureOp.cod,
    CryptoVerification.E2E.Costed.PB, _root_.ReductionDsl.AtomicPureOp.dom,
    _root_.ReductionDsl.AtomicPureOp.cod, _root_.ReductionDsl.AtomicPureOp.cost,
    _root_.ReductionDsl.PB, _root_.ReductionDsl.Ty.ioCoef, _root_.ReductionDsl.atomicIoCoef, liftTy,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftSort, PrefixHeadroom.linCap,
    PrefixHeadroom.ioLinCap]
  rw [e2ePureHooksG_eq_fast]
  dsimp only [fastE2EPureHooksG, fastOuterPureHooks, fastOuterOpShp, isOuterPureExtra,
    Computational.Proofs.WordRAM.Session.SessLiftSOK.isSessPureOverride,
    Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureShp, tightenShp]
  simp only [hFX, AutoCompHaltedPrefixSOKBase.pnat32_val]
  exact ⟨⟨trivial, by omega, by omega⟩, rfl⟩

private theorem pbytesCat_lin_shp {S : Setup} {ℓ qep w n : ℕ}
    {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt)
    (m k : ℕ+) (hm : (m : ℕ) ≤ 200) (hk : (k : ℕ) ≤ 200)
    (hmk : 32 ≤ ((m + k : ℕ+) : ℕ)) {a1 b1 a2 b2 : ℕ}
    (ha1 : a1 ≤ 20000) (hb1 : b1 ≤ 2 ^ 20) (ha2 : a2 ≤ 20000) (hb2 : b2 ≤ 2 ^ 20) :
    ∃ wOut : ℕ, wOut ≤ 20000 ∧
      e2ePureOpLinOk ℓ H.linCap H.ioLinCap Pt (.pbytesCat m k) ((a1, b1), (a2, b2)) ∧
      e2ePureOpShp ℓ Pt (.pbytesCat m k) ((a1, b1), (a2, b2)) = (wOut, b1 + b2 - 1) := by
  have hnIO18 := H.hnIO_18
  refine ⟨(e2ePureOpShp ℓ Pt (.pbytesCat m k) ((a1, b1), (a2, b2))).1, ?_, ?_, ?_⟩
  · dsimp only [e2ePureOpShp, e2ePureOpShpOf]
    rw [e2ePureHooksG_eq_fast]
    dsimp only [fastE2EPureHooksG, fastOuterPureHooks, fastOuterOpShp, isOuterPureExtra,
      Computational.Proofs.WordRAM.Session.SessLiftSOK.isSessPureOverride,
      Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureShp,
      Computational.Proofs.WordRAM.Session.SessLiftSOK.setBaseE, _root_.ReductionDsl.atomicPureOps,
      _root_.ReductionDsl.AtomicPureOp.cod, _root_.ReductionDsl.PB, tightenShp]
    refine (Nat.min_le_right _ _).trans ?_
    have hdiv1 : (b1 + b2 - 1) / 9 ≤ 2 ^ 21 / 9 := Nat.div_le_div_right (by omega)
    have hdiv2 : ((b1 + b2 - 1) / 9) / (m + k).val ≤ (2 ^ 21 / 9) / 32 :=
      (Nat.div_le_div_right hdiv1).trans (Nat.div_le_div_left hmk (by decide))
    omega
  · dsimp only [e2ePureOpLinOk, e2ePureOpShp, e2ePureOpShpOf, e2ePureIoLin,
      natInputsLe, capsLinear, fitBLin,
      Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftPureOp,
      CryptoVerification.E2E.Costed.E2EPureOp.dom, CryptoVerification.E2E.Costed.E2EPureOp.cod,
      CryptoVerification.E2E.Costed.PB,
      _root_.ReductionDsl.atomicPureOps,
      _root_.ReductionDsl.AtomicPureOp.dom, _root_.ReductionDsl.AtomicPureOp.cod,
      _root_.ReductionDsl.PB, _root_.ReductionDsl.Ty.ioCoef, _root_.ReductionDsl.atomicIoCoef,
      liftTy, Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftSort,
      PrefixHeadroom.linCap, PrefixHeadroom.ioLinCap]
    rw [e2ePureHooksG_eq_fast]
    dsimp only [fastE2EPureHooksG, fastOuterPureHooks, fastOuterOpShp, isOuterPureExtra,
      Computational.Proofs.WordRAM.Session.SessLiftSOK.isSessPureOverride,
      Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureShp,
      Computational.Proofs.WordRAM.Session.SessLiftSOK.setBaseE, _root_.ReductionDsl.atomicPureOps,
      _root_.ReductionDsl.AtomicPureOp.cod, _root_.ReductionDsl.PB, tightenShp]
    rw [cost_pbytesCat]
    simp only [AutoCompHaltedPrefixSOKBase.pnat_add_val]
    have hio1 : (m : ℕ) + (k : ℕ) + ((m : ℕ) + (k : ℕ)) ≤ 800 := by omega
    have hB : max a1 a2 + ((m : ℕ) + (k : ℕ)) + 1 ≤ 21000 := by omega
    have hmul : ((m : ℕ) + (k : ℕ) + ((m : ℕ) + (k : ℕ))) *
        (max a1 a2 + ((m : ℕ) + (k : ℕ)) + 1) ≤ 800 * 21000 :=
      Nat.mul_le_mul hio1 hB
    have hcost : ((m : ℕ) + 31) / 32 + 2 + (((k : ℕ) + 31) / 32 + 2) + 1 +
        (((m : ℕ) + (k : ℕ) + 31) / 32 + 2) ≤ 40 := by omega
    have hmulC : (((m : ℕ) + 31) / 32 + 2 + (((k : ℕ) + 31) / 32 + 2) + 1 +
        (((m : ℕ) + (k : ℕ) + 31) / 32 + 2)) *
        (max a1 a2 + ((m : ℕ) + (k : ℕ)) + 1) ≤ 40 * 21000 :=
      Nat.mul_le_mul hcost hB
    exact ⟨⟨trivial, trivial⟩, by omega, by omega⟩
  · dsimp only [e2ePureOpShp, e2ePureOpShpOf]
    rw [e2ePureHooksG_eq_fast]
    dsimp only [fastE2EPureHooksG, fastOuterPureHooks, fastOuterOpShp, isOuterPureExtra,
      Computational.Proofs.WordRAM.Session.SessLiftSOK.isSessPureOverride,
      Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureShp,
      Computational.Proofs.WordRAM.Session.SessLiftSOK.setBaseE, _root_.ReductionDsl.atomicPureOps,
      _root_.ReductionDsl.AtomicPureOp.cod, _root_.ReductionDsl.PB, tightenShp]

private theorem pbytesWiden_lin {S : Setup} {ℓ qep w n : ℕ}
    {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt)
    (m k : ℕ+) (hm : (m : ℕ) ≤ 200) (hk : (k : ℕ) ≤ 200) {a1 b1 : ℕ}
    (ha1 : a1 ≤ 20000) (hb1 : b1 ≤ 2 ^ 20) :
    e2ePureOpLinOk ℓ H.linCap H.ioLinCap Pt (.pbytesWiden m k) (a1, b1) := by
  have hnIO18 := H.hnIO_18
  dsimp only [e2ePureOpLinOk, e2ePureOpShp, e2ePureOpShpOf, e2ePureIoLin, natInputsLe, capsLinear,
    fitBLin, Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftPureOp,
    CryptoVerification.E2E.Costed.E2EPureOp.dom, CryptoVerification.E2E.Costed.E2EPureOp.cod,
    CryptoVerification.E2E.Costed.PB, _root_.ReductionDsl.atomicPureOps,
    _root_.ReductionDsl.AtomicPureOp.dom, _root_.ReductionDsl.AtomicPureOp.cod,
    _root_.ReductionDsl.PB, _root_.ReductionDsl.Ty.ioCoef, _root_.ReductionDsl.atomicIoCoef, liftTy,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftSort, PrefixHeadroom.linCap,
    PrefixHeadroom.ioLinCap]
  rw [e2ePureHooksG_eq_fast]
  dsimp only [fastE2EPureHooksG, fastOuterPureHooks, fastOuterOpShp, isOuterPureExtra,
    Computational.Proofs.WordRAM.Session.SessLiftSOK.isSessPureOverride,
    Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureShp,
    Computational.Proofs.WordRAM.Session.SessLiftSOK.setBaseE, _root_.ReductionDsl.atomicPureOps,
    _root_.ReductionDsl.AtomicPureOp.cod, _root_.ReductionDsl.PB, tightenShp]
  rw [cost_pbytesWiden]
  simp only [AutoCompHaltedPrefixSOKBase.pnat_add_val]
  have hio1 : (m : ℕ) + ((m : ℕ) + (k : ℕ)) ≤ 600 := by omega
  have hB : a1 + 1 + 1 ≤ 21000 := by omega
  have hmul : ((m : ℕ) + ((m : ℕ) + (k : ℕ))) * (a1 + 1 + 1) ≤ 600 * 21000 :=
    Nat.mul_le_mul hio1 hB
  have hBw : a1 + ((m : ℕ) + (k : ℕ)) + 1 ≤ 21000 := by omega
  have hcostW : ((m : ℕ) + 31) / 32 + 2 + (((m : ℕ) + (k : ℕ) + 31) / 32 + 2) ≤ 40 := by omega
  have hmulC : (((m : ℕ) + 31) / 32 + 2 + (((m : ℕ) + (k : ℕ) + 31) / 32 + 2)) *
      (a1 + ((m : ℕ) + (k : ℕ)) + 1) ≤ 40 * 21000 :=
    Nat.mul_le_mul hcostW hBw
  refine ⟨trivial, ?_, ?_⟩
  · exact (hb1.trans (by omega : 2 ^ 20 ≤ sessionIOBound ℓ qep n)).trans
      ((Nat.le_mul_of_pos_left _ (by decide : 0 < 1000)).trans (Nat.le_add_right _ _))
  · exact hmulC.trans ((by decide : 40 * 21000 ≤ 2 ^ 48).trans (Nat.le_add_left _ _))

theorem aExprLin_buildSecretsE {S : Setup} {ℓ qep w n : ℕ}
    {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (MP : ModelPrimArgs ℓ Pt)
    (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt)
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {dh1 dh2 dh3 : E2EExprS ℓ MP Γ
      (CryptoVerification.E2E.Costed.PB 32)}
    {dh4? : E2EExprS ℓ MP Γ
      (.opt (CryptoVerification.E2E.Costed.PB 32))}
    {ss : E2EExprS ℓ MP Γ
      (CryptoVerification.E2E.Costed.PB 32)}
    (hl1 : aExprLin w ℓ H.linCap H.ioLinCap MP ε dh1)
    (hl2 : aExprLin w ℓ H.linCap H.ioLinCap MP ε dh2)
    (hl3 : aExprLin w ℓ H.linCap H.ioLinCap MP ε dh3)
    (hl4 : aExprLin w ℓ H.linCap H.ioLinCap MP ε dh4?)
    (hl5 : aExprLin w ℓ H.linCap H.ioLinCap MP ε ss)
    (hs1 : aExprShp ℓ MP ε dh1 = wireTightBaseShp ℓ (2 ^ 17) (.pbytes 32))
    (hs2 : aExprShp ℓ MP ε dh2 = wireTightBaseShp ℓ (2 ^ 17) (.pbytes 32))
    (hs3 : aExprShp ℓ MP ε dh3 = wireTightBaseShp ℓ (2 ^ 17) (.pbytes 32))
    (hs4 : aExprShp ℓ MP ε dh4? = wireTightBaseShp ℓ (2 ^ 17) (.pbytes 32))
    (hs5 : aExprShp ℓ MP ε ss = wireTightBaseShp ℓ (2 ^ 17) (.pbytes 32)) :
    aExprLin w ℓ H.linCap H.ioLinCap MP ε
      (buildSecretsE (pqxdhHk ℓ MP) dh1 dh2 dh3 dh4? ss) := by
  have hwt : wireTightBaseShp ℓ (2 ^ 17) (.pbytes 32) = (456, 131072) := by
    dsimp only [wireTightBaseShp, pnat_subtype_val, AutoCompHaltedPrefixSOKBase.pnat32_val]
    rfl
  rw [hwt] at hs1 hs2 hs3 hs4 hs5
  have hL0 := pbytesLit32_lin_shp H
  obtain ⟨w1, hw1, hC1, hS1⟩ := pbytesCat_lin_shp H 32 32 (by decide) (by decide) (by decide)
    (a1 := 1) (b1 := 289) (a2 := 456) (b2 := 131072) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨w2, hw2, hC2, hS2⟩ := pbytesCat_lin_shp H (32 + 32) 32 (by decide) (by decide) (by decide)
    (a1 := w1) (b1 := 289 + 131072 - 1) (a2 := 456) (b2 := 131072) hw1 (by decide) (by decide) (by decide)
  obtain ⟨w3, hw3, hC3, hS3⟩ := pbytesCat_lin_shp H (32 + 32 + 32) 32 (by decide) (by decide) (by decide)
    (a1 := w2) (b1 := (289 + 131072 - 1) + 131072 - 1) (a2 := 456) (b2 := 131072) hw2 (by decide) (by decide) (by decide)
  obtain ⟨w4, hw4, hC4, hS4⟩ := pbytesCat_lin_shp H (32 + 32 + 32 + 32) 32 (by decide) (by decide) (by decide)
    (a1 := w3) (b1 := ((289 + 131072 - 1) + 131072 - 1) + 131072 - 1) (a2 := 456) (b2 := 131072) hw3 (by decide) (by decide) (by decide)
  have hW5 := pbytesWiden_lin H (32 + 32 + 32 + 32 + 32) 32 (by decide) (by decide)
    (a1 := w4) (b1 := (((289 + 131072 - 1) + 131072 - 1) + 131072 - 1) + 131072 - 1) hw4 (by decide)
  obtain ⟨_, _, hC5, _⟩ := pbytesCat_lin_shp H (32 + 32 + 32 + 32 + 32) 32 (by decide) (by decide) (by decide)
    (a1 := w4) (b1 := (((289 + 131072 - 1) + 131072 - 1) + 131072 - 1) + 131072 - 1) (a2 := 456) (b2 := 131072) hw4 (by decide) (by decide) (by decide)
  unfold buildSecretsE
  dsimp only [aExprLin, aExprShp, eLet, eCaseOpt, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v,
    Ext.wk, Ext.refl, Ext.step, ext_refl_wk, ext_step_wk, pqxdhHk, mkStepAPqxdhHooks,
    E2EPqxdhHooks.pureOp, e2ePureOp, liftVar_zero, liftVar_succ, aenv_get_zero, aenv_get_succ]
  rw [hs1, hs2, hs3, hs4, hs5, hL0.2, hS1, hS2, hS3]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial, hL0.1⟩, hl1⟩, hC1⟩, hl2⟩, hC2⟩, hl3⟩, hC3⟩, ⟨hl4, hl5⟩⟩,
    trivial, ⟨⟨⟨trivial, trivial⟩, hC4⟩, ?_⟩, ⟨⟨⟨⟨trivial, trivial⟩, hC4⟩, trivial⟩, ?_⟩⟩
  · rw [hS4]; exact hW5
  · rw [hS4]; exact hC5

private theorem pbytesCons_lin_shp {S : Setup} {ℓ qep w n : ℕ}
    {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt)
    (tag : UInt8) (k : ℕ+) (hk32 : 32 ≤ (k : ℕ)) (hk : (k : ℕ) ≤ 1600) {a1 b1 : ℕ}
    (ha1 : a1 ≤ sessionIOBound ℓ qep n / 288 + 2) (hb1 : b1 ≤ sessionIOBound ℓ qep n) :
    (e2ePureOpShp ℓ Pt (.pbytesCons tag k) (a1, b1)).1 ≤ sessionIOBound ℓ qep n / 288 + 2 ∧
      (e2ePureOpShp ℓ Pt (.pbytesCons tag k) (a1, b1)).2 = b1 + 9 ∧
      e2ePureOpLinOk ℓ H.linCap H.ioLinCap Pt (.pbytesCons tag k) (a1, b1) := by
  have hnIO18 := H.hnIO_18
  dsimp only [e2ePureOpLinOk, e2ePureOpShp, e2ePureOpShpOf, e2ePureIoLin, natInputsLe, capsLinear,
    fitBLin, Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftPureOp,
    CryptoVerification.E2E.Costed.E2EPureOp.dom, CryptoVerification.E2E.Costed.E2EPureOp.cod,
    CryptoVerification.E2E.Costed.PB, _root_.ReductionDsl.atomicPureOps,
    _root_.ReductionDsl.AtomicPureOp.dom, _root_.ReductionDsl.AtomicPureOp.cod,
    _root_.ReductionDsl.AtomicPureOp.cost, _root_.ReductionDsl.PB, _root_.ReductionDsl.Ty.ioCoef,
    _root_.ReductionDsl.atomicIoCoef, liftTy,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftSort, PrefixHeadroom.linCap,
    PrefixHeadroom.ioLinCap]
  rw [e2ePureHooksG_eq_fast]
  dsimp only [fastE2EPureHooksG, fastOuterPureHooks, fastOuterOpShp, isOuterPureExtra,
    Computational.Proofs.WordRAM.Session.SessLiftSOK.isSessPureOverride,
    Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureShp,
    Computational.Proofs.WordRAM.Session.SessLiftSOK.setBaseE, _root_.ReductionDsl.atomicPureOps,
    _root_.ReductionDsl.AtomicPureOp.cod, _root_.ReductionDsl.PB, tightenShp]
  simp only [AutoCompHaltedPrefixSOKBase.pnat_add_val, AutoCompHaltedPrefixSOKBase.pnat1_val]
  have hCost : ((k : ℕ) + 31) / 32 + 2 + (((k : ℕ) + 1 + 31) / 32 + 2) ≤ 120 := by omega
  have hmul : (((k : ℕ) + 31) / 32 + 2 + (((k : ℕ) + 1 + 31) / 32 + 2)) *
      (a1 + ((k : ℕ) + 1) + 1) ≤
      120 * (sessionIOBound ℓ qep n / 288 + 1604) :=
    Nat.mul_le_mul hCost (by omega)
  refine ⟨?_, trivial, trivial, ?_, ?_⟩
  · refine (Nat.min_le_right _ _).trans ?_
    rw [Nat.div_div_eq_div_mul]
    have h1 : (b1 + 9) / (9 * ((k : ℕ) + 1)) ≤ (sessionIOBound ℓ qep n + 9) / (9 * 32) :=
      (Nat.div_le_div_right (by omega)).trans (Nat.div_le_div_left (by omega) (by decide))
    omega
  · exact (by omega : b1 + 9 ≤ 1000 * sessionIOBound ℓ qep n).trans (Nat.le_add_right _ _)
  · exact hmul.trans (by rw [Nat.mul_add]; exact Nat.add_le_add (by omega) (by decide))

private theorem pbytesWiden_big_lin {S : Setup} {ℓ qep w n : ℕ}
    {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt)
    (m k : ℕ+) (hm : (m : ℕ) ≤ 100) (hk : (k : ℕ) ≤ 1600) {a1 b1 : ℕ}
    (ha1 : a1 ≤ sessionIOBound ℓ qep n / 288 + 2) (hb1 : b1 ≤ sessionIOBound ℓ qep n + 100) :
    e2ePureOpLinOk ℓ H.linCap H.ioLinCap Pt (.pbytesWiden m k) (a1, b1) := by
  have hnIO18 := H.hnIO_18
  dsimp only [e2ePureOpLinOk, e2ePureOpShp, e2ePureOpShpOf, e2ePureIoLin, natInputsLe, capsLinear,
    fitBLin, Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftPureOp,
    CryptoVerification.E2E.Costed.E2EPureOp.dom, CryptoVerification.E2E.Costed.E2EPureOp.cod,
    CryptoVerification.E2E.Costed.PB, _root_.ReductionDsl.atomicPureOps,
    _root_.ReductionDsl.AtomicPureOp.dom, _root_.ReductionDsl.AtomicPureOp.cod,
    _root_.ReductionDsl.PB, _root_.ReductionDsl.Ty.ioCoef, _root_.ReductionDsl.atomicIoCoef, liftTy,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftSort, PrefixHeadroom.linCap,
    PrefixHeadroom.ioLinCap]
  rw [e2ePureHooksG_eq_fast]
  dsimp only [fastE2EPureHooksG, fastOuterPureHooks, fastOuterOpShp, isOuterPureExtra,
    Computational.Proofs.WordRAM.Session.SessLiftSOK.isSessPureOverride,
    Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureShp,
    Computational.Proofs.WordRAM.Session.SessLiftSOK.setBaseE, _root_.ReductionDsl.atomicPureOps,
    _root_.ReductionDsl.AtomicPureOp.cod, _root_.ReductionDsl.PB, tightenShp]
  rw [cost_pbytesWiden]
  simp only [AutoCompHaltedPrefixSOKBase.pnat_add_val]
  have hcostW : ((m : ℕ) + 31) / 32 + 2 + (((m : ℕ) + (k : ℕ) + 31) / 32 + 2) ≤ 70 := by omega
  have hmulC : (((m : ℕ) + 31) / 32 + 2 + (((m : ℕ) + (k : ℕ) + 31) / 32 + 2)) *
      (a1 + ((m : ℕ) + (k : ℕ)) + 1) ≤ 70 * (sessionIOBound ℓ qep n / 288 + 1703) :=
    Nat.mul_le_mul hcostW (by omega)
  refine ⟨trivial, ?_, ?_⟩
  · exact (by omega : b1 ≤ 1000 * sessionIOBound ℓ qep n).trans (Nat.le_add_right _ _)
  · exact hmulC.trans (by rw [Nat.mul_add]; exact Nat.add_le_add (by omega) (by decide))

theorem aExprLin_encECWideE {S : Setup} {ℓ qep w n : ℕ}
    {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (MP : ModelPrimArgs ℓ Pt)
    (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt)
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {pk : E2EExprS ℓ MP Γ
      (CryptoVerification.E2E.Costed.PB 32)}
    (hl : aExprLin w ℓ H.linCap H.ioLinCap MP ε pk)
    (hs : aExprShp ℓ MP ε pk = wireTightBaseShp ℓ (sessionIOBound ℓ qep n) (.pbytes 32)) :
    aExprLin w ℓ H.linCap H.ioLinCap MP ε
      (encECWideE (pqxdhHk ℓ MP) pk) := by
  have hwt : wireTightBaseShp ℓ (sessionIOBound ℓ qep n) (.pbytes 32) =
      (sessionIOBound ℓ qep n / 9 / 32 + 1, sessionIOBound ℓ qep n) := by
    dsimp only [wireTightBaseShp, pnat_subtype_val, AutoCompHaltedPrefixSOKBase.pnat32_val]
  rw [hwt] at hs
  have ha1 : sessionIOBound ℓ qep n / 9 / 32 + 1 ≤ sessionIOBound ℓ qep n / 288 + 2 := by
    rw [Nat.div_div_eq_div_mul]; omega
  obtain ⟨hw1, hb1, hCons⟩ := pbytesCons_lin_shp H SignalPqxdh.TAG_EC_DJB 32 (by decide) (by decide) ha1 le_rfl
  have hWid := pbytesWiden_big_lin H 33 1536 (by decide) (by decide) hw1
    (hb1.le.trans (Nat.add_le_add_left (by decide : 9 ≤ 100) _))
  unfold encECWideE
  dsimp only [aExprLin, aExprShp, pqxdhHk, mkStepAPqxdhHooks, E2EPqxdhHooks.pureOp, e2ePureOp]
  rw [hs]
  refine ⟨⟨hl, hCons⟩, ?_⟩
  have hPair :
      e2ePureOpShp ℓ Pt (.pbytesCons SignalPqxdh.TAG_EC_DJB 32)
        (sessionIOBound ℓ qep n / 9 / 32 + 1, sessionIOBound ℓ qep n) =
      ((e2ePureOpShp ℓ Pt (.pbytesCons SignalPqxdh.TAG_EC_DJB 32)
          (sessionIOBound ℓ qep n / 9 / 32 + 1, sessionIOBound ℓ qep n)).1,
       (e2ePureOpShp ℓ Pt (.pbytesCons SignalPqxdh.TAG_EC_DJB 32)
          (sessionIOBound ℓ qep n / 9 / 32 + 1, sessionIOBound ℓ qep n)).2) :=
    (@Prod.mk.eta ℕ ℕ _).symm
  rw [hPair]
  exact hWid

theorem aExprLin_encKEME {S : Setup} {ℓ qep w n : ℕ}
    {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (MP : ModelPrimArgs ℓ Pt)
    (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt)
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {pk : E2EExprS ℓ MP Γ
      (CryptoVerification.E2E.Costed.PB 1568)}
    (hl : aExprLin w ℓ H.linCap H.ioLinCap MP ε pk)
    (hs : aExprShp ℓ MP ε pk = wireTightBaseShp ℓ (sessionIOBound ℓ qep n) (.pbytes 1568)) :
    aExprLin w ℓ H.linCap H.ioLinCap MP ε
      (encKEME (pqxdhHk ℓ MP) pk) := by
  have hwt : wireTightBaseShp ℓ (sessionIOBound ℓ qep n) (.pbytes 1568) =
      (sessionIOBound ℓ qep n / 9 / 1568 + 1, sessionIOBound ℓ qep n) := by
    dsimp only [wireTightBaseShp, pnat_subtype_val, AutoCompHaltedPrefixSOKBase.pnat1568_val]
  rw [hwt] at hs
  have ha1 : sessionIOBound ℓ qep n / 9 / 1568 + 1 ≤ sessionIOBound ℓ qep n / 288 + 2 := by
    rw [Nat.div_div_eq_div_mul]
    have := Nat.div_le_div_left (a := sessionIOBound ℓ qep n) (b := 9 * 1568) (c := 288)
      (by decide) (by decide)
    omega
  obtain ⟨_, _, hCons⟩ := pbytesCons_lin_shp H SignalPqxdh.TAG_KYBER_1024 1568 (by decide) (by decide) ha1 le_rfl
  unfold encKEME
  dsimp only [aExprLin, aExprShp, pqxdhHk, mkStepAPqxdhHooks, E2EPqxdhHooks.pureOp, e2ePureOp]
  rw [hs]
  exact ⟨hl, hCons⟩

private theorem sokPre_e2e_pu32Eq {S : Setup} {ℓ qep w n capS : ℕ}
    {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (MP : ModelPrimArgs ℓ Pt)
    (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt)
    (hcap8ℓ : 18 * ℓ + 2 ^ 26 ≤ capS) (hcapFit : Fits w capS)
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {aE bE : E2EExprS ℓ MP Γ
      CryptoVerification.E2E.Costed.PU32}
    (ha : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) aE)) (1, 32))
    (hb : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) bE)) (1, 32)) :
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (liftE2EExpr (Pt := Pt)
        ((pqxdhHk ℓ MP).pureOp .pu32Eq (.pair aE bE)))) () := by
  have hEq : liftE2EExpr (Pt := Pt) ((pqxdhHk ℓ MP).pureOp .pu32Eq (.pair aE bE)) =
      Expr.op (O := _root_.ReductionDsl.atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (Sum.inl (Sum.inl .pu32Eq)) (.pair (liftE2EExpr (Pt := Pt) aE) (liftE2EExpr (Pt := Pt) bE)) := rfl
  rw [hEq]
  refine AutoCompHaltedPrefixSOKBase.sokPre_op_any MP H.hw64 H.hw192 H.hPt512 hcap8ℓ hcapFit
    (Sum.inl (Sum.inl .pu32Eq)) (sokPre_ret_pair ha hb) ?_ trivial
  dsimp only [e2ePreOpObl, e2ePureHooksG]
  simp only [outerPureHooks_opShp_eq_fast, outerPureHooks_opIo_eq]
  dsimp only [fastOuterOpShp, isOuterPureExtra,
    Computational.Proofs.WordRAM.Session.SessLiftSOK.isSessPureOverride,
    Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureShp,
    Computational.Proofs.WordRAM.Session.SessLiftSOK.sessCap,
    Computational.Proofs.WordRAM.Compile.NatRangeHooks.lenCap, genOpHooks, ofB, tightenShp, fitB,
    _root_.ReductionDsl.atomicE2EOps, _root_.ReductionDsl.atomicAdapterOps,
    _root_.ReductionDsl.Ops.sum, _root_.ReductionDsl.atomicPureOps,
    _root_.ReductionDsl.AtomicPureOp.dom, _root_.ReductionDsl.AtomicPureOp.cod,
    _root_.ReductionDsl.AtomicPureOp.cost, _root_.ReductionDsl.Ty.ioCap, atomicSig,
    _root_.ReductionDsl.AtomicSort.ioCap, _root_.ReductionDsl.PU32, Caps]
  exact ⟨trivial, H.fits_opIo (Nat.le_trans (by decide : _ ≤ 2 ^ 48) (Nat.le_add_left _ _))⟩

private theorem sokPre_e2e_pbytesEq32 {S : Setup} {ℓ qep w n capS : ℕ}
    {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (MP : ModelPrimArgs ℓ Pt)
    (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt)
    (hcap8ℓ : 18 * ℓ + 2 ^ 26 ≤ capS) (hcapFit : Fits w capS)
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {aE bE : E2EExprS ℓ MP Γ
      (CryptoVerification.E2E.Costed.PB 32)}
    (ha : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) aE))
      (wireTightBaseShp ℓ (9 * sessionIOBound ℓ qep n + 2 ^ 17) (.pbytes 32)))
    (hb : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) bE))
      (wireTightBaseShp ℓ (9 * sessionIOBound ℓ qep n + 2 ^ 17) (.pbytes 32))) :
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (liftE2EExpr (Pt := Pt)
        ((pqxdhHk ℓ MP).pureOp (.pbytesEq 32 32) (.pair aE bE)))) () := by
  have hEq : liftE2EExpr (Pt := Pt) ((pqxdhHk ℓ MP).pureOp (.pbytesEq 32 32) (.pair aE bE)) =
      Expr.op (O := _root_.ReductionDsl.atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (Sum.inl (Sum.inl (.pbytesEq 32 32)))
        (.pair (liftE2EExpr (Pt := Pt) aE) (liftE2EExpr (Pt := Pt) bE)) := rfl
  rw [hEq]
  refine AutoCompHaltedPrefixSOKBase.sokPre_op_any MP H.hw64 H.hw192 H.hPt512 hcap8ℓ hcapFit
    (Sum.inl (Sum.inl (.pbytesEq 32 32))) (sokPre_ret_pair ha hb) ?_ trivial
  dsimp only [e2ePreOpObl, e2ePureHooksG]
  simp only [outerPureHooks_opShp_eq_fast, outerPureHooks_opIo_eq]
  dsimp only [fastOuterOpShp, isOuterPureExtra,
    Computational.Proofs.WordRAM.Session.SessLiftSOK.isSessPureOverride,
    Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureShp,
    Computational.Proofs.WordRAM.Session.SessLiftSOK.sessCap,
    Computational.Proofs.WordRAM.Compile.NatRangeHooks.lenCap, genOpHooks, ofB, tightenShp, fitB,
    wireTightBaseShp, _root_.ReductionDsl.atomicE2EOps, _root_.ReductionDsl.atomicAdapterOps,
    _root_.ReductionDsl.Ops.sum, _root_.ReductionDsl.atomicPureOps,
    _root_.ReductionDsl.AtomicPureOp.dom, _root_.ReductionDsl.AtomicPureOp.cod,
    _root_.ReductionDsl.Ty.ioCap, atomicSig, _root_.ReductionDsl.AtomicSort.ioCap,
    _root_.ReductionDsl.PB, Caps]
  simp only [AutoCompHaltedPrefixSOKBase.pnat32_val, max_self]
  set q := (9 * sessionIOBound ℓ qep n + 2 ^ 17) / 9 / 32 + 1
  have hq : q ≤ sessionIOBound ℓ qep n / 32 + 2 ^ 10 + 1 := by
    dsimp only [q]; rw [Nat.div_div_eq_div_mul]; omega
  refine ⟨trivial, H.fits_opIo ?_⟩
  exact (by omega :
    (32 * q + 31) / 32 + 1 + ((32 * q + 31) / 32 + 1) + 1 + 1 ≤
    120 * sessionIOBound ℓ qep n + 2 ^ 20).trans (Nat.add_le_add_left (by decide : 2 ^ 20 ≤ 2 ^ 48) _)

theorem sokPre_checkSeenEFuel {S : Setup} {ℓ qep w n capS : ℕ}
    {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (MP : ModelPrimArgs ℓ Pt)
    (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt)
    (hcap8ℓ : 18 * ℓ + 2 ^ 26 ≤ capS) (hcapFit : Fits w capS)
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {nFuel u : ℕ}
    {usedE : E2EExprS ℓ MP Γ
      (.list (.prod .nat (.prod CryptoVerification.E2E.Costed.PU32
        (.prod CryptoVerification.E2E.Costed.PU32 (CryptoVerification.E2E.Costed.PB 32)))))}
    {kE : E2EExprS ℓ MP Γ .nat}
    {pqIdE spkIdE : E2EExprS ℓ MP Γ
      CryptoVerification.E2E.Costed.PU32}
    {ekAE : E2EExprS ℓ MP Γ
      (CryptoVerification.E2E.Costed.PB 32)}
    (hnFuel : nFuel ≤ b.q_total)
    (hu : u ≤ 2 * (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i) + 2)
    (hused : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) usedE))
      (wireTightShp ℓ (2 ^ 32) (4 * u) (9 * sessionIOBound ℓ qep n + 2 ^ 17)
        (liftTy (Pt := Pt) (.list (.prod .nat (.prod CryptoVerification.E2E.Costed.PU32
          (.prod CryptoVerification.E2E.Costed.PU32 (CryptoVerification.E2E.Costed.PB 32))))))))
    (hk : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) kE)) (2 ^ 32 : ℕ))
    (hpq : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) pqIdE))
      (wireTightBaseShp ℓ (sessionIOBound ℓ qep n) .pu32))
    (hspk : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) spkIdE))
      (wireTightBaseShp ℓ (sessionIOBound ℓ qep n) .pu32))
    (hek : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) ekAE))
      (wireTightBaseShp ℓ (sessionIOBound ℓ qep n) (.pbytes 32))) :
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (liftE2EExpr (Pt := Pt)
        (checkSeenEFuel (S := S) (pqxdhHk ℓ MP) nFuel
          usedE kE pqIdE spkIdE ekAE)))
      ((), wireTightShp ℓ (2 ^ 32) (4 * (u + 1)) (9 * sessionIOBound ℓ qep n + 2 ^ 17)
        (liftTy (Pt := Pt) (.list (.prod .nat (.prod CryptoVerification.E2E.Costed.PU32
          (.prod CryptoVerification.E2E.Costed.PU32 (CryptoVerification.E2E.Costed.PB 32))))))) := by
  have hnIO18 := H.hnIO_18
  have hFuelRecv : min nFuel S.N_recv_tot ≤ b.q_total := (Nat.min_le_left _ _).trans hnFuel
  let seenElShp : Shp (liftTy (ℓ := ℓ) (Pt := Pt) (.prod .nat (.prod CryptoVerification.E2E.Costed.PU32
      (.prod CryptoVerification.E2E.Costed.PU32 (CryptoVerification.E2E.Costed.PB 32))))) :=
    (2 ^ 32, ((1, 32), ((1, 32),
       wireTightBaseShp ℓ (9 * sessionIOBound ℓ qep n + 2 ^ 17) (.pbytes 32))))
  have hekW : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) ekAE))
      (wireTightBaseShp ℓ (9 * sessionIOBound ℓ qep n + 2 ^ 17) (.pbytes 32)) :=
    sokPre_mono (HaltedPrefixReachSOKDShp.wireTightBaseShp_mono (by omega) (.pbytes 32)) hek
  unfold checkSeenEFuel
  dsimp only [eLet, eAny, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Ext.wk, Ext.refl, Ext.step, ext_refl_wk, ext_step_wk]
  refine sokPre_e2e_letE (Sa := ((4 * u, seenElShp), seenElShp))
    (sokPre_e2e_pair hused (sokPre_e2e_pair hk (sokPre_e2e_pair hpq (sokPre_e2e_pair hspk hekW)))) ?_
  refine sokPre_e2e_ite
    (sokPre_e2e_anyB (Sl := (4 * u, seenElShp))
      (H.fits_linear (by omega))
      (sokPre_e2e_fst (sokPre_e2e_var_eq (Pt := Pt) rfl))
      (sokPre_e2e_and
        (sokPre_e2e_eqN (Sa := 2 ^ 32) (Sb := 2 ^ 32)
          (sokPre_e2e_fst (sokPre_e2e_var_eq (Pt := Pt) rfl))
          (sokPre_e2e_fst (sokPre_e2e_snd (sokPre_e2e_var_eq (Pt := Pt) rfl))))
        (sokPre_e2e_and
          (sokPre_e2e_pu32Eq MP H hcap8ℓ hcapFit
            (sokPre_e2e_fst (sokPre_e2e_snd (sokPre_e2e_var_eq (Pt := Pt) rfl)))
            (sokPre_e2e_fst (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_var_eq (Pt := Pt) rfl)))))
          (sokPre_e2e_and
            (sokPre_e2e_pu32Eq MP H hcap8ℓ hcapFit
              (sokPre_e2e_fst (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_var_eq (Pt := Pt) rfl))))
              (sokPre_e2e_fst (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_var_eq (Pt := Pt) rfl))))))
            (sokPre_e2e_pbytesEq32 MP H hcap8ℓ hcapFit
              (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_var_eq (Pt := Pt) rfl))))
              (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_var_eq (Pt := Pt) rfl))))))))))
    (sokPre_e2e_pair (sokPre_e2e_bool false)
      (sokPre_mono (U₁ := (4 * u, seenElShp)) ⟨Nat.mul_le_mul_left 4 (Nat.le_succ u), le_refl _ _⟩
        (sokPre_e2e_fst (sokPre_e2e_var_eq (Pt := Pt) rfl))))
    (sokPre_e2e_pair (sokPre_e2e_bool true)
      (sokPre_e2e_cons (L := 4 * u) (H.fits_linear (by omega)) (by omega)
        (sokPre_e2e_snd (sokPre_e2e_var_eq (Pt := Pt) rfl))
        (sokPre_e2e_fst (sokPre_e2e_var_eq (Pt := Pt) rfl)) (le_refl _ _)))

theorem sokPre_acceptKeysC {S : Setup} {ℓ qep w n capS : ℕ}
    {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (MP : ModelPrimArgs ℓ Pt)
    (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt)
    (hcap8ℓ : 18 * ℓ + 2 ^ 26 ≤ capS) (hcapFit : Fits w capS)
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {ikSkE spkSkE : E2EExprS ℓ MP Γ
      (CryptoVerification.E2E.Costed.PB 32)}
    {opkSkE : E2EExprS ℓ MP Γ
      (.opt (CryptoVerification.E2E.Costed.PB 32))}
    {pqSkE : E2EExprS ℓ MP Γ
      (CryptoVerification.E2E.Costed.PB 3168)}
    {tpE rpE : E2EExprS ℓ MP Γ .bool}
    {hdrE : E2EExprS ℓ MP Γ
      CryptoVerification.E2E.Costed.hdrT}
    (hik : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) ikSkE))
      (wireTightBaseShp ℓ (9 * sessionIOBound ℓ qep n + 2 ^ 17) (.pbytes 32)))
    (hspk : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) spkSkE))
      (wireTightBaseShp ℓ (9 * sessionIOBound ℓ qep n + 2 ^ 17) (.pbytes 32)))
    (hopk : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) opkSkE))
      (show Shp (.opt (PB 32)) from wireTightBaseShp ℓ (9 * sessionIOBound ℓ qep n + 2 ^ 17) (.pbytes 32)))
    (hpq : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) pqSkE))
      (wireTightBaseShp ℓ (9 * sessionIOBound ℓ qep n + 2 ^ 17) (.pbytes 3168)))
    (htp : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) tpE)) ())
    (hrp : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) rpE)) ())
    (hhdr : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) hdrE))
      (wireTightShp ℓ (2 ^ 32) 0 (sessionIOBound ℓ qep n)
        (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.hdrT))) :
    SOKPre w ℓ capS MP H.hw0 ε
      (liftSessionComp (Pt := Pt)
        (acceptKeysC (pqxdhHk ℓ MP)
          ikSkE spkSkE opkSkE pqSkE tpE rpE hdrE))
      (show Shp (.opt (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.drKeyT))
        from wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17) (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.drKeyT)) := by
  have hnIO18 := H.hnIO_18
  have hFX : SignalPqxdh.F_X25519.length = 32 := rfl
  have hNone : ∀ {Γ' : List (Ty (e2eSig ℓ))} (ε' : AEnv (liftCtx (Pt := Pt) Γ')),
      SOKPre w ℓ capS MP H.hw0 ε'
        (.ret (liftE2EExpr (Pt := Pt)
          (.none : E2EExprS ℓ MP Γ'
            (.opt CryptoVerification.E2E.Costed.drKeyT))))
        (show Shp (.opt (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.drKeyT))
          from wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17) (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.drKeyT)) :=
    fun _ => H.sokPre_e2e MP hcap8ℓ hcapFit trivial (shp_zero_le _ _)
  unfold acceptKeysC
  dsimp only [letV, bindV, caseOptV]
  refine sokPre_sess_bind
    (sokPre_e2e_pair hik (sokPre_e2e_pair hspk (sokPre_e2e_pair hopk
      (sokPre_e2e_pair hpq (sokPre_e2e_pair htp (sokPre_e2e_pair hrp hhdr)))))) ?_
  refine sokPre_sess_ite
    (H.sokPre_e2e MP hcap8ℓ hcapFit
      (by
        unfold accTp accRp accHdr hdrIkA hdrEkA
        e2e_lin_tac) trivial)
    (hNone _) ?_
  refine sokPre_sess_bind
    (sokPre_pqxdhCallPrim MP H hcap8ℓ hcapFit .isCanonical (by simp)
      (by unfold accHdr
            hdrEkA; e2e_lin_tac)) ?_
  refine sokPre_sess_ite
    (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial)
    (hNone _) ?_
  refine sokPre_sess_bind
    (sokPre_pqxdhCallPrim MP H hcap8ℓ hcapFit .x25519 (by simp)
      (by unfold accSpkSk
            accHdr
            hdrIkA; e2e_lin_tac)) ?_
  refine sokPre_sess_ite
    (sokPre_e2e_not (sokPre_dhNonZeroE_v0 MP H hcap8ℓ hcapFit rfl))
    (hNone _) ?_
  refine sokPre_sess_bind
    (sokPre_pqxdhCallPrim MP H hcap8ℓ hcapFit .x25519 (by simp)
      (by unfold accIkSk
            accHdr
            hdrEkA; e2e_lin_tac)) ?_
  refine sokPre_sess_ite
    (sokPre_e2e_not (sokPre_dhNonZeroE_v0 MP H hcap8ℓ hcapFit rfl))
    (hNone _) ?_
  refine sokPre_sess_bind
    (sokPre_pqxdhCallPrim MP H hcap8ℓ hcapFit .x25519 (by simp)
      (by unfold accSpkSk
            accHdr
            hdrEkA; e2e_lin_tac)) ?_
  refine sokPre_sess_ite
    (sokPre_e2e_not (sokPre_dhNonZeroE_v0 MP H hcap8ℓ hcapFit rfl))
    (hNone _) ?_
  refine sokPre_sess_bind (Sa := show Shp (.opt (.opt (PB 32))) from wireTightBaseShp ℓ (2 ^ 17) (.pbytes 32))
    (sokPre_sess_caseOpt
      (by e2e_proj_tac)
      (sokPre_sess_caseOpt
        (by e2e_proj_tac)
        (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) (shp_zero_le _ _))
        (H.sokPre_e2e MP hcap8ℓ hcapFit trivial (shp_zero_le _ _)))
      (sokPre_sess_caseOpt
        (by e2e_proj_tac)
        (H.sokPre_e2e MP hcap8ℓ hcapFit trivial (shp_zero_le _ _))
        (sokPre_sess_bind
          (sokPre_pqxdhCallPrim MP H hcap8ℓ hcapFit .x25519 (by simp) (by e2e_lin_tac))
          (sokPre_e2e_some (sokPre_e2e_some (sokPre_e2e_var_eq (Pt := Pt) rfl)))))) ?_
  refine sokPre_sess_caseOpt
    (by e2e_proj_tac)
    (hNone _) ?_
  refine sokPre_sess_ite
    (sokPre_e2e_not (sokPre_dhOptNonZeroE_v0 MP H hcap8ℓ hcapFit rfl))
    (hNone _) ?_
  refine sokPre_sess_ite
    (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial)
    (hNone _) ?_
  refine sokPre_sess_bind
    (sokPre_pqxdhCallPrim MP H hcap8ℓ hcapFit .kemDecaps (by simp) (by e2e_lin_tac)) ?_
  refine sokPre_sess_caseOpt
    (by e2e_proj_tac)
    (hNone _) ?_
  refine sokPre_sess_bind
    (sokPre_pqxdhCallPrim MP H hcap8ℓ hcapFit .hkdfDerive96 (by simp)
      (aExprLin_buildSecretsE MP H trivial trivial trivial trivial trivial rfl rfl rfl rfl rfl)) ?_
  e2e_proj_tac

theorem sokPre_recordRespCFuel {S : Setup} {ℓ qep w n capS : ℕ}
    {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (MP : ModelPrimArgs ℓ Pt)
    (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt)
    (hcap8ℓ : 18 * ℓ + 2 ^ 26 ≤ capS) (hcapFit : Fits w capS)
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {nFuel u uOut : ℕ}
    {stE : E2EExprS ℓ MP Γ
      (e2eKeyIndStateTy ℓ S)}
    {rE : E2EExprS ℓ MP Γ
      (e2eRespEntryTy ℓ S)}
    (hnFuel : nFuel ≤ b.q_total)
    (hu : u ≤ 2 * (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i) + 2)
    (huOut : u + 1 ≤ uOut)
    (hst : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) stE))
      (stPreRespShp S ℓ (sessionIOBound ℓ qep n) u uOut Pt))
    (hr : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) rE))
      (respEntryStepShp S ℓ (sessionIOBound ℓ qep n) Pt)) :
    SOKPre w ℓ capS MP H.hw0 ε
      (liftSessionComp (Pt := Pt)
        (recordRespCFuel (pqxdhHk ℓ MP) nFuel
          stE rE))
      (stStepShp S ℓ (sessionIOBound ℓ qep n) uOut Pt) := by
  have hnIO18 := H.hnIO_18
  have hK : Fits w (min nFuel S.N_send_tot) :=
    H.fits_linear (by have := Nat.min_le_left nFuel S.N_send_tot; omega)
  unfold recordRespCFuel
  dsimp only [letV, bindV, caseOptV, findMV]
  refine sokPre_sess_bind (sokPre_e2e_pair hst hr) ?_
  refine sokPre_sess_bind
    (sokPre_sess_findM (Sl := (4 * u, initEntryStepShp S ℓ (sessionIOBound ℓ qep n) Pt)) hK
      (by dsimp only [stPreRespShp]; e2e_proj_tac)
      (sokPre_partnerC MP H hcap8ℓ hcapFit (by e2e_proj_tac) (by e2e_proj_tac))
      (le_refl _ _)) ?_
  refine sokPre_sess_bind
    (Sa := wireTightShp ℓ (2 ^ 32) 0 (9 * sessionIOBound ℓ qep n + 2 ^ 17)
      (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.drKeyT))
    (sokPre_sess_caseOpt
      (Sa := initEntryStepShp S ℓ (sessionIOBound ℓ qep n) Pt)
      (by e2e_proj_tac)
      (sokPre_mono
        (wireTightShp_mono le_rfl le_rfl (by omega)
          (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.drKeyT))
        (sokPre_sDrKey96C MP H hcap8ℓ hcapFit))
      (by e2e_proj_tac)) ?_
  dsimp only [liftSessionComp, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Ext.wk, Ext.refl,
    Ext.step, ext_refl_wk, ext_step_wk, stResp]
  exact sokPre_setRespE le_rfl
    (sokPre_mono (stPreRespShp_le_stStepShp S ℓ (sessionIOBound ℓ qep n) Pt (by omega))
      (sokPre_e2e_fst (sokPre_e2e_var_eq (Pt := Pt) rfl)))
    (sokPre_e2e_cons (H.fits_linear (by omega)) (by omega)
      (sokPre_reSetRandE
        (sokPre_e2e_snd (sokPre_e2e_var_eq (Pt := Pt) rfl))
        (sokPre_e2e_var_eq (Pt := Pt) rfl))
      (sokPre_e2e_fst (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd
        (sokPre_e2e_fst (sokPre_e2e_var_eq (Pt := Pt) rfl))))))))
      (le_refl _ _))

theorem sokPre_stVar {S : Setup} {ℓ qep w n capS u : ℕ}
    {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (MP : ModelPrimArgs ℓ Pt)
    (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt)
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    (sv : Var Γ (e2eKeyIndStateTy ℓ S))
    (hsv : ε.get (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar sv) =
      stStepShp S ℓ (sessionIOBound ℓ qep n) u Pt) :
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (liftE2EExpr (Pt := Pt) (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v sv)))
      (stStepShp S ℓ (sessionIOBound ℓ qep n) u Pt) :=
  sokPre_e2e_var_eq (Pt := Pt) hsv

set_option maxHeartbeats 800000 in
theorem sokPre_stPrin {S : Setup} {ℓ qep w n capS u : ℕ}
    {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (MP : ModelPrimArgs ℓ Pt)
    (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt)
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    (sv : Var Γ (e2eKeyIndStateTy ℓ S))
    (hsv : ε.get (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar sv) =
      stStepShp S ℓ (sessionIOBound ℓ qep n) u Pt) :
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (liftE2EExpr (Pt := Pt) (.fst (.snd (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v sv)))))
      (4 * u, (2 ^ 32, prinEntryStepShp ℓ (sessionIOBound ℓ qep n) Pt)) :=
  sokPre_e2e_fst (sokPre_e2e_snd (sokPre_stVar MP H sv hsv))

set_option maxHeartbeats 800000 in
theorem sokPre_stSpk {S : Setup} {ℓ qep w n capS u : ℕ}
    {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (MP : ModelPrimArgs ℓ Pt)
    (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt)
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    (sv : Var Γ (e2eKeyIndStateTy ℓ S))
    (hsv : ε.get (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar sv) =
      stStepShp S ℓ (sessionIOBound ℓ qep n) u Pt) :
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (liftE2EExpr (Pt := Pt) (.fst (.snd (.snd (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v sv))))))
      (4 * u, ((2 ^ 32, 2 ^ 32), wireTightShp ℓ (2 ^ 32) 0 (9 * sessionIOBound ℓ qep n + 2 ^ 17)
        (liftTy (ℓ := ℓ) (Pt := Pt) e2eSpkBundleEntryTy))) :=
  sokPre_e2e_fst (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_stVar MP H sv hsv)))

set_option maxHeartbeats 800000 in
theorem sokPre_stOpk {S : Setup} {ℓ qep w n capS u : ℕ}
    {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (MP : ModelPrimArgs ℓ Pt)
    (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt)
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    (sv : Var Γ (e2eKeyIndStateTy ℓ S))
    (hsv : ε.get (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar sv) =
      stStepShp S ℓ (sessionIOBound ℓ qep n) u Pt) :
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (liftE2EExpr (Pt := Pt) (.fst (.snd (.snd (.snd (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v sv)))))))
      (4 * u, ((2 ^ 32, (2 ^ 32, 2 ^ 32)), wireTightShp ℓ (2 ^ 32) 0 (9 * sessionIOBound ℓ qep n + 2 ^ 17)
        (liftTy (ℓ := ℓ) (Pt := Pt) e2eOpkEntryTy))) :=
  sokPre_e2e_fst (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_stVar MP H sv hsv))))

set_option maxHeartbeats 800000 in
theorem sokPre_stSess {S : Setup} {ℓ qep w n capS u : ℕ}
    {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (MP : ModelPrimArgs ℓ Pt)
    (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt)
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    (sv : Var Γ (e2eKeyIndStateTy ℓ S))
    (hsv : ε.get (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar sv) =
      stStepShp S ℓ (sessionIOBound ℓ qep n) u Pt) :
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (liftE2EExpr (Pt := Pt) (.fst (.snd (.snd (.snd (.snd (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v sv))))))))
      (4 * u, initEntryStepShp S ℓ (sessionIOBound ℓ qep n) Pt) :=
  sokPre_e2e_fst (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_stVar MP H sv hsv)))))

set_option maxHeartbeats 800000 in
theorem sokPre_stResp {S : Setup} {ℓ qep w n capS u : ℕ}
    {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (MP : ModelPrimArgs ℓ Pt)
    (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt)
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    (sv : Var Γ (e2eKeyIndStateTy ℓ S))
    (hsv : ε.get (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar sv) =
      stStepShp S ℓ (sessionIOBound ℓ qep n) u Pt) :
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (liftE2EExpr (Pt := Pt) (.fst (.snd (.snd (.snd (.snd (.snd (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v sv)))))))))
      (4 * u, respEntryStepShp S ℓ (sessionIOBound ℓ qep n) Pt) :=
  sokPre_e2e_fst (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_stVar MP H sv hsv))))))

set_option maxHeartbeats 800000 in
theorem sokPre_stUsedOpk {S : Setup} {ℓ qep w n capS u : ℕ}
    {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (MP : ModelPrimArgs ℓ Pt)
    (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt)
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    (sv : Var Γ (e2eKeyIndStateTy ℓ S))
    (hsv : ε.get (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar sv) =
      stStepShp S ℓ (sessionIOBound ℓ qep n) u Pt) :
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (liftE2EExpr (Pt := Pt) (.fst (.snd (.snd (.snd (.snd (.snd (.snd (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v sv))))))))))
      (4 * u, (2 ^ 32, (2 ^ 32, 2 ^ 32))) :=
  sokPre_e2e_fst (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_stVar MP H sv hsv)))))))

set_option maxHeartbeats 800000 in
theorem sokPre_stUsedNoOpk {S : Setup} {ℓ qep w n capS u : ℕ}
    {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (MP : ModelPrimArgs ℓ Pt)
    (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt)
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    (sv : Var Γ (e2eKeyIndStateTy ℓ S))
    (hsv : ε.get (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar sv) =
      stStepShp S ℓ (sessionIOBound ℓ qep n) u Pt) :
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (liftE2EExpr (Pt := Pt) (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v sv)))))))))))
      (4 * u, (2 ^ 32, (2 ^ 32, 2 ^ 32))) :=
  sokPre_e2e_fst (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_stVar MP H sv hsv))))))))

set_option maxHeartbeats 800000 in
theorem sokPre_stAdv {S : Setup} {ℓ qep w n capS u : ℕ}
    {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (MP : ModelPrimArgs ℓ Pt)
    (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt)
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    (sv : Var Γ (e2eKeyIndStateTy ℓ S))
    (hsv : ε.get (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar sv) =
      stStepShp S ℓ (sessionIOBound ℓ qep n) u Pt) :
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (liftE2EExpr (Pt := Pt) (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v sv)))))))))))))
      (4 * u, (wireTightBaseShp ℓ (9 * sessionIOBound ℓ qep n + 2 ^ 17) (.pbytes 32),
        wireTightBaseShp ℓ (9 * sessionIOBound ℓ qep n + 2 ^ 17) (.pbytes 32))) :=
  sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_stVar MP H sv hsv))))))))))

end Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDSubB
