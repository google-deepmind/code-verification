/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LibsignalCli.ConcreteX25519Group  -- proof-setup: allow-public-import X25519Pt, x25519Dh, x25519EncPt, x25519EncT, x25519DecT, and realPEParams appear in exported witness signatures
public import Computational.Proofs.LibsignalCli.HeadlineSession  -- proof-setup: allow-public-import v1SessionRedsHaltedClamped, sessionRAMTimeMax, and sessionWireMin appear in exported signatures
public import Computational.Proofs.WordRAM.Session.DynSessionSlices  -- proof-setup: allow-public-import DynSessionRemainingHoles, dynCanonicalWFits, dynSessionMapsAt, and dslMaps appear in exported signatures
public import Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight  -- proof-setup: allow-public-import dynSessionRAMRedsTight, dynSessionRAMFamilyTight, dynHop2CoinParamsTight, and dynHop2PtPrfParamsTight appear in exported signatures
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.MacroWordAtomic
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Session.ChainLink
import Computational.Proofs.WordRAM.Session.ClassesInst
import Computational.Proofs.WordRAM.Session.DynIdBase
import Computational.Proofs.WordRAM.Session.DynIdsCompile
import Computational.Proofs.WordRAM.Session.DynIdsFsSim
import Computational.Proofs.WordRAM.Session.DynIdsTransducers
import Computational.Proofs.WordRAM.Session.DynSessionBounded
import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs
import Computational.Proofs.WordRAM.Session.Fig8Compile
import Computational.Proofs.WordRAM.Session.Fig8DynFsAuthHoles
import Computational.Proofs.WordRAM.Session.Fig8DynSessionBudgetsCore
import Computational.Proofs.WordRAM.Session.Fig8DynSingleHoles
import Computational.Proofs.WordRAM.Session.Fig8ExtCode
import Computational.Proofs.WordRAM.Session.Fig8LiftCosts
import Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped
import Computational.Proofs.WordRAM.Session.Fig8RedParamsInst
import Computational.Proofs.WordRAM.Session.Fig8SimAssembler
import Computational.Proofs.WordRAM.Session.Fig8SimBridge
import Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkg
import Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkgCka
import Computational.Proofs.WordRAM.Session.Fig8WFitBase
import Computational.Proofs.WordRAM.Session.Fig8WFitProofs
import Computational.Proofs.WordRAM.Session.Fig8WireBij
import Computational.Proofs.WordRAM.Session.FsCongrInst
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Session.LinkSlices
import Computational.Proofs.WordRAM.Session.MapsCongr
import Computational.Proofs.WordRAM.Session.OuterDFCongrW
import Computational.Proofs.WordRAM.Session.SessOpAnsCap
import Computational.Proofs.WordRAM.Session.SpkCompile
import Computational.Proofs.WordRAM.Session.SpkExtCode
import Computational.Proofs.WordRAM.Session.SpkSessQuery

/-!
# Dynamic `Fig8` Congruence & Agreement (`#42–#49`, `Session/DynSessionFig8CongrAgree`)

**Not trusted.** Discharges `DynSessionRemainingHoles.fig8_rest_congr_and_agree` (`#42` `redCKAAuth`,
`#43` `redCKAPriv`, `#44` `redCKAPrivU`, `#45` `redPRNGAuth`, `#46` `redPRNGPriv`, `#47` `redFSAuth`,
`#48` `redFSPriv`, `#49` `redFSPrivCoin`) uniformly across:

* `dynFig8MapsAt P_args w q (qep + 1) idA idB (dynFig8CompiledReds … (dynFig8XS ℓ n q))`
  (`dynFig8CompiledReds_rest_congr_and_agree`),
* `dynSessionRAMReds` (`dynSessionRAMReds_fig8_rest_congr_and_agree`, matching
  `DynSessionRemainingHoles.fig8_rest_congr_and_agree` verbatim and plug-checked via
  `mkDynSessionRemainingHoles_of_fs_spk_outerDF`),
* `dynSessionRAMRedsTight` (`dynSessionRAMRedsTight_fig8_rest_congr_and_agree`), and
* `dynSessionRAMFamilyTight` (`dynSessionRAMFamilyTight_fig8_rest_congr_and_agree`),

together with closed `0`-binder ground `X25519Pt` Regime A (`w = 64, ℓ = 999999, n = 2 ^ 20,
q = 100, qep = 105`) and Regime B (`w = 192, ℓ = 999999, n = 2 ^ 130, q = 2 ^ 30, qep = 2 ^ 30 + 5`,
zero `ramWireMax`) witnesses.

LEAVES: none (infrastructure for `#61` `SessionSecureAbstract` and `#67.hSessFam`; `std3` axioms only).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSM (Fig8Adv)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.SM (admissibleLastLeakGuesses)
open CryptoGames.SM.Construction (healEpoch)
open CryptoVerification.E2E (Bytes evalSpkLeakRed evalSpkSwapPrfHybrid evalSpkSwapPrgHybrid
  ratchetCostBudgetN spkSwapHybridCount v1SessionRedsHaltedClamped
  v1SessionRedsHaltedClamped_bounded)
open CryptoVerification.E2E.RAM (CkaG Fig8G FsG PrngG PtPrfG SessPrimArgs advWire gameOf runAdv
  sessionRAMTimeMax sessionWireMin)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec LawfulBitCodec RAMMacros RAMWidthOK RAMWordWindow)
open ReductionDsl (Comp CostedReduction Env Expr GameCodec Iface Ops atomicFig8Ops atomicSig
  ckaTargetIface extractPtPrfBaseIface fig8SmCodec fsaeadHeaderIface prngTargetIface)
open SessionPrim (sessPrimSpec)

open Computational.Proofs.ReductionDsl.OpQuery (TEmbed liftRed)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.WordRAM.Compile.Phase (InvN)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI reSampR totalQueries_reSampR)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf_spec)
open Computational.Proofs.WordRAM.Session.ChainLink (v1SpkHaltedTier1)
open Computational.Proofs.WordRAM.Session.ClassesInst (qbClasses)
open Computational.Proofs.WordRAM.Session.DslMaps (dslMaps)
open Computational.Proofs.WordRAM.Session.DynIdBase (PureOpLift defaultIdKey dynExtOps dynInTy
  elimDynComp elimDynExpr elimDynRed elimDynRed_eval instDynRed pureOpLiftFig8 ren3)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynFig8RedCKAAuth dynFig8RedCKAAuth_eval
  dynFig8RedCKAPriv dynFig8RedCKAPriv_eval dynFig8RedCKAPrivU dynFig8RedCKAPrivU_eval
  dynFig8RedFSPriv dynFig8RedFSPriv_eval dynFig8RedFSPrivCoin dynFig8RedFSPrivCoin_eval
  dynFig8RedPRNGAuth dynFig8RedPRNGAuth_eval dynFig8RedPRNGPriv dynFig8RedPRNGPriv_eval)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (dynFig8RedFSAuth dynFig8RedFSAuth_eval
  dynFig8RedFSAuthExt dynFig8RedFSAuthExt_inst)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (dynFig8CompiledReds dynFig8Dst
  dynFig8FB dynFig8HB dynFig8SmCodecCode dynFig8XF dynFig8XI dynFig8XS dynSessionRAMReds
  mkDynFig8RedParams)
open Computational.Proofs.WordRAM.Session.DynSessionBounded (dynFig8MapsAt dynSessionMapsAt)
open Computational.Proofs.WordRAM.Session.DynSessionSlices (DynSessAdvSimHolesAt
  DynSessionRemainingHoles compileDynFig8Adv_congrW_at compileDynFig8Adv_runAdv_wOpSamp
  dynCanonicalWFits dynSessAdvSimHolesAt_of_redHolesRB_opCap)
open Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight (dynHop2CoinParamsTight
  dynHop2PtPrfParamsTight dynSessionRAMFamilyTight dynSessionRAMFamilyTight_toMaps_eq_dynSessionMapsAt
  dynSessionRAMRedsTight)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (sharedWF_fs_imp_fsChalAnsA_at)
open Computational.Proofs.WordRAM.Session.Fig8Compile (compileFig8Adv fig8ToSessOps
  fig8ToSessOps_eval liftSessBaseRed liftSessBaseRed_totalQueries ptStbl reSampEC sessBaseIface
  sessReSampFn sessReSampWireBij withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8DynFsAuthHoles (dynRedFSAuth_natCodecHolesRB)
open Computational.Proofs.WordRAM.Session.Fig8DynSessionBudgetsCore (dynFig8RedFSAuth_queryPkg
  fig8DynBudgets_regimeA_maxℓ_params fig8DynBudgets_regimeB_maxℓ_params)
open Computational.Proofs.WordRAM.Session.Fig8DynSingleHoles (dynRedCKAAuth_natCodecHolesRB
  dynRedCKAPrivU_natCodecHolesRB dynRedCKAPriv_natCodecHolesRB dynRedFSPrivCoin_natCodecHolesRB
  dynRedFSPriv_natCodecHolesRB dynRedPRNGAuth_natCodecHolesRB dynRedPRNGPriv_natCodecHolesRB
  dynSinglePair_redCKAAuth dynSinglePair_redCKAPriv dynSinglePair_redCKAPrivU
  dynSinglePair_redFSPriv dynSinglePair_redFSPrivCoin dynSinglePair_redPRNGAuth
  dynSinglePair_redPRNGPriv)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (mkSessRedParams sessBaseExtCodeC
  sessPureExtCode)
open Computational.Proofs.WordRAM.Session.Fig8LiftCosts (fig8QOutBounds_clamped)
open Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped (wOpSamp)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (ckaQC fig8Delta fig8Dst fig8FB fig8HB
  fig8XF fig8XI fsQC prngQC)
open Computational.Proofs.WordRAM.Session.Fig8SimAssembler (fig8Class_hAdv fig8QinOf)
open Computational.Proofs.WordRAM.Session.Fig8SimBridge (fig8StepTD fig8StepTS)
open Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkg (fsCertAns sessAnsPred_opCap_hPrimA)
open Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkgCka (ckaCertAns prngCertAns)
open Computational.Proofs.WordRAM.Session.Fig8WFitBase (fig8QIn sessionClassesAbs_f8_allGameQueries)
open Computational.Proofs.WordRAM.Session.Fig8WFitProofs (v1SessionRedsHaltedClamped_fig8_dslFitAt)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (ckaTarget_fwdU ckaWireBij fsaeadHeaderWireBij
  fsaeadHeader_fwdU prngTarget_fwdU prngWireBij)
open Computational.Proofs.WordRAM.Session.FsCongrInst (sharedWF_fs_default)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (sessionClassesAbs sharedWF_f8 sharedWF_fs)
open Computational.Proofs.WordRAM.Session.MapsCongr (AdvEq AdvEqW FsAgreeW FsCongrW PrgEq
  advEqW_true_iff)
open Computational.Proofs.WordRAM.Session.OuterDFCongrW (DslRedWFit)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (cka_chalAns_opCap prng_chalAns_opCap
  sessOpAnsCap)
open Computational.Proofs.WordRAM.Session.SpkCompile (SessBaseRedParams SessCoinBaseRedParams)
open Computational.Proofs.WordRAM.Session.SpkExtCode (NatCodecHolesRB nativeRC)
open Computational.Proofs.WordRAM.Session.SpkSessQuery (nativeRC_reSampR_eq)

namespace Computational.Proofs.WordRAM.Session.DynSessionFig8CongrAgree

/-! ## §0. Named Regime A & Regime B Parameter Satisfiability Witnesses -/


/-! ## §1. Generic Family `NatCodecHolesRB → DynSessAdvSimHolesAt` & Congruence/Agreement Bridges -/

private theorem ratchetCostBudgetN_ge_linear (q qep : ℕ) :
    10 * q + 20 ≤ ratchetCostBudgetN q qep := by
  unfold ratchetCostBudgetN
  have h1 : q + 1 ≤ (q + 1) ^ 2 := Nat.le_self_pow (by decide) _
  have h2 : 1 ≤ maxForwardJumps + (Nat.log 2 qep + 1) := by omega
  have h3 : 4096 * (q + 1) * 1 ≤
      2 ^ 12 * (q + 1) ^ 2 * (maxForwardJumps + (Nat.log 2 qep + 1)) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 4096 h1) h2
  omega

private theorem elimDynRed_echoEval {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) {ι κ : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    (idA idB : IdentityKey)
    (R_ext : CostedReduction (dynExtOps O) I G Cd .unit .unit .bool .bool)
    (Z : OracleComp (unifSpec + G) Bool) :
    let R_dyn := elimDynRed L R_ext
    let R_stat := instDynRed L idA idB R_ext
    ({ σ := R_dyn.σ, init := R_dyn.init, handle := R_dyn.handle,
       finish := .ret (.var (.succ .zero)) } :
      CostedReduction O I G Cd (dynInTy .unit) .unit .bool .bool).eval (fun _ => Z)
        ((idA, idB), ()) =
    ({ σ := R_stat.σ, init := R_stat.init, handle := R_stat.handle,
       finish := .ret (.var (.succ .zero)) } :
      CostedReduction O I G Cd .unit .unit .bool .bool).eval (fun _ => Z) () := by
  intro R_dyn R_stat
  let R_ext' : CostedReduction (dynExtOps O) I G Cd .unit .unit .bool .bool :=
    { σ := R_ext.σ
      init := R_ext.init
      handle := R_ext.handle
      finish := .ret (.var (.succ .zero)) }
  have hL :
      ({ σ := R_dyn.σ, init := R_dyn.init, handle := R_dyn.handle,
         finish := .ret (.var (.succ .zero)) } :
        CostedReduction O I G Cd (dynInTy .unit) .unit .bool .bool).eval (fun _ => Z)
          ((idA, idB), ()) =
      (elimDynRed L R_ext').eval (fun _ => Z) ((idA, idB), ()) := by
    dsimp only [R_dyn, R_ext', CostedReduction.eval, CostedReduction.impl]
    refine bind_congr fun _ => bind_congr fun q => ?_
    simp only [elimDynComp, elimDynExpr, ren3,
      Comp.renameM, Expr.renameM, Comp.eval, Expr.eval, Expr.v0, Expr.v2, Env.get, pure_bind]
    rfl
  rw [hL, elimDynRed_eval L idA idB R_ext' (fun _ => Z) ()]
  rfl

private theorem cka_simHoles_of_natCodecHolesRB {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (R_dyn : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (ckaTargetIface ℓ Pt)) (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt)
      (dynInTy .unit) .unit .bool .bool)
    {Reach_dyn : ℕ → R_dyn.σ.denote → Prop}
    (hNat :
      let hw0 := pos_of_ramWordWindow hWin
      let f := sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0
      let J_re := reSampI (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam
        (ckaTargetIface ℓ Pt)) f
      let BR := sessReSampWireBij ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
        w hw0 (ckaWireBij ℓ Pt)
      let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
      let EC_re := reSampEC f (sessBaseExtCodeC w hw0 (ckaQC C K Dh encPt encT decT lam w hw0))
      let R_re := reSampR f (liftSessBaseRed ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam
        (ckaTargetIface ℓ Pt) (fig8ToSessOps K decT R_dyn))
      let cc := dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (fig8StepTD ℓ w n) (fig8StepTS ℓ w n q)
      let Ans := ckaCertAns C K Dh encPt encT decT lam
      @NatCodecHolesRB _ _ _ _ J_re _ _ _ _ _ _ _
        BR.domCodec BR.pairCodec
        35 w RAMMacros.none (aEnc ℓ Pt) Ans (fig8QinOf Pt ℓ w n)
        E_sess EC_re R_re cc (fig8FB ℓ n) (dynFig8HB ℓ n) fig8Dst
        (dynFig8XI ℓ q) (dynFig8XS ℓ n q) fig8XF (fig8Delta ℓ w n q)
        ((advWire ℓ Pt (CkaG Pt) (gameOf (Fig8G Pt ℓ))
          ((defaultIdKey, defaultIdKey), ()) ()).withBridge (wireBridgeT J_re))
        Reach_dyn ((idA, idB), ()) q) :
    let hw0 := pos_of_ramWordWindow hWin
    let qcCka := ckaQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0
    let p := mkDynFig8RedParams C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0 n q qcCka
      R_dyn (dynFig8XS ℓ n q)
    DynSessAdvSimHolesAt (fun _ _ => True) (ckaWireBij ℓ Pt) (gameOf (Fig8G Pt ℓ))
      ((defaultIdKey, defaultIdKey), ()) ((idA, idB), ()) w q
      (sessionClassesAbs Pt ℓ w n q).f8 p (fig8ToSessOps K decT R_dyn) := by
  intro hw0 qcCka p
  let BR := sessReSampWireBij ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam
    (ckaTargetIface ℓ Pt) w hw0 (ckaWireBij ℓ Pt)
  let _ := BR.domCodec
  let _ := BR.pairCodec
  obtain ⟨hPt512, hPt⟩ := ptBitsOf_spec hPtF
  have hPtLe : ∀ pt : Pt, (BitCodec.encode pt).length ≤ 512 := fun pt => (hPt pt).le.trans hPt512
  have hRB := hNat.toRB (by decide) (by have := hWin.2; omega)
  have hprc : p.rc = nativeRC (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
      (reSampEC (sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam
        (ckaTargetIface ℓ Pt) w hw0) (sessBaseExtCodeC w hw0 qcCka))
      (reSampR (sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam
        (ckaTargetIface ℓ Pt) w hw0)
        (liftSessBaseRed ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
          (fig8ToSessOps K decT R_dyn)))
      (dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (fig8StepTD ℓ w n) (fig8StepTS ℓ w n q))
      (dynFig8FB ℓ n) (dynFig8HB ℓ n) dynFig8Dst (dynFig8XI ℓ q) (dynFig8XS ℓ n q) dynFig8XF := by
    dsimp only [p, mkDynFig8RedParams, mkSessRedParams]
    exact (nativeRC_reSampR_eq _ _ _ _ _ _ _ _ _ _ _).symm
  exact dynSessAdvSimHolesAt_of_redHolesRB_opCap (ckaWireBij ℓ Pt) (gameOf (Fig8G Pt ℓ))
    ((defaultIdKey, defaultIdKey), ()) ((idA, idB), ()) hWin.1 hWin.2
    (sessionClassesAbs Pt ℓ w n q).f8 p rfl (fig8ToSessOps K decT R_dyn)
    (ckaCertAns C K Dh encPt encT decT lam) (fig8QinOf Pt ℓ w n)
    (fun k snap s => InvN w (aEnc ℓ Pt) (fig8HB ℓ n) (fig8Delta ℓ w n q) q R_dyn.σ k snap s)
    Reach_dyn
    (by
      dsimp only [p, mkDynFig8RedParams, mkSessRedParams] at hprc ⊢
      rw [hprc]
      exact hRB)
    (sessAnsPred_opCap_hPrimA (ckaWireBij ℓ Pt) _)
    hPtLe
    (fun g₀ x' => cka_chalAns_opCap hPtLe (sessOpAnsCap ℓ) g₀ x' default)
    (fun g₀ x' y _ => cka_chalAns_opCap hPtLe (sessOpAnsCap ℓ) g₀ x' y)
    fig8Class_hAdv

private theorem prng_simHoles_of_natCodecHolesRB {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (R_dyn : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (prngTargetIface ℓ Pt)) (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt)
      (dynInTy .unit) .unit .bool .bool)
    {Reach_dyn : ℕ → R_dyn.σ.denote → Prop}
    (hNat :
      let hw0 := pos_of_ramWordWindow hWin
      let f := sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0
      let J_re := reSampI (sessBaseIface ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam
        (prngTargetIface ℓ Pt)) f
      let BR := sessReSampWireBij ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)
        w hw0 (prngWireBij ℓ Pt)
      let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
      let EC_re := reSampEC f (sessBaseExtCodeC w hw0 (prngQC C K Dh encPt encT decT lam w hw0))
      let R_re := reSampR f (liftSessBaseRed ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam
        (prngTargetIface ℓ Pt) (fig8ToSessOps K decT R_dyn))
      let cc := dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (fig8StepTD ℓ w n) (fig8StepTS ℓ w n q)
      let Ans := prngCertAns C K Dh encPt encT decT lam
      @NatCodecHolesRB _ _ _ _ J_re _ _ _ _ _ _ _
        BR.domCodec BR.pairCodec
        35 w RAMMacros.none (aEnc ℓ Pt) Ans (fig8QinOf Pt ℓ w n)
        E_sess EC_re R_re cc (fig8FB ℓ n) (dynFig8HB ℓ n) fig8Dst
        (dynFig8XI ℓ q) (dynFig8XS ℓ n q) fig8XF (fig8Delta ℓ w n q)
        ((advWire ℓ Pt (PrngG Pt) (gameOf (Fig8G Pt ℓ))
          ((defaultIdKey, defaultIdKey), ()) ()).withBridge (wireBridgeT J_re))
        Reach_dyn ((idA, idB), ()) q) :
    let hw0 := pos_of_ramWordWindow hWin
    let qcPrng := prngQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0
    let p := mkDynFig8RedParams C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0 n q qcPrng
      R_dyn (dynFig8XS ℓ n q)
    DynSessAdvSimHolesAt (fun _ _ => True) (prngWireBij ℓ Pt) (gameOf (Fig8G Pt ℓ))
      ((defaultIdKey, defaultIdKey), ()) ((idA, idB), ()) w q
      (sessionClassesAbs Pt ℓ w n q).f8 p (fig8ToSessOps K decT R_dyn) := by
  intro hw0 qcPrng p
  let BR := sessReSampWireBij ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam
    (prngTargetIface ℓ Pt) w hw0 (prngWireBij ℓ Pt)
  let _ := BR.domCodec
  let _ := BR.pairCodec
  obtain ⟨hPt512, hPt⟩ := ptBitsOf_spec hPtF
  have hPtLe : ∀ pt : Pt, (BitCodec.encode pt).length ≤ 512 := fun pt => (hPt pt).le.trans hPt512
  have hRB := hNat.toRB (by decide) (by have := hWin.2; omega)
  have hprc : p.rc = nativeRC (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
      (reSampEC (sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam
        (prngTargetIface ℓ Pt) w hw0) (sessBaseExtCodeC w hw0 qcPrng))
      (reSampR (sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam
        (prngTargetIface ℓ Pt) w hw0)
        (liftSessBaseRed ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)
          (fig8ToSessOps K decT R_dyn)))
      (dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (fig8StepTD ℓ w n) (fig8StepTS ℓ w n q))
      (dynFig8FB ℓ n) (dynFig8HB ℓ n) dynFig8Dst (dynFig8XI ℓ q) (dynFig8XS ℓ n q) dynFig8XF := by
    dsimp only [p, mkDynFig8RedParams, mkSessRedParams]
    exact (nativeRC_reSampR_eq _ _ _ _ _ _ _ _ _ _ _).symm
  exact dynSessAdvSimHolesAt_of_redHolesRB_opCap (prngWireBij ℓ Pt) (gameOf (Fig8G Pt ℓ))
    ((defaultIdKey, defaultIdKey), ()) ((idA, idB), ()) hWin.1 hWin.2
    (sessionClassesAbs Pt ℓ w n q).f8 p rfl (fig8ToSessOps K decT R_dyn)
    (prngCertAns C K Dh encPt encT decT lam) (fig8QinOf Pt ℓ w n)
    (fun k snap s => InvN w (aEnc ℓ Pt) (fig8HB ℓ n) (fig8Delta ℓ w n q) q R_dyn.σ k snap s)
    Reach_dyn
    (by
      dsimp only [p, mkDynFig8RedParams, mkSessRedParams] at hprc ⊢
      rw [hprc]
      exact hRB)
    (sessAnsPred_opCap_hPrimA (prngWireBij ℓ Pt) _)
    hPtLe
    (fun g₀ x' => prng_chalAns_opCap (sessOpAnsCap ℓ) g₀ x' default)
    (fun g₀ x' y _ => prng_chalAns_opCap (sessOpAnsCap ℓ) g₀ x' y)
    fig8Class_hAdv

private theorem fs_simHoles_of_natCodecHolesRB {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {WFit : ∀ t : (FsG Pt ℓ).Domain, (FsG Pt ℓ).Range t → Prop}
    (hWF : ∀ t y, WFit t y → sharedWF_fs Pt ℓ w n q t y)
    (R_dyn : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt)
      (dynInTy .unit) .unit .bool .bool)
    {Reach_dyn : ℕ → R_dyn.σ.denote → Prop}
    (hNat :
      let hw0 := pos_of_ramWordWindow hWin
      let f := sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0
      let J_re := reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt)) f
      let BR := sessReSampWireBij ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
        w hw0 (fsaeadHeaderWireBij ℓ Pt)
      let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
      let EC_re := reSampEC f (sessBaseExtCodeC w hw0 (fsQC C K Dh encPt encT decT lam w hw0 n q))
      let R_re := reSampR f (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt) (fig8ToSessOps K decT R_dyn))
      let cc := dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (fig8StepTD ℓ w n) (fig8StepTS ℓ w n q)
      let Ans := fsCertAns C K Dh encPt encT decT lam w n q
      @NatCodecHolesRB _ _ _ _ J_re _ _ _ _ _ _ _
        BR.domCodec BR.pairCodec
        35 w RAMMacros.none (aEnc ℓ Pt) Ans (fig8QinOf Pt ℓ w n)
        E_sess EC_re R_re cc (fig8FB ℓ n) (dynFig8HB ℓ n) fig8Dst
        (dynFig8XI ℓ q) (dynFig8XS ℓ n q) fig8XF (fig8Delta ℓ w n q)
        ((advWire ℓ Pt (FsG Pt ℓ) (gameOf (Fig8G Pt ℓ))
          ((defaultIdKey, defaultIdKey), ()) ()).withBridge (wireBridgeT J_re))
        Reach_dyn ((idA, idB), ()) q) :
    let hw0 := pos_of_ramWordWindow hWin
    let qcFs := fsQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 n q
    let p := mkDynFig8RedParams C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0 n q qcFs
      R_dyn (dynFig8XS ℓ n q)
    DynSessAdvSimHolesAt WFit (fsaeadHeaderWireBij ℓ Pt) (gameOf (Fig8G Pt ℓ))
      ((defaultIdKey, defaultIdKey), ()) ((idA, idB), ()) w q
      (sessionClassesAbs Pt ℓ w n q).f8 p (fig8ToSessOps K decT R_dyn) := by
  intro hw0 qcFs p
  let BR := sessReSampWireBij ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
    (fsaeadHeaderIface ℓ Pt) w hw0 (fsaeadHeaderWireBij ℓ Pt)
  let _ := BR.domCodec
  let _ := BR.pairCodec
  obtain ⟨hPt512, hPt⟩ := ptBitsOf_spec hPtF
  have hPtLe : ∀ pt : Pt, (BitCodec.encode pt).length ≤ 512 := fun pt => (hPt pt).le.trans hPt512
  have hRB := hNat.toRB (by decide) (by have := hWin.2; omega)
  have hprc : p.rc = nativeRC (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
      (reSampEC (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt) w hw0) (sessBaseExtCodeC w hw0 qcFs))
      (reSampR (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt) w hw0)
        (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
          (fig8ToSessOps K decT R_dyn)))
      (dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (fig8StepTD ℓ w n) (fig8StepTS ℓ w n q))
      (dynFig8FB ℓ n) (dynFig8HB ℓ n) dynFig8Dst (dynFig8XI ℓ q) (dynFig8XS ℓ n q) dynFig8XF := by
    dsimp only [p, mkDynFig8RedParams, mkSessRedParams]
    exact (nativeRC_reSampR_eq _ _ _ _ _ _ _ _ _ _ _).symm
  exact dynSessAdvSimHolesAt_of_redHolesRB_opCap (fsaeadHeaderWireBij ℓ Pt) (gameOf (Fig8G Pt ℓ))
    ((defaultIdKey, defaultIdKey), ()) ((idA, idB), ()) hWin.1 hWin.2
    (sessionClassesAbs Pt ℓ w n q).f8 p rfl (fig8ToSessOps K decT R_dyn)
    (fsCertAns C K Dh encPt encT decT lam w n q) (fig8QinOf Pt ℓ w n)
    (fun k snap s => InvN w (aEnc ℓ Pt) (fig8HB ℓ n) (fig8Delta ℓ w n q) q R_dyn.σ k snap s)
    Reach_dyn
    (by
      dsimp only [p, mkDynFig8RedParams, mkSessRedParams] at hprc ⊢
      rw [hprc]
      exact hRB)
    (sessAnsPred_opCap_hPrimA (fsaeadHeaderWireBij ℓ Pt) _)
    hPtLe
    (fun g₀ x' => sharedWF_fs_imp_fsChalAnsA_at (capPrim := 0) g₀ (le_refl _) x' default
      (sharedWF_fs_default ℓ w n q _))
    (fun g₀ x' y hy => sharedWF_fs_imp_fsChalAnsA_at (capPrim := 0) g₀ (le_refl _) x' y
      (hWF _ y hy))
    fig8Class_hAdv

private theorem cka_congr_and_agree_of_simHoles {ℓ w n qep q qOut : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (R_dyn : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT 0)
      (withAtomicSmp (ckaTargetIface ℓ Pt)) (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt)
      (dynInTy .unit) .unit .bool .bool)
    (R_stat : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT 0)
      (withAtomicSmp (ckaTargetIface ℓ Pt)) (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt)
      .unit .unit .bool .bool)
    (hEval : ∀ Z, R_dyn.eval (fun _ => Z) ((idA, idB), ()) = R_stat.eval (fun _ => Z) ())
    (hEcho : ∀ Z,
      ({ σ := R_dyn.σ, init := R_dyn.init, handle := R_dyn.handle,
         finish := .ret (.var (.succ .zero)) } :
        CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT 0)
          (withAtomicSmp (ckaTargetIface ℓ Pt)) (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt)
          (dynInTy .unit) .unit .bool .bool).eval (fun _ => Z) ((idA, idB), ()) =
      ({ σ := R_stat.σ, init := R_stat.init, handle := R_stat.handle,
         finish := .ret (.var (.succ .zero)) } :
        CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT 0)
          (withAtomicSmp (ckaTargetIface ℓ Pt)) (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt)
          .unit .unit .bool .bool).eval (fun _ => Z) ())
    (hWOp :
      (liftRed (withAtomicSmp (ckaTargetIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (CkaG Pt))
        (sessTblL ℓ Pt (CkaG Pt) C K Dh encPt encT decT 0)
        (ptStbl ℓ Pt (CkaG Pt) (ckaTargetIface ℓ Pt))
        (fig8ToSessOps K decT R_dyn)).totalQueries
          (wOpSamp (withAtomicSmp (ckaTargetIface ℓ Pt))
            (TEmbed.mid (sessPrimSpec ℓ Pt) (CkaG Pt))
            (sessTblL ℓ Pt (CkaG Pt) C K Dh encPt encT decT 0)
            (ptStbl ℓ Pt (CkaG Pt) (ckaTargetIface ℓ Pt)))
          (fun _ => 0) q ≤ ratchetCostBudgetN q (qep + 1))
    (hSim :
      let hw0 := pos_of_ramWordWindow hWin
      let qcCka := ckaQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT 0 w hw0
      let p := mkDynFig8RedParams C K Dh encPt encT decT 0 (ckaTargetIface ℓ Pt) w hw0 n q qcCka
        R_dyn (dynFig8XS ℓ n q)
      DynSessAdvSimHolesAt (fun _ _ => True) (ckaWireBij ℓ Pt) (gameOf (Fig8G Pt ℓ))
        ((defaultIdKey, defaultIdKey), ()) ((idA, idB), ()) w q
        (sessionClassesAbs Pt ℓ w n q).f8 p (fig8ToSessOps K decT R_dyn))
    (hQOut : ∀ Z : Fig8Adv Pt ℓ,
      IsQueryBoundP Z (fun qy => qy.isRight = true) q →
        IsQueryBoundP (R_stat.eval (fun _ => Z) ()) (fun qy => qy.isRight = true) qOut)
    (hFit : DslRedWFit (fun _ _ => True) (sharedWF_f8 Pt ℓ w n q) (fig8QIn Pt ℓ w n) q R_stat) :
    let hw0 := pos_of_ramWordWindow hWin
    let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
    let qcCka := ckaQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT 0 w hw0
    let p := mkDynFig8RedParams C K Dh encPt encT decT 0 (ckaTargetIface ℓ Pt) w hw0 n q qcCka
      R_dyn (dynFig8XS ℓ n q)
    let T := compileFig8Adv w p R_dyn
    let Kc := sessionClassesAbs Pt ℓ w n q
    (∀ {X X'}, Kc.f8 X' → AdvEqW (sharedWF_f8 Pt ℓ w n q) X X' →
      AdvEq
        (runAdv P_args (CkaG Pt) (gameOf (Fig8G Pt ℓ)) ((defaultIdKey, defaultIdKey), ()) ()
          w q qOut (ratchetCostBudgetN q (qep + 1)) T (fun _ => X) ((idA, idB), ()))
        (runAdv P_args (CkaG Pt) (gameOf (Fig8G Pt ℓ)) ((defaultIdKey, defaultIdKey), ()) ()
          w q qOut (ratchetCostBudgetN q (qep + 1)) T (fun _ => X') ((idA, idB), ()))) ∧
    (∀ X, Kc.f8 X →
      AdvEq
        (runAdv P_args (CkaG Pt) (gameOf (Fig8G Pt ℓ)) ((defaultIdKey, defaultIdKey), ()) ()
          w q qOut (ratchetCostBudgetN q (qep + 1)) T (fun _ => X) ((idA, idB), ()))
        (R_stat.eval (fun _ => X) ())) := by
  intro hw0 P_args qcCka p T Kc
  have hAG := sessionClassesAbs_f8_allGameQueries (Pt := Pt) (ℓ := ℓ) (w := w) (n := n) (q := q)
  refine ⟨fun {X X'} hX' hXX' => advEqW_true_iff.mp ?_, fun X hX => advEqW_true_iff.mp ?_⟩
  · exact compileDynFig8Adv_congrW_at (rIn := dynInTy .unit)
      (ckaWireBij ℓ Pt) (ckaTarget_fwdU ℓ Pt)
      (gameOf (Fig8G Pt ℓ)) ((defaultIdKey, defaultIdKey), ()) ((idA, idB), ()) w q qOut
      (ratchetCostBudgetN q (qep + 1)) Kc.f8 p R_dyn R_stat hEval hEcho hWOp hSim hQOut
      (fig8QIn Pt ℓ w n) hAG hFit hX' hXX'
  · exact compileDynFig8Adv_runAdv_wOpSamp (rIn := dynInTy .unit)
      (ckaWireBij ℓ Pt) (ckaTarget_fwdU ℓ Pt)
      (gameOf (Fig8G Pt ℓ)) ((defaultIdKey, defaultIdKey), ()) ((idA, idB), ()) w q qOut
      (ratchetCostBudgetN q (qep + 1)) Kc.f8 p R_dyn R_stat hEval hWOp hSim X hX
      (hQOut X (fig8Class_hAdv X hX).1)

private theorem prng_congr_and_agree_of_simHoles {ℓ w n qep q qOut : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (R_dyn : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT 0)
      (withAtomicSmp (prngTargetIface ℓ Pt)) (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt)
      (dynInTy .unit) .unit .bool .bool)
    (R_stat : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT 0)
      (withAtomicSmp (prngTargetIface ℓ Pt)) (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt)
      .unit .unit .bool .bool)
    (hEval : ∀ Z, R_dyn.eval (fun _ => Z) ((idA, idB), ()) = R_stat.eval (fun _ => Z) ())
    (hEcho : ∀ Z,
      ({ σ := R_dyn.σ, init := R_dyn.init, handle := R_dyn.handle,
         finish := .ret (.var (.succ .zero)) } :
        CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT 0)
          (withAtomicSmp (prngTargetIface ℓ Pt)) (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt)
          (dynInTy .unit) .unit .bool .bool).eval (fun _ => Z) ((idA, idB), ()) =
      ({ σ := R_stat.σ, init := R_stat.init, handle := R_stat.handle,
         finish := .ret (.var (.succ .zero)) } :
        CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT 0)
          (withAtomicSmp (prngTargetIface ℓ Pt)) (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt)
          .unit .unit .bool .bool).eval (fun _ => Z) ())
    (hWOp :
      (liftRed (withAtomicSmp (prngTargetIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (PrngG Pt))
        (sessTblL ℓ Pt (PrngG Pt) C K Dh encPt encT decT 0)
        (ptStbl ℓ Pt (PrngG Pt) (prngTargetIface ℓ Pt))
        (fig8ToSessOps K decT R_dyn)).totalQueries
          (wOpSamp (withAtomicSmp (prngTargetIface ℓ Pt))
            (TEmbed.mid (sessPrimSpec ℓ Pt) (PrngG Pt))
            (sessTblL ℓ Pt (PrngG Pt) C K Dh encPt encT decT 0)
            (ptStbl ℓ Pt (PrngG Pt) (prngTargetIface ℓ Pt)))
          (fun _ => 0) q ≤ ratchetCostBudgetN q (qep + 1))
    (hSim :
      let hw0 := pos_of_ramWordWindow hWin
      let qcPrng := prngQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT 0 w hw0
      let p := mkDynFig8RedParams C K Dh encPt encT decT 0 (prngTargetIface ℓ Pt) w hw0 n q qcPrng
        R_dyn (dynFig8XS ℓ n q)
      DynSessAdvSimHolesAt (fun _ _ => True) (prngWireBij ℓ Pt) (gameOf (Fig8G Pt ℓ))
        ((defaultIdKey, defaultIdKey), ()) ((idA, idB), ()) w q
        (sessionClassesAbs Pt ℓ w n q).f8 p (fig8ToSessOps K decT R_dyn))
    (hQOut : ∀ Z : Fig8Adv Pt ℓ,
      IsQueryBoundP Z (fun qy => qy.isRight = true) q →
        IsQueryBoundP (R_stat.eval (fun _ => Z) ()) (fun qy => qy.isRight = true) qOut)
    (hFit : DslRedWFit (fun _ _ => True) (sharedWF_f8 Pt ℓ w n q) (fig8QIn Pt ℓ w n) q R_stat) :
    let hw0 := pos_of_ramWordWindow hWin
    let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
    let qcPrng := prngQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT 0 w hw0
    let p := mkDynFig8RedParams C K Dh encPt encT decT 0 (prngTargetIface ℓ Pt) w hw0 n q qcPrng
      R_dyn (dynFig8XS ℓ n q)
    let T := compileFig8Adv w p R_dyn
    let Kc := sessionClassesAbs Pt ℓ w n q
    (∀ {X X'}, Kc.f8 X' → AdvEqW (sharedWF_f8 Pt ℓ w n q) X X' →
      AdvEq
        (runAdv P_args (PrngG Pt) (gameOf (Fig8G Pt ℓ)) ((defaultIdKey, defaultIdKey), ()) ()
          w q qOut (ratchetCostBudgetN q (qep + 1)) T (fun _ => X) ((idA, idB), ()))
        (runAdv P_args (PrngG Pt) (gameOf (Fig8G Pt ℓ)) ((defaultIdKey, defaultIdKey), ()) ()
          w q qOut (ratchetCostBudgetN q (qep + 1)) T (fun _ => X') ((idA, idB), ()))) ∧
    (∀ X, Kc.f8 X →
      AdvEq
        (runAdv P_args (PrngG Pt) (gameOf (Fig8G Pt ℓ)) ((defaultIdKey, defaultIdKey), ()) ()
          w q qOut (ratchetCostBudgetN q (qep + 1)) T (fun _ => X) ((idA, idB), ()))
        (R_stat.eval (fun _ => X) ())) := by
  intro hw0 P_args qcPrng p T Kc
  have hAG := sessionClassesAbs_f8_allGameQueries (Pt := Pt) (ℓ := ℓ) (w := w) (n := n) (q := q)
  refine ⟨fun {X X'} hX' hXX' => advEqW_true_iff.mp ?_, fun X hX => advEqW_true_iff.mp ?_⟩
  · exact compileDynFig8Adv_congrW_at (rIn := dynInTy .unit)
      (prngWireBij ℓ Pt) (prngTarget_fwdU ℓ Pt)
      (gameOf (Fig8G Pt ℓ)) ((defaultIdKey, defaultIdKey), ()) ((idA, idB), ()) w q qOut
      (ratchetCostBudgetN q (qep + 1)) Kc.f8 p R_dyn R_stat hEval hEcho hWOp hSim hQOut
      (fig8QIn Pt ℓ w n) hAG hFit hX' hXX'
  · exact compileDynFig8Adv_runAdv_wOpSamp (rIn := dynInTy .unit)
      (prngWireBij ℓ Pt) (prngTarget_fwdU ℓ Pt)
      (gameOf (Fig8G Pt ℓ)) ((defaultIdKey, defaultIdKey), ()) ((idA, idB), ()) w q qOut
      (ratchetCostBudgetN q (qep + 1)) Kc.f8 p R_dyn R_stat hEval hWOp hSim X hX
      (hQOut X (fig8Class_hAdv X hX).1)

private theorem fs_congr_and_agree_of_simHoles {ℓ w n qep q qOut : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (R_dyn : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT 0)
      (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt)
      (dynInTy .unit) .unit .bool .bool)
    (R_stat : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT 0)
      (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt)
      .unit .unit .bool .bool)
    (hEval : ∀ Z, R_dyn.eval (fun _ => Z) ((idA, idB), ()) = R_stat.eval (fun _ => Z) ())
    (hEcho : ∀ Z,
      ({ σ := R_dyn.σ, init := R_dyn.init, handle := R_dyn.handle,
         finish := .ret (.var (.succ .zero)) } :
        CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT 0)
          (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt)
          (dynInTy .unit) .unit .bool .bool).eval (fun _ => Z) ((idA, idB), ()) =
      ({ σ := R_stat.σ, init := R_stat.init, handle := R_stat.handle,
         finish := .ret (.var (.succ .zero)) } :
        CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT 0)
          (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt)
          .unit .unit .bool .bool).eval (fun _ => Z) ())
    (hWOp :
      (liftRed (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT 0)
        (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
        (fig8ToSessOps K decT R_dyn)).totalQueries
          (wOpSamp (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
            (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
            (sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT 0)
            (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt)))
          (fun _ => 0) q ≤ ratchetCostBudgetN q (qep + 1))
    (hSim :
      let hw0 := pos_of_ramWordWindow hWin
      let qcFs := fsQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT 0 w hw0 n q
      let p := mkDynFig8RedParams C K Dh encPt encT decT 0 (fsaeadHeaderIface ℓ Pt) w hw0 n q qcFs
        R_dyn (dynFig8XS ℓ n q)
      DynSessAdvSimHolesAt (sharedWF_fs Pt ℓ w n q) (fsaeadHeaderWireBij ℓ Pt) (gameOf (Fig8G Pt ℓ))
        ((defaultIdKey, defaultIdKey), ()) ((idA, idB), ()) w q
        (sessionClassesAbs Pt ℓ w n q).f8 p (fig8ToSessOps K decT R_dyn))
    (hQOut : ∀ Z : Fig8Adv Pt ℓ,
      IsQueryBoundP Z (fun qy => qy.isRight = true) q →
        IsQueryBoundP (R_stat.eval (fun _ => Z) ()) (fun qy => qy.isRight = true) qOut)
    (hFit : DslRedWFit (sharedWF_fs Pt ℓ w n q) (sharedWF_f8 Pt ℓ w n q) (fig8QIn Pt ℓ w n) q
      R_stat) :
    let hw0 := pos_of_ramWordWindow hWin
    let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
    let qcFs := fsQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT 0 w hw0 n q
    let p := mkDynFig8RedParams C K Dh encPt encT decT 0 (fsaeadHeaderIface ℓ Pt) w hw0 n q qcFs
      R_dyn (dynFig8XS ℓ n q)
    let T := compileFig8Adv w p R_dyn
    let Kc := sessionClassesAbs Pt ℓ w n q
    (∀ {X X'}, Kc.f8 X' → AdvEqW (sharedWF_f8 Pt ℓ w n q) X X' →
      AdvEqW (sharedWF_fs Pt ℓ w n q)
        (runAdv P_args (FsG Pt ℓ) (gameOf (Fig8G Pt ℓ)) ((defaultIdKey, defaultIdKey), ()) ()
          w q qOut (ratchetCostBudgetN q (qep + 1)) T (fun _ => X) ((idA, idB), ()))
        (runAdv P_args (FsG Pt ℓ) (gameOf (Fig8G Pt ℓ)) ((defaultIdKey, defaultIdKey), ()) ()
          w q qOut (ratchetCostBudgetN q (qep + 1)) T (fun _ => X') ((idA, idB), ()))) ∧
    (∀ X, Kc.f8 X →
      AdvEqW (sharedWF_fs Pt ℓ w n q)
        (runAdv P_args (FsG Pt ℓ) (gameOf (Fig8G Pt ℓ)) ((defaultIdKey, defaultIdKey), ()) ()
          w q qOut (ratchetCostBudgetN q (qep + 1)) T (fun _ => X) ((idA, idB), ()))
        (R_stat.eval (fun _ => X) ())) := by
  intro hw0 P_args qcFs p T Kc
  have hAG := sessionClassesAbs_f8_allGameQueries (Pt := Pt) (ℓ := ℓ) (w := w) (n := n) (q := q)
  refine ⟨fun {X X'} hX' hXX' => ?_, fun X hX => ?_⟩
  · exact compileDynFig8Adv_congrW_at (rIn := dynInTy .unit)
      (fsaeadHeaderWireBij ℓ Pt) (fsaeadHeader_fwdU ℓ Pt)
      (gameOf (Fig8G Pt ℓ)) ((defaultIdKey, defaultIdKey), ()) ((idA, idB), ()) w q qOut
      (ratchetCostBudgetN q (qep + 1)) Kc.f8 p R_dyn R_stat hEval hEcho hWOp hSim hQOut
      (fig8QIn Pt ℓ w n) hAG hFit hX' hXX'
  · exact compileDynFig8Adv_runAdv_wOpSamp (rIn := dynInTy .unit)
      (fsaeadHeaderWireBij ℓ Pt) (fsaeadHeader_fwdU ℓ Pt)
      (gameOf (Fig8G Pt ℓ)) ((defaultIdKey, defaultIdKey), ()) ((idA, idB), ()) w q qOut
      (ratchetCostBudgetN q (qep + 1)) Kc.f8 p R_dyn R_stat hEval hWOp hSim X hX
      (hQOut X (fig8Class_hAdv X hX).1)

/-! ## §2. Unified Congruence & Agreement on `dynFig8CompiledReds` (`#42–#49`) -/

/-- **Master `#42–#49` dynamic `Fig8` congruence + agreement** directly on
`dynFig8MapsAt P_args w q (qep + 1) idA idB (dynFig8CompiledReds … 0 w hw0 n qep q (dynFig8XS ℓ n q))`
(`0` open hypotheses). -/
theorem dynFig8CompiledReds_rest_congr_and_agree {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ w n : ℕ}
    (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (qep q : ℕ) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    let hw0 := pos_of_ramWordWindow hWin
    let wf := dynCanonicalWFits Pt ℓ w n C qep q
    let Kc := sessionClassesAbs Pt ℓ w n q
    let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
    let M_f8 := dynFig8MapsAt P_args w q (qep + 1) idA idB
      (dynFig8CompiledReds ℓ Pt C K Dh encPt encT decT 0 w hw0 n qep q (dynFig8XS ℓ n q))
    let M_cl := dslMaps q
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q)
    (∀ tL ∈ admissibleLastLeakGuesses (2 + 1) ((qep + 1) + 1),
      (∀ {X X'}, Kc.f8 X' → AdvEqW wf.f8 X X' →
        AdvEq (M_f8.redCKAAuth tL X) (M_f8.redCKAAuth tL X')) ∧
      (∀ X, Kc.f8 X → AdvEq (M_f8.redCKAAuth tL X) (M_cl.fig8.redCKAAuth tL X))) ∧
    (∀ tL ∈ admissibleLastLeakGuesses (2 + 1) ((qep + 1) + 1),
      ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
        (∀ {X X'}, Kc.f8 X' → AdvEqW wf.f8 X X' →
          AdvEq (M_f8.redPRNGAuth tL t X) (M_f8.redPRNGAuth tL t X')) ∧
        (∀ X, Kc.f8 X → AdvEq (M_f8.redPRNGAuth tL t X) (M_cl.fig8.redPRNGAuth tL t X))) ∧
    (∀ tL ∈ admissibleLastLeakGuesses (2 + 1) ((qep + 1) + 1),
      ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2), ∀ j < q + 1, ∀ stage la,
        (∀ {X X'}, Kc.f8 X' → AdvEqW wf.f8 X X' →
          AdvEqW wf.fs (M_f8.redFSAuth stage la j tL t X)
            (M_f8.redFSAuth stage la j tL t X')) ∧
        (∀ X, Kc.f8 X → AdvEqW wf.fs (M_f8.redFSAuth stage la j tL t X)
          (M_cl.fig8.redFSAuth stage la j tL t X))) ∧
    (∀ i < (qep + 1) + 1, ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) i,
      (∀ {X X'}, Kc.f8 X' → AdvEqW wf.f8 X X' →
        AdvEq (M_f8.redCKAPriv tL i X) (M_f8.redCKAPriv tL i X')) ∧
      (∀ X, Kc.f8 X → AdvEq (M_f8.redCKAPriv tL i X) (M_cl.fig8.redCKAPriv tL i X))) ∧
    (∀ i < (qep + 1) + 1, ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) i,
      (∀ {X X'}, Kc.f8 X' → AdvEqW wf.f8 X X' →
        AdvEq (M_f8.redCKAPrivU tL i X) (M_f8.redCKAPrivU tL i X')) ∧
      (∀ X, Kc.f8 X → AdvEq (M_f8.redCKAPrivU tL i X) (M_cl.fig8.redCKAPrivU tL i X))) ∧
    (∀ i < (qep + 1) + 1, ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) i,
      (∀ {X X'}, Kc.f8 X' → AdvEqW wf.f8 X X' →
        AdvEq (M_f8.redPRNGPriv tL i X) (M_f8.redPRNGPriv tL i X')) ∧
      (∀ X, Kc.f8 X → AdvEq (M_f8.redPRNGPriv tL i X) (M_cl.fig8.redPRNGPriv tL i X))) ∧
    (∀ i < (qep + 1) + 1,
      (∀ {X X'}, Kc.f8 X' → AdvEqW wf.f8 X X' →
        AdvEqW wf.fs (M_f8.redFSPriv i X) (M_f8.redFSPriv i X')) ∧
      (∀ X, Kc.f8 X → AdvEqW wf.fs (M_f8.redFSPriv i X) (M_cl.fig8.redFSPriv i X))) ∧
    (∀ i < (qep + 1) + 1,
      (∀ {X X'}, Kc.f8 X' → AdvEqW wf.f8 X X' →
        AdvEqW wf.fs (M_f8.redFSPrivCoin i X) (M_f8.redFSPrivCoin i X')) ∧
      (∀ X, Kc.f8 X → AdvEqW wf.fs (M_f8.redFSPrivCoin i X) (M_cl.fig8.redFSPrivCoin i X))) := by
  intro hw0 wf Kc P_args M_f8 M_cl
  have hBId := (v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K idA idB
    Dh encPt encT decT 0 qep q).2.1
  rcases hBId with ⟨_, _, hB3, hB4, hB5, hB6, hB7, hB8, hB9, hB10, _, _, _, _, _, _, _, _⟩
  have hQOut := fig8QOutBounds_clamped (Pt := Pt) ℓ 0 C K idA idB Dh encPt encT decT 0 qep q
  have hF80 : ∀ Z : Fig8Adv Pt ℓ,
      IsQueryBoundP Z (fun qy => qy.isRight = true) q → (qbClasses Pt ℓ 0 q).f8 Z := fun Z hZ =>
    hZ.of_imp fun qy hqy => by rcases qy with _ | _ <;> simp at hqy ⊢
  have hFit := v1SessionRedsHaltedClamped_fig8_dslFitAt hPtF hWin hℓ hq32 hW
    C K idA idB Dh encPt encT decT 0
  have hcLin := ratchetCostBudgetN_ge_linear q (qep + 1)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1 / 8: `#42` `redCKAAuth`
    intro tL htL
    obtain ⟨Reach_dyn, hNat, _, _, _, _, _⟩ :=
      dynRedCKAAuth_natCodecHolesRB (n := n) hWin hℓ hW hLaw hPtF
        C K idA idB Dh encPt encT decT 0 tL htL
    have hPair := dynSinglePair_redCKAAuth (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT 0
      qep q tL
    exact cka_congr_and_agree_of_simHoles (n := n) (qep := qep) (q := q)
      (qOut := min (2 * q) (q + 2)) hWin C K idA idB Dh encPt encT decT
      (dynFig8RedCKAAuth (Pt := Pt) ℓ C K Dh encPt encT decT 0 qep q tL)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0
        qep q).fig8.redCKAAuth tL)
      (fun Z => dynFig8RedCKAAuth_eval ℓ C K idA idB Dh encPt encT decT 0 qep q tL (fun _ => Z))
      hPair.echoEval
      (hPair.wOpSamp_le K decT (hB3 tL htL).1 hcLin)
      (cka_simHoles_of_natCodecHolesRB hWin hPtF C K idA idB Dh encPt encT decT 0 _ hNat)
      (fun Z hZ => by
        have h0 := hQOut.redCKAAuth tL htL Z (hF80 Z hZ)
        rwa [fig8ToSessOps_eval] at h0)
      (hFit.redCKAAuth tL)
  · -- 2 / 8: `#45` `redPRNGAuth`
    intro tL htL t ht
    obtain ⟨Reach_dyn, hNat, _, _, _, _, _⟩ :=
      dynRedPRNGAuth_natCodecHolesRB (n := n) hWin hℓ hW hLaw hPtF
        C K idA idB Dh encPt encT decT 0 tL htL t ht
    have hPair := dynSinglePair_redPRNGAuth (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT 0
      qep q tL t
    exact prng_congr_and_agree_of_simHoles (n := n) (qep := qep) (q := q)
      (qOut := min (2 + 2 * q) (q + 3)) hWin C K idA idB Dh encPt encT decT
      (dynFig8RedPRNGAuth (Pt := Pt) ℓ C K Dh encPt encT decT 0 qep q tL t)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0
        qep q).fig8.redPRNGAuth tL t)
      (fun Z => dynFig8RedPRNGAuth_eval ℓ C K idA idB Dh encPt encT decT 0 qep q tL t (fun _ => Z))
      hPair.echoEval
      (hPair.wOpSamp_le K decT (hB4 tL htL t ht).1 hcLin)
      (prng_simHoles_of_natCodecHolesRB hWin hPtF C K idA idB Dh encPt encT decT 0 _ hNat)
      (fun Z hZ => by
        have h0 := hQOut.redPRNGAuth tL htL t ht Z (hF80 Z hZ)
        rwa [fig8ToSessOps_eval] at h0)
      (hFit.redPRNGAuth tL t)
  · -- 3 / 8: `#47` `redFSAuth`
    intro tL htL t ht j hj stage la
    obtain ⟨Reach_dyn, hNat, _, _, _, _, _⟩ :=
      dynRedFSAuth_natCodecHolesRB (n := n) hWin hℓ hq32 hW hLaw hPtF
        C K idA idB Dh encPt encT decT 0 tL htL t ht j hj stage la
    let f := sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT 0 (fsaeadHeaderIface ℓ Pt) w hw0
    let R_dyn := dynFig8RedFSAuth (Pt := Pt) ℓ C Dh encPt encT 0 qep q stage la j tL t
    have hQ := (dynFig8RedFSAuth_queryPkg (Pt := Pt) (ℓ := ℓ) hw0 C K Dh encPt encT decT 0 qep q
      stage la j hj tL htL t ht).1
    have hWOp :
        (liftRed (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
          (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT 0)
          (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
          (fig8ToSessOps K decT R_dyn)).totalQueries
            (wOpSamp (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
              (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
              (sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT 0)
              (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt)))
            (fun _ => 0) q ≤ ratchetCostBudgetN q (qep + 1) := by
      have hEq1 := totalQueries_reSampR f
        (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT 0 (fsaeadHeaderIface ℓ Pt)
          (fig8ToSessOps K decT R_dyn))
        (wOpSamp (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
          (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT 0)
          (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt)))
        (fun _ => 0) q
      have hEq2 := liftSessBaseRed_totalQueries
        (wOpSamp (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
          (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT 0)
          (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt)))
        (fig8ToSessOps K decT R_dyn) q
      exact (hEq2.symm.trans hEq1.symm).trans_le hQ
    have hEcho : ∀ Z,
        ({ σ := R_dyn.σ, init := R_dyn.init, handle := R_dyn.handle,
           finish := .ret (.var (.succ .zero)) } :
          CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT 0)
            (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt)
            (dynInTy .unit) .unit .bool .bool).eval (fun _ => Z) ((idA, idB), ()) =
        ({ σ := ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0
              qep q).fig8.redFSAuth stage la j tL t).σ,
           init := ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0
              qep q).fig8.redFSAuth stage la j tL t).init,
           handle := ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0
              qep q).fig8.redFSAuth stage la j tL t).handle,
           finish := .ret (.var (.succ .zero)) } :
          CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT 0)
            (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt)
            .unit .unit .bool .bool).eval (fun _ => Z) () := fun Z => by
      have hInst := dynFig8RedFSAuthExt_inst (Pt := Pt) ℓ C Dh encPt encT 0 K idA idB decT qep q
        stage la j tL t
      rw [← hInst]
      exact elimDynRed_echoEval (pureOpLiftFig8 ℓ Pt C Dh encPt encT 0) idA idB
        (dynFig8RedFSAuthExt (Pt := Pt) ℓ C Dh encPt encT 0 qep q stage la j tL t) Z
    exact fs_congr_and_agree_of_simHoles (n := n) (qep := qep) (q := q)
      (qOut := min (2 * q) (q + 2)) hWin C K idA idB Dh encPt encT decT R_dyn
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0
        qep q).fig8.redFSAuth stage la j tL t)
      (fun Z => dynFig8RedFSAuth_eval ℓ C Dh encPt encT 0 K idA idB decT qep q stage la j tL t
        (fun _ => Z))
      hEcho hWOp
      (fs_simHoles_of_natCodecHolesRB hWin hPtF C K idA idB Dh encPt encT decT 0
        (fun _ _ hy => hy) R_dyn hNat)
      (fun Z hZ => by
        have h0 := hQOut.redFSAuth tL htL t ht j hj stage la Z (hF80 Z hZ)
        rwa [fig8ToSessOps_eval] at h0)
      (hFit.redFSAuth stage la j tL t)
  · -- 4 / 8: `#43` `redCKAPriv`
    intro i hi tL htL
    obtain ⟨Reach_dyn, hNat, _, _, _, _, _⟩ :=
      dynRedCKAPriv_natCodecHolesRB (n := n) hWin hℓ hW hLaw hPtF
        C K idA idB Dh encPt encT decT 0 i hi tL htL
    have hPair := dynSinglePair_redCKAPriv (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT 0
      qep q tL i
    exact cka_congr_and_agree_of_simHoles (n := n) (qep := qep) (q := q)
      (qOut := min (2 * q) (q + 2)) hWin C K idA idB Dh encPt encT decT
      (dynFig8RedCKAPriv (Pt := Pt) ℓ C K Dh encPt encT decT 0 qep q tL i)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0
        qep q).fig8.redCKAPriv tL i)
      (fun Z => dynFig8RedCKAPriv_eval ℓ C K idA idB Dh encPt encT decT 0 qep q tL i (fun _ => Z))
      hPair.echoEval
      (hPair.wOpSamp_le K decT (hB6 i hi tL htL).1 hcLin)
      (cka_simHoles_of_natCodecHolesRB hWin hPtF C K idA idB Dh encPt encT decT 0 _ hNat)
      (fun Z hZ => by
        have h0 := hQOut.redCKAPriv i hi tL htL Z (hF80 Z hZ)
        rwa [fig8ToSessOps_eval] at h0)
      (hFit.redCKAPriv tL i)
  · -- 5 / 8: `#44` `redCKAPrivU`
    intro i hi tL htL
    obtain ⟨Reach_dyn, hNat, _, _, _, _, _⟩ :=
      dynRedCKAPrivU_natCodecHolesRB (n := n) hWin hℓ hW hLaw hPtF
        C K idA idB Dh encPt encT decT 0 i hi tL htL
    have hPair := dynSinglePair_redCKAPrivU (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT 0
      qep q tL i
    exact cka_congr_and_agree_of_simHoles (n := n) (qep := qep) (q := q)
      (qOut := min (2 * q) (q + 2)) hWin C K idA idB Dh encPt encT decT
      (dynFig8RedCKAPrivU (Pt := Pt) ℓ C K Dh encPt encT decT 0 qep q tL i)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0
        qep q).fig8.redCKAPrivU tL i)
      (fun Z => dynFig8RedCKAPrivU_eval ℓ C K idA idB Dh encPt encT decT 0 qep q tL i (fun _ => Z))
      hPair.echoEval
      (hPair.wOpSamp_le K decT (hB7 i hi tL htL).1 hcLin)
      (cka_simHoles_of_natCodecHolesRB hWin hPtF C K idA idB Dh encPt encT decT 0 _ hNat)
      (fun Z hZ => by
        have h0 := hQOut.redCKAPrivU i hi tL htL Z (hF80 Z hZ)
        rwa [fig8ToSessOps_eval] at h0)
      (hFit.redCKAPrivU tL i)
  · -- 6 / 8: `#46` `redPRNGPriv`
    intro i hi tL htL
    obtain ⟨Reach_dyn, hNat, _, _, _, _, _⟩ :=
      dynRedPRNGPriv_natCodecHolesRB (n := n) hWin hℓ hW hLaw hPtF
        C K idA idB Dh encPt encT decT 0 i hi tL htL
    have hPair := dynSinglePair_redPRNGPriv (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT 0
      qep q tL i
    exact prng_congr_and_agree_of_simHoles (n := n) (qep := qep) (q := q)
      (qOut := min (2 + 2 * q) (min (q + 3) (2 * (qep + 1) + 2))) hWin C K idA idB Dh encPt
      encT decT
      (dynFig8RedPRNGPriv (Pt := Pt) ℓ C K Dh encPt encT decT 0 qep q tL i)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0
        qep q).fig8.redPRNGPriv tL i)
      (fun Z => dynFig8RedPRNGPriv_eval ℓ C K idA idB Dh encPt encT decT 0 qep q tL i (fun _ => Z))
      hPair.echoEval
      (hPair.wOpSamp_le K decT (hB8 i hi tL htL).1 hcLin)
      (prng_simHoles_of_natCodecHolesRB hWin hPtF C K idA idB Dh encPt encT decT 0 _ hNat)
      (fun Z hZ => by
        have h0 := hQOut.redPRNGPriv i hi tL htL Z (hF80 Z hZ)
        rwa [fig8ToSessOps_eval] at h0)
      (hFit.redPRNGPriv tL i)
  · -- 7 / 8: `#48` `redFSPriv`
    intro i hi
    obtain ⟨Reach_dyn, hNat, _, _, _, _, _⟩ :=
      dynRedFSPriv_natCodecHolesRB (n := n) hWin hℓ hq32 hW hLaw hPtF
        C K idA idB Dh encPt encT decT 0 i hi
    have hPair := dynSinglePair_redFSPriv (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT 0
      qep q i
    exact fs_congr_and_agree_of_simHoles (n := n) (qep := qep) (q := q)
      (qOut := min (2 * q) (q + 2)) hWin C K idA idB Dh encPt encT decT
      (dynFig8RedFSPriv (Pt := Pt) ℓ C K Dh encPt encT decT 0 qep q i)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0
        qep q).fig8.redFSPriv i)
      (fun Z => dynFig8RedFSPriv_eval ℓ C K idA idB Dh encPt encT decT 0 qep q i (fun _ => Z))
      hPair.echoEval
      (hPair.wOpSamp_le K decT (hB9 i hi).1 hcLin)
      (fs_simHoles_of_natCodecHolesRB hWin hPtF C K idA idB Dh encPt encT decT 0
        (fun _ _ hy => hy) _ hNat)
      (fun Z hZ => by
        have h0 := hQOut.redFSPriv i hi Z (hF80 Z hZ)
        rwa [fig8ToSessOps_eval] at h0)
      (hFit.redFSPriv i)
  · -- 8 / 8: `#49` `redFSPrivCoin`
    intro i hi
    obtain ⟨Reach_dyn, hNat, _, _, _, _, _⟩ :=
      dynRedFSPrivCoin_natCodecHolesRB (n := n) hWin hℓ hq32 hW hLaw hPtF
        C K idA idB Dh encPt encT decT 0 i hi
    have hPair := dynSinglePair_redFSPrivCoin (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT 0
      qep q i
    exact fs_congr_and_agree_of_simHoles (n := n) (qep := qep) (q := q)
      (qOut := min (2 * q) (q + 2)) hWin C K idA idB Dh encPt encT decT
      (dynFig8RedFSPrivCoin (Pt := Pt) ℓ C K Dh encPt encT decT 0 qep q i)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0
        qep q).fig8.redFSPrivCoin i)
      (fun Z => dynFig8RedFSPrivCoin_eval ℓ C K idA idB Dh encPt encT decT 0 qep q i (fun _ => Z))
      hPair.echoEval
      (hPair.wOpSamp_le K decT (hB10 i hi).1 hcLin)
      (fs_simHoles_of_natCodecHolesRB hWin hPtF C K idA idB Dh encPt encT decT 0
        (fun _ _ hy => hy) _ hNat)
      (fun Z hZ => by
        have h0 := hQOut.redFSPrivCoin i hi Z (hF80 Z hZ)
        rwa [fig8ToSessOps_eval] at h0)
      (hFit.redFSPrivCoin i)

/-! ## §3. Exact `DynSessionRemainingHoles.fig8_rest_congr_and_agree` & `dynSessionRAMRedsTight` Closers -/


/-- **`#42–#49` dynamic `Fig8` congruence + agreement on `dynSessionRAMRedsTight`** (for arbitrary
`hop2PrgParams` and `hop2PrfParams` at `xSFig8 := dynFig8XS ℓ n q`). -/
theorem dynSessionRAMRedsTight_fig8_rest_congr_and_agree {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ w n qep q : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT 0 :=
      dynHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin) n qep q)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT 0
        (extractPtPrfBaseIface ℓ Pt) :=
      dynHop2PtPrfParamsTight ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin) n qep q) :
    let hw0 := pos_of_ramWordWindow hWin
    let wf := dynCanonicalWFits Pt ℓ w n C qep q
    let Kc := sessionClassesAbs Pt ℓ w n q
    let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
    let R_dyn := dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT 0 w hw0 n qep q
      hop2PrgParams hop2PrfParams (dynFig8XS ℓ n q)
    let M := dynSessionMapsAt P_args w q qep idA idB R_dyn
    let M_cl := dslMaps q
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q)
    (∀ tL ∈ admissibleLastLeakGuesses (2 + 1) ((qep + 1) + 1),
      (∀ {X X'}, Kc.f8 X' → AdvEqW wf.f8 X X' →
        AdvEq (M.fig8.redCKAAuth tL X) (M.fig8.redCKAAuth tL X')) ∧
      (∀ X, Kc.f8 X → AdvEq (M.fig8.redCKAAuth tL X) (M_cl.fig8.redCKAAuth tL X))) ∧
    (∀ tL ∈ admissibleLastLeakGuesses (2 + 1) ((qep + 1) + 1),
      ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
        (∀ {X X'}, Kc.f8 X' → AdvEqW wf.f8 X X' →
          AdvEq (M.fig8.redPRNGAuth tL t X) (M.fig8.redPRNGAuth tL t X')) ∧
        (∀ X, Kc.f8 X → AdvEq (M.fig8.redPRNGAuth tL t X) (M_cl.fig8.redPRNGAuth tL t X))) ∧
    (∀ tL ∈ admissibleLastLeakGuesses (2 + 1) ((qep + 1) + 1),
      ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2), ∀ j < q + 1, ∀ stage la,
        (∀ {X X'}, Kc.f8 X' → AdvEqW wf.f8 X X' →
          AdvEqW wf.fs (M.fig8.redFSAuth stage la j tL t X)
            (M.fig8.redFSAuth stage la j tL t X')) ∧
        (∀ X, Kc.f8 X → AdvEqW wf.fs (M.fig8.redFSAuth stage la j tL t X)
          (M_cl.fig8.redFSAuth stage la j tL t X))) ∧
    (∀ i < (qep + 1) + 1, ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) i,
      (∀ {X X'}, Kc.f8 X' → AdvEqW wf.f8 X X' →
        AdvEq (M.fig8.redCKAPriv tL i X) (M.fig8.redCKAPriv tL i X')) ∧
      (∀ X, Kc.f8 X → AdvEq (M.fig8.redCKAPriv tL i X) (M_cl.fig8.redCKAPriv tL i X))) ∧
    (∀ i < (qep + 1) + 1, ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) i,
      (∀ {X X'}, Kc.f8 X' → AdvEqW wf.f8 X X' →
        AdvEq (M.fig8.redCKAPrivU tL i X) (M.fig8.redCKAPrivU tL i X')) ∧
      (∀ X, Kc.f8 X → AdvEq (M.fig8.redCKAPrivU tL i X) (M_cl.fig8.redCKAPrivU tL i X))) ∧
    (∀ i < (qep + 1) + 1, ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) i,
      (∀ {X X'}, Kc.f8 X' → AdvEqW wf.f8 X X' →
        AdvEq (M.fig8.redPRNGPriv tL i X) (M.fig8.redPRNGPriv tL i X')) ∧
      (∀ X, Kc.f8 X → AdvEq (M.fig8.redPRNGPriv tL i X) (M_cl.fig8.redPRNGPriv tL i X))) ∧
    (∀ i < (qep + 1) + 1,
      (∀ {X X'}, Kc.f8 X' → AdvEqW wf.f8 X X' →
        AdvEqW wf.fs (M.fig8.redFSPriv i X) (M.fig8.redFSPriv i X')) ∧
      (∀ X, Kc.f8 X → AdvEqW wf.fs (M.fig8.redFSPriv i X) (M_cl.fig8.redFSPriv i X))) ∧
    (∀ i < (qep + 1) + 1,
      (∀ {X X'}, Kc.f8 X' → AdvEqW wf.f8 X X' →
        AdvEqW wf.fs (M.fig8.redFSPrivCoin i X) (M.fig8.redFSPrivCoin i X')) ∧
      (∀ X, Kc.f8 X → AdvEqW wf.fs (M.fig8.redFSPrivCoin i X) (M_cl.fig8.redFSPrivCoin i X))) :=
  dynFig8CompiledReds_rest_congr_and_agree hWin hLaw hPtF C K idA idB Dh encPt encT decT
    qep q hℓ hq32 hW


end Computational.Proofs.WordRAM.Session.DynSessionFig8CongrAgree
