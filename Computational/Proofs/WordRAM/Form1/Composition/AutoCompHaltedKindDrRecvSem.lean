/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`DrRecvPreSem` and the stage defs in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvSem
-- proof-setup: allow-public-import (`KESuppNF` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppExpr
import Computational.Proofs.E2E.Dsl.DrSessionSimHooks
import Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter
import Computational.Proofs.E2E.Dsl.SpqrSimRecv
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.MacroWordAtomic
import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindCore
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppCong
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.Fig8ProtoLen
import Computational.Proofs.WordRAM.Session.SessLiftSOK
import Computational.Proofs.WordRAM.Session.SpkSessOKLib

/-!
# Consolidated DR-Receive Semantic Certificates (`AutoCompHaltedKindDrRecvSem`)

Untrusted, proofs only (`std3`). Consolidated internal support module.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindDrRecvSem

open OracleComp OracleSpec
open Computational.Proofs.E2E.Dsl.DrSessionSimHooks (advanceSingleChainC chainAdvAccT drop1BE
  eval_takeSkippedFromListE findChainWithIdx5E getDZero5E gpCEps gpEp gpPrevCtr gpRcs gpRk gpSc
  pushEvict5E replaceFirstChain5E takeSkippedFromListE)
open Computational.Proofs.E2E.Dsl.DrSessionSimRecv (drChainActiveT drRecvAfterAdvE
  drRecvChainSetupE drRecvConsumeC drRecvConsumeOutT drRecvDhStepE drRecvPreE drRecvTakeSkippedE)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (castExprTy liftE2ECoinComp liftE2EExpr
  liftE2EExpr_eval liftE2EOp)
open Computational.Proofs.E2E.Dsl.SpqrSimRecv (spqrRecvComp spqrRecvGreaterComp spqrRecvV1BodyComp)
open Computational.Proofs.E2E.Dsl.TablesHonest (e2ePureOp eval_e2ePureOp)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftEnv liftTy
  liftTy_denote_eq liftVal liftVal_heq liftVar)
open Computational.Proofs.ReductionDsl.OpQuery (qFree)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (isE2ETabledOp modelRawTbl modelRawTbl_isSome)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_iterM_fits mem_gsupp_bind
  mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW gsupp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWordAtomic (pk_len)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat Shp sat_mono)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindCore (liftVal_unliftVal
  unliftVal)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvSem (DrMidWFK DrReceiveSem
  DrReceiveSemNF DrRecvChainSetupSemNF DrRecvConsumeSem DrRecvConsumeSemNF DrRecvFinishSem
  DrRecvFinishSemNF DrRecvPreSem DrRecvPreSemNF DrSpqrRecvSem DrSpqrRecvSemNF PqTightK bLen drIe
  drOO drRcShpK drReceiveSem_of_nf drRecvConsumeSem_of_nf drRecvFinishSem_of_nf drRecvJoin_wfW
  drRecvPreSem_of_nf drSpqrRecvSem_of_nf liftDrC sat_bv256_anyK sat_u32_anyK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (IsInlE2EOp isPure_liftE2E
  liftPureAtomicExpr liftPureAtomicOp mkPureOp pureifyExpr_liftE2EExpr)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp (KESuppNF KSupp KSuppNF
  kESuppNF_iff_cSuppNF)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (lowerKindC
  lowerKindC_caseOpt_nq lowerKindC_caseOpt_pure lowerKindC_ite_nq lowerKindC_ite_pure
  lowerKindC_iter_pure lowerKindE lowerKindE_caseOpt_nq lowerKindE_ite_nq lowerKindE_letE_nq
  lowerKindE_pair_nq lowerKindE_pure pureifyExpr_eval)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (isPureE2EOp_of_qFree)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsPureE2EOp)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl wireEval_renameM)
open Computational.Proofs.WordRAM.Session.Fig8ProtoLen (signalMsgParse_eval_sum_le)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (GhostSnapWFW ghostSnapPartsShpW
  ghostSnapWFW_sat_parts)
open CryptoGames.LibsignalSession (PublicKey)
open CryptoVerification.E2E.Costed (BV256 E2EPureOp PK drRecvChainT e2eSig ghostPartsT)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.MainSecurity (BitCodec)
open _root_.ReductionDsl (Comp Env Expr Ty Var atomicE2EOps atomicSig e2eKeyIndTargetIface liftRen)
open _root_.SignalPqxdh (Setup keyIndSpec)

section S_DrRecvPreSem

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}

omit [BitCodec Pt] in
/-- Cast-free evaluation of a lifted pure (`.inl`-op only) e2e expression. -/
private theorem eval_liftE2EExpr_inl {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {t : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)} (e : Expr (drOO ℓ MP) Γ t)
    (hp : ExprOps IsInlE2EOp e) (ρ : Env (liftCtx (Pt := Pt) Γ)) :
    (liftE2EExpr (Pt := Pt) e).eval ρ = (liftPureAtomicExpr (Pt := Pt) e hp).eval ρ := by
  rw [← pureifyExpr_eval _ (isPure_liftE2E e hp), pureifyExpr_liftE2EExpr e hp]

theorem drRecvPre_of_pair {w : ℕ} {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)}
    {epMax W_c : ℕ}
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (gE : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.GhostStT)
    (cE : Expr (drOO ℓ MP) Γ (CryptoVerification.E2E.Costed.B 32))
    (hpair : KESuppNF S ℓ MP w hw A P (.pair (liftE2EExpr gE) (liftE2EExpr cE))
      (fun _ x => GhostSnapWFW epMax x.1 ∧ bLen ℓ Pt x.2 ≤ W_c)) :
    KESuppNF S ℓ MP w hw A P (liftE2EExpr (drRecvPreE gE cE))
      (fun _ y => ∀ v, y = some v →
        Sat (aEnc ℓ Pt) _root_.ReductionDsl.ghostPartsT (ghostSnapPartsShpW epMax) v.1 ∧
        bLen ℓ Pt v.2.2.2.2.1 ≤ W_c ∧ bLen ℓ Pt v.2.2.2.2.2 ≤ W_c) := by
  refine HaltedKindKSuppExpr.KESuppNF.letE_qFreeBody hpair rfl ?_
  rintro ρ ⟨g, c⟩ _ ⟨hg, hc⟩ v hv
  rw [eval_liftE2EExpr_inl _ (by
    simp [ExprOps, IsInlE2EOp, Computational.Proofs.E2E.Dsl.TablesHonest.e2ePureOp,
      Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpVer,
      Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpRemId,
      Computational.Proofs.E2E.Dsl.DrSessionSimHooks.sessionVersionEffE,
      Expr.v0, Expr.v1, Expr.v2])] at hv
  simp only [liftPureAtomicExpr, liftPureAtomicOp, mkPureOp, Expr.eval,
    Computational.Proofs.E2E.Dsl.TablesHonest.e2ePureOp,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpVer,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpRemId,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.sessionVersionEffE,
    Expr.v0, Expr.v1, Expr.v2,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, Env.get] at hv
  rcases hpx : _root_.ReductionDsl.AtomicPureOp.eval ℓ Pt .signalMsgParse c with
    _ | ⟨hdr, ct, pq, addr⟩
  · simp [hpx] at hv
  · have hsum := signalMsgParse_eval_sum_le ℓ Pt c hpx
    simp only [hpx] at hv
    have h1 := aEnc_bytes_length ℓ Pt 32 c
    have h2 := aEnc_bytes_length ℓ Pt 32 ct
    have h3 := aEnc_bytes_length ℓ Pt 32 pq
    split_ifs at hv <;> (try split at hv) <;> (try cases hv) <;>
    · refine ⟨ghostSnapWFW_sat_parts hg, ?_, ?_⟩ <;>
      · simp only [bLen] at hc ⊢
        omega

/-- `pair` with the conjunction post (thin wrapper over the canonical
`HaltedKindKSuppCong.KESuppNF.pair`). -/
theorem kESuppNF_pair {w : ℕ} {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    {ea : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ a}
    {eb : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ b}
    {Ra : Env Γ → a.denote → Prop} {Rb : Env Γ → b.denote → Prop}
    (ha : KESuppNF S ℓ MP w hw A P ea Ra) (hb : KESuppNF S ℓ MP w hw A P eb Rb) :
    KESuppNF S ℓ MP w hw A P (.pair ea eb) (fun ρ x => Ra ρ x.1 ∧ Rb ρ x.2) :=
  HaltedKindKSuppCong.KESuppNF.pair ha hb fun _ _ _ _ hx hy => ⟨hx, hy⟩

/-- **`DrRecvPreSemNF`** (P3b-3). -/
theorem drRecvPreSemNF (w : ℕ) (hw : 0 < w) (A : AnsPred (compKindIface S ℓ Pt MP w hw)) :
    DrRecvPreSemNF S ℓ Pt MP w hw A :=
  fun _ W_c _ _ _ gE cE hg hc => drRecvPre_of_pair (W_c := W_c) gE cE (kESuppNF_pair hg hc)

end S_DrRecvPreSem

section S_DrRecvFinishSem

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}

/-- Trivial post. -/
private theorem hT {w : ℕ} {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)}
    {Γ : List (Ty (_root_.ReductionDsl.atomicSig ℓ Pt))} {t : Ty (_root_.ReductionDsl.atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    (e : Expr (_root_.ReductionDsl.atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t) :
    KESuppNF S ℓ MP w hw A P e (fun _ _ => True) := fun _ _ _ _ => trivial

/-- **`DrRecvFinishSemNF`** (P3b-3). -/
theorem drRecvFinishSemNF (w : ℕ) (hw : 0 < w) (A : AnsPred (compKindIface S ℓ Pt MP w hw)) :
    DrRecvFinishSemNF S ℓ Pt MP w hw A :=
  fun epMax _ hep _ _ _ _ remIdE msgCtrE _ _ _ _ hc hp hct hmid hco hpq => by
  have hpair := kESuppNF_pair (kESuppNF_pair hc hp)
    (kESuppNF_pair (kESuppNF_pair (hT (liftE2EExpr (Pt := Pt) remIdE))
      (kESuppNF_pair (hT (liftE2EExpr (Pt := Pt) msgCtrE)) hct))
      (kESuppNF_pair hmid (kESuppNF_pair hco hpq)))
  refine HaltedKindKSuppExpr.KESuppNF.letE hpair ?_
  refine HaltedKindKSuppExpr.KESuppNF.letE (Ra := fun _ _ => True) (hT _) ?_
  refine HaltedKindKSupp.KESuppNF.ite_nq _ _ _ rfl (Rc := fun _ _ => True) (hT _) ?_
    (HaltedKindKSuppExpr.KESuppNF.none fun _ _ v hv => nomatch hv)
  refine HaltedKindKSupp.KESuppNF.caseOpt_nq _ _ _ rfl (Re := fun _ _ => True) (hT _)
    (HaltedKindKSuppExpr.KESuppNF.none fun _ _ v hv => nomatch hv) ?_
  refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl ?_
  intro ρ hP
  match ρ, hP with
  | .cons pt (.cons mks (.cons top ρ)), ⟨⟨⟨⟨_, ⟨⟨_, hp'⟩, ⟨_, hmid', hco', hpq'⟩⟩⟩, _⟩, _⟩, _⟩ =>
    intro v hv
    rw [eval_liftE2EExpr_inl _ (by
      simp [ExprOps, IsInlE2EOp, Computational.Proofs.E2E.Dsl.TablesHonest.e2ePureOp,
        Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpMk,
        Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpIsB,
        Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpVer,
        Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpLocId,
        Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpRemId,
        Expr.v0, Expr.v2])] at hv
    simp only [liftPureAtomicExpr, liftPureAtomicOp, mkPureOp, Expr.eval,
      Computational.Proofs.E2E.Dsl.TablesHonest.e2ePureOp,
      Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpMk,
      Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpIsB,
      Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpVer,
      Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpLocId,
      Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpRemId,
      Expr.v0, Expr.v2,
      Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, Env.get,
      Option.some.injEq] at hv
    subst hv
    refine ⟨drRecvJoin_wfW hep _ hp' _ hmid' _ hco' _ hpq', hmid'.2.2.1, ?_⟩
    exact Nat.succ_le_of_lt (BitVec.isLt _)

end S_DrRecvFinishSem

section S_DrReceiveSem

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}

private theorem get_zero_hd {S0 : _root_.ReductionDsl.Sig} {Γ0 : List (Ty S0)} {t0 : Ty S0}
    (ρ : Env (t0 :: Γ0)) : ρ.get .zero = envHd ρ := by
  cases ρ; rfl

private theorem get_succ_tl {S0 : _root_.ReductionDsl.Sig} {Γ0 : List (Ty S0)} {t0 u0 : Ty S0}
    (ρ : Env (u0 :: Γ0)) (v : _root_.ReductionDsl.Var Γ0 t0) :
    ρ.get (.succ v) = (envTl ρ).get v := by
  cases ρ; rfl

/-- **`DrReceiveSemNF`** from the three helper stage statements (P3b-3). -/
theorem drReceiveSemNF_of {w : ℕ} {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)}
    (hCS : DrRecvChainSetupSemNF S ℓ Pt MP w hw A) (hCo : DrRecvConsumeSemNF S ℓ Pt MP w hw A)
    (hSp : DrSpqrRecvSemNF S ℓ Pt MP w hw A) :
    DrReceiveSemNF S ℓ Pt MP w hw A := by
  intro epMax W_c hep Γ P e he
  refine HaltedKindKSupp.KSuppNF.bind he ?_
  -- Pre
  refine HaltedKindKSuppCong.KSuppNF.caseOpt
    (drRecvPreSemNF w hw A epMax W_c (by omega) (_ :: Γ) _ (.fst .v0) (.fst (.snd .v0))
      (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ h => ?_)
      (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ h => ?_))
    (HaltedKindKSuppExpr.KESuppNF.none fun _ _ v hv => nomatch hv) ?_
  · match ρ, h with
    | .cons _ _, ⟨_, hx, _⟩ => exact hx
  · match ρ, h with
    | .cons _ _, ⟨_, _, hx⟩ => exact hx
  -- ChainSetup
  refine HaltedKindKSuppCong.KSuppNF.caseOpt
    (hCS epMax hep (_ :: _ :: Γ) _ (.fst .v0) (.fst (.snd (.snd .v0))) (.snd (.snd .v1))
      (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ h => ?_)
      (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial))
    (HaltedKindKSuppExpr.KESuppNF.none fun _ _ v hv => nomatch hv) ?_
  · match ρ, h with
    | .cons _ (.cons _ _), ⟨_, hpre⟩ => exact (hpre _ rfl).1
  -- Consume
  refine HaltedKindKSupp.KSuppNF.bind
    (hCo (_ :: _ :: _ :: Γ) _ (.fst (.snd (.snd .v1))) (.fst (.snd (.snd (.snd .v1))))
      (.fst (.snd (.snd (.snd (.fst .v0))))) (.snd .v0)
      (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
      (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ h => ?_)
      (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ h => ?_)) ?_
  · match ρ, h with
    | .cons _ (.cons _ (.cons _ _)), ⟨_, hch⟩ => exact (hch _ rfl).1.1
  · match ρ, h with
    | .cons _ (.cons _ (.cons _ _)), ⟨_, hch⟩ => exact (hch _ rfl).2
  refine HaltedKindKSuppCong.KSuppNF.caseOpt
    (HaltedKindKSuppExpr.KESuppNF.of_qFree (R := fun ρ y => y = envHd ρ) rfl
      fun ρ _ => ?_)
    (HaltedKindKSuppExpr.KESuppNF.none fun _ _ v hv => nomatch hv) ?_
  · match ρ with
    | .cons _ _ => rfl
  -- SpqrRecv
  refine HaltedKindKSupp.KSuppNF.bind
    (hSp (_ :: _ :: _ :: _ :: _ :: Γ) _ _
      (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ h => ?_)) ?_
  · match ρ, h with
    | .cons _ (.cons _ (.cons _ (.cons pre (.cons _ _)))), ⟨⟨⟨⟨_, hpre⟩, _⟩, _⟩, _⟩ =>
      exact (hpre pre rfl).1.2.2.2.2.2.2.2.2.2.2.2.2
  refine HaltedKindKSuppCong.KSuppNF.caseOpt
    (HaltedKindKSuppExpr.KESuppNF.of_qFree (R := fun ρ y => y = envHd ρ) rfl
      fun ρ _ => ?_)
    (HaltedKindKSuppExpr.KESuppNF.none fun _ _ v hv => nomatch hv) ?_
  · match ρ with
    | .cons _ _ => rfl
  -- Finish
  refine HaltedKindKSuppCong.KSuppNF.ret
    (drRecvFinishSemNF w hw A epMax W_c hep _ _
      (.fst (.snd (.var (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
      (.fst (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))
      (.fst (.snd (.var (.succ (.succ (.succ (.succ (.succ .zero))))))))
      (.fst (.snd (.snd (.snd (.var (.succ (.succ (.succ (.succ (.succ .zero))))))))))
      (.fst (.snd (.snd (.snd (.snd (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
      (.fst (.var (.succ (.succ (.succ (.succ .zero))))))
      .v2 .v0
      (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ h => ?_)
      (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ h => ?_)
      (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ h => ?_)
      (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ h => ?_)
      (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ h => ?_)
      (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ h => ?_))
  · match ρ, h with
    | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ _)))))),
      ⟨⟨⟨⟨⟨⟨⟨_, hin⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ => exact hin.2
  · match ρ, h with
    | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons pre (.cons _ _)))))),
      ⟨⟨⟨⟨⟨⟨⟨_, _⟩, hpre⟩, _⟩, _⟩, _⟩, _⟩, _⟩ =>
      have h1 := (hpre pre rfl).1
      exact h1
  · simp only [Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.liftE2EExpr, Expr.eval,
      Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar]
    simp only [get_succ_tl, get_zero_hd]
    exact (h.1.1.1.1.1.2 _ rfl).2.1
  · simp only [Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.liftE2EExpr, Expr.eval,
      Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar]
    simp only [get_succ_tl, get_zero_hd]
    exact (h.1.1.1.1.2 _ rfl).1
  · simp only [Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.liftE2EExpr, Expr.eval, Expr.v2,
      Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar]
    simp only [get_succ_tl, get_zero_hd]
    exact h.1.1.1.2 _ h.1.1.2.symm
  · simp only [Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.liftE2EExpr, Expr.eval, Expr.v0,
      Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar]
    simp only [get_zero_hd]
    exact h.1.2 _ h.2.symm

end S_DrReceiveSem

section S_DrSpqrRecvSem

section Walk

variable {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
  {MP : ModelPrimArgs ℓ Pt} {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)}

/-- Unconditional guarded-support fact on a lifted e2e coin computation: on every environment,
every guarded-support result of the lowered program satisfies `R`. -/
private def SuppL (S : Setup) (ℓ w : ℕ) {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw : 0 < w) (A : AnsPred (compKindIface S ℓ Pt MP w hw))
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {t : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)}
    (c : Comp (drOO ℓ MP) (drIe ℓ) Γ t) (R : (liftTy (Pt := Pt) t).denote → Prop) : Prop :=
  ∀ ρ, ∀ y ∈ gsupp (compKindIface S ℓ Pt MP w hw) A
      (wireEval (lowerKindC S ℓ MP w hw (liftDrC S ℓ MP c)) ρ), R y

private theorem suppL_bind {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {a t : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)}
    {R : (liftTy (Pt := Pt) t).denote → Prop}
    (m : Comp (drOO ℓ MP) (drIe ℓ) Γ a) (k : Comp (drOO ℓ MP) (drIe ℓ) (a :: Γ) t)
    (hk : SuppL S ℓ w MP hw A k R) :
    SuppL S ℓ w MP hw A (.bind m k) R := by
  intro ρ y hy
  obtain ⟨x, -, hy⟩ := mem_gsupp_bind
    (oa := wireEval (lowerKindC S ℓ MP w hw (liftDrC S ℓ MP m)) ρ)
    (f := fun x => wireEval (lowerKindC S ℓ MP w hw (liftDrC S ℓ MP k)) (.cons x ρ))
    hy
  exact hk _ y hy

private theorem suppL_ite {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {t : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)}
    {R : (liftTy (Pt := Pt) t).denote → Prop}
    (b : Expr (drOO ℓ MP) Γ .bool) (c d : Comp (drOO ℓ MP) (drIe ℓ) Γ t)
    (hb : ExprOps IsInlE2EOp b)
    (hc : SuppL S ℓ w MP hw A c R) (hd : SuppL S ℓ w MP hw A d R) :
    SuppL S ℓ w MP hw A (.ite b c d) R := by
  intro ρ y hy
  have heq := lowerKindC_ite_pure S ℓ MP w hw (liftE2EExpr (Pt := Pt) b)
    (liftDrC S ℓ MP c) (liftDrC S ℓ MP d) (isPure_liftE2E b hb)
  change y ∈ gsupp _ _ (wireEval (lowerKindC S ℓ MP w hw
    (.ite (liftE2EExpr (Pt := Pt) b) (liftDrC S ℓ MP c) (liftDrC S ℓ MP d))) ρ) at hy
  rw [heq] at hy
  simp only [wireEval] at hy
  split at hy
  · exact hc ρ y hy
  · exact hd ρ y hy

private theorem suppL_caseOpt {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {a t : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)}
    {R : (liftTy (Pt := Pt) t).denote → Prop}
    (e : Expr (drOO ℓ MP) Γ (.opt a)) (n : Comp (drOO ℓ MP) (drIe ℓ) Γ t)
    (s : Comp (drOO ℓ MP) (drIe ℓ) (a :: Γ) t)
    (he : ExprOps IsInlE2EOp e)
    (hn : SuppL S ℓ w MP hw A n R) (hs : SuppL S ℓ w MP hw A s R) :
    SuppL S ℓ w MP hw A (.caseOpt e n s) R := by
  intro ρ y hy
  have heq := lowerKindC_caseOpt_pure S ℓ MP w hw (liftE2EExpr (Pt := Pt) e)
    (liftDrC S ℓ MP n) (liftDrC S ℓ MP s) (isPure_liftE2E e he)
  change y ∈ gsupp _ _ (wireEval (lowerKindC S ℓ MP w hw
    (.caseOpt (liftE2EExpr (Pt := Pt) e) (liftDrC S ℓ MP n) (liftDrC S ℓ MP s))) ρ) at hy
  rw [heq] at hy
  simp only [wireEval] at hy
  split at hy
  · exact hn ρ y hy
  · exact hs _ y hy

private theorem suppL_ret {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {t : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)}
    {R : (liftTy (Pt := Pt) t).denote → Prop}
    (e : Expr (drOO ℓ MP) Γ t) (he : ExprOps IsInlE2EOp e)
    (h : ∀ ρ, R ((liftE2EExpr (Pt := Pt) e).eval ρ)) :
    SuppL S ℓ w MP hw A (.ret e) R := by
  intro ρ y hy
  change y ∈ gsupp _ _ (wireEval (lowerKindE S ℓ MP w hw
    (liftE2EExpr (Pt := Pt) e)) ρ) at hy
  rw [lowerKindE_pure S ℓ MP w hw _ (isPure_liftE2E e he)] at hy
  have hy' := mem_gsupp_pure hy
  rw [hy', pureifyExpr_eval]
  exact h ρ

/-- The receive output predicate: every `some` pq state is tight. -/
private abbrev RPq (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (y : (liftTy (Pt := Pt) (.opt (.prod (CryptoVerification.E2E.Costed.B 32)
      (.opt CryptoVerification.E2E.Costed.BV256)) :
      Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))).denote) : Prop :=
  ∀ v, y = some v → PqTightK ℓ Pt v.1

private theorem suppL_none {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))} :
    SuppL S ℓ w MP hw A
      (.ret (Γ := Γ) (.none : Expr (drOO ℓ MP) Γ (.opt (.prod (CryptoVerification.E2E.Costed.B 32)
        (.opt CryptoVerification.E2E.Costed.BV256)))))
      (RPq ℓ Pt) :=
  suppL_ret _ trivial (fun _ _ hv => nomatch hv)

private theorem pqTightK_nil : PqTightK ℓ Pt ([] : List (BitVec 8)) := by
  refine ⟨by show (_ + 31) / 32 ≤ 11000; simp, ?_⟩
  show (aEnc ℓ Pt (.bytes 32) []).length ≤ 9 * 352000 + 1
  rw [aEnc_bytes_length]; simp

private theorem pqTightK_join (p) :
    PqTightK ℓ Pt (_root_.ReductionDsl.spqrJoinEval (ℓ := ℓ) (Pt := Pt) p) := by
  have hlen : (_root_.ReductionDsl.spqrJoinEval (ℓ := ℓ) (Pt := Pt) p).length ≤
      352000 := List.length_take_le (32 * 11000) _
  refine ⟨by show (_ + 31) / 32 ≤ 11000; omega, ?_⟩
  show (aEnc ℓ Pt (.bytes 32) _).length ≤ 9 * 352000 + 1
  rw [aEnc_bytes_length]; omega

/-- `spqrStateJoin` leaf: `some (join X, Y)`. -/
private theorem suppL_join {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (X : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.spqrStatePartsT)
    (Y : Expr (drOO ℓ MP) Γ (.opt CryptoVerification.E2E.Costed.BV256))
    (hX : ExprOps IsInlE2EOp X) (hY : ExprOps IsInlE2EOp Y) :
    SuppL S ℓ w MP hw A
      (.ret (.some (.pair (e2ePureOp .spqrStateJoin X) Y))) (RPq ℓ Pt) :=
  suppL_ret _ ⟨⟨trivial, hX⟩, hY⟩ (fun ρ v hv => by
    have hv' : some ((liftE2EExpr (Pt := Pt) (e2ePureOp .spqrStateJoin X)).eval ρ,
        (liftE2EExpr (Pt := Pt) Y).eval ρ) = some v := hv
    obtain rfl := Option.some.inj hv'
    exact pqTightK_join _)

/-- Empty-literal leaf: `some (bytesLit 32 [], none)`. -/
private theorem suppL_lit {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))} :
    SuppL S ℓ w MP hw A
      (.ret (.some (.pair (e2ePureOp (Γ := Γ) (.bytesLit 32 []) .unit)
        (.none : Expr (drOO ℓ MP) Γ (.opt CryptoVerification.E2E.Costed.BV256)))))
      (RPq ℓ Pt) :=
  suppL_ret _ ⟨⟨trivial, trivial⟩, trivial⟩ (fun ρ v hv => by
    have hv' : some ((liftE2EExpr (Pt := Pt)
        (e2ePureOp (Γ := Γ) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
          (encT := MP.sp.encT) (.bytesLit 32 []) .unit)).eval ρ,
        (none : Option (BitVec 256))) = some v := hv
    obtain rfl := Option.some.inj hv'
    exact pqTightK_nil)

private theorem suppL_greater {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (parts : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.spqrStatePartsT)
    (msgIdx : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.U32) :
    SuppL S ℓ w MP hw A (spqrRecvGreaterComp (drIe ℓ) parts msgIdx) (RPq ℓ Pt) := by
  unfold spqrRecvGreaterComp
  refine suppL_bind _ _ (suppL_bind _ _ (suppL_caseOpt _ _ _ trivial suppL_none
    (suppL_bind _ _ (suppL_caseOpt _ _ _ trivial suppL_none (suppL_join _ _ ?_ ?_)))))
  all_goals simp [ExprOps, Expr.v0, Expr.v4]

private theorem suppL_v1Body {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (stateParts : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.spqrStatePartsT)
    (msgEp : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.U64)
    (msgIdx : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.U32)
    (msgRem : Expr (drOO ℓ MP) Γ (CryptoVerification.E2E.Costed.B 32)) :
    SuppL S ℓ w MP hw A (spqrRecvV1BodyComp (drIe ℓ) stateParts msgEp msgIdx msgRem)
      (RPq ℓ Pt) := by
  unfold spqrRecvV1BodyComp
  refine suppL_bind _ _ (suppL_caseOpt _ _ _ ?_ suppL_lit
    (suppL_bind _ _ (suppL_caseOpt _ _ _ ?_ suppL_none
      (suppL_bind _ _ (suppL_caseOpt _ _ _ trivial suppL_none (suppL_join _ _ ?_ ?_))))))
  all_goals simp [ExprOps, Expr.v0, Expr.v2]

private theorem suppL_spqrRecv {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (e : Expr (drOO ℓ MP) Γ
      (.prod (CryptoVerification.E2E.Costed.B 32) (CryptoVerification.E2E.Costed.B 32))) :
    SuppL S ℓ w MP hw A (spqrRecvComp (drIe ℓ) e) (RPq ℓ Pt) := by
  unfold spqrRecvComp
  refine suppL_bind _ _ (suppL_caseOpt _ _ _ ?_ suppL_none
    (suppL_caseOpt _ _ _ ?_ suppL_none
      (suppL_bind _ _ (suppL_ite _ _ _ ?_ suppL_none (suppL_ite _ _ _ ?_ suppL_none
        (suppL_ite _ _ _ ?_ suppL_lit (suppL_ite _ _ _ ?_ (suppL_greater _ _)
          (suppL_bind _ _ (suppL_caseOpt _ _ _ trivial suppL_none (suppL_v1Body _ _ _ _))))))))))
  all_goals simp [ExprOps, IsInlE2EOp, e2ePureOp, Expr.v0, Expr.v1, Expr.v2]

end Walk

/-- **`DrSpqrRecvSemNF`** (H-C): every `some` output pq state of the lowered `spqrRecvComp` is
tight (`PqTightK`), for every answer admitted by `A` (any answer predicate). The input
precondition is not needed. -/
theorem drSpqrRecvSemNF (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w) (A : AnsPred (compKindIface S ℓ Pt MP w hw)) :
    DrSpqrRecvSemNF S ℓ Pt MP w hw A := by
  intro Γ P e _ ρ _ y hy
  exact suppL_spqrRecv (S := S) (hw := hw) (A := A) e ρ y hy

end S_DrSpqrRecvSem

section S_DrRecvChainSetupSem

/-! ## §1. List facts for the fold-based combinators -/

section Folds

/-- The `drop1BE` fold returns the list and its tail. -/
private theorem foldr_drop1 {α : Type} :
    ∀ l : List α,
      l.foldr (fun x (acc : List α × List α) => (x :: acc.1, acc.1)) ([], []) = (l, l.drop 1)
  | [] => rfl
  | x :: xs => by rw [List.foldr_cons, foldr_drop1 xs]; rfl

/-- A right fold whose step keeps the second slot or sets it to the current element returns
the initial slot or an element of the list. -/
private theorem foldr_slot_mem {α β : Type} (g : α → β × α → β × α)
    (hg : ∀ x acc, (g x acc).2 = x ∨ (g x acc).2 = acc.2) (z : β × α) :
    ∀ (l : List α) (M : List α), (∀ y ∈ l, y ∈ M) →
      (l.foldr g z).2 = z.2 ∨ (l.foldr g z).2 ∈ M
  | [], _, _ => .inl rfl
  | x :: xs, M, hM => by
    rw [List.foldr_cons]
    rcases hg x (xs.foldr g z) with h | h
    · exact .inr (by rw [h]; exact hM x List.mem_cons_self)
    · rw [h]
      exact foldr_slot_mem g hg z xs M (fun y hy => hM y (List.mem_cons_of_mem x hy))

/-- A right fold whose step keeps the second slot or sets it to the current element stays
below any bound on the initial slot and the list. -/
private theorem foldr_slot_le {β : Type} {g : ℕ → β × ℕ → β × ℕ}
    (hg : ∀ x acc, (g x acc).2 = x ∨ (g x acc).2 = acc.2) (z : β × ℕ) {M : ℕ} (hz : z.2 ≤ M) :
    ∀ (l : List ℕ), (∀ y ∈ l, y ≤ M) → (l.foldr g z).2 ≤ M := by
  intro l hl
  rcases foldr_slot_mem g hg z l l (fun _ h => h) with h | h
  · rw [h]; exact hz
  · exact hl _ h

/-- A right fold whose step keeps the option slot or sets it to the current element returns
`none` or an element of the list. -/
private theorem foldr_optSlot_mem {α β : Type} (g : α → β × Option α → β × Option α)
    (hg : ∀ x acc, (g x acc).2 = some x ∨ (g x acc).2 = acc.2) (z : β × Option α)
    (hz : z.2 = none) :
    ∀ (l : List α) (M : List α), (∀ y ∈ l, y ∈ M) → ∀ r, (l.foldr g z).2 = some r → r ∈ M
  | [], _, _, r, h => by rw [List.foldr_nil, hz] at h; cases h
  | x :: xs, M, hM, r, h => by
    rw [List.foldr_cons] at h
    rcases hg x (xs.foldr g z) with h' | h'
    · rw [h'] at h
      cases h
      exact hM x List.mem_cons_self
    · rw [h'] at h
      exact foldr_optSlot_mem g hg z hz xs M (fun y hy => hM y (List.mem_cons_of_mem x hy)) r h

end Folds

/-! ## §2. Lifted evaluation facts -/

section Lifted

variable {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}

/-- `pushEvict5E` (lifted) keeps at most 5 entries, each from `xs` or equal to `x`. -/
theorem lift_pushEvict5E_spec {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (xs : Expr (drOO ℓ MP) Γ (.list t)) (x : Expr (drOO ℓ MP) Γ t)
    (ρ : Env (liftCtx (Pt := Pt) Γ)) :
    ((liftE2EExpr (Pt := Pt) (pushEvict5E xs x)).eval ρ).length ≤ 5 ∧
      ∀ z ∈ (liftE2EExpr (Pt := Pt) (pushEvict5E xs x)).eval ρ,
        z ∈ (liftE2EExpr (Pt := Pt) xs).eval ρ ∨ z = (liftE2EExpr (Pt := Pt) x).eval ρ := by
  simp only [pushEvict5E, drop1BE, liftE2EExpr, Expr.eval, Expr.v0, Expr.v1, liftVar, Env.get]
  refine ⟨List.length_take_le _ _, fun z hz => ?_⟩
  rcases List.mem_append.mp (List.mem_of_mem_take hz) with h | h
  · left
    split at h
    · exact h
    · rw [foldr_drop1] at h
      exact List.mem_of_mem_take (List.mem_of_mem_drop h)
  · right
    simpa using h

/-- `getDZero5E` (lifted) returns `0` or an entry of `cEps`, so any bound on `cEps` bounds it. -/
theorem lift_getDZero5E_le {Γ : List (Ty (e2eSig ℓ))}
    (cEps : Expr (drOO ℓ MP) Γ (.list .nat)) (idx : Expr (drOO ℓ MP) Γ .nat)
    (ρ : Env (liftCtx (Pt := Pt) Γ)) {M : ℕ}
    (hle : ∀ e ∈ (liftE2EExpr (Pt := Pt) cEps).eval ρ, e ≤ M) :
    (liftE2EExpr (Pt := Pt) (getDZero5E cEps idx)).eval ρ ≤ M := by
  simp only [getDZero5E, liftE2EExpr, Expr.eval, Expr.v0, Expr.v1, liftVar, Env.get]
  split
  · refine foldr_slot_le (fun x acc => ?_) _ (Nat.zero_le M) _
      (fun y hy => hle y (List.mem_of_mem_take (List.mem_of_mem_take hy)))
    split <;> simp
  · exact Nat.zero_le M

/-- A chain found by `findChainWithIdx5E` (lifted) is an element of `rcs`. -/
theorem lift_findChain_mem {Γ : List (Ty (e2eSig ℓ))}
    (rcs : Expr (drOO ℓ MP) Γ (.list drRecvChainT)) (th : Expr (drOO ℓ MP) Γ PK)
    (ρ : Env (liftCtx (Pt := Pt) Γ)) (r)
    (h : ((liftE2EExpr (Pt := Pt) (findChainWithIdx5E rcs th)).eval ρ).2 = some r) :
    r ∈ (liftE2EExpr (Pt := Pt) rcs).eval ρ := by
  simp only [findChainWithIdx5E, liftE2EExpr, Expr.eval, Expr.v0, Expr.v1, Expr.v2, liftVar,
    Env.get] at h
  exact foldr_optSlot_mem _ (fun x acc => by split <;> simp) _ rfl _ _
    (fun y hy => List.mem_of_mem_take hy) r h

theorem sat_pk_anyK [BitCodec Pt] (x : PublicKey) :
    Sat (aEnc ℓ Pt) (_root_.ReductionDsl.PK (ℓ := ℓ) (Pt := Pt)) (2, 256) x :=
  ⟨le_rfl, by change (BitCodec.encode x).length ≤ 256; rw [pk_len]⟩

theorem sat_drRcK_of_len [BitCodec Pt] (rc : (_root_.ReductionDsl.drRecvChainT (ℓ := ℓ) (Pt := Pt)).denote)
    (h : rc.2.2.length ≤ 2000) :
    Sat (aEnc ℓ Pt) _root_.ReductionDsl.drRecvChainT (drRcShpK ℓ Pt) rc := by
  obtain ⟨pk, o, l⟩ := rc
  refine ⟨sat_pk_anyK pk, ?_, h, fun mk _ => ⟨sat_bv256_anyK mk.1, sat_u32_anyK mk.2⟩⟩
  cases o with
  | none => trivial
  | some ck => exact ⟨sat_bv256_anyK ck.1, sat_u32_anyK ck.2⟩

end Lifted

/-! ## §3. Guarded support of lowered expressions -/

section KG

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt} {w : ℕ}
  {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)}

/-- Guarded wire support of the lowered expression `e` at `ρ`. A plain `def`, so unification
never unfolds it into `lowerKindE` (whose `qFree` test would be reduced on concrete syntax). -/
def KG (S : Setup) (ℓ : ℕ) {Pt : Type} [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt) (w : ℕ)
    (hw : 0 < w) (A : AnsPred (compKindIface S ℓ Pt MP w hw))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t) (ρ : Env Γ) :
    Set t.denote :=
  gsupp (compKindIface S ℓ Pt MP w hw) A (wireEval (lowerKindE S ℓ MP w hw e) ρ)

/-- Read a `KESuppNF` triple at a guarded support point. -/
theorem kg_of_nf {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t}
    {P : Env Γ → Prop} {R : Env Γ → t.denote → Prop} (h : KESuppNF S ℓ MP w hw A P e R)
    {ρ : Env Γ} (hP : P ρ) {y : t.denote} (hy : y ∈ KG S ℓ MP w hw A e ρ) : R ρ y := by
  unfold KG at hy
  exact (kESuppNF_iff_cSuppNF.1 h) ρ hP y hy

/-- Build a `KESuppNF` triple from guarded support points. -/
theorem kg_to_nf {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t}
    {P : Env Γ → Prop} {R : Env Γ → t.denote → Prop}
    (h : ∀ ρ, P ρ → ∀ y ∈ KG S ℓ MP w hw A e ρ, R ρ y) : KESuppNF S ℓ MP w hw A P e R :=
  kESuppNF_iff_cSuppNF.2 fun ρ hP y hy => h ρ hP y (by unfold KG; exact hy)

theorem mem_gsupp_pure_self {α : Type} (a : α) :
    a ∈ gsupp (compKindIface S ℓ Pt MP w hw) A
      (pure a : OracleComp (unifSpec + _root_.Computational.Proofs.WordRAM.Compile.Interface.wireSpec
        (compKindIface S ℓ Pt MP w hw)) α) := by
  simp [gsupp]

/-- A pure expression has guarded support `{e.eval ρ}`. -/
theorem kg_pure {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t}
    (hp : ExprOps IsPureE2EOp e) {ρ : Env Γ} {y : t.denote} :
    y ∈ KG S ℓ MP w hw A e ρ ↔ y = e.eval ρ := by
  unfold KG
  rw [lowerKindE_pure S ℓ MP w hw e hp]
  dsimp only [wireEval]
  rw [pureifyExpr_eval]
  exact ⟨mem_gsupp_pure, fun h => h ▸ mem_gsupp_pure_self _⟩

/-- `letE`: a support point comes from a support point of the bound expression. -/
theorem kg_letE {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {ea : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ a}
    {eb : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (a :: Γ) b}
    {ρ : Env Γ} {y : b.denote} (hy : y ∈ KG S ℓ MP w hw A (.letE ea eb) ρ) :
    ∃ x ∈ KG S ℓ MP w hw A ea ρ, y ∈ KG S ℓ MP w hw A eb (.cons x ρ) := by
  by_cases hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.letE ea eb) = true
  · have hp := isPureE2EOp_of_qFree (keyIndSpec S) MP _ hq
    rw [kg_pure hp] at hy
    exact ⟨ea.eval ρ, (kg_pure hp.1).2 rfl, (kg_pure hp.2).2 hy⟩
  · unfold KG at hy
    rw [lowerKindE_letE_nq S ℓ MP w hw ea eb (Bool.eq_false_iff.2 hq)] at hy
    exact mem_gsupp_bind hy

/-- `pair`: both components are support points. -/
theorem kg_pair {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {ea : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ a}
    {eb : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ b}
    {ρ : Env Γ} {y : (Ty.prod a b).denote} (hy : y ∈ KG S ℓ MP w hw A (.pair ea eb) ρ) :
    y.1 ∈ KG S ℓ MP w hw A ea ρ ∧ y.2 ∈ KG S ℓ MP w hw A eb ρ := by
  by_cases hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.pair ea eb) = true
  · have hp := isPureE2EOp_of_qFree (keyIndSpec S) MP _ hq
    rw [kg_pure hp] at hy
    subst hy
    exact ⟨(kg_pure hp.1).2 rfl, (kg_pure hp.2).2 rfl⟩
  · unfold KG at hy
    rw [lowerKindE_pair_nq S ℓ MP w hw ea eb (Bool.eq_false_iff.2 hq)] at hy
    obtain ⟨x, hx, hy⟩ := mem_gsupp_bind hy
    obtain ⟨z, hz, hy⟩ := mem_gsupp_bind hy
    have hy' := mem_gsupp_pure hy
    have hwk : wireEval (lowerKindE S ℓ MP w hw eb).wk1 (Env.cons x ρ) =
        wireEval (lowerKindE S ℓ MP w hw eb) ρ :=
      wireEval_renameM _ _ ρ _ (fun _ _ => rfl)
    rw [hwk] at hz
    subst hy'
    exact ⟨hx, hz⟩

/-- `caseOpt`: a support point comes from a support point of the scrutinee and the matching
branch. -/
theorem kg_caseOpt {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {ee : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.opt a)}
    {en : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t}
    {es : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (a :: Γ) t}
    {ρ : Env Γ} {y : t.denote} (hy : y ∈ KG S ℓ MP w hw A (.caseOpt ee en es) ρ) :
    ∃ o ∈ KG S ℓ MP w hw A ee ρ,
      (o = none ∧ y ∈ KG S ℓ MP w hw A en ρ) ∨
      ∃ v, o = some v ∧ y ∈ KG S ℓ MP w hw A es (.cons v ρ) := by
  by_cases hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.caseOpt ee en es) = true
  · have hp := isPureE2EOp_of_qFree (keyIndSpec S) MP _ hq
    rw [kg_pure hp] at hy
    refine ⟨ee.eval ρ, (kg_pure hp.1).2 rfl, ?_⟩
    dsimp only [Expr.eval] at hy
    cases hx : ee.eval ρ with
    | none =>
        rw [hx] at hy
        exact .inl ⟨rfl, (kg_pure hp.2.1).2 hy⟩
    | some v =>
        rw [hx] at hy
        exact .inr ⟨v, rfl, (kg_pure hp.2.2).2 hy⟩
  · unfold KG at hy
    rw [lowerKindE_caseOpt_nq S ℓ MP w hw ee en es (Bool.eq_false_iff.2 hq)] at hy
    obtain ⟨o, ho, hy⟩ := mem_gsupp_bind hy
    refine ⟨o, ho, ?_⟩
    cases o with
    | none =>
        have hwk : wireEval (lowerKindE S ℓ MP w hw en).wk1 (Env.cons (t := Ty.opt a) none ρ) =
            wireEval (lowerKindE S ℓ MP w hw en) ρ :=
          wireEval_renameM _ _ ρ _ (fun _ _ => rfl)
        refine .inl ⟨rfl, ?_⟩
        unfold KG
        rw [← hwk]
        exact hy
    | some v =>
        have hwk : wireEval ((lowerKindE S ℓ MP w hw es).renameM
              (_root_.ReductionDsl.liftRen (fun ⦃_⦄ v => Var.succ v)))
              (Env.cons (t := a) v (Env.cons (t := Ty.opt a) (some v) ρ)) =
            wireEval (lowerKindE S ℓ MP w hw es) (Env.cons (t := a) v ρ) :=
          wireEval_renameM _ _ (Env.cons (t := a) v ρ) _ (fun _ x => by cases x <;> rfl)
        refine .inr ⟨v, rfl, ?_⟩
        unfold KG
        rw [← hwk]
        exact hy

end KG

/-! ## §4. Lifted support rules -/

section KGLift

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt} {w : ℕ}
  {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)}

private theorem kg_pure_lift {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    {e : Expr (drOO ℓ MP) Γ t} (hp : ExprOps IsInlE2EOp e) {ρ : Env (liftCtx (Pt := Pt) Γ)}
    {y : (liftTy (Pt := Pt) t).denote} :
    y ∈ KG S ℓ MP w hw A (liftE2EExpr e) ρ ↔ y = (liftE2EExpr e).eval ρ :=
  kg_pure (isPure_liftE2E e hp)

theorem kg_letE_lift {Γ : List (Ty (e2eSig ℓ))} {a b : Ty (e2eSig ℓ)}
    {ea : Expr (drOO ℓ MP) Γ a} {eb : Expr (drOO ℓ MP) (a :: Γ) b}
    {ρ : Env (liftCtx (Pt := Pt) Γ)} {y : (liftTy (Pt := Pt) b).denote}
    (hy : y ∈ KG S ℓ MP w hw A (liftE2EExpr (.letE ea eb)) ρ) :
    ∃ x ∈ KG S ℓ MP w hw A (liftE2EExpr ea) ρ,
      y ∈ KG S ℓ MP w hw A (liftE2EExpr eb) (.cons x ρ) :=
  kg_letE hy

theorem kg_pair_lift {Γ : List (Ty (e2eSig ℓ))} {a b : Ty (e2eSig ℓ)}
    {ea : Expr (drOO ℓ MP) Γ a} {eb : Expr (drOO ℓ MP) Γ b}
    {ρ : Env (liftCtx (Pt := Pt) Γ)} {y : (liftTy (Pt := Pt) (.prod a b)).denote}
    (hy : y ∈ KG S ℓ MP w hw A (liftE2EExpr (.pair ea eb)) ρ) :
    y.1 ∈ KG S ℓ MP w hw A (liftE2EExpr ea) ρ ∧ y.2 ∈ KG S ℓ MP w hw A (liftE2EExpr eb) ρ :=
  kg_pair hy

theorem kg_caseOpt_lift {Γ : List (Ty (e2eSig ℓ))} {a t : Ty (e2eSig ℓ)}
    {ee : Expr (drOO ℓ MP) Γ (.opt a)} {en : Expr (drOO ℓ MP) Γ t}
    {es : Expr (drOO ℓ MP) (a :: Γ) t}
    {ρ : Env (liftCtx (Pt := Pt) Γ)} {y : (liftTy (Pt := Pt) t).denote}
    (hy : y ∈ KG S ℓ MP w hw A (liftE2EExpr (.caseOpt ee en es)) ρ) :
    ∃ o ∈ KG S ℓ MP w hw A (liftE2EExpr ee) ρ,
      (o = none ∧ y ∈ KG S ℓ MP w hw A (liftE2EExpr en) ρ) ∨
      ∃ v, o = some v ∧ y ∈ KG S ℓ MP w hw A (liftE2EExpr es) (.cons v ρ) :=
  kg_caseOpt hy

end KGLift

/-! ## §5. The DH step and the chain setup -/

section Main

/- Seal `KG` here. Otherwise `whnf` on a hypothesis `y ∈ KG … (liftE2EExpr e) ρ` (the linter,
the final defeq checks) unfolds `lowerKindE` on the concrete syntax and evaluates `qFree`. -/
attribute [local irreducible] KG

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt} {w : ℕ}
  {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)}

/-- **DH step.** Every `some` result has a well-formed mid at `epMax + 1` and an empty active
skipped list. -/
theorem dhStep_supp {Γ : List (Ty (e2eSig ℓ))} (epMax : ℕ)
    (partsE : Expr (drOO ℓ MP) Γ ghostPartsT) (theirE : Expr (drOO ℓ MP) Γ PK)
    (rcCoinsE : Expr (drOO ℓ MP) Γ BV256) (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hparts : ∀ p ∈ KG S ℓ MP w hw A (liftE2EExpr partsE) ρ,
      Sat (aEnc ℓ Pt) _root_.ReductionDsl.ghostPartsT (ghostSnapPartsShpW epMax) p)
    {y} (hy : y ∈ KG S ℓ MP w hw A (liftE2EExpr (drRecvDhStepE partsE theirE rcCoinsE)) ρ) :
    ∀ v, y = some v → DrMidWFK ℓ Pt (epMax + 1) v.1 ∧ v.2.2.length ≤ 2000 := by
  intro v hv
  simp only [drRecvDhStepE] at hy
  obtain ⟨x, hx, hy⟩ := kg_letE_lift hy
  have hsat := hparts x.1 (kg_pair_lift hx).1
  obtain ⟨o1, -, hy⟩ := kg_caseOpt_lift hy
  rcases hy with ⟨-, hy⟩ | ⟨sc, -, hy⟩
  · replace hy := (kg_pure_lift (by exact trivial)).1 hy; subst hy; cases hv
  obtain ⟨o2, -, hy⟩ := kg_caseOpt_lift hy
  rcases hy with ⟨-, hy⟩ | ⟨p1, -, hy⟩
  · replace hy := (kg_pure_lift (by exact trivial)).1 hy; subst hy; cases hv
  obtain ⟨kp, -, hy⟩ := kg_letE_lift hy
  obtain ⟨o3, -, hy⟩ := kg_caseOpt_lift hy
  rcases hy with ⟨-, hy⟩ | ⟨p2, -, hy⟩
  · replace hy := (kg_pure_lift (by exact trivial)).1 hy; subst hy; cases hv
  rw [kg_pure_lift (by simp [ExprOps, IsInlE2EOp, e2ePureOp, pushEvict5E, drop1BE, gpRcs, gpEp,
    gpCEps, Expr.v0, Expr.v1, Expr.v2, Expr.v3])] at hy
  subst hy
  obtain rfl := Option.some.inj hv
  have hrcs := hsat.2.2.2.2.2.2.2.2.2.2.1
  have hep := hsat.2.2.2.2.2.2.2.1
  have hcEps := hsat.2.2.2.2.2.2.2.2.1
  -- Split the goal and instantiate `lift_pushEvict5E_spec` at explicit arguments, then
  -- normalize both sides with the same `simp only` set: unifying the spec lemma against the
  -- projection-form goal makes `whnf` unfold `liftE2EExpr` through `castExpr` (timeout).
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · have hs := lift_pushEvict5E_spec (Pt := Pt) (MP := MP)
      (gpRcs (Expr.var (.succ (.succ (.succ (.succ .zero))))).fst)
      (.pair (Expr.var (.succ (.succ (.succ (.succ .zero))))).snd.fst
        (.pair (.some (.pair Expr.v2.snd (e2ePureOp (.u32Lit 0#32) .unit))) .nil))
      (Env.cons p2 (Env.cons kp (Env.cons p1 (Env.cons sc
        (Env.cons x ρ)))))
    simp only [liftE2EExpr, Expr.eval] at hs ⊢
    refine ⟨hs.1, fun z hz => ?_⟩
    rcases hs.2 z hz with h | h
    · exact hrcs.2 z h
    · subst h
      exact sat_drRcK_of_len _ (Nat.zero_le _)
  · exact Nat.succ_le_succ hep
  · exact Nat.succ_le_succ hep
  · have hs := lift_pushEvict5E_spec (Pt := Pt) (MP := MP)
      (gpCEps (Expr.var (.succ (.succ (.succ (.succ .zero))))).fst)
      ((gpEp (Expr.var (.succ (.succ (.succ (.succ .zero))))).fst).add (.nat 1))
      (Env.cons p2 (Env.cons kp (Env.cons p1 (Env.cons sc
        (Env.cons x ρ)))))
    simp only [liftE2EExpr, Expr.eval] at hs ⊢
    refine ⟨hs.1, fun z hz => ?_⟩
    rcases hs.2 z hz with h | h
    · exact Nat.le_succ_of_le (hcEps.2 z h)
    · subst h
      exact Nat.succ_le_succ hep
  · exact Nat.zero_le _

/-- **`DrRecvChainSetupSemNF`** (H-A, #66 Track B). -/
theorem drRecvChainSetupSemNF (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w) (A : AnsPred (compKindIface S ℓ Pt MP w hw)) :
    DrRecvChainSetupSemNF S ℓ Pt MP w hw A := by
  intro epMax _ Γ P partsE theirE rcCoinsE hparts _ _
  refine kg_to_nf fun ρ hP y hy v hv => ?_
  simp only [drRecvChainSetupE] at hy
  obtain ⟨x, hx, hy⟩ := kg_letE_lift hy
  have hsat := kg_of_nf hparts hP (kg_pair_lift hx).1
  obtain ⟨f, hf, hy⟩ := kg_letE_lift hy
  rw [kg_pure_lift (by simp [ExprOps, IsInlE2EOp, e2ePureOp, findChainWithIdx5E, gpRcs,
    Expr.v0, Expr.v1, Expr.v2])] at hf
  subst hf
  obtain ⟨o, ho, hy⟩ := kg_caseOpt_lift hy
  replace ho := (kg_pure_lift (by exact trivial)).1 ho
  rcases hy with ⟨-, hy⟩ | ⟨rc, horc, hy⟩
  · exact dhStep_supp epMax _ _ _ _
      (fun p hp => by
        replace hp := (kg_pure_lift (by exact trivial)).1 hp; subst hp; exact hsat) hy v hv
  have hrc := lift_findChain_mem _ _ _ rc (ho.symm.trans horc)
  obtain ⟨o', -, hy⟩ := kg_caseOpt_lift hy
  rcases hy with ⟨-, hy⟩ | ⟨ck, -, hy⟩
  · replace hy := (kg_pure_lift (by exact trivial)).1 hy; subst hy; cases hv
  rw [kg_pure_lift (by simp [ExprOps, getDZero5E, gpRk, gpPrevCtr, gpSc,
    gpRcs, gpEp, gpCEps, Expr.v0, Expr.v1, Expr.v2, Expr.v3])] at hy
  subst hy
  simp only [liftE2EExpr, Expr.eval, Option.some.injEq] at hv
  subst hv
  have hrcs := hsat.2.2.2.2.2.2.2.2.2.2.1
  have hep := hsat.2.2.2.2.2.2.2.1
  have hcEps := hsat.2.2.2.2.2.2.2.2.1
  refine ⟨⟨hrcs, Nat.le_succ_of_le hep,
    lift_getDZero5E_le _ _ _ (fun e he => Nat.le_succ_of_le (hcEps.2 e he)),
    sat_mono (aEnc ℓ Pt) (.list .nat) (5, epMax) (5, epMax + 1) _
      ⟨le_rfl, Nat.le_succ epMax⟩ hcEps⟩, (hrcs.2 rc hrc).2.2.1⟩

end Main

end S_DrRecvChainSetupSem

section S_DrRecvConsumeSem

/-! ## Raw guarded-support algebra on lowered programs -/

section RawAlg

variable {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}
  {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)}

local notation "AOps" => atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
local notation "KI" => e2eKeyIndTargetIface S ℓ Pt
local notation "tbl" => modelRawTbl ℓ Pt (keyIndSpec S) MP

variable (S MP hw A) in
/-- Every guarded-support point of the lowered expression at `ρ` satisfies `R`. -/
def ESupp {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ρ : Env Γ) (e : Expr AOps Γ t) (R : t.denote → Prop) : Prop :=
  ∀ y ∈ gsupp (compKindIface S ℓ Pt MP w hw) A
      (wireEval (lowerKindE S ℓ MP w hw e) ρ), R y

variable (S MP hw A) in
/-- Every guarded-support point of the lowered computation at `ρ` satisfies `R`. -/
def CS {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ρ : Env Γ) (c : Comp AOps KI Γ t) (R : t.denote → Prop) : Prop :=
  ∀ y ∈ gsupp (compKindIface S ℓ Pt MP w hw) A
      (wireEval (lowerKindC S ℓ MP w hw c) ρ), R y

theorem mem_gsupp_pure_self' {S₀ : _root_.ReductionDsl.Sig} {ι : Type} {T : OracleSpec ι}
    {I : _root_.ReductionDsl.Iface S₀ T}
    (A : Computational.Proofs.WordRAM.Compile.Interface.AnsPred I) {α : Type} (a : α) :
    a ∈ gsupp I A (pure a : OracleComp (unifSpec + wireSpec I) α) := by
  simp [gsupp]

theorem wireEval_wk1' {S₀ : _root_.ReductionDsl.Sig} {O : _root_.ReductionDsl.Ops S₀} {ι : Type}
    {T : OracleSpec ι} {I : _root_.ReductionDsl.Iface S₀ T}
    {Γ : List (Ty S₀)} {a t : Ty S₀} (c : Comp O I Γ t) (x : a.denote) (ρ : Env Γ) :
    wireEval (Comp.renameM (fun ⦃_⦄ v => Var.succ v) c : Comp O I (a :: Γ) t) (.cons x ρ) =
      wireEval c ρ :=
  wireEval_renameM c _ ρ (.cons x ρ) (fun ⦃_⦄ _ => rfl)

theorem wireEval_liftRen_succ {S₀ : _root_.ReductionDsl.Sig} {O : _root_.ReductionDsl.Ops S₀}
    {ι : Type} {T : OracleSpec ι} {I : _root_.ReductionDsl.Iface S₀ T}
    {Γ : List (Ty S₀)} {a b t : Ty S₀} (c : Comp O I (b :: Γ) t) (x : a.denote) (y : b.denote)
    (ρ : Env Γ) :
    wireEval (Comp.renameM (liftRen (fun ⦃_⦄ v => Var.succ v)) c : Comp O I (b :: a :: Γ) t)
        (.cons y (.cons x ρ)) = wireEval c (.cons y ρ) :=
  wireEval_renameM c _ (.cons y ρ) (.cons y (.cons x ρ)) (fun ⦃_⦄ v => by cases v <;> rfl)

/-- Pure (`qFree`) expressions: the only support point is the value. -/
theorem eSupp_qFree {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {ρ : Env Γ} {e : Expr AOps Γ t} {R : t.denote → Prop}
    (hq : qFree tbl e = true) :
    ESupp S MP hw A ρ e R ↔ R (e.eval ρ) := by
  unfold ESupp
  rw [lowerKindE_pure S ℓ MP w hw e (isPureE2EOp_of_qFree (keyIndSpec S) MP e hq)]
  simp only [wireEval, pureifyExpr_eval]
  exact ⟨fun h => h _ (mem_gsupp_pure_self' _ _), fun h y hy => (mem_gsupp_pure hy) ▸ h⟩

theorem eSupp_of_qFree {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {ρ : Env Γ} {e : Expr AOps Γ t} {R : t.denote → Prop}
    (hq : qFree tbl e = true) (h : R (e.eval ρ)) : ESupp S MP hw A ρ e R :=
  (eSupp_qFree hq).2 h

theorem eSupp_true {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ρ : Env Γ) (e : Expr AOps Γ t) : ESupp S MP hw A ρ e (fun _ => True) :=
  fun _ _ => trivial

theorem eSupp_mono {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {ρ : Env Γ} {e : Expr AOps Γ t} {R R' : t.denote → Prop}
    (h : ESupp S MP hw A ρ e R) (hR : ∀ y, R y → R' y) : ESupp S MP hw A ρ e R' :=
  fun y hy => hR y (h y hy)

theorem eSupp_pair {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {ρ : Env Γ} {ea : Expr AOps Γ a} {eb : Expr AOps Γ b}
    {Ra : a.denote → Prop} {Rb : b.denote → Prop}
    (ha : ESupp S MP hw A ρ ea Ra) (hb : ESupp S MP hw A ρ eb Rb) :
    ESupp S MP hw A ρ (.pair ea eb) (fun p => Ra p.1 ∧ Rb p.2) := by
  cases hq : qFree tbl (Expr.pair ea eb) with
  | true =>
    have h2 : qFree tbl ea = true ∧ qFree tbl eb = true := by
      simpa [qFree] using hq
    exact eSupp_of_qFree hq ⟨(eSupp_qFree h2.1).1 ha, (eSupp_qFree h2.2).1 hb⟩
  | false =>
    intro y hy
    unfold ESupp at ha hb
    rw [lowerKindE_pair_nq S ℓ MP w hw ea eb hq] at hy
    simp only [wireEval] at hy
    obtain ⟨x, hx, hy⟩ := mem_gsupp_bind hy
    obtain ⟨z, hz, hy⟩ := mem_gsupp_bind hy
    rw [Comp.wk1, wireEval_wk1'] at hz
    try simp only [wireEval] at hy
    cases mem_gsupp_pure hy
    exact ⟨ha x hx, hb z hz⟩

theorem eSupp_letE {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {ρ : Env Γ} {ea : Expr AOps Γ a} {eb : Expr AOps (a :: Γ) b}
    {Ra : a.denote → Prop} {R : b.denote → Prop}
    (ha : ESupp S MP hw A ρ ea Ra)
    (hb : ∀ x, Ra x → ESupp S MP hw A (.cons x ρ) eb R) :
    ESupp S MP hw A ρ (.letE ea eb) R := by
  cases hq : qFree tbl (Expr.letE ea eb) with
  | true =>
    have h2 : qFree tbl ea = true ∧ qFree tbl eb = true := by
      simpa [qFree] using hq
    exact eSupp_of_qFree hq ((eSupp_qFree h2.2).1 (hb _ ((eSupp_qFree h2.1).1 ha)))
  | false =>
    intro y hy
    rw [lowerKindE_letE_nq S ℓ MP w hw ea eb hq] at hy
    simp only [wireEval] at hy
    obtain ⟨x, hx, hy⟩ := mem_gsupp_bind hy
    exact hb x (ha x hx) y hy

theorem eSupp_ite {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {ρ : Env Γ} {ec : Expr AOps Γ .bool} {ea eb : Expr AOps Γ t} {R : t.denote → Prop}
    (ha : ESupp S MP hw A ρ ea R) (hb : ESupp S MP hw A ρ eb R) :
    ESupp S MP hw A ρ (.ite ec ea eb) R := by
  cases hq : qFree tbl (Expr.ite ec ea eb) with
  | true =>
    have h3 : (qFree tbl ec = true ∧ qFree tbl ea = true) ∧ qFree tbl eb = true := by
      simpa [qFree] using hq
    refine eSupp_of_qFree hq ?_
    simp only [Expr.eval]
    split
    · exact (eSupp_qFree h3.1.2).1 ha
    · exact (eSupp_qFree h3.2).1 hb
  | false =>
    intro y hy
    rw [lowerKindE_ite_nq S ℓ MP w hw ec ea eb hq] at hy
    simp only [wireEval] at hy
    obtain ⟨x, _, hy⟩ := mem_gsupp_bind hy
    simp only [Expr.eval, Env.get] at hy
    cases x
    · simp only [Bool.false_eq_true, ↓reduceIte, Comp.wk1, wireEval_wk1'] at hy
      exact hb y hy
    · simp only [↓reduceIte, Comp.wk1, wireEval_wk1'] at hy
      exact ha y hy

theorem eSupp_caseOpt {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {ρ : Env Γ} {ee : Expr AOps Γ (.opt a)} {en : Expr AOps Γ t} {es : Expr AOps (a :: Γ) t}
    {Re : (Ty.opt a).denote → Prop} {R : t.denote → Prop}
    (he : ESupp S MP hw A ρ ee Re)
    (hn : Re none → ESupp S MP hw A ρ en R)
    (hs : ∀ x, Re (some x) → ESupp S MP hw A (.cons x ρ) es R) :
    ESupp S MP hw A ρ (.caseOpt ee en es) R := by
  cases hq : qFree tbl (Expr.caseOpt ee en es) with
  | true =>
    have h3 : (qFree tbl ee = true ∧ qFree tbl en = true) ∧ qFree tbl es = true := by
      simpa [qFree] using hq
    refine eSupp_of_qFree hq ?_
    have hRe := (eSupp_qFree h3.1.1).1 he
    simp only [Expr.eval]
    revert hRe
    cases ee.eval ρ with
    | none => exact fun h => (eSupp_qFree h3.1.2).1 (hn h)
    | some x => exact fun h => (eSupp_qFree h3.2).1 (hs x h)
  | false =>
    intro y hy
    rw [lowerKindE_caseOpt_nq S ℓ MP w hw ee en es hq] at hy
    simp only [wireEval] at hy
    obtain ⟨x, hx, hy⟩ := mem_gsupp_bind hy
    have hRe := he x hx
    simp only [Expr.eval, Env.get] at hy
    cases x with
    | none =>
      simp only [Comp.wk1, wireEval_wk1'] at hy
      exact hn hRe y hy
    | some v =>
      simp only [wireEval_liftRen_succ] at hy
      exact hs v hRe y hy

theorem cS_bind {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {ρ : Env Γ} {c : Comp AOps KI Γ a} {k : Comp AOps KI (a :: Γ) t}
    {Ra : a.denote → Prop} {R : t.denote → Prop}
    (hc : CS S MP hw A ρ c Ra) (hk : ∀ x, Ra x → CS S MP hw A (.cons x ρ) k R) :
    CS S MP hw A ρ (.bind c k) R := by
  intro y hy
  change y ∈ gsupp _ _ (wireEval (lowerKindC S ℓ MP w hw c) ρ >>= fun x =>
    wireEval (lowerKindC S ℓ MP w hw k) (.cons x ρ)) at hy
  obtain ⟨x, hx, hy⟩ := mem_gsupp_bind hy
  exact hk x (hc x hx) y hy

theorem cS_ite {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {ρ : Env Γ} {b : Expr AOps Γ .bool} {c d : Comp AOps KI Γ t} {R : t.denote → Prop}
    (hc : CS S MP hw A ρ c R) (hd : CS S MP hw A ρ d R) :
    CS S MP hw A ρ (.ite b c d) R := by
  intro y hy
  cases hq : qFree tbl b with
  | true =>
    rw [lowerKindC_ite_pure S ℓ MP w hw b c d
      (isPureE2EOp_of_qFree (keyIndSpec S) MP b hq)] at hy
    simp only [wireEval] at hy
    split at hy
    · exact hc y hy
    · exact hd y hy
  | false =>
    rw [lowerKindC_ite_nq S ℓ MP w hw b c d hq] at hy
    simp only [wireEval] at hy
    obtain ⟨x, _, hy⟩ := mem_gsupp_bind hy
    simp only [Expr.eval, Env.get] at hy
    cases x
    · simp only [Bool.false_eq_true, ↓reduceIte, Comp.wk1, wireEval_wk1'] at hy
      exact hd y hy
    · simp only [↓reduceIte, Comp.wk1, wireEval_wk1'] at hy
      exact hc y hy

theorem cS_caseOpt {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {ρ : Env Γ} {e : Expr AOps Γ (.opt a)} {n : Comp AOps KI Γ t} {s : Comp AOps KI (a :: Γ) t}
    {Re : (Ty.opt a).denote → Prop} {R : t.denote → Prop}
    (he : ESupp S MP hw A ρ e Re)
    (hn : Re none → CS S MP hw A ρ n R)
    (hs : ∀ x, Re (some x) → CS S MP hw A (.cons x ρ) s R) :
    CS S MP hw A ρ (.caseOpt e n s) R := by
  intro y hy
  cases hq : qFree tbl e with
  | true =>
    have hRe := (eSupp_qFree hq).1 he
    rw [lowerKindC_caseOpt_pure S ℓ MP w hw e n s
      (isPureE2EOp_of_qFree (keyIndSpec S) MP e hq)] at hy
    simp only [wireEval, pureifyExpr_eval] at hy
    revert hRe hy
    cases e.eval ρ with
    | none => exact fun h hy => hn h y hy
    | some x => exact fun h hy => hs x h y hy
  | false =>
    rw [lowerKindC_caseOpt_nq S ℓ MP w hw e n s hq] at hy
    simp only [wireEval] at hy
    obtain ⟨x, hx, hy⟩ := mem_gsupp_bind hy
    have hRe := he x hx
    simp only [Expr.eval, Env.get] at hy
    cases x with
    | none =>
      simp only [Comp.wk1, wireEval_wk1'] at hy
      exact hn hRe y hy
    | some v =>
      simp only [wireEval_liftRen_succ] at hy
      exact hs v hRe y hy

/-- `iter` with a pure initial expression and an invariant `Inv`. -/
theorem cS_iter {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {ρ : Env Γ} (n : ℕ) {e : Expr AOps Γ t} {body : Comp AOps KI (t :: Γ) t}
    {Inv : t.denote → Prop}
    (hq : qFree tbl e = true) (he : Inv (e.eval ρ))
    (hb : ∀ x, Inv x → CS S MP hw A (.cons x ρ) body Inv) :
    CS S MP hw A ρ (.iter n e body) Inv := by
  intro y hy
  rw [lowerKindC_iter_pure S ℓ MP w hw n e body
    (isPureE2EOp_of_qFree (keyIndSpec S) MP e hq)] at hy
  simp only [wireEval, pureifyExpr_eval] at hy
  exact gsupp_iterM_fits _ (fun _ x => Inv x) 0
    (fun a => wireEval (lowerKindC S ℓ MP w hw body) (.cons a ρ))
    (fun _ a ha y hy => hb a ha y hy) n 0 _ he y hy

end RawAlg

/-! ## Lifting helpers -/

section Lift

variable {ℓ : ℕ} {Pt : Type}

theorem liftVal_surjK {t : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)}
    (y : (liftTy (Pt := Pt) t).denote) : ∃ x : t.denote, liftVal (Pt := Pt) x = y :=
  ⟨_, liftVal_unliftVal y⟩

/-- Inverse of `liftEnv`. -/
def unliftEnvK : {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))} →
    Env (liftCtx (Pt := Pt) Γ) → Env Γ
  | [], _ => .nil
  | _ :: _, .cons x ρ => .cons (unliftVal x) (unliftEnvK ρ)

theorem liftEnv_unliftEnvK : {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))} →
    (ρ : Env (liftCtx (Pt := Pt) Γ)) → liftEnv (Pt := Pt) (unliftEnvK ρ) = ρ
  | [], .nil => rfl
  | _ :: _, .cons x ρ => by
    simp only [unliftEnvK, liftEnv, liftVal_unliftVal, liftEnv_unliftEnvK ρ]

end Lift

/-! ## Shape of the receive-chain list -/

section Shape

/-- The receive-chain list invariant behind `Sat (.list drRecvChainT) (5, drRcShpK)`. -/
def RcsOK {α β γ : Type} (l : List (α × β × List γ)) : Prop :=
  l.length ≤ 5 ∧ ∀ c ∈ l, c.2.2.length ≤ 2000

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt]

theorem sat_drRc_of_lenK (rc : (_root_.ReductionDsl.drRecvChainT (ℓ := ℓ) (Pt := Pt)).denote)
    (hlen : rc.2.2.length ≤ 2000) :
    Sat (aEnc ℓ Pt) _root_.ReductionDsl.drRecvChainT (drRcShpK ℓ Pt) rc :=
  ⟨⟨le_rfl, by change (BitCodec.encode rc.1).length ≤ 256; rw [pk_len]⟩,
   by cases rc.2.1 with
     | none => exact trivial
     | some ck => exact ⟨sat_bv256_anyK ck.1, sat_u32_anyK ck.2⟩,
   hlen, fun mk _ => ⟨sat_bv256_anyK mk.1, sat_u32_anyK mk.2⟩⟩

theorem sat_rcs_of_rcsOK
    (l : (Ty.list (_root_.ReductionDsl.drRecvChainT (ℓ := ℓ) (Pt := Pt))).denote)
    (h : RcsOK l) :
    Sat (aEnc ℓ Pt) (.list _root_.ReductionDsl.drRecvChainT) (5, drRcShpK ℓ Pt) l :=
  ⟨h.1, fun c hc => sat_drRc_of_lenK c (h.2 c hc)⟩

theorem rcsOK_of_sat
    (l : (Ty.list (_root_.ReductionDsl.drRecvChainT (ℓ := ℓ) (Pt := Pt))).denote)
    (h : Sat (aEnc ℓ Pt) (.list _root_.ReductionDsl.drRecvChainT) (5, drRcShpK ℓ Pt) l) :
    RcsOK l :=
  ⟨h.1, fun c hc => (h.2 c hc).2.2.1⟩

omit [BitCodec Pt] in
theorem rcsOK_liftVal
    (l : (Ty.list (CryptoVerification.E2E.Costed.drRecvChainT (ℓ := ℓ))).denote) :
    RcsOK (liftVal (Pt := Pt) l) ↔ RcsOK l := by
  have hl : ∀ c : (CryptoVerification.E2E.Costed.drRecvChainT (ℓ := ℓ)).denote,
      (liftVal (Pt := Pt) c).2.2.length = c.2.2.length := by
    rintro ⟨a, b, m⟩
    simp [liftVal]
  change (l.map liftVal).length ≤ 5 ∧ (∀ c ∈ l.map (liftVal (Pt := Pt)), c.2.2.length ≤ 2000) ↔ _
  simp only [RcsOK, List.length_map, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, hl]

/-- The `replaceFirstStep` fold: the second component has the input length, and each of its
elements is an input element or the replacement. -/
theorem foldr_replace_inv {α : Type} (p : α → Bool) (n : α) :
    ∀ l : List α,
      (l.foldr (fun x acc => (x :: acc.1, if p x = true then n :: acc.1 else x :: acc.2))
          ([], [])).1 = l ∧
      (l.foldr (fun x acc => (x :: acc.1, if p x = true then n :: acc.1 else x :: acc.2))
          ([], [])).2.length = l.length ∧
      ∀ y ∈ (l.foldr (fun x acc => (x :: acc.1, if p x = true then n :: acc.1 else x :: acc.2))
          ([], [])).2, y ∈ l ∨ y = n
  | [] => ⟨rfl, rfl, fun _ h => nomatch h⟩
  | x :: xs => by
    obtain ⟨h1, h2, h3⟩ := foldr_replace_inv p n xs
    simp only [List.foldr_cons]
    refine ⟨by rw [h1], ?_, ?_⟩
    · split <;> simp [h1, h2]
    · split
      · intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact Or.inr rfl
        · rw [h1] at hy; exact Or.inl (List.mem_cons_of_mem _ hy)
      · intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact Or.inl List.mem_cons_self
        · rcases h3 y hy with h | h
          · exact Or.inl (List.mem_cons_of_mem _ h)
          · exact Or.inr h

end Shape

/-! ## Semantic cores at the e2e level -/

section Core

variable {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}

local notation "OO" => drOO ℓ MP

theorem replace_core {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))} (σ : Env Γ)
    (rcs : Expr OO Γ (.list CryptoVerification.E2E.Costed.drRecvChainT))
    (their : Expr OO Γ CryptoVerification.E2E.Costed.PK)
    (newRc : Expr OO Γ CryptoVerification.E2E.Costed.drRecvChainT)
    (hr : RcsOK (rcs.eval σ)) (hn : (newRc.eval σ).2.2.length ≤ 2000) :
    RcsOK ((replaceFirstChain5E rcs their newRc).eval σ) := by
  simp only [replaceFirstChain5E, Expr.eval, eval_e2ePureOp, E2EPureOp.eval,
    Expr.v0, Expr.v1, Expr.v2, Env.get]
  rw [List.take_of_length_le hr.1]
  obtain ⟨_, h2, h3⟩ := foldr_replace_inv _ (newRc.eval σ) (rcs.eval σ)
  refine ⟨?_, fun c hc => ?_⟩
  · exact h2 ▸ hr.1
  · rcases h3 c hc with h | rfl
    · exact hr.2 c h
    · exact hn

theorem takeSkipped_core {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))} (σ : Env Γ)
    (theirE : Expr OO Γ CryptoVerification.E2E.Costed.PK)
    (msgCtrE : Expr OO Γ CryptoVerification.E2E.Costed.U32)
    (rcs1E : Expr OO Γ (.list CryptoVerification.E2E.Costed.drRecvChainT))
    (activeE : Expr OO Γ (drChainActiveT ℓ))
    (hr : RcsOK (rcs1E.eval σ)) (ha : (activeE.eval σ).2.length ≤ 2000) :
    ∀ p, (drRecvTakeSkippedE theirE msgCtrE rcs1E activeE).eval σ = some p → RcsOK p.2 := by
  intro p hp
  simp only [drRecvTakeSkippedE, Expr.eval] at hp
  have hlen : ((Expr.snd (Expr.snd (Expr.snd Expr.v0)) : Expr OO
      (.prod (.prod CryptoVerification.E2E.Costed.PK CryptoVerification.E2E.Costed.U32)
        (.prod (.list CryptoVerification.E2E.Costed.drRecvChainT) (drChainActiveT ℓ)) :: Γ)
        (.list (.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.U32))).eval
      (.cons ((theirE.eval σ, msgCtrE.eval σ), (rcs1E.eval σ, activeE.eval σ)) σ)).length ≤ 2000 :=
    ha
  have htk := eval_takeSkippedFromListE (Expr.snd (Expr.snd (Expr.snd Expr.v0)))
    (Expr.snd (Expr.fst Expr.v0)) _ hlen
  have hr2 : ((takeSkippedFromListE (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
      (decT := MP.sp.decT) (encT := MP.sp.encT) (Expr.snd (Expr.snd (Expr.snd Expr.v0)))
      (Expr.snd (Expr.fst Expr.v0))).eval
      (.cons ((theirE.eval σ, msgCtrE.eval σ), (rcs1E.eval σ, activeE.eval σ)) σ)).2.length
        ≤ 2000 := by
    split at htk
    · rw [htk]; exact hlen
    · rw [htk]; exact le_trans (List.length_eraseIdx_le _ _) hlen
  revert hp hr2
  generalize (takeSkippedFromListE (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
      (decT := MP.sp.decT) (encT := MP.sp.encT) (Expr.snd (Expr.snd (Expr.snd Expr.v0)))
      (Expr.snd (Expr.fst Expr.v0))).eval
      (.cons ((theirE.eval σ, msgCtrE.eval σ), (rcs1E.eval σ, activeE.eval σ)) σ) = r
  obtain ⟨o, rem⟩ := r
  intro hp hr2
  cases o with
  | none => simp [Expr.eval, Expr.v0] at hp
  | some k =>
    simp only [Expr.eval, Expr.v0, Env.get, Option.some.injEq] at hp
    subst hp
    exact replace_core _ _ _ _ hr hr2

end Core

/-! ## Pure lifted expressions -/

section PureLift

variable {S : Setup} {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}

local notation "AOps" => atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
local notation "tbl" => modelRawTbl ℓ Pt (keyIndSpec S) MP

/-- Every op of an e2e expression is an `E2EPureOp`. -/
local notation "PureOps" e => ExprOps (fun o => Sum.isLeft o = true) e

theorem qFree_castExprTyK {Γ : List (Ty (atomicSig ℓ Pt))} {t u : Ty (atomicSig ℓ Pt)}
    (h : t = u) (e : Expr AOps Γ t) : qFree tbl (castExprTy h e) = qFree tbl e := by
  cases h; rfl

/-- A lifted pure e2e expression is `qFree`. -/
theorem qFree_liftPure :
    ∀ {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
      {t : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)} (e : Expr (drOO ℓ MP) Γ t),
      (PureOps e) → qFree tbl (liftE2EExpr (Pt := Pt) e) = true := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => intro _; rfl
  | op o a iha =>
      intro h
      rcases o with p | o
      · simp only [liftE2EExpr]
        rw [qFree_castExprTyK]
        simp only [qFree]
        rw [qFree_castExprTyK, iha h.2, modelRawTbl_isSome]
        rfl
      · exact absurd h.1 (by simp)
  | mulK _ _ iha | divK _ _ iha | modK _ _ iha | not _ iha | fst _ iha | snd _ iha
  | inl _ iha | inr _ iha | some _ iha | len _ iha | tconst _ iha =>
      intro h; simp only [liftE2EExpr, qFree, iha h]
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb
  | and _ _ iha ihb | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb
  | appendL _ _ _ iha ihb | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb
  | tget _ _ iha ihb | letE _ _ iha ihb =>
      intro h; simp only [liftE2EExpr, qFree, iha h.1, ihb h.2, Bool.and_self]
  | ite _ _ _ iha ihb ihc | caseOpt _ _ _ iha ihb ihc | caseSum _ _ _ iha ihb ihc
  | foldrB _ _ _ _ iha ihb ihc | tset _ _ _ iha ihb ihc =>
      intro h; simp only [liftE2EExpr, qFree, iha h.1, ihb h.2.1, ihc h.2.2, Bool.and_self]

variable {w : ℕ} [BitCodec Pt] {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)}

theorem eSupp_liftPure {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {t : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)} {σ : Env Γ} {e : Expr (drOO ℓ MP) Γ t}
    (he : PureOps e) {R : (liftTy (Pt := Pt) t).denote → Prop} :
    ESupp S MP hw A (liftEnv (Pt := Pt) σ) (liftE2EExpr e) R ↔ R (liftVal (e.eval σ)) := by
  rw [eSupp_qFree (qFree_liftPure e he), liftE2EExpr_eval]

theorem eSupp_liftPureU {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {t : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)} {ρ : Env (liftCtx (Pt := Pt) Γ)}
    {e : Expr (drOO ℓ MP) Γ t}
    (he : PureOps e) {R : (liftTy (Pt := Pt) t).denote → Prop} :
    ESupp S MP hw A ρ (liftE2EExpr e) R ↔ R (liftVal (e.eval (unliftEnvK ρ))) := by
  have h := eSupp_liftPure (S := S) (hw := hw) (A := A) (σ := unliftEnvK ρ) (R := R) he
  rwa [liftEnv_unliftEnvK] at h

theorem eSupp_liftPureU_eq {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {t : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)} {ρ : Env (liftCtx (Pt := Pt) Γ)}
    {e : Expr (drOO ℓ MP) Γ t} (he : PureOps e) :
    ESupp S MP hw A ρ (liftE2EExpr e) (fun y => y = liftVal (e.eval (unliftEnvK ρ))) :=
  (eSupp_liftPureU he).2 rfl

omit [BitCodec Pt] in
theorem liftE2EExpr_evalU {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {t : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)} (ρ : Env (liftCtx (Pt := Pt) Γ))
    (e : Expr (drOO ℓ MP) Γ t) :
    (liftE2EExpr (Pt := Pt) e).eval ρ = liftVal (e.eval (unliftEnvK ρ)) := by
  conv_lhs => rw [← liftEnv_unliftEnvK ρ]
  exact liftE2EExpr_eval _ _

end PureLift

/-! ## Value-lift bookkeeping -/

section LiftVal

variable {ℓ : ℕ} {Pt : Type}

private theorem unliftValK_liftVal {t : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)} (x : t.denote) :
    unliftVal (liftVal (Pt := Pt) x) = x :=
  eq_of_heq ((cast_heq _ _).trans (liftVal_heq x))

private theorem rcsOK_unliftK
    (y : (liftTy (Pt := Pt) (.list (CryptoVerification.E2E.Costed.drRecvChainT (ℓ := ℓ)))).denote)
    (h : RcsOK y) : RcsOK (unliftVal y) := by
  obtain ⟨y', rfl⟩ := liftVal_surjK y
  rw [unliftValK_liftVal]
  exact (rcsOK_liftVal y').1 h

private theorem activeLen_unliftK (y : (liftTy (Pt := Pt) (drChainActiveT ℓ)).denote)
    (h : y.2.length ≤ 2000) : (unliftVal y).2.length ≤ 2000 := by
  obtain ⟨⟨a, l⟩, rfl⟩ := liftVal_surjK y
  rw [unliftValK_liftVal]
  simpa [liftVal] using h

private theorem unliftValK_some {t : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)}
    (x : (liftTy (Pt := Pt) t).denote) :
    unliftVal (t := .opt t) (some x : (liftTy (Pt := Pt) (.opt t)).denote) = some (unliftVal x) := by
  obtain ⟨x', rfl⟩ := liftVal_surjK x
  rw [unliftValK_liftVal]
  exact unliftValK_liftVal (t := .opt t) (some x')

end LiftVal

/-! ## The `advanceSingleChainC` invariant and the two consume arms -/

section Sem

variable {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}
  {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)}

local notation "PureOps" e => ExprOps (fun o => Sum.isLeft o = true) e

/-- Every `some` accumulator of the bounded advance carries `≤ 2000` skipped keys. -/
def AdvInv (x : (chainAdvAccT ℓ).denote) : Prop := ∀ v, x = some v → v.2.length ≤ 2000

/-- Every `some` consume output carries a well-shaped receive-chain list. -/
def OutOK (y : (drRecvConsumeOutT ℓ).denote) : Prop := ∀ p, y = some p → RcsOK p.2

macro "pure_ops" : tactic =>
  `(tactic| simp [ExprOps, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
    Computational.Proofs.E2E.Dsl.TablesHonest.e2ePureOp, drRecvTakeSkippedE,
    takeSkippedFromListE, replaceFirstChain5E])

/-! ### Structural rules stated directly on lifted terms

These match `liftE2EExpr (.caseOpt …)` etc. syntactically. They never unfold concrete lifted
terms, so elaboration does not have to unfold `liftE2EExpr`/`liftVal` on large expressions. -/

theorem cSL_ret {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))} {t : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)} {ρ : Env (liftCtx (Pt := Pt) Γ)}
    {e : Expr (drOO ℓ MP) Γ t} {R : (liftTy (Pt := Pt) t).denote → Prop}
    (h : ESupp S MP hw A ρ (liftE2EExpr e) R) :
    CS S MP hw A ρ (liftDrC S ℓ MP (.ret e)) R := h

theorem cSL_bind {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))} {a t : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)} {ρ : Env (liftCtx (Pt := Pt) Γ)}
    {c : Comp (drOO ℓ MP) (drIe ℓ) Γ a} {k : Comp (drOO ℓ MP) (drIe ℓ) (a :: Γ) t}
    {Ra : (liftTy (Pt := Pt) a).denote → Prop} {R : (liftTy (Pt := Pt) t).denote → Prop}
    (hc : CS S MP hw A ρ (liftDrC S ℓ MP c) Ra)
    (hk : ∀ x, Ra x →
      CS S MP hw A (Env.cons (Γ := liftCtx (Pt := Pt) Γ) (t := liftTy a) x ρ) (liftDrC S ℓ MP k) R) :
    CS S MP hw A ρ (liftDrC S ℓ MP (.bind c k)) R :=
  cS_bind hc hk

theorem cSL_ite {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))} {t : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)} {ρ : Env (liftCtx (Pt := Pt) Γ)}
    {b : Expr (drOO ℓ MP) Γ .bool} {c d : Comp (drOO ℓ MP) (drIe ℓ) Γ t}
    {R : (liftTy (Pt := Pt) t).denote → Prop}
    (hc : CS S MP hw A ρ (liftDrC S ℓ MP c) R) (hd : CS S MP hw A ρ (liftDrC S ℓ MP d) R) :
    CS S MP hw A ρ (liftDrC S ℓ MP (.ite b c d)) R :=
  cS_ite hc hd

theorem cSL_caseOpt {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))} {a t : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)} {ρ : Env (liftCtx (Pt := Pt) Γ)}
    {e : Expr (drOO ℓ MP) Γ (.opt a)} {n : Comp (drOO ℓ MP) (drIe ℓ) Γ t}
    {s : Comp (drOO ℓ MP) (drIe ℓ) (a :: Γ) t}
    {Re : (liftTy (Pt := Pt) (.opt a)).denote → Prop} {R : (liftTy (Pt := Pt) t).denote → Prop}
    (he : ESupp S MP hw A ρ (liftE2EExpr e) Re)
    (hn : Re none → CS S MP hw A ρ (liftDrC S ℓ MP n) R)
    (hs : ∀ x : (liftTy (Pt := Pt) a).denote, Re (some x) →
      CS S MP hw A (Env.cons (Γ := liftCtx (Pt := Pt) Γ) (t := liftTy a) x ρ) (liftDrC S ℓ MP s) R) :
    CS S MP hw A ρ (liftDrC S ℓ MP (.caseOpt e n s)) R :=
  cS_caseOpt he hn hs

theorem cSL_iter {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))} {t : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)} {ρ : Env (liftCtx (Pt := Pt) Γ)}
    (n : ℕ) {e : Expr (drOO ℓ MP) Γ t} {body : Comp (drOO ℓ MP) (drIe ℓ) (t :: Γ) t}
    {Inv : (liftTy (Pt := Pt) t).denote → Prop}
    (hq : PureOps e) (he : Inv ((liftE2EExpr (Pt := Pt) e).eval ρ))
    (hb : ∀ x, Inv x →
      CS S MP hw A (Env.cons (Γ := liftCtx (Pt := Pt) Γ) (t := liftTy t) x ρ) (liftDrC S ℓ MP body) Inv) :
    CS S MP hw A ρ (liftDrC S ℓ MP (.iter n e body)) Inv :=
  cS_iter n (qFree_liftPure e hq) he hb

theorem eSuppL_letE {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))} {a b : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)} {ρ : Env (liftCtx (Pt := Pt) Γ)}
    {ea : Expr (drOO ℓ MP) Γ a} {eb : Expr (drOO ℓ MP) (a :: Γ) b}
    {Ra : (liftTy (Pt := Pt) a).denote → Prop} {R : (liftTy (Pt := Pt) b).denote → Prop}
    (ha : ESupp S MP hw A ρ (liftE2EExpr ea) Ra)
    (hb : ∀ x, Ra x →
      ESupp S MP hw A (Env.cons (Γ := liftCtx (Pt := Pt) Γ) (t := liftTy a) x ρ) (liftE2EExpr eb) R) :
    ESupp S MP hw A ρ (liftE2EExpr (.letE ea eb)) R :=
  eSupp_letE ha hb

theorem eSuppL_ite {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))} {t : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)} {ρ : Env (liftCtx (Pt := Pt) Γ)}
    {ec : Expr (drOO ℓ MP) Γ .bool} {ea eb : Expr (drOO ℓ MP) Γ t}
    {R : (liftTy (Pt := Pt) t).denote → Prop}
    (ha : ESupp S MP hw A ρ (liftE2EExpr ea) R) (hb : ESupp S MP hw A ρ (liftE2EExpr eb) R) :
    ESupp S MP hw A ρ (liftE2EExpr (.ite ec ea eb)) R :=
  eSupp_ite ha hb

theorem eSuppL_caseOpt {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))} {a t : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)} {ρ : Env (liftCtx (Pt := Pt) Γ)}
    {ee : Expr (drOO ℓ MP) Γ (.opt a)} {en : Expr (drOO ℓ MP) Γ t}
    {es : Expr (drOO ℓ MP) (a :: Γ) t}
    {Re : (liftTy (Pt := Pt) (.opt a)).denote → Prop} {R : (liftTy (Pt := Pt) t).denote → Prop}
    (he : ESupp S MP hw A ρ (liftE2EExpr ee) Re)
    (hn : Re none → ESupp S MP hw A ρ (liftE2EExpr en) R)
    (hs : ∀ x : (liftTy (Pt := Pt) a).denote, Re (some x) →
      ESupp S MP hw A (Env.cons (Γ := liftCtx (Pt := Pt) Γ) (t := liftTy a) x ρ) (liftE2EExpr es) R) :
    ESupp S MP hw A ρ (liftE2EExpr (.caseOpt ee en es)) R :=
  eSupp_caseOpt he hn hs

private theorem advance_inv {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (ck : Expr (drOO ℓ MP) Γ
      (.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.U32))
    (mks : Expr (drOO ℓ MP) Γ
      (.list (.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.U32)))
    (tgt : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.U32)
    (hck : PureOps ck) (hmks : PureOps mks) (htgt : PureOps tgt)
    (hm : (mks.eval (unliftEnvK ρ)).length ≤ 2000) :
    CS S MP hw A ρ
      (liftDrC S ℓ MP (advanceSingleChainC (drIe ℓ) ck mks tgt))
      (fun x => AdvInv (unliftVal x)) := by
  unfold advanceSingleChainC
  refine cSL_bind (Ra := fun x => unliftVal x =
      Expr.eval (.pair (.nat 2000) (.pair tgt (.some (.pair ck mks)))) (unliftEnvK ρ))
    (cSL_ret ((eSupp_liftPureU (by exact ⟨trivial, htgt, hck, hmks⟩)).2 (unliftValK_liftVal _))) ?_
  intro x hx
  refine cSL_iter 25000 (by pure_ops) ?_ ?_
  · beta_reduce
    rw [liftE2EExpr_evalU, unliftValK_liftVal]
    intro v hv
    have hv' : (unliftVal x).2.2 = some v := hv
    rw [hx] at hv'
    obtain rfl := Option.some.inj hv'
    exact hm
  · intro a ha
    refine cSL_ret (eSuppL_caseOpt (Re := fun y => y = liftVal (unliftVal a)) (eSupp_mono (eSupp_liftPureU_eq (by pure_ops))
      (fun y hy => (hy : y = liftVal (unliftVal a)))) (fun _ => ?_) (fun v hv => ?_))
    · exact (eSupp_liftPureU (by pure_ops)).2 (by
        rw [unliftValK_liftVal]; intro v hv; simp [Expr.eval] at hv)
    · rw [liftVal_unliftVal] at hv
      subst hv
      rw [unliftValK_some] at ha
      refine eSuppL_ite ?_ ?_
      · refine eSuppL_caseOpt (eSupp_true _ _) (fun _ => ?_) (fun s _ => ?_)
        · exact (eSupp_liftPureU (by pure_ops)).2 (by
            rw [unliftValK_liftVal]; intro v hv; simp [Expr.eval] at hv)
        · refine (eSupp_liftPureU (by pure_ops)).2 ?_
          rw [unliftValK_liftVal]
          intro u hu
          obtain rfl := Option.some.inj (hu : some _ = some u)
          exact (List.length_take_le _ _).trans_eq ((congrArg Prod.fst hx).trans rfl)
      · refine (eSupp_liftPureU (by pure_ops)).2 ?_
        rw [unliftValK_liftVal]
        intro u hu
        obtain rfl := Option.some.inj (hu : some _ = some u)
        exact ha _ rfl

/-- Shape facts on the bundled after-advance inputs. -/
def AftIn (x : (Ty.prod CryptoVerification.E2E.Costed.PK
    (.prod (.list CryptoVerification.E2E.Costed.drRecvChainT) (drChainActiveT ℓ))).denote) :
    Prop :=
  RcsOK x.2.1 ∧ x.2.2.2.length ≤ 2000

private theorem afterAdv_ok {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (theirE : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.PK)
    (rcs1E : Expr (drOO ℓ MP) Γ (.list CryptoVerification.E2E.Costed.drRecvChainT))
    (advE : Expr (drOO ℓ MP) Γ (drChainActiveT ℓ))
    (hth : PureOps theirE) (hr1 : PureOps rcs1E) (had : PureOps advE)
    (hr : RcsOK (rcs1E.eval (unliftEnvK ρ)))
    (ha : (advE.eval (unliftEnvK ρ)).2.length ≤ 2000) :
    ESupp S MP hw A ρ (liftE2EExpr (drRecvAfterAdvE theirE rcs1E advE))
      (fun y => OutOK (unliftVal y)) := by
  unfold drRecvAfterAdvE
  refine eSuppL_letE (Ra := fun u => AftIn (unliftVal u))
    ((eSupp_liftPureU (by exact ⟨hth, hr1, had⟩)).2 ?_) ?_
  · rw [unliftValK_liftVal]
    exact ⟨hr, ha⟩
  · intro u hu
    refine eSuppL_caseOpt (eSupp_true _ _) (fun _ => ?_) (fun s _ => ?_)
    · exact (eSupp_liftPureU (by pure_ops)).2 (by
        rw [unliftValK_liftVal]; intro v hv; simp [Expr.eval] at hv)
    · refine (eSupp_liftPureU (by pure_ops)).2 ?_
      rw [unliftValK_liftVal]
      intro p hp
      obtain rfl := Option.some.inj (hp : some _ = some p)
      exact replace_core _ _ _ _ hu.1 hu.2

private theorem outOK_final (y : (liftTy (Pt := Pt) (drRecvConsumeOutT ℓ)).denote)
    (h : OutOK (unliftVal y)) :
    ∀ p, y = some p →
      Sat (aEnc ℓ Pt) (.list _root_.ReductionDsl.drRecvChainT) (5, drRcShpK ℓ Pt) p.2 := by
  obtain ⟨y', rfl⟩ := liftVal_surjK y
  rw [unliftValK_liftVal] at h
  intro p hp
  cases y' with
  | none => exact absurd hp (by simp [liftVal])
  | some q =>
    obtain ⟨a, l⟩ := q
    have hp' : some (liftVal (Pt := Pt) (a, l)) = some p := hp
    simp only [Option.some.injEq] at hp'
    subst hp'
    exact sat_rcs_of_rcsOK _ ((rcsOK_liftVal l).2 (h _ rfl))

/-- Shape facts on the bundled consume inputs. -/
def InOK (x : (Ty.prod (.prod CryptoVerification.E2E.Costed.PK CryptoVerification.E2E.Costed.U32)
    (.prod (.list CryptoVerification.E2E.Costed.drRecvChainT) (drChainActiveT ℓ))).denote) :
    Prop :=
  RcsOK x.2.1 ∧ x.2.2.2.length ≤ 2000

/-- The per-environment core of `DrRecvConsumeSem`: pointwise support facts on the four
inputs at `liftEnv σ` give the shape post on the lowered consume computation. -/
theorem consumeAt {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (theirE : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.PK)
    (msgCtrE : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.U32)
    (rcs1E : Expr (drOO ℓ MP) Γ (.list CryptoVerification.E2E.Costed.drRecvChainT))
    (activeE : Expr (drOO ℓ MP) Γ (drChainActiveT ℓ))
    (hT' : ESupp S MP hw A ρ (liftE2EExpr theirE) (fun _ => True))
    (hM' : ESupp S MP hw A ρ (liftE2EExpr msgCtrE) (fun _ => True))
    (hR : ESupp S MP hw A ρ (liftE2EExpr rcs1E)
      (fun rcs => Sat (aEnc ℓ Pt) (.list _root_.ReductionDsl.drRecvChainT) (5, drRcShpK ℓ Pt)
        rcs))
    (hA : ESupp S MP hw A ρ (liftE2EExpr activeE)
      (fun act => act.2.length ≤ 2000)) :
    CS S MP hw A ρ
      (liftDrC S ℓ MP (drRecvConsumeC (drIe ℓ) theirE msgCtrE rcs1E activeE))
      (fun y => ∀ p, y = some p →
        Sat (aEnc ℓ Pt) (.list _root_.ReductionDsl.drRecvChainT) (5, drRcShpK ℓ Pt) p.2) := by
  have hR' : ESupp S MP hw A ρ (liftE2EExpr rcs1E)
      (fun y => RcsOK (unliftVal y)) :=
    fun y hy => rcsOK_unliftK y (rcsOK_of_sat y (hR y hy))
  have hA' : ESupp S MP hw A ρ (liftE2EExpr activeE)
      (fun y => (unliftVal y).2.length ≤ 2000) :=
    fun y hy => activeLen_unliftK y (hA y hy)
  suffices key : CS S MP hw A ρ
      (liftDrC S ℓ MP (drRecvConsumeC (drIe ℓ) theirE msgCtrE rcs1E activeE))
      (fun y => OutOK (unliftVal y)) from
    fun y hy => outOK_final y (key y hy)
  unfold drRecvConsumeC
  refine cSL_bind (Ra := fun x => InOK (unliftVal x))
    (cSL_ret ?_) ?_
  · refine eSupp_mono (eSupp_pair (eSupp_pair hT' hM') (eSupp_pair hR' hA')) ?_
    intro y hy
    obtain ⟨⟨⟨t, m⟩, ⟨r, a⟩⟩, rfl⟩ := liftVal_surjK y
    have h1 : RcsOK (unliftVal (liftVal (Pt := Pt) r)) := hy.2.1
    have h2 : (unliftVal (liftVal (Pt := Pt) a)).2.length ≤ 2000 := hy.2.2
    rw [unliftValK_liftVal] at h1 h2 ⊢
    exact ⟨h1, h2⟩
  · intro x hx
    refine cSL_ite (cSL_ret ?_) (cSL_ite (cSL_ret ?_) ?_)
    · refine (eSupp_liftPureU (by pure_ops)).2 ?_
      rw [unliftValK_liftVal]
      exact takeSkipped_core _ _ _ _ _ hx.1 hx.2
    · exact (eSupp_liftPureU (by pure_ops)).2 (by
        rw [unliftValK_liftVal]; intro v hv; simp [Expr.eval] at hv)
    · refine cSL_bind (advance_inv _ _ _ _ (by pure_ops) (by pure_ops) (by pure_ops)
        hx.2) ?_
      intro b hb
      refine cSL_caseOpt (Re := fun y => y = liftVal (unliftVal b)) (eSupp_mono (eSupp_liftPureU_eq (by pure_ops))
        (fun y hy => (hy : y = liftVal (unliftVal b)))) (fun _ => cSL_ret ?_) (fun v hv => ?_)
      · exact (eSupp_liftPureU (by pure_ops)).2 (by
          rw [unliftValK_liftVal]; intro v hv; simp [Expr.eval] at hv)
      · rw [liftVal_unliftVal] at hv
        subst hv
        rw [unliftValK_some] at hb
        exact cSL_ret (afterAdv_ok _ _ _ _ (by pure_ops) (by pure_ops) (by pure_ops)
          hx.1 (hb _ rfl))

/-- **`DrRecvConsumeSemNF`**: the NF consume support triple. -/
theorem drRecvConsumeSemNF : DrRecvConsumeSemNF S ℓ Pt MP w hw A := by
  intro Γ P theirE msgCtrE rcs1E activeE hT hM hR hA ρ hP
  exact consumeAt ρ theirE msgCtrE rcs1E activeE (hT ρ hP) (hM ρ hP) (hR ρ hP) (hA ρ hP)

end Sem

end S_DrRecvConsumeSem

end Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindDrRecvSem
