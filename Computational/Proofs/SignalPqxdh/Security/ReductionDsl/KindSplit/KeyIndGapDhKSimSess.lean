/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LegacySpec.Pqxdh.Security.CostedBudgets -- proof-setup: allow-public-import
public import Computational.Proofs.LegacySpec.Pqxdh.Security.Headline -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.StepSim -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.AtomicLift -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshake
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDhEvalEq
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeySigEval
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKSimBase -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKSimBase -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoCacheRefine

/-!
# Shadow-Indexed Session-Arm Simulation for `KeyInd` Gap-DH

Forgetful step-simulation (`KeyIndStepSim`) and `GdhSimInv` preservation for the four online
session query arms (`.initiateOPK`, `.initiateNoOPK`, `.acceptOPK`, `.acceptNoOPK`) across the
shadow-indexed `KeyInd` Gap-DH and 1-key active reductions.
-/

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKSimSess

set_option autoImplicit false

open Computational.Proofs.ReductionDsl.StepSim (bumpPred)
open Computational.Proofs.SignalPqxdh.AtomicLift (
  compRename compRename_eval embedEnv embedTy embedVal embedVal_projVal keyIndUnsupportedPrimW
  liftKeyIndHandle liftKeyIndHandle_eval mapComp mapComp_eval projVal projVal_embedVal tlGapDhKeyInd
  tlSigDdhKeyInd
)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs (
  callGdhActiveHandle extract1KeyActiveC fgKeyInd1KeyGapDhActiveAtomicProg
  fgKeyInd1KeyGapDhActiveDslProg gdh1KeyActiveHandle gdh1KeyActiveStateTy genSpkGdhActiveB
  initiateActiveGdhB initiateGdhActiveInnerB optNatMatchesE saInner saTP sig1KeyActiveHandleC
  sig1KeyActiveInitiateCheckC sig1KeyActivePreDispatchC sig1KeyActiveStTy
  sigKeyInd1KeyActiveAtomicProg sigKeyInd1KeyActiveDslProg
)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (
  extract1KeyActiveC_unsupported gdh1KeyKindHandleC gdhKindAcceptNoOpkSessLeg
  gdhKindAcceptOpkSessLeg gdhKindInitiateSessLeg genOpkActiveGdhB_unsupported
  genSpk1KeyActiveGdhB_unsupported initPrin1KeyActiveGdhB_unsupported liftSigDdhSessArm
  sig1KeyActiveInitPrinB_unsupported sig1KeyKindHandleC sig1KeyTargetGenSpkB_unsupported
  sigKindAcceptNoOpkSessLeg sigKindAcceptOpkSessLeg sigKindInitiateSessLeg
)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (
  accPayToNatE initPayToNatE
)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKSimBase (
  BaseOnlineLenInv beq_fixSent_of_le_mOn bumpPred_keyIndSimPred_sum checkProvC_min_eq
  dispatchKeyIndQ_eval fixSent keyIndSimBounds keyIndSimPred keyIndSimPred_one_iff_kind
  keyIndSimPred_zero_iff_kind runAt2_eval stPrinList stRespsList stSessList stSpksList
  take_min_eq_of_length_le
)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK (
  KeyIndKFuels acceptNoOpkGdhShadowB acceptOpkGdh2ShadowB acceptOpkGdhCoreShadowB fgListAndShadowTy
  fgPatchShadowC fgSessCtrTy fgShadowAtomicTy initiateGdh2ShadowB initiateGdhActiveShadowInnerB
  keyIndKFuelsOfBudget seqFgEntryTy simShadowAtomicTy
)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKSimBase (
  FgEntryA Gdh1KeyActiveSimInv GdhSimInv KeyIndStepSim RoFgEntryWf Sig1KeyActiveSimInv
  entryMatchesC_unsupported_zero fgEntryDk fixParamsSent forgetGdh1KeyActiveK forgetSig1KeyActiveK
  liftGdhComp_unsupported_keyInd
)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoCacheRefine (
  ShadowRelB192 TaggedEntry roEntriesOf roEntriesOf_cons_sess
)
open _root_.ReductionDsl (
  Comp CostedReduction Env Expr Iface Ty Var drKeyT findML pqAtomicOps pqAtomicSig pqKeyIndCodec
)
open _root_.SignalPqxdh (
  Bytes HandshakeHdr KeyIndQuery PreKeyBundleInput QueryBudget Setup gapDhOracleSpec sigAndDdhSpec
  sigOracleSpec
)
open _root_.SignalPqxdh.LegacyCosted (
  B ChallengerOracle U32 bundleV gapDhDdhOracle hdrV keyIndCodec keyIndQenc pqChalIface pqGapDhIface
  pqPrimIface pqSig pqSigAndDdhIface pqxdhOps sigAndDdhOracle
)
open _root_.SignalPqxdh.Security (keyIndQueryKind)
open _root_.SignalPqxdh.Security.FgGapDh (GdhSimSpec)
open _root_.SignalPqxdh.Security.FgGapDh1Key (liftGdhToSign)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (
  Env.get_succ' Env.get_zero' Ext Ext.refl_wk' Ext.step_wk' PT accQTy acceptNoOpkGdhB acceptOpkGdh2B
  anyMV bindV buOpkB buPqspkB buSpkB caseOptV caseSumV checkProvC chooseInitRandC chooseRespRandC
  computeOptPosInitC computePosC corruptB drKeyTy eAny eCaseOpt eCaseSum eFind eLet eLet2 eMap
  embedGdhSigDdh_bind embedGdhSigDdh_pure encEC_eval encKEM_eval entryMatchesC ephSidMatchesE eqB
  eqU32 feDk feMk fgPatchC fgPatchEntryTy fgPosTy findHonestC findMV finishAcceptGdhC gPrim
  gdhHandle2 genOpkGdh2B genSpkGdh2B hdEkAPk hdIkAPk hdOpkId hdPqspkId hdSpkId honestPeerC
  initPrinGdh2B initQTy initSidE initiateGdh2B isAdvPowsE isGameOpkC isGameSpkC isSomeE
  keyIndQueryTy keyIndRespEntryTy keyIndRespTy keyIndSessionEntryTy keyIndStateTy koskBundleOkPowsC
  koskSenderOkPowsC kyberCheckE kyberEq lenB letV letV_eval liftBase liftGdhToSigDdh
  liftGdhToSigDdh_eval litB litB_eval lookupSpkSkC mkPairPosC mkSecretPosC nat2Eq nat3Eq natEq
  natEq_eval nonZero32 oeOpkPk oeUpd opkEntryTy optFst optSnd optU32Eq orE pa2DhFlag
  pa2EphTarget pa2Mk pa2OpkMode pa2U paDhFlag paEphIdx paOpkMode paU paUp paV params2Ty paramsTy
  partnerC preKeyBundleTy principalEntryTy qHdr qIsCanonical qJ qK qKJO qKemDecaps qKemEncaps
  qKemKeyGen qO qPow8 qSigDdhSign qSigPkGen qSigSign qSigVerify qX25519 qX25519Base rAccFresh
  rDrKey rHdr rInitUnfresh rNone reMk reUpd registerGdhB renamePair resolveSigPkC revealB
  revealSpkB roParsedC roRawFallbackC s1Base s1Fg s1Forgery s1Pk s1Prim s1Upd sBytes32 sDrKey96
  sRandom64 sbPqspkPk sbSpkPk seSid seUpd sidEq_eval simTy smBase smFgL smLog
  smMk smPows smRaw smUpd spkBundleEntryTy stAdv stKyb stOpks stPrin stResps stRo stSecb
  stSess stSpks stUpd stUsedN stUsedO testB u32OfNat v wrapBase2 wrapSim2
)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (
  Ren liftGdhComp_eval liftGdhToSign_bind liftGdhToSign_map liftGdhToSign_pure
  mem_support_liftGdhToSign pullEnv_twoVarRen renameComp renameComp_eval sigChalQ_dsl
)

private abbrev E := Expr pqxdhOps
private abbrev C {ι : Type} {T : OracleSpec ι} (I : Iface pqSig T) := Comp pqxdhOps I

private abbrev simShadow (sm : simTy.denote) (fgSh : fgSessCtrTy.denote)
    (fgShFull : fgShadowAtomicTy.denote) : simShadowAtomicTy.denote :=
  (embedVal simTy sm, ((embedVal fgSessCtrTy fgSh).1, ((embedVal fgSessCtrTy fgSh).2, fgShFull.2.2)))

@[local simp] private theorem v_eval_cons {Γ Δ : List PT} {σ τ : PT} [Ext Γ Δ]
    (x : Var Γ τ) (a : σ.denote) (env : Env Δ) :
    (@v Γ (σ :: Δ) τ Ext.step x).eval (.cons a env) = (v x).eval env := rfl

@[local simp] private theorem v_zero_eval {Γ : List PT} {τ : PT} (a : τ.denote) (env : Env Γ) :
    (@v (τ :: Γ) (τ :: Γ) τ Ext.refl .zero).eval (.cons a env) = a := rfl

private theorem bind_congr' {ι : Type} {spec : OracleSpec ι} {α β : Type}
    {m₁ m₂ : OracleComp spec α} {k₁ k₂ : α → OracleComp spec β}
    (hm : m₁ = m₂) (hk : ∀ a, k₁ a = k₂ a) : (m₁ >>= k₁) = (m₂ >>= k₂) := by
  rw [hm]
  exact congrArg (_ >>= ·) (funext hk)

private theorem op_eval_congr {Γ₁ Γ₂ : List PT} (op : pqxdhOps.Op)
    {e₁ : E Γ₁ (pqxdhOps.dom op)} {e₂ : E Γ₂ (pqxdhOps.dom op)} {env₁ : Env Γ₁} {env₂ : Env Γ₂}
    (h : e₁.eval env₁ = e₂.eval env₂) :
    (Expr.op op e₁).eval env₁ = (Expr.op op e₂).eval env₂ :=
  congrArg (pqxdhOps.eval op) h

private inductive VarList (Δ : List PT) : List PT → Type
  | nil : VarList Δ []
  | cons {A : PT} {Γ : List PT} : Var Δ A → VarList Δ Γ → VarList Δ (A :: Γ)

private def VarList.ren {Δ : List PT} : {Γ : List PT} → VarList Δ Γ → ∀ {τ}, Var Γ τ → Var Δ τ
  | _, .cons x _, _, .zero => x
  | _, .cons _ xs, _, .succ y => xs.ren y

private def VarList.eval {Δ : List PT} : {Γ : List PT} → VarList Δ Γ → Env Δ → Env Γ
  | _, .nil, _ => .nil
  | _, .cons x xs, env => .cons (env.get x) (xs.eval env)

private theorem VarList.get_ren {Δ : List PT} :
    {Γ : List PT} → (vs : VarList Δ Γ) → (env : Env Δ) → ∀ {τ} (x : Var Γ τ),
      env.get (vs.ren x) = (vs.eval env).get x
  | _, .cons _ _, _, _, .zero => rfl
  | _, .cons _ xs, env, _, .succ y => xs.get_ren env y

private theorem comp_eval_congr_canon {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ Δ₁ Δ₂ : List PT} {R : PT} (c1 c2 : C I Γ R) {d₁ : C I Δ₁ R} {d₂ : C I Δ₂ R}
    (vs₁ : VarList Δ₁ Γ) (vs₂ : VarList Δ₂ Γ) {env₁ : Env Δ₁} {env₂ : Env Δ₂}
    (h1 : compRename vs₁.ren c1 = d₁) (h2 : compRename vs₂.ren c2 = d₂)
    (hMid : c1.eval (vs₁.eval env₁) = c2.eval (vs₂.eval env₂)) : d₁.eval env₁ = d₂.eval env₂ := by
  rw [← h1, ← h2, compRename_eval c1 _ _ env₁ (vs₁.get_ren env₁),
    compRename_eval c2 _ _ env₂ (vs₂.get_ren env₂), hMid]

private theorem comp_eval_congr2 {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {A β R : PT} {Γ₁ Γ₂ Δ₁ Γ₁' Γ₂' Δ₂ : List PT}
    [Ext Γ₁ Δ₁] [Ext Γ₂ Δ₁] [Ext Γ₁' Δ₂] [Ext Γ₂' Δ₂]
    (c : ℕ → C I [A, β] R) (K₁ K₂ : ℕ) {d₁ : C I Δ₁ R} {d₂ : C I Δ₂ R}
    (a₁ : Var Γ₁ A) (b₁ : Var Γ₂ β) (a₂ : Var Γ₁' A) (b₂ : Var Γ₂' β)
    {env₁ : Env Δ₁} {env₂ : Env Δ₂}
    (h1 : compRename (VarList.cons (Ext.wk a₁) (.cons (Ext.wk b₁) .nil)).ren (c K₁) = d₁)
    (h2 : compRename (VarList.cons (Ext.wk a₂) (.cons (Ext.wk b₂) .nil)).ren (c K₂) = d₂)
    (ha : (v a₁).eval env₁ = (v a₂).eval env₂) (hb : (v b₁).eval env₁ = (v b₂).eval env₂)
    (hMid : (c K₁).eval (.cons ((v a₁).eval env₁) (.cons ((v b₁).eval env₁) .nil)) =
      (c K₂).eval (.cons ((v a₁).eval env₁) (.cons ((v b₁).eval env₁) .nil))) :
    d₁.eval env₁ = d₂.eval env₂ :=
  comp_eval_congr_canon (c K₁) (c K₂) _ _ h1 h2 (by
    simp only [v, Expr.eval] at ha hb hMid
    simpa only [VarList.eval, ← ha, ← hb] using hMid)

set_option allowUnsafeReducibility true
attribute [local implicit_reducible] pqPrimIface

section QueryCongr

variable {Γ₁ Γ₂ : List PT} {env₁ : Env Γ₁} {env₂ : Env Γ₂}

private theorem query_eval_congr {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {tag : I.Tag} {e₁ : E Γ₁ (I.dom tag)} {e₂ : E Γ₂ (I.dom tag)} (h : e₁.eval env₁ = e₂.eval env₂) :
    (Comp.query tag e₁ : C I Γ₁ (I.cod tag)).eval env₁ =
      (Comp.query tag e₂ : C I Γ₂ (I.cod tag)).eval env₂ :=
  congrArg (fun x => I.dec tag x <$> liftM (OracleSpec.query (I.enc tag x))) h

private theorem liftBase_eq_liftChal {Ch : ChallengerOracle} {Γ : List PT} {t : PT}
    (c : C pqPrimIface Γ t) : liftBase (C := Ch) c = Comp.liftChal (C := Ch) c := by
  induction c <;> simp [liftBase, Comp.liftChal, *]
  all_goals rfl

private theorem liftBase_eval_congr {Ch : ChallengerOracle} {t : PT}
    {c₁ : C pqPrimIface Γ₁ t} {c₂ : C pqPrimIface Γ₂ t} (h : c₁.eval env₁ = c₂.eval env₂) :
    (liftBase (C := Ch) c₁).eval env₁ = (liftBase (C := Ch) c₂).eval env₂ := by
  rw [liftBase_eq_liftChal, liftBase_eq_liftChal, Comp.eval_liftChal, Comp.eval_liftChal, h]

end QueryCongr

public section

/-- Online `fgPatchShadowC` vs `fgPatchC` simulation and `ShadowRelB192` preservation. -/
theorem fgPatchShadowC_sim {S : Setup} {b : QueryBudget}
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ₁ Γ₁' Γ₂' Γ₃' Γ₄' Γ₅' Δ₂ : List PT}
    [Ext Γ₁ Δ₁] [Ext Γ₂ Δ₁] [Ext Γ₃ Δ₁] [Ext Γ₄ Δ₁] [Ext Γ₅ Δ₁]
    [Ext Γ₁' Δ₂] [Ext Γ₂' Δ₂] [Ext Γ₃' Δ₂] [Ext Γ₄' Δ₂] [Ext Γ₅' Δ₂]
    (pos1₁ : Var Γ₁ fgPosTy) (pos2₁ : Var Γ₂ fgPosTy) (pos3₁ : Var Γ₃ fgPosTy)
    (pos4₁ : Var Γ₄ (.opt fgPosTy)) (ss₁ : Var Γ₅ (B 32))
    (fgL₁ : Expr pqxdhOps Δ₁ (.list fgPatchEntryTy))
    (fgSess₁ : Expr pqxdhOps Δ₁ (.list seqFgEntryTy))
    (ctr₁ : Expr pqxdhOps Δ₁ .nat)
    (pos1₂ : Var Γ₁' fgPosTy) (pos2₂ : Var Γ₂' fgPosTy) (pos3₂ : Var Γ₃' fgPosTy)
    (pos4₂ : Var Γ₄' (.opt fgPosTy)) (ss₂ : Var Γ₅' (B 32))
    (fgL₂ : Expr pqxdhOps Δ₂ (.list fgPatchEntryTy))
    (env₁ : Env Δ₁) (env₂ : Env Δ₂)
    (fgRoAvl : _)
    (hp1 : env₁.get (Ext.wk pos1₁) = env₂.get (Ext.wk pos1₂))
    (hp2 : env₁.get (Ext.wk pos2₁) = env₂.get (Ext.wk pos2₂))
    (hp3 : env₁.get (Ext.wk pos3₁) = env₂.get (Ext.wk pos3₂))
    (hp4 : env₁.get (Ext.wk pos4₁) = env₂.get (Ext.wk pos4₂))
    (hss : env₁.get (Ext.wk ss₁) = env₂.get (Ext.wk ss₂))
    (hL  : fgL₁.eval env₁ = fgL₂.eval env₂)
    (hLenK : (fgL₁.eval env₁).length ≤ (keyIndKFuelsOfBudget S b).kFg)
    (hLenQ : (fgL₁.eval env₁).length ≤ b.q_total)
    (hCtrRoom : ctr₁.eval env₁ + 1 ≤ b.q_total)
    {c1 : ℕ}
    (hShadow : ∃ tagged : List (TaggedEntry Bytes FgEntryA),
      ShadowRelB192 (drKeyT (ℓ := 0) (Pt := Empty)) b.q_total (keyIndKFuelsOfBudget S b).kAvl
        fgEntryDk (embedVal (.list fgPatchEntryTy) (fgL₁.eval env₁))
        tagged fgRoAvl (embedVal (.list seqFgEntryTy) (fgSess₁.eval env₁)) (ctr₁.eval env₁) ∧
      (∀ te ∈ tagged, ∀ sec, te.tag = .ro sec → RoFgEntryWf sec te.entry) ∧
      (roEntriesOf fgEntryDk tagged).length ≤ c1) :
    (fun r => (r.1, r.2.1)) <$>
      (fgPatchShadowC (keyIndKFuelsOfBudget S b).kFg
        pos1₁ pos2₁ pos3₁ pos4₁ ss₁ fgL₁ fgSess₁ ctr₁).eval env₁ =
      (fgPatchC b.q_total pos1₂ pos2₂ pos3₂ pos4₂ ss₂ fgL₂).eval env₂ ∧
    ∀ r ∈ support
      ((fgPatchShadowC (keyIndKFuelsOfBudget S b).kFg
        pos1₁ pos2₁ pos3₁ pos4₁ ss₁ fgL₁ fgSess₁ ctr₁).eval env₁),
      (embedVal (.list seqFgEntryTy) r.2.2.1).length ≤
        (embedVal (.list seqFgEntryTy) (fgSess₁.eval env₁)).length + 1 ∧
      ∃ tagged' : List (TaggedEntry Bytes FgEntryA),
        ShadowRelB192 (drKeyT (ℓ := 0) (Pt := Empty)) b.q_total (keyIndKFuelsOfBudget S b).kAvl
          fgEntryDk (embedVal (.list fgPatchEntryTy) r.2.1)
          tagged' fgRoAvl (embedVal (.list seqFgEntryTy) r.2.2.1) r.2.2.2 ∧
        (∀ te ∈ tagged', ∀ sec, te.tag = .ro sec → RoFgEntryWf sec te.entry) ∧
        (roEntriesOf fgEntryDk tagged').length ≤ c1 := by
  obtain ⟨tagged, hRel, hValidRo, hRoLe⟩ := hShadow
  unfold fgPatchShadowC fgPatchC
  simp only [letV_eval, bindV, caseOptV, findMV, Comp.eval, v, Expr.eval,
    Env.get_zero', Env.get_succ', Ext.step_wk', Ext.refl_wk',
    List.take_of_length_le hLenK, hL ▸ List.take_of_length_le hLenQ, map_bind]
  refine ⟨?_, fun r hr => ?_⟩
  · let L : List PT := [fgPosTy, fgPosTy, fgPosTy, .opt fgPosTy, B 32, fgPatchEntryTy]
    let em0 := entryMatchesC (Γ₁ := L) (Γ₂ := L) (Γ₃ := L) (Γ₄ := L) (Γ₅ := L) (Δ := L)
      .zero (.succ .zero) (.succ (.succ .zero)) (.succ (.succ (.succ .zero)))
      (.succ (.succ (.succ (.succ .zero)))) (.succ (.succ (.succ (.succ (.succ .zero)))))
    refine bind_congr' (congrArg₂ findML (funext fun _ =>
        comp_eval_congr_canon em0 em0
          (.cons (Ext.wk pos1₁) (.cons (Ext.wk pos2₁) (.cons (Ext.wk pos3₁)
            (.cons (Ext.wk pos4₁) (.cons (Ext.wk ss₁) (.cons .zero .nil))))))
          (.cons (Ext.wk pos1₂) (.cons (Ext.wk pos2₂) (.cons (Ext.wk pos3₂)
            (.cons (Ext.wk pos4₂) (.cons (Ext.wk ss₂) (.cons .zero .nil)))))) rfl rfl (by
            simp only [VarList.eval, Env.get_zero', Env.get_succ', Ext.step_wk',
              hp1, hp2, hp3, hp4, hss])) hL) fun o => ?_
    cases o
    · simp only [map_bind, map_pure]
      exact bind_congr' rfl fun _ => by
        simp only [feMk, Expr.eval, Env.get_zero', Env.get_succ', hp1, hp2, hp3, hp4, hss, hL]
    · simp only [feDk, Expr.eval, Env.get_zero', hL, map_pure]
  · rw [mem_support_bind_iff] at hr
    rcases hr with ⟨_ | _, _, hr⟩
    · simp only [mem_support_bind_iff, mem_support_pure_iff] at hr
      rcases hr with ⟨dk, _, rfl⟩
      refine ⟨by simp [embedVal],
        ⟨⟨ctr₁.eval env₁, .sess, embedVal fgPatchEntryTy
            (env₁.get (Ext.wk pos1₁), (env₁.get (Ext.wk pos2₁), (env₁.get (Ext.wk pos3₁),
              (env₁.get (Ext.wk pos4₁), (env₁.get (Ext.wk ss₁), dk)))))⟩ :: tagged,
          hRel.cons_sess _ hCtrRoom,
          fun te hMem sec hTag => (List.mem_cons.mp hMem).elim (fun h => nomatch h ▸ hTag)
            (fun h => hValidRo te h sec hTag),
          (roEntriesOf_cons_sess _ _ _ _).symm ▸ hRoLe⟩⟩
    · simp only [mem_support_pure_iff] at hr
      exact hr ▸ ⟨Nat.le_succ _, ⟨tagged, hRel, hValidRo, hRoLe⟩⟩

end

section PrimCongr

variable {Γ₁ Γ₂ Δ₁ Δ₂ : List PT} {K₁ K₂ : ℕ} {env₁ : Env Γ₁} {env₂ : Env Γ₂}

private theorem take_congr_le {α : Type} {l₁ l₂ : List α} (hEq : l₁ = l₂) (hLen : l₁.length ≤ K₁)
    (hLe : K₁ ≤ K₂) : l₁.take K₁ = l₂.take K₂ := by
  rw [List.take_of_length_le hLen, ← hEq, List.take_of_length_le (Nat.le_trans hLen hLe)]

private theorem eFind_congr_le {τ : PT} {xs₁ : E Γ₁ (.list τ)} {xs₂ : E Γ₂ (.list τ)}
    {p₁ : Var (τ :: Γ₁) τ → E (τ :: Γ₁) .bool} {p₂ : Var (τ :: Γ₂) τ → E (τ :: Γ₂) .bool}
    (hxs : xs₁.eval env₁ = xs₂.eval env₂) (hLen : (xs₁.eval env₁).length ≤ K₁) (hLe : K₁ ≤ K₂)
    (hp : ∀ x, (p₁ .zero).eval (.cons x env₁) = (p₂ .zero).eval (.cons x env₂)) :
    (eFind K₁ xs₁ p₁).eval env₁ = (eFind K₂ xs₂ p₂).eval env₂ := by
  simp only [eFind, Expr.eval, take_congr_le hxs hLen hLe]
  exact congrArg (List.find? · _) (funext hp)

private theorem eAny_congr_le {τ : PT} {xs₁ : E Γ₁ (.list τ)} {xs₂ : E Γ₂ (.list τ)}
    {p₁ : Var (τ :: Γ₁) τ → E (τ :: Γ₁) .bool} {p₂ : Var (τ :: Γ₂) τ → E (τ :: Γ₂) .bool}
    (hxs : xs₁.eval env₁ = xs₂.eval env₂) (hLen : (xs₁.eval env₁).length ≤ K₁) (hLe : K₁ ≤ K₂)
    (hp : ∀ x, (p₁ .zero).eval (.cons x env₁) = (p₂ .zero).eval (.cons x env₂)) :
    (eAny K₁ xs₁ p₁).eval env₁ = (eAny K₂ xs₂ p₂).eval env₂ := by
  simp only [eAny, Expr.eval, take_congr_le hxs hLen hLe]
  exact congrArg (List.any _) (funext hp)

private theorem eMap_congr_le {τ τ₂ : PT} {xs₁ : E Γ₁ (.list τ)} {xs₂ : E Γ₂ (.list τ)}
    {f₁ : Var (τ :: Γ₁) τ → E (τ :: Γ₁) τ₂} {f₂ : Var (τ :: Γ₂) τ → E (τ :: Γ₂) τ₂}
    (hxs : xs₁.eval env₁ = xs₂.eval env₂) (hLen : (xs₁.eval env₁).length ≤ K₁) (hLe : K₁ ≤ K₂)
    (hf : ∀ x, (f₁ .zero).eval (.cons x env₁) = (f₂ .zero).eval (.cons x env₂)) :
    (eMap K₁ xs₁ f₁).eval env₁ = (eMap K₂ xs₂ f₂).eval env₂ := by
  simp only [eMap, Expr.eval, take_congr_le hxs hLen hLe]
  exact congrArg (List.map · _) (funext hf)

private theorem mkSecretPosC_congr {z₁ : E Γ₁ (B 32)} {z₂ : E Γ₂ (B 32)}
    (hz : z₁.eval env₁ = z₂.eval env₂) :
    (mkSecretPosC z₁).eval env₁ = (mkSecretPosC z₂).eval env₂ := by
  simp only [mkSecretPosC, letV_eval, bindV, Comp.eval, gPrim, liftBase_eq_liftChal,
    Comp.eval_liftChal, qIsCanonical, Expr.eval, v_zero_eval, v_eval_cons, hz]

private theorem computePosC_congr {sk1₁ sk2₁ pk1₁ pk2₁ : E Γ₁ (B 32)}
    {sk1₂ sk2₂ pk1₂ pk2₂ : E Γ₂ (B 32)}
    (hsk1 : sk1₁.eval env₁ = sk1₂.eval env₂) (hsk2 : sk2₁.eval env₁ = sk2₂.eval env₂)
    (hpk1 : pk1₁.eval env₁ = pk1₂.eval env₂) (hpk2 : pk2₁.eval env₁ = pk2₂.eval env₂) :
    (computePosC sk1₁ sk2₁ pk1₁ pk2₁).eval env₁ = (computePosC sk1₂ sk2₂ pk1₂ pk2₂).eval env₂ := by
  have hb (e₁ : E Γ₁ (B 32)) (e₂ : E Γ₂ (B 32)) (h : e₁.eval env₁ = e₂.eval env₂) :
      (Expr.not (natEq (lenB e₁) (.nat 0))).eval env₁ =
        (Expr.not (natEq (lenB e₂) (.nat 0))).eval env₂ := by
    simp only [Expr.eval, natEq_eval]
    exact congrArg (fun x => !(x == 0)) (congrArg (pqxdhOps.eval _) h)
  unfold computePosC
  simp only [Comp.eval, hb _ _ hsk1, hb _ _ hsk2]
  split_ifs
  · exact bind_congr' (liftBase_eval_congr (query_eval_congr (by simp [Expr.eval, hsk1, hpk2])))
      fun _ => mkSecretPosC_congr rfl
  · exact bind_congr' (liftBase_eval_congr (query_eval_congr (by simp [Expr.eval, hsk2, hpk1])))
      fun _ => mkSecretPosC_congr rfl
  · simp only [mkPairPosC, letV_eval, bindV, Comp.eval, gPrim, liftBase_eq_liftChal,
      Comp.eval_liftChal, qPow8, Expr.eval, v_zero_eval, v_eval_cons, hpk1, hpk2]

private theorem computeOptPosInitC_congr {sk1₁ pk1₁ : E Γ₁ (B 32)}
    {opk₁ : E Γ₁ (.opt (.prod U32 (B 32)))} {sk1₂ pk1₂ : E Γ₂ (B 32)}
    {opk₂ : E Γ₂ (.opt (.prod U32 (B 32)))}
    (hsk1 : sk1₁.eval env₁ = sk1₂.eval env₂) (hpk1 : pk1₁.eval env₁ = pk1₂.eval env₂)
    (hopk : opk₁.eval env₁ = opk₂.eval env₂) :
    (computeOptPosInitC sk1₁ pk1₁ opk₁).eval env₁ = (computeOptPosInitC sk1₂ pk1₂ opk₂).eval env₂ := by
  simp only [computeOptPosInitC, letV_eval, caseOptV, Comp.eval, Expr.eval, v_zero_eval, hopk]
  cases opk₂.eval env₂
  · rfl
  · exact bind_congr' (computePosC_congr (by simp [Expr.eval, hsk1]) rfl (by simp [Expr.eval, hpk1]) rfl)
      fun _ => rfl

private abbrev kybEntryTy : PT := .prod .nat (.prod U32 (.prod U32 (B 32)))

private theorem kyberCheckE_sim {used₁ : E Γ₁ (.list kybEntryTy)} {entry₁ : E Γ₁ kybEntryTy}
    {used₂ : E Γ₂ (.list kybEntryTy)} {entry₂ : E Γ₂ kybEntryTy}
    (hu : used₁.eval env₁ = used₂.eval env₂) (he : entry₁.eval env₁ = entry₂.eval env₂)
    (hLen : (used₁.eval env₁).length ≤ K₁) (hLe : K₁ ≤ K₂) :
    (kyberCheckE K₁ used₁ entry₁).eval env₁ = (kyberCheckE K₂ used₂ entry₂).eval env₂ := by
  simp only [kyberCheckE, eLet2, eLet, Expr.eval, v_eval_cons, v_zero_eval]
  exact if_congr (Eq.to_iff (congrArg (· = true) (eAny_congr_le hu hLen hLe fun _ => by
    simp only [kyberEq, natEq, eqU32, eqB, Expr.eval, v_eval_cons, v_zero_eval, he]
    rfl))) (by simp [hu]) (by simp [hu, he])

end PrimCongr

private theorem ite_bool_congr {α : Type} {b₁ b₂ : Bool} {t₁ t₂ e₁ e₂ : α}
    (hb : b₁ = b₂) (ht : t₁ = t₂) (he : e₁ = e₂) :
    (if b₁ = true then t₁ else e₁) = if b₂ = true then t₂ else e₂ := by
  rw [hb, ht, he]

section SetupPrimCongr

variable (S : Setup) {Γ₁ Γ₂ Δ₁ Δ₂ : List PT} {K₁ K₂ : ℕ} {env₁ : Env Δ₁} {env₂ : Env Δ₂}

private abbrev powsListTy : PT := .list (.prod (B 32) (B 32))

private theorem isAdvPowsE_sim {pows₁ : E Δ₁ powsListTy} {pows₂ : E Δ₂ powsListTy}
    {pk₁ : E Δ₁ (B 32)} {pk₂ : E Δ₂ (B 32)} (hpows : pows₁.eval env₁ = pows₂.eval env₂)
    (hpk : pk₁.eval env₁ = pk₂.eval env₂) (hPows : (pows₁.eval env₁).length ≤ K₁) (hLe : K₁ ≤ K₂) :
    (isAdvPowsE K₁ pows₁ pk₁).eval env₁ = (isAdvPowsE K₂ pows₂ pk₂).eval env₂ := by
  simp only [isAdvPowsE, eLet, eAny, eqB, Expr.eval, v_eval_cons, v_zero_eval, hpows, hpk]
  rw [take_congr_le rfl (hpows ▸ hPows) hLe]

section StPair

variable [Ext Γ₁ Δ₁] [Ext Γ₂ Δ₂] {st₁ : Var Γ₁ keyIndStateTy} {st₂ : Var Γ₂ keyIndStateTy}
variable (hst : (v st₁).eval env₁ = (v st₂).eval env₂) (hLe : K₁ ≤ K₂)
include hst hLe

private theorem findHonestC_sim {ik₁ : E Δ₁ (B 32)} {ik₂ : E Δ₂ (B 32)}
    (hik : ik₁.eval env₁ = ik₂.eval env₂) (hLen : (stPrinList ((v st₁).eval env₁)).length ≤ K₁) :
    (findHonestC S K₁ st₁ ik₁).eval env₁ = (findHonestC S K₂ st₂ ik₂).eval env₂ := by
  simp only [findHonestC, letV_eval, findMV, bindV, Comp.eval, qPow8, stPrin, eqB, Expr.eval,
    v_zero_eval, v_eval_cons, hst]
  rw [hik, take_min_eq_of_length_le _ (hst ▸ hLen) hLe]

private theorem koskSenderOkPowsC_sim {pows₁ : E Δ₁ powsListTy} {ik₁ : E Δ₁ (B 32)}
    {pows₂ : E Δ₂ powsListTy} {ik₂ : E Δ₂ (B 32)} (hpows : pows₁.eval env₁ = pows₂.eval env₂)
    (hik : ik₁.eval env₁ = ik₂.eval env₂) (hPrin : (stPrinList ((v st₁).eval env₁)).length ≤ K₁)
    (hPows : (pows₁.eval env₁).length ≤ K₁) :
    (koskSenderOkPowsC S K₁ st₁ pows₁ ik₁).eval env₁ =
      (koskSenderOkPowsC S K₂ st₂ pows₂ ik₂).eval env₂ := by
  simp only [koskSenderOkPowsC, letV_eval, bindV, Comp.eval]
  refine bind_congr' (findHonestC_sim S (by simp [hst]) hLe (by simp [Expr.eval, hik])
      (by simpa using hPrin)) fun _ =>
    bind_congr' (query_eval_congr (by simp [Expr.eval, hik])) fun _ => by
      simp only [orE, isSomeE, Expr.eval, v_eval_cons, v_zero_eval]
      exact congrArg pure (ite_bool_congr rfl rfl
        (isAdvPowsE_sim (by simp [Expr.eval, hpows]) rfl (by simpa [Expr.eval] using hPows) hLe))

private theorem lookupSpkSkC_sim {pows₁ : E Δ₁ powsListTy} {spk₁ : E Δ₁ (B 32)}
    {pows₂ : E Δ₂ powsListTy} {spk₂ : E Δ₂ (B 32)} (hpows : pows₁.eval env₁ = pows₂.eval env₂)
    (hspk : spk₁.eval env₁ = spk₂.eval env₂) (hSpks : (stSpksList ((v st₁).eval env₁)).length ≤ K₁)
    (hPows : (pows₁.eval env₁).length ≤ K₁) :
    (lookupSpkSkC S K₁ st₁ pows₁ spk₁).eval env₁ = (lookupSpkSkC S K₂ st₂ pows₂ spk₂).eval env₂ := by
  simp only [lookupSpkSkC, letV_eval, bindV, findMV, Comp.eval, qPow8, eCaseOpt, eFind, stSpks,
    sbSpkPk, eqB, litB, Expr.eval, v_zero_eval, v_eval_cons, hst, hpows]
  rw [hspk, take_min_eq_of_length_le _ (hst ▸ hSpks) hLe, take_congr_le rfl (hpows ▸ hPows) hLe]

private theorem resolveSigPkC_sim {ik₁ : E Δ₁ (B 32)} {ik₂ : E Δ₂ (B 32)}
    (hik : ik₁.eval env₁ = ik₂.eval env₂) (hLen : (stPrinList ((v st₁).eval env₁)).length ≤ K₁) :
    (resolveSigPkC S K₁ st₁ ik₁).eval env₁ = (resolveSigPkC S K₂ st₂ ik₂).eval env₂ := by
  simp only [resolveSigPkC, letV_eval, bindV, Comp.eval]
  exact bind_congr' (findHonestC_sim S (by simp [hst]) hLe (by simp [hik]) (by simpa using hLen))
    fun f => by
      cases f
      all_goals simp [eCaseOpt, Expr.eval, hik]

private theorem honestPeerC_sim {ik₁ : E Δ₁ (B 32)} {ik₂ : E Δ₂ (B 32)}
    (hik : ik₁.eval env₁ = ik₂.eval env₂) (hLen : (stPrinList ((v st₁).eval env₁)).length ≤ K₁) :
    (honestPeerC S K₁ st₁ ik₁).eval env₁ = (honestPeerC S K₂ st₂ ik₂).eval env₂ :=
  bind_congr' (findHonestC_sim S hst hLe hik hLen) fun f => by
    cases f
    all_goals simp [Comp.eval, eCaseOpt, Expr.eval]

private theorem chooseInitRandC_sim {s₁ : Var Δ₁ keyIndSessionEntryTy}
    {s₂ : Var Δ₂ keyIndSessionEntryTy} (hs : (v s₁).eval env₁ = (v s₂).eval env₂)
    (hLen : (stRespsList ((v st₁).eval env₁)).length ≤ K₁) :
    (chooseInitRandC S K₁ st₁ s₁).eval env₁ = (chooseInitRandC S K₂ st₂ s₂).eval env₂ :=
  comp_eval_congr2 (fun K => chooseInitRandC S K (Γ := [keyIndStateTy, keyIndSessionEntryTy])
      (Δ := [keyIndStateTy, keyIndSessionEntryTy]) .zero (.succ .zero)) K₁ K₂ st₁ s₁ st₂ s₂ rfl rfl
    hst hs (by
      simp only [chooseInitRandC, bindV, Comp.eval, gPrim, liftBase_eq_liftChal,
        Comp.eval_liftChal, findMV, stResps, Expr.eval, v, Ext.wk, Env.get]
      rw [take_min_eq_of_length_le _ (by simpa only [stRespsList, v, Expr.eval] using hLen) hLe])

private theorem chooseRespRandC_sim {r₁ : Var Δ₁ keyIndRespEntryTy}
    {r₂ : Var Δ₂ keyIndRespEntryTy} (hr : (v r₁).eval env₁ = (v r₂).eval env₂)
    (hLen : (stSessList ((v st₁).eval env₁)).length ≤ K₁) :
    (chooseRespRandC S K₁ st₁ r₁).eval env₁ = (chooseRespRandC S K₂ st₂ r₂).eval env₂ :=
  comp_eval_congr2 (fun K => chooseRespRandC S K (Γ := [keyIndStateTy, keyIndRespEntryTy])
      (Δ := [keyIndStateTy, keyIndRespEntryTy]) .zero (.succ .zero)) K₁ K₂ st₁ r₁ st₂ r₂ rfl rfl
    hst hr (by
      simp only [chooseRespRandC, bindV, Comp.eval, gPrim, liftBase_eq_liftChal,
        Comp.eval_liftChal, findMV, stSess, Expr.eval, v, Ext.wk, Env.get]
      rw [take_min_eq_of_length_le _ (by simpa only [stSessList, v, Expr.eval] using hLen) hLe])

private theorem koskBundleOkPowsC_sim {Γb₁ Γb₂ : List PT} [Ext Γb₁ Δ₁] [Ext Γb₂ Δ₂]
    {pows₁ : E Δ₁ powsListTy} {bu₁ : Var Γb₁ preKeyBundleTy}
    {pows₂ : E Δ₂ powsListTy} {bu₂ : Var Γb₂ preKeyBundleTy} {c : Fin 3 → ℕ}
    (hpows : pows₁.eval env₁ = pows₂.eval env₂) (hbu : (v bu₁).eval env₁ = (v bu₂).eval env₂)
    (hInv : BaseOnlineLenInv c ((v st₁).eval env₁)) (hc : c 0 ≤ K₁)
    (hPows : (pows₁.eval env₁).length ≤ K₁) :
    (koskBundleOkPowsC S K₁ st₁ pows₁ bu₁).eval env₁ =
      (koskBundleOkPowsC S K₂ st₂ pows₂ bu₂).eval env₂ := by
  simp only [koskBundleOkPowsC, letV_eval, bindV, caseOptV, Comp.eval]
  refine bind_congr' (findHonestC_sim S (by simp [hst]) hLe (by simp [Expr.eval, hbu])
        (by simpa using Nat.le_trans hInv.prin_le hc))
      fun _ => bind_congr' (query_eval_congr (by simp [Expr.eval, hbu])) fun _ =>
    bind_congr' (by
      simp only [isGameSpkC, letV_eval, anyMV, bindV, Comp.eval, qPow8, stSpks, sbSpkPk, buSpkB, eqB,
        Expr.eval, v_zero_eval, v_eval_cons, hst]
      rw [hbu, take_min_eq_of_length_le _ (hst ▸ Nat.le_trans hInv.spks_le hc) hLe]) fun _ =>
    bind_congr' (query_eval_congr (by simp [Expr.eval, hbu])) fun _ => bind_congr' ?_ fun _ => by
      simp only [orE, isSomeE, Expr.eval, v_eval_cons, v_zero_eval]
      exact congrArg pure (congrArg₂ Bool.and (congrArg₂ Bool.and
        (ite_bool_congr rfl rfl (isAdvPowsE_sim (by simp [hpows]) rfl (by simpa using hPows) hLe))
        (ite_bool_congr rfl rfl (isAdvPowsE_sim (by simp [hpows]) rfl (by simpa using hPows) hLe))) rfl)
  simp only [Expr.eval, v_eval_cons, hbu]
  cases ((v bu₂).eval env₂).2.2.2.2.1
  · rfl
  · refine bind_congr' (by
        simp only [isGameOpkC, letV_eval, anyMV, bindV, Comp.eval, qPow8, stOpks, oeOpkPk, eqB,
          Expr.eval, v_zero_eval, v_eval_cons, hst]
        rw [take_min_eq_of_length_le _ (hst ▸ Nat.le_trans hInv.opks_le hc) hLe]) fun _ =>
      bind_congr' rfl fun _ => by
        simp only [orE, Expr.eval, v_eval_cons, v_zero_eval]
        exact congrArg pure (ite_bool_congr rfl rfl
          (isAdvPowsE_sim (by simp [hpows]) rfl (by simpa using hPows) hLe))

private theorem checkProvC_sim {Γb₁ Γb₂ : List PT} [Ext Γb₁ Δ₁] [Ext Γb₂ Δ₂]
    {bu₁ : Var Γb₁ preKeyBundleTy} {bu₂ : Var Γb₂ preKeyBundleTy} {c : Fin 3 → ℕ}
    (hbu : (v bu₁).eval env₁ = (v bu₂).eval env₂)
    (hInv : BaseOnlineLenInv c ((v st₁).eval env₁)) (hc : c 0 ≤ K₁) :
    (checkProvC S K₁ st₁ bu₁).eval env₁ = (checkProvC S K₂ st₂ bu₂).eval env₂ :=
  comp_eval_congr2 (fun K => checkProvC S K (Γ₁ := [keyIndStateTy, preKeyBundleTy])
      (Γ₂ := [keyIndStateTy, preKeyBundleTy]) (Δ := [keyIndStateTy, preKeyBundleTy]) .zero (.succ .zero))
    K₁ K₂ st₁ bu₁ st₂ bu₂ rfl rfl hst hbu (checkProvC_min_eq S .zero (.succ .zero) _ hInv hc hLe)

end StPair

end SetupPrimCongr

public section

/-- Congruence for `extract1KeyActiveC` under fuel clamping `K₁ ≤ K₂` when `BaseOnlineLenInv` holds. -/
theorem extract1KeyActiveC_sim (S : Setup) {K₁ K₂ : Nat}
    {Γs₁ Γb₁ Δ₁ Γs₂ Γb₂ Δ₂ : List PT} [Ext Γs₁ Δ₁] [Ext Γb₁ Δ₁] [Ext Γs₂ Δ₂] [Ext Γb₂ Δ₂]
    (st₁ : Var Γs₁ Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.sig1KeyActiveStTy)
    (bu₁ : Var Γb₁ preKeyBundleTy)
    (st₂ : Var Γs₂ Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.sig1KeyActiveStTy)
    (bu₂ : Var Γb₂ preKeyBundleTy)
    (env₁ : Env Δ₁) (env₂ : Env Δ₂) {c : Fin 3 → ℕ}
    (htp : ((v st₁).eval env₁).1 = ((v st₂).eval env₂).1)
    (hsm : ((v st₁).eval env₁).2.1 = ((v st₂).eval env₂).2.1)
    (hpk : ((v st₁).eval env₁).2.2.2.1 = ((v st₂).eval env₂).2.2.2.1)
    (hfg : ((v st₁).eval env₁).2.2.2.2.2 = ((v st₂).eval env₂).2.2.2.2.2)
    (hbu : (v bu₁).eval env₁ = (v bu₂).eval env₂)
    (hInv : BaseOnlineLenInv c ((v st₁).eval env₁).2.1.1) (hc : c 0 ≤ K₁) (hLe : K₁ ≤ K₂) :
    (Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.extract1KeyActiveC
      S K₁ st₁ bu₁).eval env₁ =
    (Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.extract1KeyActiveC
      S K₂ st₂ bu₂).eval env₂ := by
  have hSpks := Nat.le_trans hInv.spks_le hc
  simp only [extract1KeyActiveC, letV_eval, Comp.eval]
  refine ite_bool_congr (by simp [Expr.eval, hbu]) ?_
    (by simp only [eCaseOpt, s1Forgery, Expr.eval, v_zero_eval, hfg])
  refine bind_congr' (liftBase_eval_congr (by
      simp only [letV_eval]
      exact honestPeerC_sim S (by simp [s1Base, s1Fg, smBase, Expr.eval, hsm]) hLe
        (by simp [Expr.eval, hbu])
        (by simpa [s1Base, s1Fg, smBase, Expr.eval] using Nat.le_trans hInv.prin_le hc)))
      fun peer =>
    bind_congr' (liftBase_eval_congr (query_eval_congr (by
      simp only [encEC_eval, buSpkB, Expr.eval, v_eval_cons, v_zero_eval, hpk, hbu]))) fun _ =>
    bind_congr' (liftBase_eval_congr (query_eval_congr (by
      simp only [encKEM_eval, buPqspkB, Expr.eval, v_eval_cons, v_zero_eval, hpk, hbu]))) fun _ => ?_
  simp only [Comp.eval, eCaseOpt, s1Forgery, Expr.eval, v_eval_cons, v_zero_eval, hfg]
  cases ((v st₂).eval env₂).2.2.2.2.2
  · cases peer
    · rfl
    · congr 1
      refine ite_bool_congr (by
          simp only [optNatMatchesE, saTP, eLet2, eLet, eCaseOpt, natEq, Expr.eval,
            v_eval_cons, v_zero_eval, htp]
          rfl)
        (ite_bool_congr (congrArg₂ Bool.and rfl (congrArg Bool.not
            (eAny_congr_le (by simp [s1Base, s1Fg, smBase, Expr.eval, hsm])
              (by simpa [s1Base, s1Fg, stSpks, stSpksList, smBase, Expr.eval] using hSpks) hLe fun _ => by
                simp only [natEq, eqB, sbSpkPk, buSpkB, Expr.eval, v_eval_cons, v_zero_eval, hbu]
                rfl)))
          (congrArg some (Prod.ext (op_eval_congr _ (op_eval_congr _ (congrArg (·.2.2.1) hbu)))
            (congrArg (·.2.2.2.1) hbu)))
          (ite_bool_congr (congrArg₂ Bool.and rfl (congrArg Bool.not
              (eAny_congr_le (by simp [s1Base, s1Fg, smBase, Expr.eval, hsm])
                (by simpa [s1Base, s1Fg, stSpks, stSpksList, smBase, Expr.eval] using hSpks) hLe fun _ => by
                  simp only [natEq, eqB, sbPqspkPk, buPqspkB, Expr.eval, v_eval_cons, v_zero_eval, hbu]
                  rfl)))
            (by simp only [encKEM_eval, buPqspkB, Expr.eval, v_eval_cons, hbu]) rfl)) rfl
  · rfl

end

section SimInvHelpers

variable {S : Setup} {b : QueryBudget} {c : Fin 3 → ℕ} {t : KeyIndQuery S}

private structure GdhSessCtx (S : Setup) (b : QueryBudget) (c : Fin 3 → ℕ) (t : KeyIndQuery S)
    (smVal : simTy.denote) (bSt₁Val bSt₂Val : keyIndStateTy.denote)
    (fgShVal : fgSessCtrTy.denote) : Prop where
  hbStEq : bSt₁Val = bSt₂Val
  hOn : BaseOnlineLenInv c bSt₁Val
  hc0K : c 0 ≤ (keyIndKFuelsOfBudget S b).kOn
  hkOnLe : (keyIndKFuelsOfBudget S b).kOn ≤ b.q_total
  hPowsLe : smVal.2.2.2.2.length ≤ (keyIndKFuelsOfBudget S b).kOn
  hCtrRoom : fgShVal.2 + 1 ≤ b.q_total
  hc0Bump : bumpPred (keyIndSimPred S) c t 0 = c 0 + 1

private theorem gdhSimInv_online_len_val {sm : simTy.denote} {sh : fgShadowAtomicTy.denote}
    (hInv : GdhSimInv S b c (embedVal simTy sm, sh)) : BaseOnlineLenInv c sm.1 :=
  (projVal_embedVal keyIndStateTy sm.1) ▸ hInv.online_len

private theorem mkGdhSessCtx {sm₁Val sm₂Val : simTy.denote}
    {bSt₁Val bSt₂Val : keyIndStateTy.denote} {fgShVal : fgSessCtrTy.denote}
    {fgShFull : fgShadowAtomicTy.denote} (hsm : sm₁Val = sm₂Val)
    (hbSt : bSt₁Val = sm₁Val.1) (hbSt₂ : bSt₂Val = sm₂Val.1)
    (ht0 : keyIndSimPred S 0 t = true) (hB : ∀ j, c j ≤ keyIndSimBounds b j)
    (hRoom : ∀ j, keyIndSimPred S j t → c j + 1 ≤ keyIndSimBounds b j)
    (hInv : GdhSimInv S b c (simShadow sm₁Val fgShVal fgShFull)) :
    GdhSessCtx S b c t sm₁Val bSt₁Val bSt₂Val fgShVal :=
  ⟨by rw [hbSt, hbSt₂, hsm], hbSt.symm ▸ gdhSimInv_online_len_val hInv, hB 0, Nat.min_le_right _ _,
    by simpa only [embedVal, List.length_map] using hInv.smPows_length_le_kOn hB,
    hInv.ctr_add_one_le_q_total hRoom, by simp only [bumpPred, ht0, ↓reduceIte]⟩

private theorem bump0 (ht0 : keyIndSimPred S 0 t = true) :
    bumpPred (keyIndSimPred S) c t 0 = c 0 + 1 := by simp [bumpPred, ht0]

private theorem bump1 (ht1 : keyIndSimPred S 1 t = false) :
    bumpPred (keyIndSimPred S) c t 1 = c 1 := by simp [bumpPred, ht1]

private theorem baseOnlineLenInv_mono_bump {bSt : keyIndStateTy.denote}
    (ht0 : keyIndSimPred S 0 t = true) (hOn : BaseOnlineLenInv c bSt) :
    BaseOnlineLenInv (bumpPred (keyIndSimPred S) c t) bSt := by
  let lift {n : ℕ} (h : n ≤ c 0) : n ≤ bumpPred (keyIndSimPred S) c t 0 :=
    (bump0 ht0).symm ▸ Nat.le_succ_of_le h
  exact ⟨lift hOn.prin_le, lift hOn.spks_le, lift hOn.opks_le, lift hOn.sess_le, lift hOn.resps_le,
    lift hOn.usedO_le, lift hOn.usedN_le, lift hOn.kyb_le, lift hOn.adv_le,
    bumpPred_keyIndSimPred_sum t hOn.counts_eq⟩

private theorem GdhSimInv_bump_online {sK : simShadowAtomicTy.denote}
    (ht0 : keyIndSimPred S 0 t = true) (ht1 : keyIndSimPred S 1 t = false)
    (hInv : GdhSimInv S b c sK) :
    GdhSimInv S b (bumpPred (keyIndSimPred S) c t) sK := by
  obtain ⟨tagged, hRel, hWf, hRoLe⟩ := hInv.fg_shadow
  exact ⟨baseOnlineLenInv_mono_bump ht0 hInv.online_len,
    (bump0 ht0).symm ▸ Nat.le_succ_of_le hInv.fg_sess_le, ⟨tagged, hRel, hWf, bump1 ht1 ▸ hRoLe⟩,
    bump1 ht1 ▸ hInv.raw_len, hInv.raw_shadow, bump1 ht1 ▸ hInv.log_len,
    (bump0 ht0).symm ▸ Nat.le_succ_of_le hInv.pows_len⟩

private def fgPatchPost (S : Setup) (b : QueryBudget) (c1 : ℕ)
    (fgShVal : fgSessCtrTy.denote) (fgShFull : fgShadowAtomicTy.denote)
    (r : (Ty.prod drKeyTy (.prod (.list fgPatchEntryTy) fgSessCtrTy)).denote) : Prop :=
  (embedVal (.list seqFgEntryTy) r.2.2.1).length ≤ (embedVal (.list seqFgEntryTy) fgShVal.1).length + 1 ∧
  ∃ tagged' : List (TaggedEntry Bytes FgEntryA),
    ShadowRelB192 (drKeyT (ℓ := 0) (Pt := Empty)) b.q_total (keyIndKFuelsOfBudget S b).kAvl
      fgEntryDk (embedVal (.list fgPatchEntryTy) r.2.1)
      tagged' fgShFull.2.2.1 (embedVal (.list seqFgEntryTy) r.2.2.1) r.2.2.2 ∧
    (∀ te ∈ tagged', ∀ sec, te.tag = .ro sec → RoFgEntryWf sec te.entry) ∧
    (roEntriesOf fgEntryDk tagged').length ≤ c1

private theorem GdhSimInv_after_fgPatch (sm : simTy.denote) (fgSh : fgSessCtrTy.denote)
    (fgShFull : fgShadowAtomicTy.denote) (bSt' : keyIndStateTy.denote)
    (patchR : (Ty.prod drKeyTy (.prod (.list fgPatchEntryTy) fgSessCtrTy)).denote)
    (ht0 : keyIndSimPred S 0 t = true) (ht1 : keyIndSimPred S 1 t = false)
    (hInv : GdhSimInv S b c (simShadow sm fgSh fgShFull))
    (hbSt' : BaseOnlineLenInv (bumpPred (keyIndSimPred S) c t) bSt')
    (hPatch : fgPatchPost S b (c 1) fgSh fgShFull patchR) :
    GdhSimInv S b (bumpPred (keyIndSimPred S) c t)
      (simShadow (bSt', (patchR.2.1, sm.2.2)) patchR.2.2 fgShFull) := by
  obtain ⟨hSessLen, tagged', hRel', hWf', hRoLe'⟩ := hPatch
  exact ⟨(projVal_embedVal keyIndStateTy bSt').symm ▸ hbSt',
    (bump0 ht0).symm ▸ Nat.le_trans hSessLen (Nat.succ_le_succ hInv.fg_sess_le),
    ⟨tagged', hRel', hWf', bump1 ht1 ▸ hRoLe'⟩, bump1 ht1 ▸ hInv.raw_len, hInv.raw_shadow,
    bump1 ht1 ▸ hInv.log_len, (bump0 ht0).symm ▸ Nat.le_succ_of_le hInv.pows_len⟩

private theorem gdhSimInv_cons_sess (sm : simTy.denote) (fgSh : fgSessCtrTy.denote)
    (fgShFull : fgShadowAtomicTy.denote) (se : keyIndSessionEntryTy.denote)
    (patchR : (Ty.prod drKeyTy (.prod (.list fgPatchEntryTy) fgSessCtrTy)).denote)
    (ht0 : keyIndSimPred S 0 t = true) (ht1 : keyIndSimPred S 1 t = false)
    (hInv : GdhSimInv S b c (simShadow sm fgSh fgShFull))
    (hPatch : fgPatchPost S b (c 1) fgSh fgShFull patchR) :
    let bSt := sm.1
    let bSt' : keyIndStateTy.denote :=
      (bSt.1, bSt.2.1, bSt.2.2.1, bSt.2.2.2.1, se :: bSt.2.2.2.2.1, bSt.2.2.2.2.2)
    GdhSimInv S b (bumpPred (keyIndSimPred S) c t)
      (simShadow (bSt', (patchR.2.1, sm.2.2)) patchR.2.2 fgShFull) :=
  let hOn := gdhSimInv_online_len_val hInv
  GdhSimInv_after_fgPatch sm fgSh fgShFull _ patchR ht0 ht1 hInv
    { baseOnlineLenInv_mono_bump ht0 hOn with
      sess_le := (bump0 ht0).symm ▸ Nat.succ_le_succ hOn.sess_le } hPatch

end SimInvHelpers

section SimCombinators

variable {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
variable {Γ₁ Γ₂ : List PT} {σ τ₁ τ₂ : PT} {Q : Prop}
variable {env₁ : Env Γ₁} {env₂ : Env Γ₂} {f : τ₁.denote → τ₂.denote} {P : τ₁.denote → Prop}

private abbrev GdhSimC (Q : Prop) (f : τ₁.denote → τ₂.denote) (P : τ₁.denote → Prop)
    (c₁ : C I Γ₁ τ₁) (c₂ : C I Γ₂ τ₂) (ρ₁ : Env Γ₁) (ρ₂ : Env Γ₂) : Prop :=
  f <$> c₁.eval ρ₁ = c₂.eval ρ₂ ∧ (Q → ∀ r ∈ support (c₁.eval ρ₁), P r)

private theorem GdhSimC.to_and {c₁ : C I Γ₁ τ₁} {c₂ : C I Γ₂ τ₂}
    (h : GdhSimC True f P c₁ c₂ env₁ env₂) :
    f <$> c₁.eval env₁ = c₂.eval env₂ ∧ ∀ r ∈ support (c₁.eval env₁), P r :=
  ⟨h.1, h.2 trivial⟩

private theorem sim_letV_eq {e₁ : E Γ₁ σ} {e₂ : E Γ₂ σ}
    {k₁ : Var (σ :: Γ₁) σ → C I (σ :: Γ₁) τ₁} {k₂ : Var (σ :: Γ₂) σ → C I (σ :: Γ₂) τ₂}
    (he : e₁.eval env₁ = e₂.eval env₂)
    (hk : ∀ a, a = e₁.eval env₁ →
      GdhSimC Q f P (k₁ .zero) (k₂ .zero) (.cons a env₁) (.cons a env₂)) :
    GdhSimC Q f P (letV e₁ k₁) (letV e₂ k₂) env₁ env₂ := by
  simp only [GdhSimC, letV_eval, ← he]
  exact hk _ rfl

private theorem sim_letV {e₁ : E Γ₁ σ} {e₂ : E Γ₂ σ}
    {k₁ : Var (σ :: Γ₁) σ → C I (σ :: Γ₁) τ₁} {k₂ : Var (σ :: Γ₂) σ → C I (σ :: Γ₂) τ₂}
    (he : e₁.eval env₁ = e₂.eval env₂)
    (hk : ∀ a, GdhSimC Q f P (k₁ .zero) (k₂ .zero) (.cons a env₁) (.cons a env₂)) :
    GdhSimC Q f P (letV e₁ k₁) (letV e₂ k₂) env₁ env₂ :=
  sim_letV_eq he fun a _ => hk a

private theorem sim_letV_lhs {e₁ : E Γ₁ σ} {k₁ : Var (σ :: Γ₁) σ → C I (σ :: Γ₁) τ₁}
    {c₂ : C I Γ₂ τ₂}
    (hk : ∀ a, a = e₁.eval env₁ → GdhSimC Q f P (k₁ .zero) c₂ (.cons a env₁) env₂) :
    GdhSimC Q f P (letV e₁ k₁) c₂ env₁ env₂ := by
  simp only [GdhSimC, letV_eval]
  exact hk _ rfl

private theorem sim_ite {b₁ : E Γ₁ .bool} {b₂ : E Γ₂ .bool}
    {t₁ e₁ : C I Γ₁ τ₁} {t₂ e₂ : C I Γ₂ τ₂} (hb : b₁.eval env₁ = b₂.eval env₂)
    (ht : GdhSimC Q f P t₁ t₂ env₁ env₂) (he : GdhSimC Q f P e₁ e₂ env₁ env₂) :
    GdhSimC Q f P (.ite b₁ t₁ e₁) (.ite b₂ t₂ e₂) env₁ env₂ := by
  simp only [GdhSimC, Comp.eval, hb]
  split_ifs
  · exact ht
  · exact he

private theorem sim_caseOptV {o₁ : E Γ₁ (.opt σ)} {o₂ : E Γ₂ (.opt σ)}
    {n₁ : C I Γ₁ τ₁} {n₂ : C I Γ₂ τ₂}
    {s₁ : Var (σ :: Γ₁) σ → C I (σ :: Γ₁) τ₁} {s₂ : Var (σ :: Γ₂) σ → C I (σ :: Γ₂) τ₂}
    (ho : o₁.eval env₁ = o₂.eval env₂) (hn : GdhSimC Q f P n₁ n₂ env₁ env₂)
    (hs : ∀ a, GdhSimC Q f P (s₁ .zero) (s₂ .zero) (.cons a env₁) (.cons a env₂)) :
    GdhSimC Q f P (caseOptV o₁ n₁ s₁) (caseOptV o₂ n₂ s₂) env₁ env₂ := by
  simp only [GdhSimC, caseOptV, Comp.eval, ho]
  cases o₂.eval env₂
  · exact hn
  · exact hs _

private theorem sim_bindV {c₁ : C I Γ₁ σ} {c₂ : C I Γ₂ σ}
    {k₁ : Var (σ :: Γ₁) σ → C I (σ :: Γ₁) τ₁} {k₂ : Var (σ :: Γ₂) σ → C I (σ :: Γ₂) τ₂}
    (hc : c₁.eval env₁ = c₂.eval env₂)
    (hk : ∀ a, GdhSimC Q f P (k₁ .zero) (k₂ .zero) (.cons a env₁) (.cons a env₂)) :
    GdhSimC Q f P (bindV c₁ k₁) (bindV c₂ k₂) env₁ env₂ :=
  ⟨by
      simp only [bindV, Comp.eval, hc, map_bind]
      exact bind_congr' rfl fun a => (hk a).1,
    fun hQ r hr => by
      simp only [bindV, Comp.eval, mem_support_bind_iff] at hr
      rcases hr with ⟨a, _, hr'⟩
      exact (hk a).2 hQ r hr'⟩

private theorem sim_ret_pure {e₁ : E Γ₁ τ₁} {e₂ : E Γ₂ τ₂}
    (hfe : f (e₁.eval env₁) = e₂.eval env₂) (hP : Q → P (e₁.eval env₁)) :
    GdhSimC (I := I) Q f P (.ret e₁) (.ret e₂) env₁ env₂ :=
  ⟨by simpa only [Comp.eval, map_pure] using congrArg pure hfe,
    fun hQ _ hr => by
      simp only [Comp.eval, mem_support_pure_iff] at hr
      exact hr ▸ hP hQ⟩

private theorem sim_gPrim {c₁ : C pqPrimIface Γ₁ σ} {c₂ : C pqPrimIface Γ₂ σ}
    {k₁ : Var (σ :: Γ₁) σ → C pqGapDhIface (σ :: Γ₁) τ₁}
    {k₂ : Var (σ :: Γ₂) σ → C pqGapDhIface (σ :: Γ₂) τ₂} (hc : c₁.eval env₁ = c₂.eval env₂)
    (hk : ∀ a, GdhSimC Q f P (k₁ .zero) (k₂ .zero) (.cons a env₁) (.cons a env₂)) :
    GdhSimC Q f P (bindV (gPrim c₁) k₁) (bindV (gPrim c₂) k₂) env₁ env₂ :=
  sim_bindV (liftBase_eval_congr hc) hk

section GdhRetHelpers

variable {S : Setup} {b : QueryBudget} {c : Fin 3 → ℕ} {t : KeyIndQuery S}
variable {fgShFull : fgShadowAtomicTy.denote}

private abbrev AccRetSim (S : Setup) (b : QueryBudget) (c : Fin 3 → ℕ) (t : KeyIndQuery S)
    (fgShFull : fgShadowAtomicTy.denote) (Q : Prop) {Δ₁ Δ₂ : List PT} :=
  GdhSimC (I := pqGapDhIface) (Γ₁ := Δ₁) (Γ₂ := Δ₂)
    (τ₁ := .prod keyIndRespTy (.prod simTy fgSessCtrTy)) (τ₂ := .prod keyIndRespTy simTy) Q
    (fun r => (r.1, r.2.1))
    (fun r => GdhSimInv S b (bumpPred (keyIndSimPred S) c t) (simShadow r.2.1 r.2.2 fgShFull))

private theorem sim_fgPatch {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Γs₁ Γf₁ Δ₁ Γ₁' Γ₂' Γ₃' Γ₄' Γ₅' Γs₂ Δ₂ : List PT}
    [Ext Γ₁ Δ₁] [Ext Γ₂ Δ₁] [Ext Γ₃ Δ₁] [Ext Γ₄ Δ₁] [Ext Γ₅ Δ₁] [Ext Γs₁ Δ₁] [Ext Γf₁ Δ₁]
    [Ext Γ₁' Δ₂] [Ext Γ₂' Δ₂] [Ext Γ₃' Δ₂] [Ext Γ₄' Δ₂] [Ext Γ₅' Δ₂] [Ext Γs₂ Δ₂]
    {pos1₁ : Var Γ₁ fgPosTy} {pos2₁ : Var Γ₂ fgPosTy} {pos3₁ : Var Γ₃ fgPosTy}
    {pos4₁ : Var Γ₄ (.opt fgPosTy)} {ss₁ : Var Γ₅ (B 32)} {sm₁ : Var Γs₁ simTy} {fgSh₁ : Var Γf₁ fgSessCtrTy}
    {pos1₂ : Var Γ₁' fgPosTy} {pos2₂ : Var Γ₂' fgPosTy} {pos3₂ : Var Γ₃' fgPosTy}
    {pos4₂ : Var Γ₄' (.opt fgPosTy)} {ss₂ : Var Γ₅' (B 32)} {sm₂ : Var Γs₂ simTy}
    {k₁ : Var (Ty.prod drKeyTy (.prod (.list fgPatchEntryTy) fgSessCtrTy) :: Δ₁) _ → C pqGapDhIface _ τ₁}
    {k₂ : Var (Ty.prod drKeyTy (.list fgPatchEntryTy) :: Δ₂) _ → C pqGapDhIface _ τ₂} {ρ₁ : Env Δ₁} {ρ₂ : Env Δ₂}
    (hp1 : ρ₁.get (Ext.wk pos1₁) = ρ₂.get (Ext.wk pos1₂)) (hp2 : ρ₁.get (Ext.wk pos2₁) = ρ₂.get (Ext.wk pos2₂))
    (hp3 : ρ₁.get (Ext.wk pos3₁) = ρ₂.get (Ext.wk pos3₂)) (hp4 : ρ₁.get (Ext.wk pos4₁) = ρ₂.get (Ext.wk pos4₂))
    (hss : ρ₁.get (Ext.wk ss₁) = ρ₂.get (Ext.wk ss₂)) (hsm : (v sm₁).eval ρ₁ = (v sm₂).eval ρ₂)
    (hB : ∀ j, c j ≤ keyIndSimBounds b j) (hCtrRoom : ((v fgSh₁).eval ρ₁).2 + 1 ≤ b.q_total)
    (hInv : GdhSimInv S b c (simShadow ((v sm₁).eval ρ₁) ((v fgSh₁).eval ρ₁) fgShFull))
    (hk : ∀ patchR, GdhSimC (fgPatchPost S b (c 1) ((v fgSh₁).eval ρ₁) fgShFull patchR)
      f P (k₁ .zero) (k₂ .zero) (.cons patchR ρ₁)
      (.cons ((patchR.1, patchR.2.1) : (Ty.prod drKeyTy (.list fgPatchEntryTy)).denote) ρ₂)) :
    GdhSimC True f P
      (bindV (fgPatchShadowC (keyIndKFuelsOfBudget S b).kFg
        pos1₁ pos2₁ pos3₁ pos4₁ ss₁ (smFgL (v sm₁)) (.fst (v fgSh₁)) (.snd (v fgSh₁))) k₁)
      (bindV (fgPatchC b.q_total pos1₂ pos2₂ pos3₂ pos4₂ ss₂ (smFgL (v sm₂))) k₂) ρ₁ ρ₂ := by
  have hfg := fgPatchShadowC_sim (S := S) (b := b)
    pos1₁ pos2₁ pos3₁ pos4₁ ss₁ (smFgL (v sm₁)) (.fst (v fgSh₁)) (.snd (v fgSh₁))
    pos1₂ pos2₂ pos3₂ pos4₂ ss₂ (smFgL (v sm₂)) ρ₁ ρ₂ fgShFull.2.2.1
    hp1 hp2 hp3 hp4 hss (by simp [smFgL, Expr.eval, hsm])
    (by simpa [smFgL, Expr.eval, embedVal] using hInv.fgL_length_le_kFg hB)
    (by simpa [smFgL, Expr.eval, embedVal] using hInv.fgL_length_le_q_total hB)
    (by simpa [Expr.eval] using hCtrRoom)
    (by simpa only [simShadow, smFgL, Expr.eval, embedVal] using hInv.fg_shadow)
  refine ⟨by
      simp only [bindV, Comp.eval, map_bind]
      rw [← hfg.1, map_eq_bind_pure_comp, bind_assoc]
      exact bind_congr' rfl fun a => by simpa only [Function.comp_apply, pure_bind] using (hk a).1,
    fun _ r hr => by
      simp only [bindV, Comp.eval, mem_support_bind_iff] at hr
      rcases hr with ⟨a, ha, hr'⟩
      exact (hk a).2 (by simpa [fgPatchPost, Expr.eval] using hfg.2 a ha) r hr'⟩

section RetNone

variable {Γ₂a Γ₅a Δ₁ Γ₂b Δ₂ : List PT} [Ext Γ₂a Δ₁] [Ext Γ₅a Δ₁] [Ext Γ₂b Δ₂]
variable {sm₁ : Var Γ₂a simTy} {fgSh₁ : Var Γ₅a fgSessCtrTy} {sm₂ : Var Γ₂b simTy}
variable {ρ₁ : Env Δ₁} {ρ₂ : Env Δ₂}

private theorem sim_ret_none (hsm : (v sm₁).eval ρ₁ = (v sm₂).eval ρ₂)
    (ht0 : keyIndSimPred S 0 t = true) (ht1 : keyIndSimPred S 1 t = false)
    (hInv : GdhSimInv S b c (simShadow ((v sm₁).eval ρ₁) ((v fgSh₁).eval ρ₁) fgShFull)) :
    AccRetSim S b c t fgShFull Q
      (.ret (.pair rNone (.pair (v sm₁) (v fgSh₁)))) (.ret (.pair rNone (v sm₂))) ρ₁ ρ₂ :=
  sim_ret_pure (by simp [rNone, Expr.eval, hsm])
    fun _ => by simpa [Expr.eval] using GdhSimInv_bump_online ht0 ht1 hInv

private theorem sim_ret_none_cnt {Γ₆a Γ₅b : List PT} [Ext Γ₆a Δ₁] [Ext Γ₅b Δ₂]
    {cnt₁ : Var Γ₆a .nat} {cnt₂ : Var Γ₅b .nat} (hsm : (v sm₁).eval ρ₁ = (v sm₂).eval ρ₂)
    (hcnt : (v cnt₁).eval ρ₁ = (v cnt₂).eval ρ₂) (hcntLe : (v cnt₁).eval ρ₁ ≤ c 0)
    (ht0 : keyIndSimPred S 0 t = true) (ht1 : keyIndSimPred S 1 t = false)
    (hInv : GdhSimInv S b c (simShadow ((v sm₁).eval ρ₁) ((v fgSh₁).eval ρ₁) fgShFull)) :
    GdhSimC Q (fun r : (Ty.prod keyIndRespTy (.prod (.prod simTy fgSessCtrTy) .nat)).denote =>
        ((r.1, (r.2.1.1, r.2.2)) : (Ty.prod keyIndRespTy (.prod simTy .nat)).denote))
      (fun r => GdhSimInv S b (bumpPred (keyIndSimPred S) c t) (simShadow r.2.1.1 r.2.1.2 fgShFull) ∧
        r.2.2 ≤ bumpPred (keyIndSimPred S) c t 0)
      (.ret (.pair rNone (.pair (.pair (v sm₁) (v fgSh₁)) (v cnt₁))) : C pqGapDhIface Δ₁ _)
      (.ret (.pair rNone (.pair (v sm₂) (v cnt₂))) : C pqGapDhIface Δ₂ _) ρ₁ ρ₂ :=
  sim_ret_pure (by simp [rNone, Expr.eval, hsm, hcnt]) fun _ =>
    ⟨by simpa [Expr.eval] using GdhSimInv_bump_online ht0 ht1 hInv,
      (bump0 ht0).symm ▸ Nat.le_succ_of_le hcntLe⟩

end RetNone

end GdhRetHelpers

end SimCombinators

local macro "init_shared_steps" S:ident hasOpk:ident "(" hA:term ")" hX:ident hBSt:ident hBSt1:ident
    hBSt2:ident hOn:ident hC0:ident hLe:ident hSm:ident hPows:ident hB:ident hCtr:ident hInv:ident
    fgFull:ident patchR:ident hfgL':ident hfgSh':ident hsmV:ident
    "(" hEph:term ")" "(" hU:term ")" : tactic => `(tactic| (
  refine sim_letV (congrArg (fun p => p.2.2) $hX) fun _ =>
    sim_ite (by
        cases hOpk : $hasOpk
        all_goals simp [isSomeE, buOpkB, Expr.eval]) ($hA)
    (sim_letV (by
        cases hOpk : $hasOpk
        all_goals simp [initSidE, Expr.eval, $hX:term]) fun _ =>
    sim_ite (eAny_congr_le (by simp [Expr.eval, $hBSt:term])
        (by simpa [stSess, stSessList, Expr.eval] using Nat.le_trans ($hOn).sess_le $hC0) $hLe
        fun _ => by simp [sidEq_eval, seSid, Expr.eval]) ($hA)
    (sim_caseOptV (eFind_congr_le (by simp [Expr.eval, $hBSt:term])
        (by simpa [stPrin, stPrinList, Expr.eval] using Nat.le_trans ($hOn).prin_le $hC0) $hLe
        fun _ => by
          simp [natEq, Expr.eval, $hX:term]
          try rfl) ($hA) fun _ =>
    sim_gPrim (koskBundleOkPowsC_sim $S (by simp [$hBSt:term]) $hLe
        (by simp [smPows, Expr.eval, $hSm:term]) rfl (by simpa using $hOn) $hC0
        (by simpa [smPows, Expr.eval] using $hPows)) fun _ =>
    sim_ite (by simp [Expr.eval]) ($hA)
    (sim_letV ($hEph) fun _ => ?_)))
  iterate 2 refine sim_gPrim rfl fun _ => ?_
  refine sim_gPrim (resolveSigPkC_sim $S (by simp [$hBSt:term]) $hLe (by simp [Expr.eval])
      (by simpa using Nat.le_trans ($hOn).prin_le $hC0)) fun _ =>
    sim_gPrim (query_eval_congr (by simp [encEC_eval, buSpkB, Expr.eval])) fun _ =>
    sim_gPrim (query_eval_congr (by simp [encKEM_eval, buPqspkB, Expr.eval])) fun _ =>
    sim_ite (by simp [Expr.eval]) ($hA)
    (sim_gPrim (query_eval_congr (by simp [Expr.eval])) fun _ =>
    sim_caseOptV (by simp) ($hA) fun _ =>
    sim_gPrim (query_eval_congr (by simp)) fun _ =>
    sim_letV (by
      simp [litB_eval, Expr.eval]
      rfl) fun _ =>
    sim_letV ($hU) fun _ =>
    sim_gPrim (lookupSpkSkC_sim $S (by simp [$hBSt:term]) $hLe
      (by simp [smPows, Expr.eval, $hSm:term]) (by simp [Expr.eval])
      (by simpa using Nat.le_trans ($hOn).spks_le $hC0)
      (by simpa [smPows, Expr.eval] using $hPows)) fun _ =>
    sim_bindV (computePosC_congr (by simp [Expr.eval]) (by simp) (by simp [Expr.eval])
      (by simp [Expr.eval])) fun _ => ?_)
  iterate 2 refine sim_bindV (computePosC_congr (by simp) (by simp [litB_eval]) (by simp)
      (by simp [Expr.eval])) fun _ => ?_
  refine sim_bindV (computeOptPosInitC_congr (by simp) (by simp) (by simp [Expr.eval])) fun _ =>
    sim_letV (by simp [Expr.eval]) fun _ =>
    sim_fgPatch (fgShFull := $fgFull) rfl rfl rfl rfl rfl ($hSm) $hB
      (by simpa using $hCtr) ($hInv) fun $patchR =>
    sim_letV (by simp [Expr.eval]) fun _ =>
    sim_letV_eq (by simp [Expr.eval]) fun _ $hfgL' =>
    sim_letV_lhs fun _ $hfgSh' =>
    sim_letV (by
        simp [optFst, eCaseOpt, buOpkB, Expr.eval]
        try rfl) fun _ =>
    sim_gPrim (honestPeerC_sim $S (by simp [$hBSt:term]) $hLe (by
        simp [Expr.eval]
        try rfl) (by simpa using Nat.le_trans ($hOn).prin_le $hC0)) fun _ =>
    sim_gPrim (checkProvC_sim $S (by simp [$hBSt:term]) $hLe (by simp)
      (by simpa using $hOn) $hC0) fun _ =>
    sim_letV (by
        simp [optSnd, eCaseOpt, isSomeE, buOpkB, Expr.eval]
        try rfl) fun _ =>
    sim_bindV (chooseInitRandC_sim $S (by simp [$hBSt:term]) $hLe (by simp)
      (by simpa using Nat.le_trans ($hOn).resps_le $hC0)) fun _ =>
    sim_letV_eq (by simp only [smUpd, smMk, stUpd, stSecb, stPrin, stSpks, stOpks, stSess,
      stResps, stUsedO, stUsedN, stKyb, stRo, stAdv, smRaw, smLog, smPows, seUpd, Expr.eval,
      v_eval_cons, v_zero_eval, $hBSt1:term, $hBSt2:term, $hSm:term]) fun _ $hsmV => ?_))

local macro "init_cons_inv" sm₁:ident fgSh₁:ident env₁:ident fgShFull:ident patchR:ident
    ht0:ident ht1:ident hInv:ident hPatch:ident hsmV:ident hfgSh':ident hbSt:ident hfgL':ident :
    tactic => `(tactic| (
  rw [$hsmV:term, $hfgSh':term]
  simpa [smUpd, smMk, stUpd, stSecb, stPrin, stSpks, stOpks, stSess, stResps,
    stUsedO, stUsedN, stKyb, stRo, stAdv, smRaw, smLog, smPows, Expr.eval, $hbSt:term, $hfgL':term] using
    gdhSimInv_cons_sess ((v $sm₁).eval $env₁) ((v $fgSh₁).eval $env₁) $fgShFull _ $patchR
      $ht0 $ht1 $hInv $hPatch))

local macro "init_fh_ret" S:ident hbStEq:ident hkOnLe:ident hOn:ident hc0K:ident hPatch:ident
    "(" hPost:term ")" : tactic => `(tactic| (
  refine sim_gPrim (findHonestC_sim $S (by simp [$hbStEq:term]) $hkOnLe
    (by simp [Expr.eval]) (by simpa using Nat.le_trans ($hOn).prin_le $hc0K)) fun fh =>
    sim_ret_pure (by
      cases fh
      all_goals simp [eCaseOpt, rInitUnfresh, rHdr, Expr.eval]) fun $hPatch => by
    cases fh
    all_goals
      simp only [eCaseOpt, Expr.eval, v_eval_cons, v_zero_eval]
      exact $hPost))

public section

/-- Arm-level simulation and `GdhSimInv` preservation for `initiateGdh2ShadowB` vs `initiateGdh2B`. -/
theorem initiateGdh2ShadowB_sim (S : Setup) (b : QueryBudget) (hasOpk : Bool)
    {Γ₁a Γ₂a Γ₃a Γ₄a Γ₅a Δ₁ Γ₁b Γ₂b Γ₃b Γ₄b Δ₂ : List PT}
    [Ext Γ₁a Δ₁] [Ext Γ₂a Δ₁] [Ext Γ₃a Δ₁] [Ext Γ₄a Δ₁] [Ext Γ₅a Δ₁]
    [Ext Γ₁b Δ₂] [Ext Γ₂b Δ₂] [Ext Γ₃b Δ₂] [Ext Γ₄b Δ₂]
    (pa₁ : Var Γ₁a params2Ty) (sm₁ : Var Γ₂a simTy) (bSt₁ : Var Γ₃a keyIndStateTy)
    (fgSh₁ : Var Γ₅a fgSessCtrTy) (x₁ : Var Γ₄a initQTy)
    (pa₂ : Var Γ₁b params2Ty) (sm₂ : Var Γ₂b simTy) (bSt₂ : Var Γ₃b keyIndStateTy)
    (x₂ : Var Γ₄b initQTy)
    (env₁ : Env Δ₁) (env₂ : Env Δ₂)
    (c : Fin 3 → ℕ) (t : KeyIndQuery S)
    (fgShFull : fgShadowAtomicTy.denote)
    (hpa : (v pa₁).eval env₁ = (v pa₂).eval env₂)
    (hsm : (v sm₁).eval env₁ = (v sm₂).eval env₂)
    (hbSt : (v bSt₁).eval env₁ = ((v sm₁).eval env₁).1)
    (hbSt₂ : (v bSt₂).eval env₂ = ((v sm₂).eval env₂).1)
    (hx : (v x₁).eval env₁ = (v x₂).eval env₂)
    (ht0 : keyIndSimPred S 0 t = true)
    (ht1 : keyIndSimPred S 1 t = false)
    (hB : ∀ j, c j ≤ keyIndSimBounds b j)
    (hRoom : ∀ j, keyIndSimPred S j t → c j + 1 ≤ keyIndSimBounds b j)
    (hInv : GdhSimInv S b c
      (embedVal simTy ((v sm₁).eval env₁),
        ((embedVal fgSessCtrTy ((v fgSh₁).eval env₁)).1,
          ((embedVal fgSessCtrTy ((v fgSh₁).eval env₁)).2, fgShFull.2.2)))) :
    (fun r => (r.1, r.2.1)) <$>
      (initiateGdh2ShadowB S (keyIndKFuelsOfBudget S b) pa₁ sm₁ bSt₁ fgSh₁ hasOpk x₁).eval env₁ =
      (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initiateGdh2B
        S b.q_total pa₂ sm₂ bSt₂ hasOpk x₂).eval env₂ ∧
    ∀ r ∈ support
      ((initiateGdh2ShadowB S (keyIndKFuelsOfBudget S b) pa₁ sm₁ bSt₁ fgSh₁ hasOpk x₁).eval env₁),
      GdhSimInv S b (bumpPred (keyIndSimPred S) c t)
        (embedVal simTy r.2.1,
          ((embedVal fgSessCtrTy r.2.2).1, ((embedVal fgSessCtrTy r.2.2).2, fgShFull.2.2))) := by
  obtain ⟨hbStEq, hOn, hc0K, hkOnLe, hPowsLe, hCtrRoom, _⟩ :=
    mkGdhSessCtx hsm hbSt hbSt₂ ht0 hB hRoom hInv
  refine GdhSimC.to_and (τ₂ := .prod keyIndRespTy simTy) ?_
  unfold initiateGdh2ShadowB initiateGdh2B
  init_shared_steps S hasOpk (sim_ret_none hsm ht0 ht1 hInv) hx hbStEq hbSt hbSt₂ hOn hc0K hkOnLe
    hsm hPowsLe hB hCtrRoom hInv fgShFull patchR hfgL' hfgSh' hsmV
    (by
      simp only [pa2DhFlag, pa2EphTarget, ephSidMatchesE, eCaseOpt, eCaseSum,
        nat2Eq, natEq, Expr.eval, v_eval_cons, v_zero_eval, hpa]
      rfl)
    (by simp [pa2U, Expr.eval, hpa])
  init_fh_ret S hbStEq hkOnLe hOn hc0K hPatch (by
    init_cons_inv sm₁ fgSh₁ env₁ fgShFull patchR ht0 ht1 hInv hPatch hsmV hfgSh' hbSt hfgL')

end

private theorem fixParamsSent_fields {S : Setup} {b : QueryBudget} {pa₁ pa₂ : paramsTy.denote}
    (h : embedVal paramsTy pa₂ = fixParamsSent S b (embedVal paramsTy pa₁)) :
    pa₁.1 = pa₂.1 ∧ pa₁.2.2.2.2.2.1 = pa₂.2.2.2.2.2.1 ∧
    pa₂.2.2.2.2.2.2.1 = fixSent S b pa₁.2.2.2.2.2.2.1 ∧
    pa₁.2.2.2.2.2.2.2.2.1 = pa₂.2.2.2.2.2.2.2.2.1 := by
  rcases pa₁ with ⟨_, _, _, _, _, _, _, _, _, _, _⟩
  rcases pa₂ with ⟨_, _, _, _, _, _, _, _, _, _, _⟩
  simp only [embedVal, fixParamsSent, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.2.2.2.2.1.symm, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1.symm⟩

public section

/-- Arm-level simulation, `GdhSimInv` preservation, and `sendOpkCnt` bound preservation for
    `initiateGdhActiveShadowInnerB` vs `initiateGdhActiveInnerB`. -/
theorem initiateGdhActiveShadowInnerB_sim (S : Setup) (b : QueryBudget) (hasOpk : Bool)
    {Γ₁a Γ₂a Γ₃a Γ₄a Γ₅a Γ₆a Δ₁ Γ₁b Γ₂b Γ₃b Γ₄b Γ₅b Δ₂ : List PT}
    [Ext Γ₁a Δ₁] [Ext Γ₂a Δ₁] [Ext Γ₃a Δ₁] [Ext Γ₄a Δ₁] [Ext Γ₅a Δ₁] [Ext Γ₆a Δ₁]
    [Ext Γ₁b Δ₂] [Ext Γ₂b Δ₂] [Ext Γ₃b Δ₂] [Ext Γ₄b Δ₂] [Ext Γ₅b Δ₂]
    (pa₁ : Var Γ₁a paramsTy) (sm₁ : Var Γ₂a simTy) (bSt₁ : Var Γ₃a keyIndStateTy)
    (fgSh₁ : Var Γ₆a fgSessCtrTy) (sendOpkCnt₁ : Var Γ₅a .nat) (x₁ : Var Γ₄a initQTy)
    (pa₂ : Var Γ₁b paramsTy) (sm₂ : Var Γ₂b simTy) (bSt₂ : Var Γ₃b keyIndStateTy)
    (sendOpkCnt₂ : Var Γ₅b .nat) (x₂ : Var Γ₄b initQTy)
    (env₁ : Env Δ₁) (env₂ : Env Δ₂)
    (c : Fin 3 → ℕ) (t : KeyIndQuery S)
    (fgShFull : fgShadowAtomicTy.denote)
    (hpa : embedVal paramsTy ((v pa₂).eval env₂) =
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKSimBase.fixParamsSent
        S b (embedVal paramsTy ((v pa₁).eval env₁)))
    (hsm : (v sm₁).eval env₁ = (v sm₂).eval env₂)
    (hbSt : (v bSt₁).eval env₁ = ((v sm₁).eval env₁).1)
    (hbSt₂ : (v bSt₂).eval env₂ = ((v sm₂).eval env₂).1)
    (hcnt : (v sendOpkCnt₁).eval env₁ = (v sendOpkCnt₂).eval env₂)
    (hcntLe : (v sendOpkCnt₁).eval env₁ ≤ c 0)
    (hx : (v x₁).eval env₁ = (v x₂).eval env₂)
    (ht0 : keyIndSimPred S 0 t = true)
    (ht1 : keyIndSimPred S 1 t = false)
    (hB : ∀ j, c j ≤ keyIndSimBounds b j)
    (hRoom : ∀ j, keyIndSimPred S j t → c j + 1 ≤ keyIndSimBounds b j)
    (hInv : GdhSimInv S b c
      (embedVal simTy ((v sm₁).eval env₁),
        ((embedVal fgSessCtrTy ((v fgSh₁).eval env₁)).1,
          ((embedVal fgSessCtrTy ((v fgSh₁).eval env₁)).2, fgShFull.2.2)))) :
    (fun r => (r.1, (r.2.1.1, r.2.2))) <$>
      (initiateGdhActiveShadowInnerB S (keyIndKFuelsOfBudget S b)
        pa₁ sm₁ bSt₁ fgSh₁ sendOpkCnt₁ hasOpk x₁).eval env₁ =
      (Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.initiateGdhActiveInnerB
        S b.q_total pa₂ sm₂ bSt₂ sendOpkCnt₂ hasOpk x₂).eval env₂ ∧
    ∀ r ∈ support
      ((initiateGdhActiveShadowInnerB S (keyIndKFuelsOfBudget S b)
        pa₁ sm₁ bSt₁ fgSh₁ sendOpkCnt₁ hasOpk x₁).eval env₁),
      GdhSimInv S b (bumpPred (keyIndSimPred S) c t)
        (embedVal simTy r.2.1.1,
          ((embedVal fgSessCtrTy r.2.1.2).1, ((embedVal fgSessCtrTy r.2.1.2).2, fgShFull.2.2))) ∧
      r.2.2 ≤ bumpPred (keyIndSimPred S) c t 0 := by
  obtain ⟨hpaU, hpaDf, hpaEi, hpaOm⟩ := fixParamsSent_fields hpa
  obtain ⟨hbStEq, hOn, hc0K, hkOnLe, hPowsLe, hCtrRoom, hc0Bump⟩ :=
    mkGdhSessCtx hsm hbSt hbSt₂ ht0 hB hRoom hInv
  have hSessLenM : ((v bSt₁).eval env₁).2.2.2.2.1.length ≤ min b.q_on b.q_total :=
    Nat.le_trans hOn.sess_le hc0K
  have hCntM : (v sendOpkCnt₁).eval env₁ ≤ min b.q_on b.q_total := Nat.le_trans hcntLe hc0K
  refine GdhSimC.to_and (τ₂ := .prod keyIndRespTy (.prod simTy .nat)) ?_
  unfold initiateGdhActiveShadowInnerB initiateGdhActiveInnerB
  init_shared_steps S hasOpk (sim_ret_none_cnt hsm hcnt hcntLe ht0 ht1 hInv) hx hbStEq hbSt hbSt₂
    hOn hc0K hkOnLe hsm hPowsLe hB hCtrRoom hInv fgShFull patchR hfgL' hfgSh' hsmV
    (by
      cases hasOpk
      · simp only [ite_false, Bool.false_eq_true, natEq_eval, paDhFlag, paOpkMode, paEphIdx, stSess,
          Expr.eval, v_eval_cons, hpaDf, hpaOm, hpaEi, ← hbStEq]
        rw [← beq_fixSent_of_le_mOn hSessLenM]
      · simp only [ite_true, natEq_eval, paDhFlag, paOpkMode, paEphIdx, stSess,
          Expr.eval, v_eval_cons, hpaDf, hpaOm, hpaEi, ← hcnt, ← hbStEq]
        cases ((v pa₂).eval env₂).2.2.2.2.2.2.2.2.1
        · simp only [Bool.false_eq_true, ↓reduceIte, ← beq_fixSent_of_le_mOn hSessLenM]
        · simp only [↓reduceIte, ← beq_fixSent_of_le_mOn hCntM])
    (by simp only [paU, Expr.eval, v_eval_cons, v_zero_eval, hpaU])
  refine sim_letV_eq (by
      cases hasOpk
      all_goals simp only [Bool.false_eq_true, ↓reduceIte, Expr.eval, v_eval_cons, hcnt])
    fun _ hcntV => ?_
  init_fh_ret S hbStEq hkOnLe hOn hc0K hPatch (⟨by
      init_cons_inv sm₁ fgSh₁ env₁ fgShFull patchR ht0 ht1 hInv hPatch hsmV hfgSh' hbSt hfgL',
    by
      rw [hcntV, hc0Bump]
      cases hasOpk
      · simpa only [Bool.false_eq_true, ↓reduceIte, v_eval_cons] using Nat.le_succ_of_le hcntLe
      · simpa only [↓reduceIte, Expr.eval, v_eval_cons] using Nat.add_le_add_right hcntLe 1⟩)

end

section AcceptHelpers

private abbrev fgResTy : PT := .prod drKeyTy (.list fgPatchEntryTy)
private abbrev fgFullTy : PT := .prod drKeyTy fgListAndShadowTy
private abbrev opkListTy : PT := .list (.prod (.prod .nat (.prod .nat .nat)) opkEntryTy)
private abbrev usedListTy : PT := .list (.prod .nat (.prod .nat .nat))
private abbrev kybListTy : PT := .list kybEntryTy

variable (S : Setup)
variable {Γ₂a Γ₃a Γ₄a Γ₆a Γ₇a Δ₁ Γ₂b Γ₃b Γ₄b Γ₆b Γ₇b Δ₂ : List PT}
variable [Ext Γ₂a Δ₁] [Ext Γ₃a Δ₁] [Ext Γ₄a Δ₁] [Ext Γ₆a Δ₁] [Ext Γ₇a Δ₁]
variable [Ext Γ₂b Δ₂] [Ext Γ₃b Δ₂] [Ext Γ₄b Δ₂] [Ext Γ₆b Δ₂] [Ext Γ₇b Δ₂]
variable {sm₁ : Var Γ₂a simTy} {bSt₁ : Var Γ₃a keyIndStateTy} {x₁ : Var Γ₄a accQTy}
variable {ke₁ : Var Γ₆a (.prod .nat principalEntryTy)}
variable {be₁ : Var Γ₇a (.prod (.prod .nat .nat) spkBundleEntryTy)}
variable {sm₂ : Var Γ₂b simTy} {bSt₂ : Var Γ₃b keyIndStateTy} {x₂ : Var Γ₄b accQTy}
variable {ke₂ : Var Γ₆b (.prod .nat principalEntryTy)}
variable {be₂ : Var Γ₇b (.prod (.prod .nat .nat) spkBundleEntryTy)}
variable {env₁ : Env Δ₁} {env₂ : Env Δ₂} {c : Fin 3 → ℕ}

private theorem kyb_len_le_succ {K n : Nat} {Δ : List PT} {used : E Δ kybListTy}
    {entry : E Δ kybEntryTy} {env : Env Δ} {val : (Ty.prod .bool kybListTy).denote}
    (hEq : val = (kyberCheckE K used entry).eval env) (hLen : (used.eval env).length ≤ n) :
    val.2.length ≤ n + 1 := by
  have hIte : ∀ {α : Type} (c : Bool) (xs : List α) (e : α), xs.length ≤ n →
      ((if c = true then (false, xs) else (true, e :: xs)).2).length ≤ n + 1 := fun c _ _ h => by
    cases c
    · exact Nat.succ_le_succ h
    · exact Nat.le_succ_of_le h
  rw [hEq]
  exact hIte _ _ _ hLen

private theorem qKJO_nat3Eq_congr {A : PT} {Γ₁ Γ₂ Δa Δb : List PT} [Ext Γ₁ Δa] [Ext Γ₂ Δb]
    {ρa : Env Δa} {ρb : Env Δb} {xa : Var Γ₁ accQTy} {xb : Var Γ₂ accQTy}
    {e₁ : E (A :: Δa) (.prod .nat (.prod .nat .nat))}
    {e₂ : E (A :: Δb) (.prod .nat (.prod .nat .nat))} (hx : (v xa).eval ρa = (v xb).eval ρb)
    (he : ∀ a, e₁.eval (.cons a ρa) = e₂.eval (.cons a ρb)) (a : A.denote) :
    (nat3Eq e₁ (qKJO (v xa))).eval (.cons a ρa) = (nat3Eq e₂ (qKJO (v xb))).eval (.cons a ρb) := by
  simp only [nat3Eq, nat2Eq, natEq, qKJO, qK, qJ, qO, Expr.eval, v_eval_cons, hx, he a]
  rfl

private theorem finishAcceptGdhC_sim {K₁ K₂ : Nat} {ΓpRa ΓpRb : List PT}
    [Ext ΓpRa Δ₁] [Ext ΓpRb Δ₂] (hasOpk : Bool) {opkPkOpt₁ : E Δ₁ (.opt (B 32))}
    {opks₁ : E Δ₁ opkListTy} {usedO₁ usedN₁ : E Δ₁ usedListTy} {kyb₁ : E Δ₁ kybListTy}
    {pR₁ : Var ΓpRa fgResTy} {opkPkOpt₂ : E Δ₂ (.opt (B 32))} {opks₂ : E Δ₂ opkListTy}
    {usedO₂ usedN₂ : E Δ₂ usedListTy} {kyb₂ : E Δ₂ kybListTy} {pR₂ : Var ΓpRb fgResTy}
    (hsm : (v sm₁).eval env₁ = (v sm₂).eval env₂) (hbSt : (v bSt₁).eval env₁ = (v bSt₂).eval env₂)
    (hx : (v x₁).eval env₁ = (v x₂).eval env₂) (hke : (v ke₁).eval env₁ = (v ke₂).eval env₂)
    (hbe : (v be₁).eval env₁ = (v be₂).eval env₂) (hopkPk : opkPkOpt₁.eval env₁ = opkPkOpt₂.eval env₂)
    (hopks : opks₁.eval env₁ = opks₂.eval env₂) (husedO : usedO₁.eval env₁ = usedO₂.eval env₂)
    (husedN : usedN₁.eval env₁ = usedN₂.eval env₂) (hkyb : kyb₁.eval env₁ = kyb₂.eval env₂)
    (hpR : (v pR₁).eval env₁ = (v pR₂).eval env₂) (hInv : BaseOnlineLenInv c ((v bSt₁).eval env₁))
    (hc : c 0 ≤ K₁) (hLe : K₁ ≤ K₂) :
    (finishAcceptGdhC S K₁ sm₁ bSt₁ hasOpk x₁ ke₁ be₁ opkPkOpt₁ opks₁ usedO₁ usedN₁ kyb₁ pR₁).eval env₁ =
      (finishAcceptGdhC S K₂ sm₂ bSt₂ hasOpk x₂ ke₂ be₂ opkPkOpt₂ opks₂ usedO₂ usedN₂ kyb₂ pR₂).eval env₂ := by
  simp only [finishAcceptGdhC, letV_eval]
  refine bind_congr' (liftBase_eval_congr (findHonestC_sim S (by simp [hbSt]) hLe
    (by simp [qHdr, Expr.eval, hx]) (by simpa using Nat.le_trans hInv.prin_le hc))) fun shOpt => ?_
  simp only [letV_eval]
  refine bind_congr' (chooseRespRandC_sim S (by simp [hbSt]) hLe
    (by
      cases hasOpk
      all_goals simp [qKJO, qK, qJ, qO, qHdr, isSomeE, Expr.eval, hx, hke, hbe, hopkPk, hpR])
    (by simpa using Nat.le_trans hInv.sess_le hc)) fun _ => ?_
  simp only [letV_eval, Comp.eval, eCaseOpt, Expr.eval, v_zero_eval]
  cases hasOpk
  all_goals
    cases shOpt
    all_goals
      simp [smUpd, smMk, stUpd, stSecb, stPrin, stSpks, stSess, stResps, stRo, stAdv,
        smRaw, smLog, smPows, reUpd, reMk, qKJO, qK, qJ, qO, qHdr, isSomeE, rDrKey, rAccFresh,
        Expr.eval, hsm, hbSt, hx, hke, hbe, hopkPk, hopks, husedO, husedN, hkyb, hpR]

private abbrev AccCtx (S : Setup) (b : QueryBudget) (c : Fin 3 → ℕ) (t : KeyIndQuery S)
    (fgShFull : fgShadowAtomicTy.denote) (sm₁ sm₂ : simTy.denote)
    (bSt₁ bSt₂ : keyIndStateTy.denote) (fgSh₁ : fgSessCtrTy.denote) (x₁ x₂ : accQTy.denote) :
    Prop :=
  sm₁ = sm₂ ∧ bSt₁ = sm₁.1 ∧ bSt₂ = sm₂.1 ∧ x₁ = x₂ ∧
  keyIndSimPred S 0 t = true ∧ keyIndSimPred S 1 t = false ∧
  (∀ j, c j ≤ keyIndSimBounds b j) ∧ (∀ j, keyIndSimPred S j t → c j + 1 ≤ keyIndSimBounds b j) ∧
  GdhSimInv S b c (simShadow sm₁ fgSh₁ fgShFull)

section PatchHelpers

variable {Γ₅a Γp1a Γp2a Γp3a Γssa Γp1b Γp2b Γp3b Γssb : List PT}
variable [Ext Γ₅a Δ₁] [Ext Γp1a Δ₁] [Ext Γp2a Δ₁] [Ext Γp3a Δ₁] [Ext Γssa Δ₁]
variable [Ext Γp1b Δ₂] [Ext Γp2b Δ₂] [Ext Γp3b Δ₂] [Ext Γssb Δ₂]
variable {fgSh₁ : Var Γ₅a fgSessCtrTy} {ss₁ : Var Γssa (B 32)} {ss₂ : Var Γssb (B 32)}
variable {p1₁ : Var Γp1a fgPosTy} {p2₁ : Var Γp2a fgPosTy} {p3₁ : Var Γp3a fgPosTy}
variable {p1₂ : Var Γp1b fgPosTy} {p2₂ : Var Γp2b fgPosTy} {p3₂ : Var Γp3b fgPosTy}
variable {t : KeyIndQuery S} {fgShFull : fgShadowAtomicTy.denote}

private theorem patchAndFinishAccept_sim (b : QueryBudget) (hasOpk : Bool) {Γp4a Γp4b : List PT}
    [Ext Γp4a Δ₁] [Ext Γp4b Δ₂] {p4₁ : Var Γp4a (.opt fgPosTy)} {p4₂ : Var Γp4b (.opt fgPosTy)}
    {opkPkOpt₁' : E (fgResTy :: fgFullTy :: Δ₁) (.opt (B 32))} {opks₁ : E (fgResTy :: fgFullTy :: Δ₁) opkListTy}
    {usedO₁ usedN₁ : E (fgResTy :: fgFullTy :: Δ₁) usedListTy} {kyb₁ : E (fgResTy :: fgFullTy :: Δ₁) kybListTy}
    {opkPkOpt₂ : E (fgResTy :: Δ₂) (.opt (B 32))} {opks₂ : E (fgResTy :: Δ₂) opkListTy}
    {usedO₂ usedN₂ : E (fgResTy :: Δ₂) usedListTy} {kyb₂ : E (fgResTy :: Δ₂) kybListTy}
    (hCtx : AccCtx S b c t fgShFull ((v sm₁).eval env₁) ((v sm₂).eval env₂)
      ((v bSt₁).eval env₁) ((v bSt₂).eval env₂) ((v fgSh₁).eval env₁) ((v x₁).eval env₁) ((v x₂).eval env₂))
    (hValEqs : ∀ pf pr,
      opkPkOpt₁'.eval (.cons pr (.cons pf env₁)) = opkPkOpt₂.eval (.cons pr env₂) ∧
      opks₁.eval (.cons pr (.cons pf env₁)) = opks₂.eval (.cons pr env₂) ∧
      usedO₁.eval (.cons pr (.cons pf env₁)) = usedO₂.eval (.cons pr env₂) ∧
      usedN₁.eval (.cons pr (.cons pf env₁)) = usedN₂.eval (.cons pr env₂) ∧
      kyb₁.eval (.cons pr (.cons pf env₁)) = kyb₂.eval (.cons pr env₂))
    (hLens : ∀ pf pr,
      (opks₁.eval (.cons pr (.cons pf env₁))).length ≤ c 0 + 1 ∧
      (usedO₁.eval (.cons pr (.cons pf env₁))).length ≤ c 0 + 1 ∧
      (usedN₁.eval (.cons pr (.cons pf env₁))).length ≤ c 0 + 1 ∧
      (kyb₁.eval (.cons pr (.cons pf env₁))).length ≤ c 0 + 1)
    (hEqs : (v ke₁).eval env₁ = (v ke₂).eval env₂ ∧ (v be₁).eval env₁ = (v be₂).eval env₂ ∧
      (v p1₁).eval env₁ = (v p1₂).eval env₂ ∧ (v p2₁).eval env₁ = (v p2₂).eval env₂ ∧
      (v p3₁).eval env₁ = (v p3₂).eval env₂ ∧ (v ss₁).eval env₁ = (v ss₂).eval env₂ :=
      by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
    (hp4 : (v p4₁).eval env₁ = (v p4₂).eval env₂ := by rfl) :
    let f := keyIndKFuelsOfBudget S b
    AccRetSim S b c t fgShFull True
      (bindV (fgPatchShadowC f.kFg p1₁ p2₁ p3₁ p4₁ ss₁ (smFgL (v sm₁)) (.fst (v fgSh₁))
          (.snd (v fgSh₁))) fun patchFull =>
        letV (.pair (.fst (v patchFull)) (.fst (.snd (v patchFull)))) fun patchR =>
        bindV (finishAcceptGdhC S f.kOn sm₁ bSt₁ hasOpk x₁ ke₁ be₁ opkPkOpt₁' opks₁ usedO₁ usedN₁
          kyb₁ patchR) fun accRes =>
        .ret (.pair (.fst (v accRes)) (.pair (.snd (v accRes)) (.snd (.snd (v patchFull))))))
      (bindV (fgPatchC b.q_total p1₂ p2₂ p3₂ p4₂ ss₂ (smFgL (v sm₂))) fun patchR =>
        finishAcceptGdhC S b.q_total sm₂ bSt₂ hasOpk x₂ ke₂ be₂ opkPkOpt₂ opks₂ usedO₂ usedN₂
          kyb₂ patchR) env₁ env₂ := by
  intro f
  obtain ⟨hsm, hbSt, hbSt₂, hx, ht0, ht1, hB, hRoom, hInv⟩ := hCtx
  obtain ⟨hke, hbe, hp1, hp2, hp3, hss⟩ := hEqs
  obtain ⟨hbStEq, hBaseInv, hcOn, hLe, _, hCtrRoom, hc0⟩ :=
    mkGdhSessCtx hsm hbSt hbSt₂ ht0 hB hRoom hInv
  refine sim_fgPatch (fgShFull := fgShFull) hp1 hp2 hp3 hp4 hss hsm
    hB hCtrRoom hInv fun pf => sim_letV_lhs fun pr hpr => ?_
  rcases hpr with rfl
  obtain ⟨hopkPk, hopks, husedO, husedN, hkyb⟩ := hValEqs pf (pf.1, pf.2.1)
  obtain ⟨hopksLen, husedOLen, husedNLen, hkybLen⟩ := hLens pf (pf.1, pf.2.1)
  refine ⟨by
      simp only [bindV, Comp.eval, map_bind, map_pure, v_zero_eval, v_eval_cons, Expr.eval]
      exact (bind_pure _).trans (finishAcceptGdhC_sim S hasOpk (by simpa only [v_eval_cons] using hsm)
        (by simpa only [v_eval_cons] using hbStEq) (by simpa only [v_eval_cons] using hx)
        (by simpa only [v_eval_cons] using hke) (by simpa only [v_eval_cons] using hbe)
        hopkPk hopks husedO husedN hkyb rfl (by simpa only [v_eval_cons] using hBaseInv) hcOn hLe),
    fun hPatch r hr => ?_⟩
  simp only [bindV, Comp.eval, mem_support_bind_iff, mem_support_pure_iff] at hr
  rcases hr with ⟨accRes, hacc, rfl⟩
  simp only [finishAcceptGdhC, letV_eval, bindV, Comp.eval, mem_support_bind_iff, mem_support_pure_iff] at hacc
  rcases hacc with ⟨shOpt, _, _, _, rfl⟩
  cases shOpt
  all_goals
    dsimp only [eCaseOpt, smUpd, smMk, stUpd, stSecb, stPrin, stSpks, stSess, stResps, stRo, stAdv,
      smRaw, smLog, smPows, Expr.eval, v_eval_cons, v_zero_eval]
    exact GdhSimInv_after_fgPatch ((v sm₁).eval env₁) ((v fgSh₁).eval env₁) fgShFull _ pf
      ht0 ht1 hInv
      { baseOnlineLenInv_mono_bump ht0 hBaseInv with
        opks_le := hc0.symm ▸ hopksLen,
        resps_le := hc0.symm ▸ Nat.add_le_add_right hBaseInv.resps_le 1,
        usedO_le := hc0.symm ▸ husedOLen,
        usedN_le := hc0.symm ▸ husedNLen,
        kyb_le := hc0.symm ▸ hkybLen } hPatch

private abbrev opkConsumeE {Γ Γx : List PT} [Ext Γx Γ] (K : ℕ) (opks : E Γ opkListTy)
    (x : Var Γx accQTy) : E Γ opkListTy :=
  eMap K opks fun p => .ite (nat3Eq (.fst (v p)) (qKJO (v x)))
    (.pair (.fst (v p)) (oeUpd (.snd (v p)) (consumed := .bool true))) (v p)

private theorem accept_opk_tail_sim (b : QueryBudget) {Γp4a Γp4b Γoea Γoeb Γka Γkb : List PT}
    [Ext Γp4a Δ₁] [Ext Γp4b Δ₂] [Ext Γoea Δ₁] [Ext Γoeb Δ₂] [Ext Γka Δ₁] [Ext Γkb Δ₂]
    {p4₁ : Var Γp4a fgPosTy} {p4₂ : Var Γp4b fgPosTy}
    {oe₁ : Var Γoea (.prod (.prod .nat (.prod .nat .nat)) opkEntryTy)}
    {oe₂ : Var Γoeb (.prod (.prod .nat (.prod .nat .nat)) opkEntryTy)}
    {kyb₁ : Var Γka (.prod .bool kybListTy)} {kyb₂ : Var Γkb (.prod .bool kybListTy)}
    (hCtx : AccCtx S b c t fgShFull ((v sm₁).eval env₁) ((v sm₂).eval env₂)
      ((v bSt₁).eval env₁) ((v bSt₂).eval env₂) ((v fgSh₁).eval env₁) ((v x₁).eval env₁) ((v x₂).eval env₂))
    (hKybLen : ((v kyb₁).eval env₁).2.length ≤ c 0 + 1)
    (hEqs : (v ke₁).eval env₁ = (v ke₂).eval env₂ ∧ (v be₁).eval env₁ = (v be₂).eval env₂ ∧
      (v p1₁).eval env₁ = (v p1₂).eval env₂ ∧ (v p2₁).eval env₁ = (v p2₂).eval env₂ ∧
      (v p3₁).eval env₁ = (v p3₂).eval env₂ ∧ (v ss₁).eval env₁ = (v ss₂).eval env₂ ∧
      (v p4₁).eval env₁ = (v p4₂).eval env₂ ∧ (v oe₁).eval env₁ = (v oe₂).eval env₂ ∧
      (v kyb₁).eval env₁ = (v kyb₂).eval env₂ := by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) :
    let f := keyIndKFuelsOfBudget S b
    AccRetSim S b c t fgShFull True
      (letV (.some (v p4₁)) fun p4 =>
        bindV (fgPatchShadowC f.kFg p1₁ p2₁ p3₁ p4 ss₁ (smFgL (v sm₁)) (.fst (v fgSh₁))
            (.snd (v fgSh₁))) fun patchFull =>
        letV (.pair (.fst (v patchFull)) (.fst (.snd (v patchFull)))) fun patchR =>
        bindV (finishAcceptGdhC S f.kOn sm₁ bSt₁ true x₁ ke₁ be₁ (.some (oeOpkPk (.snd (v oe₁))))
          (opkConsumeE f.kOn (stOpks (v bSt₁)) x₁) (.cons (qKJO (v x₁)) (stUsedO (v bSt₁)))
          (stUsedN (v bSt₁)) (.snd (v kyb₁)) patchR) fun accRes =>
        .ret (.pair (.fst (v accRes)) (.pair (.snd (v accRes)) (.snd (.snd (v patchFull))))))
      (letV (.some (v p4₂)) fun p4 =>
        bindV (fgPatchC b.q_total p1₂ p2₂ p3₂ p4 ss₂ (smFgL (v sm₂))) fun patchR =>
        finishAcceptGdhC S b.q_total sm₂ bSt₂ true x₂ ke₂ be₂ (.some (oeOpkPk (.snd (v oe₂))))
          (opkConsumeE b.q_total (stOpks (v bSt₂)) x₂) (.cons (qKJO (v x₂)) (stUsedO (v bSt₂)))
          (stUsedN (v bSt₂)) (.snd (v kyb₂)) patchR) env₁ env₂ := by
  obtain ⟨hsm, hbSt, hbSt₂, hx, ht0, ht1, hB, hRoom, hInv⟩ := hCtx
  obtain ⟨hke, hbe, hp1, hp2, hp3, hss, hp4, hoe, hkyb⟩ := hEqs
  obtain ⟨hbStEq, hBaseInv, hcOn, hLe, _, _, _⟩ := mkGdhSessCtx hsm hbSt hbSt₂ ht0 hB hRoom hInv
  refine sim_letV (congrArg some hp4) fun _ =>
    patchAndFinishAccept_sim S b true ⟨hsm, hbSt, hbSt₂, hx, ht0, ht1, hB, hRoom, hInv⟩
      (fun _ _ => ⟨by simp only [Expr.eval, v_eval_cons, hoe],
        eMap_congr_le (by simp only [Expr.eval, v_eval_cons, hbStEq])
          (Nat.le_trans hBaseInv.opks_le hcOn) hLe fun _ => by
            simp only [nat3Eq, nat2Eq, natEq, qKJO, qK, qJ, qO, Expr.eval, v_zero_eval, v_eval_cons, hx]
            rfl,
        by simp only [qKJO, qK, qJ, qO, Expr.eval, v_eval_cons, hbStEq, hx],
        by simp only [Expr.eval, v_eval_cons, hbStEq],
        by simp only [Expr.eval, v_eval_cons, hkyb]⟩)
      (fun _ _ => ⟨by
          simp only [eMap, Expr.eval, List.length_map, List.length_take]
          exact Nat.le_succ_of_le (Nat.le_trans (Nat.min_le_right _ _) hBaseInv.opks_le),
        Nat.add_le_add_right hBaseInv.usedO_le 1, Nat.le_succ_of_le hBaseInv.usedN_le, hKybLen⟩)
      ⟨hke, hbe, hp1, hp2, hp3, hss⟩ rfl

end PatchHelpers

private abbrev acceptGuardE {Γ : List PT} (x : E Γ accQTy) (opkId : E Γ (.opt U32)) : E Γ .bool :=
  .not (.and (.and (.and (.and (eqU32 (hdSpkId (qHdr x)) (u32OfNat (qJ x)))
    (eqU32 (hdPqspkId (qHdr x)) (u32OfNat (qJ x)))) (optU32Eq (hdOpkId (qHdr x)) opkId))
    (natEq (lenB (hdIkAPk (qHdr x))) (.nat 32))) (natEq (lenB (hdEkAPk (qHdr x))) (.nat 32)))

private theorem acceptGuardOk_eval_congr {Γ₁ Γ₂ : List PT}
    {x₁ : E Γ₁ accQTy} {x₂ : E Γ₂ accQTy} {opkId₁ : E Γ₁ (.opt U32)} {opkId₂ : E Γ₂ (.opt U32)}
    {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂} (hx : x₁.eval ρ₁ = x₂.eval ρ₂)
    (hopk : opkId₁.eval ρ₁ = opkId₂.eval ρ₂) :
    (acceptGuardE x₁ opkId₁).eval ρ₁ = (acceptGuardE x₂ opkId₂).eval ρ₂ := by
  have hEval : ∀ {Γ : List PT} (x : E Γ accQTy) (o : E Γ (.opt U32)) (ρ : Env Γ),
      (acceptGuardE x o).eval ρ =
        (acceptGuardE (Γ := [accQTy, .opt U32]) (.var .zero) (.var (.succ .zero))).eval
          (.cons (x.eval ρ) (.cons (o.eval ρ) .nil)) := fun x o ρ => by
    simp only [eqU32, optU32Eq, natEq, lenB, u32OfNat, hdSpkId, hdPqspkId, hdOpkId,
      hdIkAPk, hdEkAPk, qHdr, qJ, eLet2, eLet, eCaseOpt, Expr.eval, v_zero_eval, v_eval_cons, Env.get]
    rfl
  rw [hEval x₁ opkId₁ ρ₁, hEval x₂ opkId₂ ρ₂, hx, hopk]

end AcceptHelpers

local macro "accept_common_steps" S:ident hsm:ident hbStEq:ident hx:ident
    hBaseInv:ident hcOn:ident hPowsLen:ident hLe:ident ht0:ident ht1:ident hInv:ident
    "(" hGuard:term ")" "(" hUsed:term ")" : tactic => `(tactic| (
  refine sim_ite ($hGuard) (sim_ret_none $hsm $ht0 $ht1 $hInv)
    (sim_ite (eAny_congr_le (by simp only [Expr.eval, v_eval_cons, $hbStEq:term]) ($hUsed) $hLe
      (qKJO_nat3Eq_congr $hx fun _ => rfl)) (sim_ret_none $hsm $ht0 $ht1 $hInv)
    (sim_gPrim (koskSenderOkPowsC_sim $S (by simp only [v_eval_cons, $hbStEq:term]) $hLe
      (by simp only [smPows, Expr.eval, v_eval_cons, $hsm:term])
      (by simp only [qHdr, Expr.eval, v_eval_cons, $hx:term])
      (by simpa only [stPrinList, v_eval_cons] using Nat.le_trans ($hBaseInv).prin_le $hcOn)
      (by simpa only [smPows, Expr.eval, v_eval_cons] using $hPowsLen)) fun _ =>
    sim_ite rfl (sim_ret_none $hsm $ht0 $ht1 $hInv)
    (sim_caseOptV (eFind_congr_le (by simp only [Expr.eval, v_eval_cons, $hbStEq:term])
      (Nat.le_trans ($hBaseInv).prin_le $hcOn) $hLe fun _ => by
        simp only [natEq, qK, Expr.eval, v_zero_eval, v_eval_cons, $hx:term]
        rfl) (sim_ret_none $hsm $ht0 $ht1 $hInv) fun _ =>
    sim_caseOptV (eFind_congr_le (by simp only [Expr.eval, v_eval_cons, $hbStEq:term])
      (Nat.le_trans ($hBaseInv).spks_le $hcOn) $hLe fun _ => by
        simp only [nat2Eq, natEq, qK, qJ, Expr.eval, v_zero_eval, v_eval_cons, $hx:term]
        rfl) (sim_ret_none $hsm $ht0 $ht1 $hInv) fun _ => ?_)))))

local macro "accept_kyb_dhz_steps" hx:ident hbStEq:ident hBaseInv:ident hcOn:ident hLe:ident
    hKybEq:ident : tactic => `(tactic| (
  refine sim_letV_eq (kyberCheckE_sim (by simp only [Expr.eval, v_eval_cons, $hbStEq:term])
      (by simp only [qK, qHdr, Expr.eval, v_eval_cons, $hx:term])
      (Nat.le_trans ($hBaseInv).kyb_le $hcOn) $hLe) fun _ $hKybEq => ?_
  iterate 3 refine sim_gPrim (query_eval_congr
    (by simp only [qHdr, litB_eval, Expr.eval, v_zero_eval, v_eval_cons, $hx:term])) fun _ => ?_))

local macro "accept_decaps_pos3" hsm:ident hx:ident ht0:ident ht1:ident hInv:ident :
    tactic => `(tactic| (
  refine sim_gPrim (query_eval_congr
      (by simp only [qHdr, Expr.eval, v_zero_eval, v_eval_cons, $hx:term])) fun _ =>
    sim_ite (by simp only [nonZero32, eqB, litB_eval, Expr.eval, v_zero_eval, v_eval_cons])
      (sim_ret_none $hsm $ht0 $ht1 $hInv)
    (sim_caseOptV rfl (sim_ret_none $hsm $ht0 $ht1 $hInv) fun _ => ?_)
  iterate 3 refine sim_bindV (computePosC_congr (by simp only [litB_eval])
    (by simp only [Expr.eval, v_zero_eval, v_eval_cons])
    (by simp only [qHdr, Expr.eval, v_eval_cons, $hx:term])
    (by simp only [Expr.eval, v_zero_eval, v_eval_cons])) fun _ => ?_))

public section

/-- Arm-level simulation and `GdhSimInv` preservation for `acceptOpkGdh2ShadowB` vs `acceptOpkGdh2B`. -/
theorem acceptOpkGdh2ShadowB_sim (S : Setup) (b : QueryBudget)
    {Γ₁a Γ₂a Γ₃a Γ₄a Γ₅a Δ₁ Γ₁b Γ₂b Γ₃b Γ₄b Δ₂ : List PT}
    [Ext Γ₁a Δ₁] [Ext Γ₂a Δ₁] [Ext Γ₃a Δ₁] [Ext Γ₄a Δ₁] [Ext Γ₅a Δ₁]
    [Ext Γ₁b Δ₂] [Ext Γ₂b Δ₂] [Ext Γ₃b Δ₂] [Ext Γ₄b Δ₂]
    (pa₁ : Var Γ₁a params2Ty) (sm₁ : Var Γ₂a simTy) (bSt₁ : Var Γ₃a keyIndStateTy)
    (fgSh₁ : Var Γ₅a fgSessCtrTy) (x₁ : Var Γ₄a accQTy)
    (pa₂ : Var Γ₁b params2Ty) (sm₂ : Var Γ₂b simTy) (bSt₂ : Var Γ₃b keyIndStateTy)
    (x₂ : Var Γ₄b accQTy)
    (env₁ : Env Δ₁) (env₂ : Env Δ₂)
    (c : Fin 3 → ℕ) (t : KeyIndQuery S)
    (fgShFull : fgShadowAtomicTy.denote)
    (hpa : (v pa₁).eval env₁ = (v pa₂).eval env₂)
    (hsm : (v sm₁).eval env₁ = (v sm₂).eval env₂)
    (hbSt : (v bSt₁).eval env₁ = ((v sm₁).eval env₁).1)
    (hbSt₂ : (v bSt₂).eval env₂ = ((v sm₂).eval env₂).1)
    (hx : (v x₁).eval env₁ = (v x₂).eval env₂)
    (ht0 : keyIndSimPred S 0 t = true)
    (ht1 : keyIndSimPred S 1 t = false)
    (hB : ∀ j, c j ≤ keyIndSimBounds b j)
    (hRoom : ∀ j, keyIndSimPred S j t → c j + 1 ≤ keyIndSimBounds b j)
    (hInv : GdhSimInv S b c
      (embedVal simTy ((v sm₁).eval env₁),
        ((embedVal fgSessCtrTy ((v fgSh₁).eval env₁)).1,
          ((embedVal fgSessCtrTy ((v fgSh₁).eval env₁)).2, fgShFull.2.2)))) :
    (fun r => (r.1, r.2.1)) <$>
      (acceptOpkGdh2ShadowB S (keyIndKFuelsOfBudget S b) pa₁ sm₁ bSt₁ fgSh₁ x₁).eval env₁ =
      (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.acceptOpkGdh2B
        S b.q_total pa₂ sm₂ bSt₂ x₂).eval env₂ ∧
    ∀ r ∈ support
      ((acceptOpkGdh2ShadowB S (keyIndKFuelsOfBudget S b) pa₁ sm₁ bSt₁ fgSh₁ x₁).eval env₁),
      GdhSimInv S b (bumpPred (keyIndSimPred S) c t)
        (embedVal simTy r.2.1,
          ((embedVal fgSessCtrTy r.2.2).1, ((embedVal fgSessCtrTy r.2.2).2, fgShFull.2.2))) := by
  obtain ⟨hbStEq, hBaseInv, hcOn, hLe, hPowsLen, _, _⟩ :=
    mkGdhSessCtx hsm hbSt hbSt₂ ht0 hB hRoom hInv
  refine GdhSimC.to_and (τ₂ := .prod keyIndRespTy simTy) ?_
  unfold acceptOpkGdh2ShadowB
  refine sim_letV_lhs fun om hom => ?_
  unfold acceptOpkGdhCoreShadowB acceptOpkGdh2B
  accept_common_steps S hsm hbStEq hx hBaseInv hcOn hPowsLen hLe ht0 ht1 hInv
    (acceptGuardOk_eval_congr hx (congrArg some (op_eval_congr _ (congrArg (·.2.2.1)
      (show (v x₁).eval (.cons om env₁) = (v x₂).eval env₂ from hx)))))
    (Nat.le_trans hBaseInv.usedO_le hcOn)
  refine sim_caseOptV (eFind_congr_le (by simp only [Expr.eval, v_eval_cons, hbStEq])
      (Nat.le_trans hBaseInv.opks_le hcOn) hLe (qKJO_nat3Eq_congr hx fun _ => rfl))
    (sim_ret_none hsm ht0 ht1 hInv) fun _ =>
    sim_ite rfl (sim_ret_none hsm ht0 ht1 hInv) ?_
  accept_kyb_dhz_steps hx hbStEq hBaseInv hcOn hLe hKybEq
  have hKybLen := kyb_len_le_succ hKybEq hBaseInv.kyb_le
  refine sim_ite (by simp only [pa2OpkMode, Expr.eval, v_zero_eval, v_eval_cons, hpa, hom]) ?_ ?_
  · accept_decaps_pos3 hsm hx ht0 ht1 hInv
    refine sim_bindV (computePosC_congr (by simp only [litB_eval])
        (by simp only [Expr.eval, v_zero_eval, v_eval_cons])
        (by simp only [qHdr, Expr.eval, v_eval_cons, hx])
        (by simp only [Expr.eval, v_zero_eval, v_eval_cons])) fun _ => ?_
    exact accept_opk_tail_sim S b ⟨hsm, hbSt, hbSt₂, hx, ht0, ht1, hB, hRoom, hInv⟩ hKybLen
  · refine sim_gPrim (query_eval_congr
        (by simp only [qHdr, Expr.eval, v_zero_eval, v_eval_cons, hx])) fun _ => ?_
    accept_decaps_pos3 hsm hx ht0 ht1 hInv
    refine sim_bindV (mkSecretPosC_congr rfl) fun _ => ?_
    exact accept_opk_tail_sim S b ⟨hsm, hbSt, hbSt₂, hx, ht0, ht1, hB, hRoom, hInv⟩ hKybLen

/-- Arm-level simulation and `GdhSimInv` preservation for `acceptNoOpkGdhShadowB` vs `acceptNoOpkGdhB`. -/
theorem acceptNoOpkGdhShadowB_sim (S : Setup) (b : QueryBudget)
    {Γ₂a Γ₃a Γ₄a Γ₅a Δ₁ Γ₂b Γ₃b Γ₄b Δ₂ : List PT}
    [Ext Γ₂a Δ₁] [Ext Γ₃a Δ₁] [Ext Γ₄a Δ₁] [Ext Γ₅a Δ₁]
    [Ext Γ₂b Δ₂] [Ext Γ₃b Δ₂] [Ext Γ₄b Δ₂]
    (sm₁ : Var Γ₂a simTy) (bSt₁ : Var Γ₃a keyIndStateTy)
    (fgSh₁ : Var Γ₅a fgSessCtrTy) (x₁ : Var Γ₄a accQTy)
    (sm₂ : Var Γ₂b simTy) (bSt₂ : Var Γ₃b keyIndStateTy) (x₂ : Var Γ₄b accQTy)
    (env₁ : Env Δ₁) (env₂ : Env Δ₂)
    (c : Fin 3 → ℕ) (t : KeyIndQuery S)
    (fgShFull : fgShadowAtomicTy.denote)
    (hsm : (v sm₁).eval env₁ = (v sm₂).eval env₂)
    (hbSt : (v bSt₁).eval env₁ = ((v sm₁).eval env₁).1)
    (hbSt₂ : (v bSt₂).eval env₂ = ((v sm₂).eval env₂).1)
    (hx : (v x₁).eval env₁ = (v x₂).eval env₂)
    (ht0 : keyIndSimPred S 0 t = true)
    (ht1 : keyIndSimPred S 1 t = false)
    (hB : ∀ j, c j ≤ keyIndSimBounds b j)
    (hRoom : ∀ j, keyIndSimPred S j t → c j + 1 ≤ keyIndSimBounds b j)
    (hInv : GdhSimInv S b c
      (embedVal simTy ((v sm₁).eval env₁),
        ((embedVal fgSessCtrTy ((v fgSh₁).eval env₁)).1,
          ((embedVal fgSessCtrTy ((v fgSh₁).eval env₁)).2, fgShFull.2.2)))) :
    (fun r => (r.1, r.2.1)) <$>
      (acceptNoOpkGdhShadowB S (keyIndKFuelsOfBudget S b) sm₁ bSt₁ fgSh₁ x₁).eval env₁ =
      (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.acceptNoOpkGdhB
        S b.q_total sm₂ bSt₂ x₂).eval env₂ ∧
    ∀ r ∈ support
      ((acceptNoOpkGdhShadowB S (keyIndKFuelsOfBudget S b) sm₁ bSt₁ fgSh₁ x₁).eval env₁),
      GdhSimInv S b (bumpPred (keyIndSimPred S) c t)
        (embedVal simTy r.2.1,
          ((embedVal fgSessCtrTy r.2.2).1, ((embedVal fgSessCtrTy r.2.2).2, fgShFull.2.2))) := by
  obtain ⟨hbStEq, hBaseInv, hcOn, hLe, hPowsLen, _, _⟩ :=
    mkGdhSessCtx hsm hbSt hbSt₂ ht0 hB hRoom hInv
  refine GdhSimC.to_and (τ₂ := .prod keyIndRespTy simTy) ?_
  unfold acceptNoOpkGdhShadowB acceptNoOpkGdhB
  dsimp only
  accept_common_steps S hsm hbStEq hx hBaseInv hcOn hPowsLen hLe ht0 ht1 hInv
    (acceptGuardOk_eval_congr hx rfl) (Nat.le_trans hBaseInv.usedN_le hcOn)
  accept_kyb_dhz_steps hx hbStEq hBaseInv hcOn hLe hKybEq
  accept_decaps_pos3 hsm hx ht0 ht1 hInv
  refine sim_letV rfl fun _ =>
    patchAndFinishAccept_sim S b false ⟨hsm, hbSt, hbSt₂, hx, ht0, ht1, hB, hRoom, hInv⟩
      (fun _ _ => ⟨rfl, by simp only [Expr.eval, v_eval_cons, hbStEq],
        by simp only [Expr.eval, v_eval_cons, hbStEq],
        by simp only [qKJO, qK, qJ, qO, Expr.eval, v_eval_cons, hbStEq, hx], rfl⟩)
      (fun _ _ => ⟨Nat.le_succ_of_le hBaseInv.opks_le, Nat.le_succ_of_le hBaseInv.usedO_le,
        Nat.add_le_add_right hBaseInv.usedN_le 1, kyb_len_le_succ hKybEq hBaseInv.kyb_le⟩)

end

section SessProgramWrappers

attribute [local irreducible]
  initiateGdh2ShadowB initiateGdh2B initiateGdhActiveShadowInnerB initiateGdhActiveInnerB
  acceptOpkGdh2ShadowB acceptOpkGdh2B acceptNoOpkGdhShadowB acceptNoOpkGdhB extract1KeyActiveC

attribute [local implicit_reducible]
  pqChalIface
  pqGapDhIface
  pqSigAndDdhIface
  sigAndDdhOracle
  sigAndDdhSpec
  sigOracleSpec
  gapDhOracleSpec
  gapDhDdhOracle
  sigKeyInd1KeyActiveAtomicProg
  fgKeyInd1KeyGapDhActiveAtomicProg
  sigKeyInd1KeyActiveDslProg
  fgKeyInd1KeyGapDhActiveDslProg
  CostedReduction.σ
  Env.get

variable (S : Setup) (b : QueryBudget)

section UnsupLemmas

variable {Γ Δ : List PT} {t : PT}

@[local simp] private theorem sessWrap_liftGdhToSigDdh_unsupported (c : C pqGapDhIface Γ t) :
    (liftGdhToSigDdh c).queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) =
      c.queries tlGapDhKeyInd.unsupportedW (fun _ => 0) := by
  induction c with
  | query g _ =>
    rcases g with _ | ⟨⟩
    all_goals rfl
  | sample _ _ => rfl
  | _ => simp_all [liftGdhToSigDdh, Comp.queries]

private theorem sessWrap_liftBase_queries_loc {Ch : ChallengerOracle}
    (w : (pqChalIface Ch).Tag → ℕ) (ws : (pqChalIface Ch).smp.Samp → ℕ) (c : C pqPrimIface Γ t) :
    (liftBase (C := Ch) c).queries w ws =
      Comp.queries (I := pqPrimIface) (fun g => w (.inl g)) (fun s => ws s) c := by
  induction c
  all_goals simp_all [liftBase, Comp.queries]

private theorem sessWrap_comp_rename_queries_loc {ι : Type} {T : OracleSpec ι}
    {I : Iface pqSig T} (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ)
    (c : C I Γ t) (ρ : ∀ {τ}, Var Γ τ → Var Δ τ) : (c.rename ρ).queries w ws = c.queries w ws := by
  induction c generalizing Δ
  all_goals simp_all [Comp.rename, Comp.queries]

private theorem renameComp_queries_fg {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    (w : I.Tag → Nat) (ws : I.smp.Samp → Nat)
    (ρ : Ren Γ Δ) (c : C I Γ t) :
    (renameComp ρ c).queries w ws = c.queries w ws := by
  induction c generalizing Δ
  all_goals simp_all [renameComp, Comp.queries]

end UnsupLemmas

local macro "solve_unsup_leaf" : tactic => `(tactic| (
  simp only [extract1KeyActiveC_unsupported,
    sig1KeyActiveInitPrinB_unsupported, sig1KeyTargetGenSpkB_unsupported, initPrin1KeyActiveGdhB_unsupported,
    genSpk1KeyActiveGdhB_unsupported, genOpkActiveGdhB_unsupported, entryMatchesC_unsupported_zero,
    liftGdhComp_unsupported_keyInd, sigChalQ_dsl,
    sessWrap_liftGdhToSigDdh_unsupported, sessWrap_comp_rename_queries_loc, renameComp_queries_fg, wrapBase2,
    wrapSim2, gPrim, s1Prim, chooseInitRandC, chooseRespRandC, lookupSpkSkC, computePosC, mkPairPosC,
    mkSecretPosC, findHonestC, honestPeerC, checkProvC, koskBundleOkPowsC, koskSenderOkPowsC, computeOptPosInitC,
    isGameSpkC, isGameOpkC, resolveSigPkC, partnerC, findMV, anyMV, sessWrap_liftBase_queries_loc, letV, bindV,
    caseOptV, caseSumV, Comp.queries]
  simp [sBytes32, sRandom64, sDrKey96, qX25519, qX25519Base, qPow8, qIsCanonical, qSigPkGen, qSigSign, qSigVerify,
    qSigDdhSign, qKemKeyGen, qKemEncaps, qKemDecaps, Comp.queries, tlGapDhKeyInd, tlSigDdhKeyInd,
    keyIndUnsupportedPrimW]))

private theorem fgPatchC_unsup {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ]
    [Ext Γ₄ Δ] [Ext Γ₅ Δ] (K : Nat) (p1 : Var Γ₁ fgPosTy) (p2 : Var Γ₂ fgPosTy)
    (p3 : Var Γ₃ fgPosTy) (p4 : Var Γ₄ (.opt fgPosTy)) (ss : Var Γ₅ (B 32))
    (fgL : E Δ (.list fgPatchEntryTy)) :
    (fgPatchC K p1 p2 p3 p4 ss fgL).queries tlGapDhKeyInd.unsupportedW (fun _ => 0) = 0 := by
  unfold fgPatchC; solve_unsup_leaf

private theorem fgPatchShadowC_unsup {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] (kFg : Nat) (p1 : Var Γ₁ fgPosTy) (p2 : Var Γ₂ fgPosTy)
    (p3 : Var Γ₃ fgPosTy) (p4 : Var Γ₄ (.opt fgPosTy)) (ss : Var Γ₅ (B 32))
    (fgL : E Δ (.list fgPatchEntryTy)) (fgSess : E Δ (.list seqFgEntryTy)) (ctr : E Δ .nat) :
    (fgPatchShadowC kFg p1 p2 p3 p4 ss fgL fgSess ctr).queries tlGapDhKeyInd.unsupportedW (fun _ => 0) = 0 := by
  unfold fgPatchShadowC; solve_unsup_leaf

private theorem finishAcceptGdhC_unsup {Γ₂ Γ₃ Γ₄ Γ₅ Γ₆ Γ₇ Δ : List PT} [Ext Γ₂ Δ] [Ext Γ₃ Δ]
    [Ext Γ₄ Δ] [Ext Γ₅ Δ] [Ext Γ₆ Δ] [Ext Γ₇ Δ] (S : Setup) (K : Nat) (sm : Var Γ₂ simTy)
    (bSt : Var Γ₃ keyIndStateTy) (hasOpk : Bool) (x : Var Γ₄ accQTy)
    (ke : Var Γ₅ (.prod .nat principalEntryTy))
    (be : Var Γ₆ (.prod (.prod .nat .nat) spkBundleEntryTy)) (oPk? : E Δ (.opt (B 32)))
    (opks' : E Δ (.list (.prod (.prod .nat (.prod .nat .nat)) opkEntryTy)))
    (usedO' usedN' : E Δ (.list (.prod .nat (.prod .nat .nat))))
    (kyb' : E Δ (.list (.prod .nat (.prod U32 (.prod U32 (B 32))))))
    (patchR : Var Γ₇ (.prod drKeyTy (.list fgPatchEntryTy))) :
    (finishAcceptGdhC S K sm bSt hasOpk x ke be oPk? opks' usedO' usedN' kyb' patchR).queries
      tlGapDhKeyInd.unsupportedW (fun _ => 0) = 0 := by
  unfold finishAcceptGdhC; solve_unsup_leaf

private theorem initiateGdh2B_unsup {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ]
    [Ext Γ₄ Δ] (S : Setup) (K : Nat) (pa : Var Γ₁ params2Ty) (sm : Var Γ₂ simTy)
    (bSt : Var Γ₃ keyIndStateTy) (hasOpk : Bool) (x : Var Γ₄ initQTy) :
    (initiateGdh2B S K (Δ := Δ) pa sm bSt hasOpk x).queries tlGapDhKeyInd.unsupportedW (fun _ => 0) = 0 := by
  unfold initiateGdh2B
  simp only [fgPatchC_unsup, letV, bindV, caseOptV, Comp.queries]
  solve_unsup_leaf

private theorem acceptOpkGdh2B_unsup {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ]
    [Ext Γ₄ Δ] (S : Setup) (K : Nat) (pa : Var Γ₁ params2Ty) (sm : Var Γ₂ simTy)
    (bSt : Var Γ₃ keyIndStateTy) (x : Var Γ₄ accQTy) :
    (acceptOpkGdh2B S K (Δ := Δ) pa sm bSt x).queries tlGapDhKeyInd.unsupportedW (fun _ => 0) = 0 := by
  unfold acceptOpkGdh2B
  simp only [fgPatchC_unsup, finishAcceptGdhC_unsup, letV, bindV, caseOptV, Comp.queries]
  solve_unsup_leaf

private theorem acceptNoOpkGdhB_unsup {Γ₁ Γ₂ Γ₃ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ]
    (S : Setup) (K : Nat) (sm : Var Γ₁ simTy) (bSt : Var Γ₂ keyIndStateTy) (x : Var Γ₃ accQTy) :
    (acceptNoOpkGdhB S K (Δ := Δ) sm bSt x).queries tlGapDhKeyInd.unsupportedW (fun _ => 0) = 0 := by
  unfold acceptNoOpkGdhB
  simp only [fgPatchC_unsup, finishAcceptGdhC_unsup, letV, bindV, caseOptV, Comp.queries]
  solve_unsup_leaf

private theorem gdhHandle2_unsup (S : Setup) (K : Nat) :
    (gdhHandle2 S K).queries tlGapDhKeyInd.unsupportedW (fun _ => 0) = 0 := by
  unfold gdhHandle2
  simp only [initPrinGdh2B, genSpkGdh2B, genOpkGdh2B, initiateGdh2B_unsup, acceptOpkGdh2B_unsup,
    acceptNoOpkGdhB_unsup, corruptB, testB, roParsedC, roRawFallbackC, fgPatchC_unsup, revealB,
    registerGdhB, revealSpkB, wrapBase2, wrapSim2, letV, bindV, caseOptV, caseSumV, Comp.queries]
  solve_unsup_leaf

private theorem sig1KeyActiveHandleC_unsup (S : Setup) (K : Nat) :
    (sig1KeyActiveHandleC S K).queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) = 0 := by
  unfold sig1KeyActiveHandleC sig1KeyActivePreDispatchC sig1KeyActiveInitiateCheckC
  simp only [sessWrap_liftGdhToSigDdh_unsupported, sessWrap_comp_rename_queries_loc, gdhHandle2_unsup,
    extract1KeyActiveC_unsupported, sig1KeyActiveInitPrinB_unsupported, sig1KeyTargetGenSpkB_unsupported,
    letV, bindV, caseSumV, Comp.queries]
  simp

private theorem gdh1KeyActiveHandle_unsup (S : Setup) (K : Nat) :
    (gdh1KeyActiveHandle S K).queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) = 0 := by
  unfold gdh1KeyActiveHandle callGdhActiveHandle initiateActiveGdhB initiateGdhActiveInnerB
  simp only [renameComp_queries_fg, liftGdhComp_unsupported_keyInd, gdhHandle2_unsup,
    initPrin1KeyActiveGdhB_unsupported, genSpk1KeyActiveGdhB_unsupported, genOpkActiveGdhB_unsupported,
    fgPatchC_unsup, letV, bindV, caseOptV, caseSumV, Comp.queries]
  solve_unsup_leaf

private theorem sigKindInitiateSessLeg_unsup (S : Setup)
    (f : KeyIndKFuels) (hasOpk : Bool) :
    (sigKindInitiateSessLeg S f hasOpk).queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) = 0 := by
  unfold sigKindInitiateSessLeg initiateGdh2ShadowB
  simp only [sessWrap_liftGdhToSigDdh_unsupported, extract1KeyActiveC_unsupported, fgPatchShadowC_unsup,
    letV, bindV, caseOptV, Comp.queries]
  solve_unsup_leaf

private theorem sigKindAcceptOpkSessLeg_unsup (S : Setup)
    (f : KeyIndKFuels) :
    (sigKindAcceptOpkSessLeg S f).queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) = 0 := by
  unfold sigKindAcceptOpkSessLeg acceptOpkGdh2ShadowB acceptOpkGdhCoreShadowB
  simp only [sessWrap_liftGdhToSigDdh_unsupported, fgPatchShadowC_unsup, finishAcceptGdhC_unsup,
    letV, bindV, caseOptV, Comp.queries]
  solve_unsup_leaf

private theorem sigKindAcceptNoOpkSessLeg_unsup (S : Setup)
    (f : KeyIndKFuels) :
    (sigKindAcceptNoOpkSessLeg S f).queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) = 0 := by
  unfold sigKindAcceptNoOpkSessLeg acceptNoOpkGdhShadowB
  simp only [sessWrap_liftGdhToSigDdh_unsupported, fgPatchShadowC_unsup, finishAcceptGdhC_unsup,
    letV, bindV, caseOptV, Comp.queries]
  solve_unsup_leaf

private theorem gdhKindInitiateSessLeg_unsup (S : Setup)
    (f : KeyIndKFuels) (hasOpk : Bool) :
    (gdhKindInitiateSessLeg S f hasOpk).queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) = 0 := by
  unfold gdhKindInitiateSessLeg initiateGdhActiveShadowInnerB
  simp only [liftGdhComp_unsupported_keyInd, fgPatchShadowC_unsup,
    letV, bindV, caseOptV, Comp.queries]
  solve_unsup_leaf

private theorem gdhKindAcceptOpkSessLeg_unsup (S : Setup)
    (f : KeyIndKFuels) :
    (gdhKindAcceptOpkSessLeg S f).queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) = 0 := by
  unfold gdhKindAcceptOpkSessLeg acceptOpkGdh2ShadowB acceptOpkGdhCoreShadowB
  simp only [liftGdhComp_unsupported_keyInd, fgPatchShadowC_unsup, finishAcceptGdhC_unsup,
    letV, bindV, caseOptV, Comp.queries]
  solve_unsup_leaf

private theorem gdhKindAcceptNoOpkSessLeg_unsup (S : Setup)
    (f : KeyIndKFuels) :
    (gdhKindAcceptNoOpkSessLeg S f).queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) = 0 := by
  unfold gdhKindAcceptNoOpkSessLeg acceptNoOpkGdhShadowB
  simp only [liftGdhComp_unsupported_keyInd, fgPatchShadowC_unsup, finishAcceptGdhC_unsup,
    letV, bindV, caseOptV, Comp.queries]
  solve_unsup_leaf

local macro "solve_unsup" : tactic => `(tactic| (
  first
  | with_reducible exact sig1KeyActiveHandleC_unsup _ _
  | with_reducible exact gdh1KeyActiveHandle_unsup _ _
  | with_reducible exact sigKindInitiateSessLeg_unsup _ _ _
  | with_reducible exact sigKindAcceptOpkSessLeg_unsup _ _
  | with_reducible exact sigKindAcceptNoOpkSessLeg_unsup _ _
  | with_reducible exact gdhKindInitiateSessLeg_unsup _ _ _
  | with_reducible exact gdhKindAcceptOpkSessLeg_unsup _ _
  | with_reducible exact gdhKindAcceptNoOpkSessLeg_unsup _ _))

attribute [local irreducible]
  sig1KeyActiveHandleC gdh1KeyActiveHandle
  sig1KeyKindHandleC gdh1KeyKindHandleC liftSigDdhSessArm
  sigKindInitiateSessLeg sigKindAcceptOpkSessLeg sigKindAcceptNoOpkSessLeg
  gdhKindInitiateSessLeg gdhKindAcceptOpkSessLeg gdhKindAcceptNoOpkSessLeg

private abbrev liftSessOut {S : Setup} {stTy : PT} (sh : fgShadowAtomicTy.denote)
    (r : (Ty.prod keyIndRespTy (.prod stTy fgSessCtrTy)).denote) :
    (pqKeyIndCodec S).R.denote × (embedTy stTy).denote × fgShadowAtomicTy.denote :=
  (embedVal keyIndRespTy r.1, (embedVal stTy r.2.1,
    ((embedVal fgSessCtrTy r.2.2).1, ((embedVal fgSessCtrTy r.2.2).2, sh.2.2))))

private def initQuery (hasOpk : Bool) (u : Fin S.N_id)
    (i : Fin (if hasOpk then S.N_send_opk else S.N_send_no_opk))
    (bu : PreKeyBundleInput) : KeyIndQuery S :=
  match hasOpk, i with
  | true, i => .initiateOPK u i bu
  | false, i => .initiateNoOPK u i bu

private def accQuery (hasOpk : Bool) (k : Fin S.N_id) (j : Fin S.N_recv)
    (o : Fin (if hasOpk then S.N_opk else S.N_no_opk))
    (hdr : HandshakeHdr) : KeyIndQuery S :=
  match hasOpk, o with
  | true, o => .acceptOPK k j o hdr
  | false, o => .acceptNoOPK k j o hdr

private abbrev SessLegC (stTy qPayTy : PT) :=
  C pqSigAndDdhIface [.prod stTy fgSessCtrTy, qPayTy] (.prod keyIndRespTy (.prod stTy fgSessCtrTy))

private def sessWrap_fixSigLeg (st : sig1KeyActiveStTy.denote) : sig1KeyActiveStTy.denote :=
  (st.1, (st.2.1, (fixSent S b st.2.2.1, st.2.2.2)))

private def fixGdhLeg_fg (stA : gdh1KeyActiveStateTy.denote) : gdh1KeyActiveStateTy.denote :=
  let p := stA.1.1.1
  let pa' := (p.1, (p.2.1, (p.2.2.1, (p.2.2.2.1, (fixSent S b p.2.2.2.2.1,
    (p.2.2.2.2.2.1, (fixSent S b p.2.2.2.2.2.2.1, (fixSent S b p.2.2.2.2.2.2.2.1,
      (p.2.2.2.2.2.2.2.2.1, (fixSent S b p.2.2.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.2.2))))))))))
  (((pa', stA.1.1.2), stA.1.2), stA.2)

private theorem liftGdh_bind_sim_fg {α β γ δ : Type}
    {m₁ : OracleComp GdhSimSpec α} {m₂ : OracleComp GdhSimSpec β}
    (proj : α → β) {k₁ : α → γ} {k₁' : α → δ} {k₂ : β → δ} {Q : γ → Prop} {R : α → Prop}
    (hSim : proj <$> m₁ = m₂ ∧ ∀ r ∈ support m₁, R r)
    (hk : ∀ r, k₁' r = k₂ (proj r)) (hQR : ∀ r, R r → Q (k₁ r)) :
    (liftGdhToSign m₁ >>= fun r => pure (k₁' r)) = (liftGdhToSign m₂ >>= fun b => pure (k₂ b)) ∧
    ∀ p ∈ support (liftGdhToSign m₁ >>= fun r => pure (k₁ r)), Q p :=
  ⟨by
      have h1 := congrArg liftGdhToSign hSim.1
      rw [liftGdhToSign_map, map_eq_bind_pure_comp] at h1
      rw [← h1, bind_assoc]
      simp only [Function.comp_def, pure_bind, hk],
    fun _ hp => by
      simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hp
      rcases hp with ⟨r, hr, rfl⟩
      exact hQR r (hSim.2 r (mem_support_liftGdhToSign hr))⟩

private theorem liftSessArm_sim {stTy qPayTy : PT} {PayAtomic : Ty pqAtomicSig}
    {forgetK : (embedTy stTy).denote × fgShadowAtomicTy.denote → (embedTy stTy).denote}
    {fixLeg : stTy.denote → stTy.denote}
    {Inv : (Fin 3 → ℕ) → (embedTy stTy).denote × fgShadowAtomicTy.denote → Prop}
    {newH : Comp pqAtomicOps _root_.ReductionDsl.pqSigAndDdhIface
      [.prod (embedTy stTy) fgShadowAtomicTy, (pqKeyIndCodec S).Q]
      (.prod (pqKeyIndCodec S).R (.prod (embedTy stTy) fgShadowAtomicTy))}
    {oldH : C pqSigAndDdhIface [stTy, keyIndQueryTy] (.prod keyIndRespTy stTy)}
    (t : KeyIndQuery S) (hOn : keyIndQueryKind t = 0) (payA : PayAtomic.denote) (pay : qPayTy.denote)
    (payE : Expr pqAtomicOps (PayAtomic :: [.prod (embedTy stTy) fgShadowAtomicTy, (pqKeyIndCodec S).Q])
      (embedTy qPayTy)) (legC : SessLegC stTy qPayTy)
    (hForg : ∀ stL sh, forgetK (embedVal stTy stL, sh) = embedVal stTy (fixLeg stL))
    (hOldUnsup : oldH.queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) = 0)
    (hUnsup : legC.queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) = 0)
    (hPay : ∀ s q, payE.eval (.cons payA (.cons s (.cons q .nil))) = embedVal qPayTy pay)
    (hDisp : ∀ stL sh, newH.eval (.cons (embedVal stTy stL, sh) (.cons ((pqKeyIndCodec S).qenc t) .nil)) =
      (liftSigDdhSessArm S payE legC).eval
        (.cons payA (.cons (embedVal stTy stL, sh) (.cons ((pqKeyIndCodec S).qenc t) .nil))))
    (hBody : ∀ c stL fgSc sh, (sh.1, sh.2.1) = embedVal fgSessCtrTy fgSc →
      (∀ j, c j ≤ keyIndSimBounds b j) → (∀ j, keyIndSimPred S j t → c j + 1 ≤ keyIndSimBounds b j) →
      keyIndSimPred S 0 t = true → keyIndSimPred S 1 t = false → Inv c (embedVal stTy stL, sh) →
      let outK := liftSessOut (S := S) sh <$> legC.eval (.cons (stL, fgSc) (.cons pay .nil))
      Prod.map id forgetK <$> outK =
        embedVal (.prod keyIndRespTy stTy) <$>
          oldH.eval (.cons (fixLeg stL) (.cons ((keyIndCodec S).qenc t) .nil)) ∧
      ∀ y ∈ support outK, Inv (bumpPred (keyIndSimPred S) c t) y.2) :
    KeyIndStepSim S b forgetK Inv newH (liftKeyIndHandle tlSigDdhKeyInd S oldH) t := by
  have ht0 : keyIndSimPred S 0 t = true :=
    propext ⟨fun _ => rfl, fun _ => (keyIndSimPred_zero_iff_kind t).mpr hOn⟩
  have ht1 : keyIndSimPred S 1 t = false :=
    propext ⟨fun h => absurd ((keyIndSimPred_one_iff_kind t).mp h) (by omega), Bool.noConfusion⟩
  intro c ⟨stA, sh⟩ hB hRoom hInv
  set stL := projVal stTy stA
  set fgSc := projVal fgSessCtrTy (sh.1, sh.2.1)
  have hSc : (sh.1, sh.2.1) = embedVal fgSessCtrTy fgSc :=
    (embedVal_projVal fgSessCtrTy (sh.1, sh.2.1)).symm
  rw [(embedVal_projVal stTy stA).symm] at hInv ⊢
  rw [hDisp stL sh, hForg stL sh, show (liftSigDdhSessArm S payE legC).eval
      (.cons payA (.cons (embedVal stTy stL, sh) (.cons ((pqKeyIndCodec S).qenc t) .nil))) =
      liftSessOut (S := S) sh <$> legC.eval (.cons (stL, fgSc) (.cons pay .nil)) by
    simp only [liftSigDdhSessArm, Comp.eval, runAt2_eval, Expr.eval, Env.get, Expr.v0, Expr.v1,
      Expr.v2, hSc, hPay]
    change (mapComp tlSigDdhKeyInd legC).eval (embedEnv (.cons (stL, fgSc) (.cons pay .nil))) >>= _ = _
    rw [mapComp_eval tlSigDdhKeyInd legC hUnsup, map_eq_bind_pure_comp, map_eq_bind_pure_comp]
    simp only [bind_assoc, pure_bind, Function.comp_def]
    rfl]
  erw [liftKeyIndHandle_eval tlSigDdhKeyInd S oldH hOldUnsup (fixLeg stL) t]
  exact hBody c stL fgSc sh hSc hB hRoom ht0 ht1 hInv

private theorem simShadow_of_hSc {S : Setup} {b : QueryBudget} {c : Fin 3 → ℕ}
    {sm : simTy.denote} {fgSc : fgSessCtrTy.denote} {sh : fgShadowAtomicTy.denote}
    (hSc : (sh.1, sh.2.1) = embedVal fgSessCtrTy fgSc)
    (hInv : GdhSimInv S b c (embedVal simTy sm, sh)) :
    GdhSimInv S b c (simShadow sm fgSc sh) := by
  dsimp only [simShadow]
  rw [(congrArg Prod.fst hSc).symm, (congrArg Prod.snd hSc).symm]
  exact hInv

private theorem bind_eq_and_support {ι : Type} {spec : OracleSpec ι}
    {α β γ : Type} {m₁ m₂ : OracleComp spec α} {k₁ k₂ : α → OracleComp spec γ}
    {k₁' : α → OracleComp spec β} {P : β → Prop}
    (hm : m₁ = m₂) (hk : ∀ a, k₁ a = k₂ a ∧ ∀ y ∈ support (k₁' a), P y) :
    (m₁ >>= k₁) = (m₂ >>= k₂) ∧ ∀ y ∈ support (m₁ >>= k₁'), P y :=
  ⟨bind_congr' hm fun a => (hk a).1, fun y hy => by
    rw [mem_support_bind_iff] at hy
    rcases hy with ⟨a, _, hy⟩
    exact (hk a).2 y hy⟩

private theorem caseSumV_eval_inl_k {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Δ : List PT} {a b r : PT} (e : E Δ (.sum a b))
    (l : Var (a :: Δ) a → C I (a :: Δ) r) (rr : Var (b :: Δ) b → C I (b :: Δ) r)
    (env : Env Δ) (x : a.denote) (he : e.eval env = Sum.inl x) :
    (caseSumV e l rr).eval env = (l .zero).eval (.cons x env) := by
  simp only [caseSumV, Comp.eval, he]

private theorem caseSumV_eval_inr_k {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Δ : List PT} {a b r : PT} (e : E Δ (.sum a b))
    (l : Var (a :: Δ) a → C I (a :: Δ) r) (rr : Var (b :: Δ) b → C I (b :: Δ) r)
    (env : Env Δ) (x : b.denote) (he : e.eval env = Sum.inr x) :
    (caseSumV e l rr).eval env = (rr .zero).eval (.cons x env) := by
  simp only [caseSumV, Comp.eval, he]

private theorem bindV_eval_k {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Δ : List PT} {σ τ : PT} (c : C I Δ σ) (k : Var (σ :: Δ) σ → C I (σ :: Δ) τ) (env : Env Δ) :
    (bindV c k).eval env = c.eval env >>= fun x => (k .zero).eval (.cons x env) := rfl

private theorem ite_eval_true_k {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Δ : List PT} {τ : PT} (b : E Δ .bool) (t e : C I Δ τ) (env : Env Δ) (hb : b.eval env = true) :
    (Comp.ite b t e).eval env = t.eval env := by
  simp only [Comp.eval, hb, ↓reduceIte]

private theorem ite_eval_false_k {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Δ : List PT} {τ : PT} (b : E Δ .bool) (t e : C I Δ τ) (env : Env Δ) (hb : b.eval env = false) :
    (Comp.ite b t e).eval env = e.eval env := by
  simp only [Comp.eval, hb, Bool.false_eq_true, ↓reduceIte]

private theorem wrapSim2_eval_k {Γ₁ Δ : List PT} [Ext Γ₁ Δ] (pa : Var Γ₁ params2Ty)
    (c : C pqGapDhIface Δ (.prod keyIndRespTy simTy)) (env : Env Δ) :
    (wrapSim2 pa c).eval env = c.eval env >>= fun r => pure (r.1, ((v pa).eval env, r.2)) := by
  simp only [wrapSim2, bindV, Comp.eval, Expr.eval, v_eval_cons, v_zero_eval]

private theorem sig1KeyActiveHandleC_eval_fg_some (K : Nat)
    (tp? : (Ty.opt .nat).denote) (sm : simTy.denote) (ord : Nat) (pk : (B 32).denote)
    (sigB : Nat) (fgVal : (Ty.prod (B 1569) (B 64)).denote) (q : keyIndQueryTy.denote) :
    (sig1KeyActiveHandleC S K).eval (.cons (tp?, (sm, (ord, (pk, (sigB, some fgVal))))) (.cons q .nil)) =
      pure ((Sum.inl (), (tp?, (sm, (ord, (pk, (sigB, some fgVal)))))) :
        (Ty.prod keyIndRespTy sig1KeyActiveStTy).denote) := by
  unfold sig1KeyActiveHandleC
  rw [bindV_eval_k]
  have hPre : (sig1KeyActivePreDispatchC S K
      (Γ₁ := [sig1KeyActiveStTy, keyIndQueryTy]) (Γ₂ := [sig1KeyActiveStTy, keyIndQueryTy])
      (Δ := [sig1KeyActiveStTy, keyIndQueryTy]) .zero (.succ .zero)).eval
      (.cons (tp?, (sm, (ord, (pk, (sigB, some fgVal))))) (.cons q .nil)) =
      pure (Sum.inl ((Sum.inl (), (tp?, (sm, (ord, (pk, (sigB, some fgVal)))))) :
        (Ty.prod keyIndRespTy sig1KeyActiveStTy).denote)) := by
    unfold sig1KeyActivePreDispatchC
    rw [ite_eval_true_k _ _ _ _ rfl]
    rfl
  rw [hPre, pure_bind, caseSumV_eval_inl_k _ _ _ _ _ (v_zero_eval _ _)]
  rfl

local macro "step_caseSumV" : tactic => `(tactic| (
  repeat first
    | rw [caseSumV_eval_inr_k _ _ _ _ _ (v_zero_eval _ _)]
    | rw [caseSumV_eval_inr_k _ _ _ _ _ rfl]
  try first
    | rw [caseSumV_eval_inl_k _ _ _ _ _ (v_zero_eval _ _)]
    | rw [caseSumV_eval_inl_k _ _ _ _ _ rfl]))

local macro "sig_split_fg" hasOpk:ident c:ident sh:ident hB:ident hRoom:ident
    ht0:ident ht1:ident hInvSh:ident : tactic => `(tactic| (
  intro $c ⟨tp?, sm, ord, pk, sigB, fg?⟩ fgSc $sh hSc $hB $hRoom $ht0 $ht1 hInv
  rcases fg? with _ | fgVal
  case some =>
    cases $hasOpk:term
    all_goals
      dsimp only [keyIndCodec, sessWrap_fixSigLeg]
      try simp only [Bool.false_eq_true, ↓reduceIte]
      rw [sig1KeyActiveHandleC_eval_fg_some]
      first
      | (unfold sigKindInitiateSessLeg; rw [letV_eval, letV_eval, ite_eval_true_k _ _ _ _ rfl])
      | (unfold sigKindAcceptNoOpkSessLeg; rw [letV_eval, letV_eval, ite_eval_true_k _ _ _ _ rfl])
      | (unfold sigKindAcceptOpkSessLeg; rw [letV_eval, letV_eval, ite_eval_true_k _ _ _ _ rfl])
      simp only [Comp.eval, Expr.eval, v, Ext.wk, Env.get, rNone, map_pure, Prod.map_apply,
        liftSessOut, support_pure, Set.mem_singleton_iff, ← hSc]
      exact ⟨rfl, fun _ h => h ▸ GdhSimInv_bump_online $ht0 $ht1 hInv⟩
  have $hInvSh := simShadow_of_hSc hSc hInv))

local macro "lift_sess_arm" S:ident b:ident "(" fixLeg:term ")" "(" oldH:term ")" "(" q:term ")"
    "(" payA:term ")" "(" pay:term ")" "(" payE:term ")" "(" leg:term ")" "(" hForg:term ")"
    dispH:ident hasOpk:ident "(" hPay:term ")" : tactic => `(tactic| (
  refine liftSessArm_sim $S $b (fixLeg := $fixLeg) (oldH := $oldH) $q
    (by
      cases $hasOpk:term
      all_goals rfl)
    $payA $pay $payE $leg $hForg (by solve_unsup)
    (by
      cases $hasOpk:term
      all_goals
        try simp only [Bool.false_eq_true, ↓reduceIte]
        solve_unsup)
    (fun _ _ => $hPay)
    (fun _ _ => by
      cases $hasOpk:term
      all_goals
        unfold $dispH
        rw [dispatchKeyIndQ_eval]
        try rfl) ?_))

local macro "lift_init_arm" S:ident b:ident "(" fixLeg:term ")" "(" oldH:term ")" "(" leg:term ")"
    "(" hForg:term ")" dispH:ident hasOpk:ident u:ident i:ident bu:ident : tactic => `(tactic|
  lift_sess_arm $S $b ($fixLeg) ($oldH) (initQuery $S $hasOpk $u $i $bu)
    (($u, ($i, _root_.ReductionDsl.bundleV $bu))) ((($u:term).val, (($i:term).val, bundleV $bu)))
    (initPayToNatE _ $S .v0) ($leg) ($hForg) $dispH $hasOpk (by
      rcases $bu:term with ⟨_, _, _, _, _ | ⟨_, _⟩, _, _, _⟩
      all_goals rfl))

local macro "lift_acc_arm" S:ident b:ident "(" fixLeg:term ")" "(" oldH:term ")" "(" leg:term ")"
    "(" hForg:term ")" dispH:ident hasOpk:ident k:ident j:ident o:ident hdr:ident : tactic => `(tactic|
  lift_sess_arm $S $b ($fixLeg) ($oldH) (accQuery $S $hasOpk $k $j $o $hdr)
    (($k, ($j, ($o, _root_.ReductionDsl.hdrV $hdr))))
    ((($k:term).val, (($j:term).val, (($o:term).val, hdrV $hdr))))
    (accPayToNatE _ $S .v0) ($leg) ($hForg) $dispH $hasOpk (by
      rcases $hdr:term with ⟨_, _, _, _ | _, _, _⟩
      all_goals rfl))

private theorem sigStep_initiate (hasOpk : Bool) (u : Fin S.N_id)
    (i : Fin (if hasOpk then S.N_send_opk else S.N_send_no_opk))
    (bu : PreKeyBundleInput) :
    KeyIndStepSim S b (forgetSig1KeyActiveK S b) (Sig1KeyActiveSimInv S b)
      (sig1KeyKindHandleC S b) (sigKeyInd1KeyActiveAtomicProg S b).handle
      (initQuery S hasOpk u i bu) := by
  lift_init_arm S b (sessWrap_fixSigLeg S b) (sig1KeyActiveHandleC S b.q_total)
    (sigKindInitiateSessLeg S (keyIndKFuelsOfBudget S b) hasOpk) (fun _ _ => rfl)
    sig1KeyKindHandleC hasOpk u i bu
  sig_split_fg hasOpk c sh hB hRoom ht0 ht1 hInvSh
  cases hasOpk
  all_goals
    dsimp only [keyIndCodec, initQuery, liftSessOut, sessWrap_fixSigLeg]
    unfold sigKindInitiateSessLeg sig1KeyActiveHandleC sig1KeyActivePreDispatchC
    rw [letV_eval, letV_eval, ite_eval_false_k _ _ _ _ rfl, letV_eval, bindV_eval_k]
    rw [bindV_eval_k, ite_eval_false_k _ _ _ _ rfl]
    step_caseSumV
    unfold sig1KeyActiveInitiateCheckC
    rw [letV_eval, bindV_eval_k]
    simp only [map_eq_bind_pure_comp, Function.comp_apply, bind_assoc]
    refine bind_eq_and_support (extract1KeyActiveC_sim S _ _ _ _ _ _ rfl rfl rfl rfl rfl
        (gdhSimInv_online_len_val hInvSh) (hB 0) (Nat.min_le_right _ _)) fun fg => ?_
    cases fg with
    | some _ =>
      rw [ite_eval_true_k _ _ _ _ rfl, ite_eval_true_k _ _ _ _ rfl]
      simp only [Comp.eval, Expr.eval, v, Ext.wk, Env.get, pure_bind, Function.comp_apply]
      rw [caseSumV_eval_inl_k _ _ _ _ _ rfl]
      simp only [Comp.eval, Expr.eval, Env.get, rNone]
      refine ⟨rfl, fun y hy => ?_⟩
      rw [support_pure, Set.mem_singleton_iff] at hy
      exact hy ▸ GdhSimInv_bump_online ht0 ht1 hInvSh
    | none =>
      rw [ite_eval_false_k _ _ _ _ rfl, ite_eval_false_k _ _ _ _ rfl]
      rw [letV_eval, letV_eval, letV_eval, letV_eval, bindV_eval_k]
      rw [show (Comp.ret (.inr .unit) : C pqSigAndDdhIface _ _).eval _ = pure (Sum.inr ()) from rfl,
        pure_bind, caseSumV_eval_inr_k _ _ _ _ _ rfl, letV_eval, letV_eval,
        bindV_eval_k, liftGdhToSigDdh_eval, liftGdhToSigDdh_eval, Comp.rename_eval]
      dsimp only [Env.ofRename, renamePair, saInner, saTP, s1Pk, s1Fg, s1Upd, pa2Mk, smBase, litB,
        Expr.eval, v, Ext.wk, Env.get]
      unfold gdhHandle2
      rw [letV_eval, letV_eval, letV_eval]
      step_caseSumV
      rw [wrapSim2_eval_k, embedGdhSigDdh_bind]
      simp only [embedGdhSigDdh_pure, pure_bind, bind_assoc, Comp.eval, Expr.eval, v, Ext.wk,
        Env.get, Function.comp_apply]
      refine liftGdh_bind_sim_fg (fun r => (r.1, r.2.1))
        (R := fun r => GdhSimInv S b (bumpPred (keyIndSimPred S) c _) (simShadow r.2.1 r.2.2 sh))
        ?_ (fun _ => rfl) (fun _ h => h)
      exact initiateGdh2ShadowB_sim S b _ _ _ _ _ _ _ _ _ _ _ _ c _ sh
        rfl rfl rfl rfl rfl ht0 ht1 hB hRoom
        (by simpa only [Expr.eval, v, Ext.wk, Env.get] using hInvSh)

private theorem sigStep_accept (hasOpk : Bool) (k : Fin S.N_id) (j : Fin S.N_recv)
    (o : Fin (if hasOpk then S.N_opk else S.N_no_opk)) (hdr : HandshakeHdr) :
    KeyIndStepSim S b (forgetSig1KeyActiveK S b) (Sig1KeyActiveSimInv S b)
      (sig1KeyKindHandleC S b) (sigKeyInd1KeyActiveAtomicProg S b).handle
      (accQuery S hasOpk k j o hdr) := by
  lift_acc_arm S b (sessWrap_fixSigLeg S b) (sig1KeyActiveHandleC S b.q_total)
    (if hasOpk then sigKindAcceptOpkSessLeg S (keyIndKFuelsOfBudget S b)
      else sigKindAcceptNoOpkSessLeg S (keyIndKFuelsOfBudget S b)) (fun _ _ => rfl)
    sig1KeyKindHandleC hasOpk k j o hdr
  sig_split_fg hasOpk c sh hB hRoom ht0 ht1 hInvSh
  cases hasOpk
  · dsimp only [keyIndCodec, accQuery, sessWrap_fixSigLeg, liftSessOut]
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold sigKindAcceptNoOpkSessLeg sig1KeyActiveHandleC sig1KeyActivePreDispatchC
    rw [letV_eval, letV_eval, ite_eval_false_k _ _ _ _ rfl, letV_eval, letV_eval, letV_eval,
      bindV_eval_k, liftGdhToSigDdh_eval]
    rw [bindV_eval_k, ite_eval_false_k _ _ _ _ rfl]
    step_caseSumV
    rw [show (Comp.ret (.inr .unit) : C pqSigAndDdhIface _ _).eval _ = pure (Sum.inr ()) from rfl,
      pure_bind, caseSumV_eval_inr_k _ _ _ _ _ (v_zero_eval _ _), letV_eval, letV_eval, bindV_eval_k,
      liftGdhToSigDdh_eval, Comp.rename_eval]
    dsimp only [Env.ofRename, renamePair, saInner, saTP, s1Pk, s1Fg, s1Upd, pa2Mk, smBase, litB,
      Expr.eval, v, Ext.wk, Env.get]
    unfold gdhHandle2
    rw [letV_eval, letV_eval, letV_eval]
    step_caseSumV
    rw [wrapSim2_eval_k, embedGdhSigDdh_bind]
    simp only [embedGdhSigDdh_pure, pure_bind, bind_assoc, map_eq_bind_pure_comp, Comp.eval,
      Expr.eval, v, Ext.wk, Env.get, Function.comp_apply]
    refine liftGdh_bind_sim_fg (fun r => (r.1, r.2.1))
      (R := fun r => GdhSimInv S b (bumpPred (keyIndSimPred S) c _) (simShadow r.2.1 r.2.2 sh))
      ?_ (fun _ => rfl) (fun _ h => h)
    exact acceptNoOpkGdhShadowB_sim S b _ _ _ _ _ _ _ _ _ c _ sh
      rfl rfl rfl rfl ht0 ht1 hB hRoom (by simpa only [Expr.eval, v, Ext.wk, Env.get] using hInvSh)
  · dsimp only [keyIndCodec, accQuery, sessWrap_fixSigLeg, liftSessOut]
    simp only [↓reduceIte]
    unfold sigKindAcceptOpkSessLeg sig1KeyActiveHandleC sig1KeyActivePreDispatchC
    rw [letV_eval, letV_eval, ite_eval_false_k _ _ _ _ rfl, letV_eval, letV_eval, letV_eval,
      letV_eval, bindV_eval_k, liftGdhToSigDdh_eval]
    rw [bindV_eval_k, ite_eval_false_k _ _ _ _ rfl]
    step_caseSumV
    rw [show (Comp.ret (.inr .unit) : C pqSigAndDdhIface _ _).eval _ = pure (Sum.inr ()) from rfl,
      pure_bind, caseSumV_eval_inr_k _ _ _ _ _ (v_zero_eval _ _), letV_eval, letV_eval, bindV_eval_k,
      liftGdhToSigDdh_eval, Comp.rename_eval]
    dsimp only [Env.ofRename, renamePair, saInner, saTP, s1Pk, s1Fg, s1Upd, pa2Mk, smBase, litB,
      Expr.eval, v, Ext.wk, Env.get]
    unfold gdhHandle2
    rw [letV_eval, letV_eval, letV_eval]
    step_caseSumV
    rw [wrapSim2_eval_k, embedGdhSigDdh_bind]
    simp only [embedGdhSigDdh_pure, pure_bind, bind_assoc, map_eq_bind_pure_comp, Comp.eval,
      Expr.eval, v, Ext.wk, Env.get, Function.comp_apply]
    refine liftGdh_bind_sim_fg (fun r => (r.1, r.2.1))
      (R := fun r => GdhSimInv S b (bumpPred (keyIndSimPred S) c _) (simShadow r.2.1 r.2.2 sh))
      ?_ (fun _ => rfl) (fun _ h => h)
    exact acceptOpkGdh2ShadowB_sim S b _ _ _ _ _ _ _ _ _ _ _ c _ sh
      rfl rfl rfl rfl rfl ht0 ht1 hB hRoom (by simpa only [Expr.eval, v, Ext.wk, Env.get] using hInvSh)

public section

/-- `.initiateOPK` step simulation for active 1-key `sigKeyInd1KeyKindAtomicProg`. -/
theorem sigKeyInd1KeyKindAtomicProg_hStep_initiateOPK (S : Setup) (b : QueryBudget) :
    ∀ u i bu, KeyIndStepSim S b (forgetSig1KeyActiveK S b) (Sig1KeyActiveSimInv S b)
      (sig1KeyKindHandleC S b) (sigKeyInd1KeyActiveAtomicProg S b).handle
      (.initiateOPK u i bu) :=
  sigStep_initiate S b true

/-- `.initiateNoOPK` step simulation for active 1-key `sigKeyInd1KeyKindAtomicProg`. -/
theorem sigKeyInd1KeyKindAtomicProg_hStep_initiateNoOPK (S : Setup) (b : QueryBudget) :
    ∀ u i bu, KeyIndStepSim S b (forgetSig1KeyActiveK S b) (Sig1KeyActiveSimInv S b)
      (sig1KeyKindHandleC S b) (sigKeyInd1KeyActiveAtomicProg S b).handle
      (.initiateNoOPK u i bu) :=
  sigStep_initiate S b false

/-- `.acceptOPK` step simulation for active 1-key `sigKeyInd1KeyKindAtomicProg`. -/
theorem sigKeyInd1KeyKindAtomicProg_hStep_acceptOPK (S : Setup) (b : QueryBudget) :
    ∀ k j o hdr, KeyIndStepSim S b (forgetSig1KeyActiveK S b) (Sig1KeyActiveSimInv S b)
      (sig1KeyKindHandleC S b) (sigKeyInd1KeyActiveAtomicProg S b).handle
      (.acceptOPK k j o hdr) :=
  sigStep_accept S b true

/-- `.acceptNoOPK` step simulation for active 1-key `sigKeyInd1KeyKindAtomicProg`. -/
theorem sigKeyInd1KeyKindAtomicProg_hStep_acceptNoOPK (S : Setup) (b : QueryBudget) :
    ∀ k j l hdr, KeyIndStepSim S b (forgetSig1KeyActiveK S b) (Sig1KeyActiveSimInv S b)
      (sig1KeyKindHandleC S b) (sigKeyInd1KeyActiveAtomicProg S b).handle
      (.acceptNoOPK k j l hdr) :=
  sigStep_accept S b false

end

private theorem gdhStep_initiate (hasOpk : Bool) (u : Fin S.N_id)
    (i : Fin (if hasOpk then S.N_send_opk else S.N_send_no_opk))
    (bu : PreKeyBundleInput) :
    KeyIndStepSim S b (forgetGdh1KeyActiveK S b) (Gdh1KeyActiveSimInv S b)
      (gdh1KeyKindHandleC S b) (fgKeyInd1KeyGapDhActiveAtomicProg S b).handle
      (initQuery S hasOpk u i bu) := by
  lift_init_arm S b (fixGdhLeg_fg S b) (gdh1KeyActiveHandle S b.q_total)
    (gdhKindInitiateSessLeg S (keyIndKFuelsOfBudget S b) hasOpk)
    (fun ⟨⟨⟨_, _⟩, _⟩, _, _⟩ _ => rfl) gdh1KeyKindHandleC hasOpk u i bu
  intro c ⟨⟨⟨pa, sm⟩, sigB⟩, rp?, cnt⟩ fgSc sh hSc hB hRoom ht0 ht1 hInv
  have hInvSh := simShadow_of_hSc hSc hInv.sim_inv
  have hFixPa : embedVal paramsTy (fixGdhLeg_fg S b (((pa, sm), sigB), (rp?, cnt))).1.1.1 =
      fixParamsSent S b (embedVal paramsTy pa) := by
    rcases pa with ⟨_, _, _, _, _, _, _, _, _, _, _⟩
    rfl
  cases hasOpk
  all_goals
    dsimp only [keyIndCodec, initQuery, liftSessOut]
    unfold gdh1KeyActiveHandle gdhKindInitiateSessLeg
    step_caseSumV
    unfold initiateActiveGdhB
    rw [letV_eval, letV_eval, letV_eval, letV_eval, letV_eval, letV_eval, letV_eval, bindV_eval_k,
      liftGdhComp_eval]
    rw [letV_eval, letV_eval, letV_eval, letV_eval, letV_eval, bindV_eval_k, liftGdhComp_eval]
    simp only [Comp.eval, Expr.eval, v, Ext.wk, Env.get, fixGdhLeg_fg, smBase, pure_bind,
      map_eq_bind_pure_comp, Function.comp_apply, bind_assoc]
    refine liftGdh_bind_sim_fg (fun r => (r.1, (r.2.1.1, r.2.2)))
      (R := fun r => GdhSimInv S b (bumpPred (keyIndSimPred S) c _) (simShadow r.2.1.1 r.2.1.2 sh) ∧
        r.2.2 ≤ bumpPred (keyIndSimPred S) c _ 0)
      ?_ (fun _ => rfl) (fun _ h => ⟨h.1, h.2⟩)
    exact initiateGdhActiveShadowInnerB_sim S b _ _ _ _ _ _ _ _ _ _ _ _ _ _ c _ sh
      hFixPa rfl rfl rfl rfl hInv.sendOpkCnt_le rfl ht0 ht1 hB hRoom
      (by simpa only [Expr.eval, v, Ext.wk, Env.get] using hInvSh)

private theorem gdhStep_accept (hasOpk : Bool) (k : Fin S.N_id) (j : Fin S.N_recv)
    (o : Fin (if hasOpk then S.N_opk else S.N_no_opk)) (hdr : HandshakeHdr) :
    KeyIndStepSim S b (forgetGdh1KeyActiveK S b) (Gdh1KeyActiveSimInv S b)
      (gdh1KeyKindHandleC S b) (fgKeyInd1KeyGapDhActiveAtomicProg S b).handle
      (accQuery S hasOpk k j o hdr) := by
  lift_acc_arm S b (fixGdhLeg_fg S b) (gdh1KeyActiveHandle S b.q_total)
    (if hasOpk then gdhKindAcceptOpkSessLeg S (keyIndKFuelsOfBudget S b)
      else gdhKindAcceptNoOpkSessLeg S (keyIndKFuelsOfBudget S b))
    (fun ⟨⟨⟨_, _⟩, _⟩, _, _⟩ _ => rfl) gdh1KeyKindHandleC hasOpk k j o hdr
  intro c ⟨⟨⟨pa, sm⟩, sigB⟩, rp?, cnt⟩ fgSc sh hSc hB hRoom ht0 ht1 hInv
  have hInvSh := simShadow_of_hSc hSc hInv.sim_inv
  cases hasOpk
  · dsimp only [keyIndCodec, accQuery, liftSessOut]
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold gdh1KeyActiveHandle gdhKindAcceptNoOpkSessLeg
    step_caseSumV
    unfold callGdhActiveHandle
    rw [letV_eval, letV_eval, letV_eval, letV_eval, letV_eval, letV_eval, bindV_eval_k,
      liftGdhComp_eval]
    rw [letV_eval, letV_eval, letV_eval, bindV_eval_k, renameComp_eval, pullEnv_twoVarRen,
      liftGdhComp_eval]
    dsimp only [fixGdhLeg_fg, pa2Mk, paU, paV, paUp, paOpkMode, Expr.eval, v, Ext.wk, Env.get]
    unfold gdhHandle2
    rw [letV_eval, letV_eval, letV_eval]
    step_caseSumV
    rw [wrapSim2_eval_k, liftGdhToSign_bind]
    simp only [Comp.eval, Expr.eval, v, Ext.wk, Env.get, smBase, liftGdhToSign_pure, pure_bind,
      map_eq_bind_pure_comp, Function.comp_apply, bind_assoc]
    refine liftGdh_bind_sim_fg (fun r => (r.1, r.2.1))
      (R := fun r => GdhSimInv S b (bumpPred (keyIndSimPred S) c _) (simShadow r.2.1 r.2.2 sh)) ?_
      (fun _ => by
        rcases pa with ⟨_, _, _, _, _, _, _, _, _, _, _⟩
        rfl)
      (fun _ h => ⟨h, (bump0 ht0).symm ▸ Nat.le_succ_of_le hInv.sendOpkCnt_le⟩)
    exact acceptNoOpkGdhShadowB_sim S b _ _ _ _ _ _ _ _ _ c _ sh
      rfl rfl rfl rfl ht0 ht1 hB hRoom (by simpa only [Expr.eval, v, Ext.wk, Env.get] using hInvSh)
  · dsimp only [keyIndCodec, accQuery, liftSessOut]
    simp only [↓reduceIte]
    unfold gdh1KeyActiveHandle gdhKindAcceptOpkSessLeg
    step_caseSumV
    unfold callGdhActiveHandle
    rw [letV_eval, letV_eval, letV_eval, letV_eval, letV_eval, letV_eval, letV_eval, bindV_eval_k,
      liftGdhComp_eval]
    rw [letV_eval, letV_eval, letV_eval, bindV_eval_k, renameComp_eval, pullEnv_twoVarRen,
      liftGdhComp_eval]
    dsimp only [fixGdhLeg_fg, pa2Mk, paU, paV, paUp, paOpkMode, Expr.eval, v, Ext.wk, Env.get]
    unfold gdhHandle2
    rw [letV_eval, letV_eval, letV_eval]
    step_caseSumV
    rw [wrapSim2_eval_k, liftGdhToSign_bind]
    simp only [Comp.eval, Expr.eval, v, Ext.wk, Env.get, smBase,
      liftGdhToSign_pure, pure_bind, map_eq_bind_pure_comp, Function.comp_apply, bind_assoc]
    refine liftGdh_bind_sim_fg (fun r => (r.1, r.2.1))
      (R := fun r => GdhSimInv S b (bumpPred (keyIndSimPred S) c _) (simShadow r.2.1 r.2.2 sh)) ?_
      (fun _ => by
        rcases pa with ⟨_, _, _, _, _, _, _, _, _, _, _⟩
        rfl)
      (fun _ h => ⟨h, (bump0 ht0).symm ▸ Nat.le_succ_of_le hInv.sendOpkCnt_le⟩)
    exact acceptOpkGdh2ShadowB_sim S b _ _ _ _ _ _ _ _ _ _ _ c _ sh
      (by simp only [Expr.eval, v, Ext.wk, Env.get]) rfl rfl rfl rfl ht0 ht1 hB hRoom
      (by simpa only [Expr.eval, v, Ext.wk, Env.get] using hInvSh)

public section

/-- `.initiateOPK` step simulation for active 1-key `fgKeyInd1KeyGapDhKindAtomicProg`. -/
theorem fgKeyInd1KeyGapDhKindAtomicProg_hStep_initiateOPK (S : Setup) (b : QueryBudget) :
    ∀ u i bu, KeyIndStepSim S b (forgetGdh1KeyActiveK S b) (Gdh1KeyActiveSimInv S b)
      (gdh1KeyKindHandleC S b) (fgKeyInd1KeyGapDhActiveAtomicProg S b).handle
      (.initiateOPK u i bu) :=
  gdhStep_initiate S b true

/-- `.initiateNoOPK` step simulation for active 1-key `fgKeyInd1KeyGapDhKindAtomicProg`. -/
theorem fgKeyInd1KeyGapDhKindAtomicProg_hStep_initiateNoOPK (S : Setup) (b : QueryBudget) :
    ∀ u i bu, KeyIndStepSim S b (forgetGdh1KeyActiveK S b) (Gdh1KeyActiveSimInv S b)
      (gdh1KeyKindHandleC S b) (fgKeyInd1KeyGapDhActiveAtomicProg S b).handle
      (.initiateNoOPK u i bu) :=
  gdhStep_initiate S b false

/-- `.acceptOPK` step simulation for active 1-key `fgKeyInd1KeyGapDhKindAtomicProg`. -/
theorem fgKeyInd1KeyGapDhKindAtomicProg_hStep_acceptOPK (S : Setup) (b : QueryBudget) :
    ∀ k j o hdr, KeyIndStepSim S b (forgetGdh1KeyActiveK S b) (Gdh1KeyActiveSimInv S b)
      (gdh1KeyKindHandleC S b) (fgKeyInd1KeyGapDhActiveAtomicProg S b).handle
      (.acceptOPK k j o hdr) :=
  gdhStep_accept S b true

/-- `.acceptNoOPK` step simulation for active 1-key `fgKeyInd1KeyGapDhKindAtomicProg`. -/
theorem fgKeyInd1KeyGapDhKindAtomicProg_hStep_acceptNoOPK (S : Setup) (b : QueryBudget) :
    ∀ k j l hdr, KeyIndStepSim S b (forgetGdh1KeyActiveK S b) (Gdh1KeyActiveSimInv S b)
      (gdh1KeyKindHandleC S b) (fgKeyInd1KeyGapDhActiveAtomicProg S b).handle
      (.acceptNoOPK k j l hdr) :=
  gdhStep_accept S b false

end

end SessProgramWrappers

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKSimSess
