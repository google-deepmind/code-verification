/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`prepStartSpkClampedE`, `guardBodyRaw`, `guardOpHooks`, `SetupFits32` in exports)
public import Computational.Proofs.E2E.Dsl.HaltedStartSessionSim
-- proof-setup: allow-public-import (`onlineClampedBudget` in exported signatures)
public import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind
-- proof-setup: allow-public-import (`SetupFits32` in exported signatures)
public import Computational.Proofs.IntermediateSpecs.Pqxdh.HeadlineRAM
-- proof-setup: allow-public-import (`KEOK`, `KindReach` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr
-- proof-setup: allow-public-import (`OpAbsHooks` in exported `guardOpHooks` signature)
public import Computational.Proofs.WordRAM.Compile.Auto.Analyzer
-- proof-setup: allow-public-import (`AutoExprOKRel`, `RelTrue`, `PostTrue` in exported `guardBody_keok` signature)
public import Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.RelAbsDomain
-- proof-setup: allow-public-import (`costGateOpW`, `kindBaseAbs` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindV2Base
-- proof-setup: allow-public-import (`envHd` in exported signatures)
public import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.E2E.Dsl.E2EStateRepr
import Computational.Proofs.E2E.Dsl.M3Interfaces
import Computational.Proofs.E2E.Dsl.PqxdhSimTypes
import Computational.Proofs.E2E.Dsl.StartAndExtSmAux
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables
import Computational.Proofs.WordRAM.Compile.Auto.AbsDomain
import Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.UnifiedWalker
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.MacroWord.Nav
import Computational.Proofs.WordRAM.Compile.MacroWordAtomic
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecordScan
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKeyIndCodecSat
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Session.SessLiftSOK

/-!
# V2 Shared Guard Engine & `prepStartSpk_kindOK` (`HaltedKindV2PrepStart`)

Untrusted, proofs only (`std3` axioms only, `0` option raises). Houses the shared `AutoAbsIntV2`
`guardOpHooks` / `guardBody_keok` engine and proves `prepStartSpk_kindOK`, keeping both this
module and `HaltedKindV2Fs` cleanly under 60s compile time.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindV2PrepStart

open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.SignalPqxdh (Primitives QueryBudget Setup)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E.Costed (e2eOps e2eSig)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (AtomicPureOp B Env Expr FinT Ops PB Sig Ty Var atomicE2EOps
  atomicPureOps atomicSig bits sidT)
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (drvTy liftE2EExpr liftE2EExpr_cost
  liftE2EOp liftLet1E liftPureOp prepStartSpkClampedE sessHTy)
open Computational.Proofs.E2E.Dsl.M3Interfaces (e2eDrvStateTy e2eInstMetaTy e2eModelInstTy)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (Ext bndIkB bndOpkB bndPqB bndSpkB eAny eCaseOpt
  eCaseSum eFind eLet hdrEkA hdrPqId hdrSpkId optMapE v)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)
open Computational.Proofs.E2E.Dsl.StartAndExtSmAux (bhBaseOpkOkE drvBase drvConsumedOpks
  drvCorrPrins drvInstMeta drvInsts e2eSidEqE guardCheckPrinOpkE guardCorrOkE guardFindBundleE
  guardOpkAvailableE imOpkId imRespPrin imRespSpkIdx mbBundles mbOpks mbPrins mbSends miHdr miSid)
open Computational.Proofs.E2E.Dsl.TablesHonest (e2ePureOp)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftTy liftVar)
open Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables (bundleT hdrT)
open Computational.Proofs.WordRAM.Compile.Auto.AbsDomain (AbsEnv AbsVal BaseAbs BoolAbs NatAbs
  OptTag)
open Computational.Proofs.WordRAM.Compile.Auto.Analyzer (OpAbsHooks)
open Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.RelAbsDomain (AutoExprOKRel PostTrue
  RelTrue absValOfShp autoExprRel_and autoExprRel_anyB autoExprRel_caseOpt_check
  autoExprRel_caseSum_check autoExprRel_eqN autoExprRel_findB autoExprRel_fst
  autoExprRel_ite_simple autoExprRel_letE autoExprRel_none_check autoExprRel_op_hook
  autoExprRel_pair autoExprRel_snd autoExprRel_some_check autoExprRel_var
  sat_absValOfShp_of_natRange shpBaseAbs)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW opFitsK)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (KEOK.conseq)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKeyIndCodecSat (baseCap codecShp
  sat_sid)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (pureifyExpr)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KEOK KEOK.caseOpt
  KEOK.letE KindReach kindDrvShp kindUniformShp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindV2Base (KEOK.liftLet1 KEOK.zeroWork
  KEOK.zeroWork_eq costGateOpW exprOps_liftE2EExpr_pure exprOps_mono fits_of_lt64
  fits_opFitsK_of_le40 keok_of_costGate kindBaseAbs kindPureCostHooks kindPureCostHooks_sound
  kindPureOpIo kindPureOpWork sat_tightShp tightB tightShp)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsPureE2EOp exprUnInl)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)

section SharedGuard

variable {S : Setup} {ℓ w : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}

theorem keok_mono [BitCodec Pt] {cap : ℕ} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t}
    {Q : Env Γ → t.denote → Prop} {B B' : ℕ}
    (h : KEOK S ℓ w cap MP hWin qc Q_dom P e Q B) (hB : B ≤ B') :
    KEOK S ℓ w cap MP hWin qc Q_dom P e Q B' :=
  KEOK.conseq h (fun _ hp _ => hp) (fun _ _ _ _ hq => hq) hB

theorem keok_triv [BitCodec Pt] {cap : ℕ} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t}
    {Q : Env Γ → t.denote → Prop} {B B' : ℕ}
    (h : KEOK S ℓ w cap MP hWin qc Q_dom P e Q B) (hB : B ≤ B') :
    KEOK S ℓ w cap MP hWin qc Q_dom P e (fun _ _ => True) B' :=
  KEOK.conseq h (fun _ hp _ => hp) (fun _ _ _ _ _ => trivial) hB


@[expose] def guardBodyRaw (S : Setup) (ℓ : ℕ) (P : Primitives) (C : Crypto) (K : MlKem)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (b : QueryBudget) (qStart : ℕ)
    (eSid1 : Expr (e2eOps ℓ P C K decT encT)
      [.prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.sidT S)] .bool)
    (eFindSend : Expr (e2eOps ℓ P C K decT encT)
      [.prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.sidT S)]
      (.opt (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eMirrorSendEntryTy S ℓ)))
    (eFindBnd : Expr (e2eOps ℓ P C K decT encT)
      [Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eMirrorSendEntryTy S ℓ,
        .prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.sidT S)]
      (.opt (.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
        (CryptoVerification.E2E.Costed.FinT S.N_recv))))
    (eChkOpk : Expr (e2eOps ℓ P C K decT encT)
      [.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
        (CryptoVerification.E2E.Costed.FinT S.N_recv),
        Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eMirrorSendEntryTy S ℓ,
        .prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.sidT S)] .bool) :
    Expr (e2eOps ℓ P C K decT encT)
      [.prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.sidT S)]
      (.opt (.prod hdrT (.prod bundleT
        (.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
          (CryptoVerification.E2E.Costed.FinT S.N_recv))))) :=
  let nI := min qStart (min b.q_total S.N_send_tot)
  let ps : Var [.prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.sidT S)] _ := .zero
  .ite eSid1
    .none
    (eCaseOpt eFindSend
      .none
      (fun sbh =>
        .ite (eAny nI (drvInsts (.fst (v ps))) fun d =>
                e2ePureOp (.pbytesEq 32 32)
                  (.pair (hdrEkA (miHdr (v d))) (hdrEkA (.snd (.snd (v sbh))))))
          .none
          (eCaseOpt eFindBnd
            .none
            (fun uj =>
              .ite (.and (.and eChkOpk
                    (guardOpkAvailableE nI b.q_total (drvInstMeta (.fst (v ps)))
                      (drvConsumedOpks (.fst (v ps))) (v uj) (.fst (.snd (v sbh)))))
                    (guardCorrOkE b.q_total (drvCorrPrins (.fst (v ps))) (.fst (v uj))
                      (.fst (.snd (v sbh)))))
                (.some (.pair (.snd (.snd (v sbh))) (.pair (.fst (.snd (v sbh))) (v uj))))
                .none))))


private def psSid1E (S : Setup) (ℓ : ℕ) (P : Primitives) (C : Crypto) (K : MlKem)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (b : QueryBudget) (qStart : ℕ) :
    Expr (e2eOps ℓ P C K decT encT)
      [.prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.sidT S)] .bool :=
  let ps : Var [.prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.sidT S)] _ := .zero
  eAny (min qStart (min b.q_total S.N_send_tot)) (drvInsts (.fst (v ps))) fun d =>
    Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eSidEqE (miSid (v d)) (.snd (v ps))

private def psFindSendE (S : Setup) (ℓ : ℕ) (P : Primitives) (C : Crypto) (K : MlKem)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (b : QueryBudget) :
    Expr (e2eOps ℓ P C K decT encT)
      [.prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.sidT S)]
      (.opt (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eMirrorSendEntryTy S ℓ)) :=
  let ps : Var [.prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.sidT S)] _ := .zero
  eFind (min b.q_total S.N_send_tot) (mbSends (drvBase (.fst (v ps)))) fun sbh =>
    Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eSidEqE (.fst (v sbh)) (.snd (v ps))

private def psFindBndE (S : Setup) (ℓ : ℕ) (P : Primitives) (C : Crypto) (K : MlKem)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (b : QueryBudget) :
    Expr (e2eOps ℓ P C K decT encT)
      [Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eMirrorSendEntryTy S ℓ,
        .prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.sidT S)]
      (.opt (.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
        (CryptoVerification.E2E.Costed.FinT S.N_recv))) :=
  Computational.Proofs.E2E.Dsl.E2EStateRepr.guardFindBundleE (min b.q_total S.N_spk_tot)
    (mbBundles (drvBase (.fst (.var (.succ .zero)))))
    (.fst (.snd (.var .zero))) (.snd (.snd (.var .zero)))

private def psChkOpkE (S : Setup) (ℓ : ℕ) (P : Primitives) (C : Crypto) (K : MlKem)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (b : QueryBudget) :
    Expr (e2eOps ℓ P C K decT encT)
      [.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
        (CryptoVerification.E2E.Costed.FinT S.N_recv),
        Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eMirrorSendEntryTy S ℓ,
        .prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.sidT S)] .bool :=
  Computational.Proofs.E2E.Dsl.E2EStateRepr.guardCheckPrinOpkE b.q_total
    (min b.q_total S.N_opk_tot) (drvBase (.fst (.var (.succ (.succ .zero)))))
    (.var .zero) (.fst (.snd (.var (.succ .zero))))

private def psGuardInnerRaw (S : Setup) (ℓ : ℕ) (P : Primitives) (C : Crypto) (K : MlKem)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (b : QueryBudget) (qStart : ℕ) :=
  guardBodyRaw S ℓ P C K decT encT b qStart
    (psSid1E S ℓ P C K decT encT b qStart) (psFindSendE S ℓ P C K decT encT b)
    (psFindBndE S ℓ P C K decT encT b) (psChkOpkE S ℓ P C K decT encT b)

private def psGuardInner (S : Setup) (ℓ : ℕ) (Pt : Type) (MP : ModelPrimArgs ℓ Pt)
    (b : QueryBudget) (qStart : ℕ) :=
  liftE2EExpr (Pt := Pt) (psGuardInnerRaw (S := S) (ℓ := ℓ) MP.P MP.sp.C MP.sp.K MP.sp.decT
    MP.sp.encT b qStart)

private theorem psGuardInner_pure (b : QueryBudget) (qStart : ℕ) :
    ExprOps IsPureE2EOp (psGuardInner S ℓ Pt MP b qStart) := by
  refine exprOps_mono (fun o ho => ?_) _ (exprOps_liftE2EExpr_pure (fun _ => True) _ ?_)
  · rcases o with (o | _) | _
    · exact trivial
    · exact ho.elim
    · exact ho.elim
  · simp [psGuardInnerRaw, guardBodyRaw, psSid1E, psFindSendE, psFindBndE, psChkOpkE,
      Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eSidEqE,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.sidEqE,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.nat4EqE,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.nat3EqE,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.nat2EqE,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.sidKeyE,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.finValE,
      Computational.Proofs.E2E.Dsl.E2EStateRepr.guardFindBundleE,
      Computational.Proofs.E2E.Dsl.E2EStateRepr.guardCheckPrinOpkE,
      Computational.Proofs.E2E.Dsl.E2EStateRepr.bhBaseOpkOkE,
      Computational.Proofs.E2E.Dsl.E2EStateRepr.mbPrins,
      Computational.Proofs.E2E.Dsl.E2EStateRepr.mbOpks,
      guardOpkAvailableE, guardCorrOkE, drvInsts, drvInstMeta, drvConsumedOpks, drvBase,
      drvCorrPrins, mbSends, mbBundles, miSid, miHdr, imRespPrin, imRespSpkIdx, imOpkId, bndSpkB,
      bndPqB, bndIkB, bndOpkB, hdrEkA, hdrSpkId, hdrPqId, optMapE, eLet, eCaseOpt, eCaseSum, eFind,
      eAny, v, e2ePureOp, ExprOps]


theorem bits_le32 {m : ℕ} (hm : m ≤ 2 ^ 32) : bits m ≤ 33 := by
  have := _root_.ReductionDsl.bits_mono hm
  have h32 : bits (2 ^ 32) = 33 := by decide
  omega

theorem fits_opFitsK_finEq {w n : ℕ} (hWin : RAMWordWindow w) (hb : bits n ≤ 33) :
    Fits w (opFitsK * w * (((2 * (bits n / 256)).add 3).succ + 1)) :=
  fits_opFitsK_of_le40 hWin (by change (2 * (bits n / 256) + 3) + 1 ≤ 2 ^ 40; omega)

theorem findB_cost0 {S : Sig} {O : Ops S} {w : ℕ}
    {enc : ∀ b : S.Base, S.den b → List Bool} {B : BaseAbs S enc}
    {opW : (o : O.Op) → (O.dom o).denote → ℕ}
    {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ}
    {K : ℕ} {l : Expr O Γ (.list t)} {p : Expr O (t :: Γ) .bool}
    {ul : AbsVal B (.list t)} {Pl : Env Γ → List t.denote → Prop}
    (hK : Fits w K)
    (hl : AutoExprOKRel w enc B opW ε RelTrue l ul Pl 0)
    (hp : AutoExprOKRel w enc B opW (.cons ul.2 ε) RelTrue p .top PostTrue 0) :
    AutoExprOKRel w enc B opW ε RelTrue (.findB K l p) (.any, ul.2) PostTrue 0 :=
  autoExprRel_findB hK hl hp (by simp)

theorem anyB_cost0 {S : Sig} {O : Ops S} {w : ℕ}
    {enc : ∀ b : S.Base, S.den b → List Bool} {B : BaseAbs S enc}
    {opW : (o : O.Op) → (O.dom o).denote → ℕ}
    {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ}
    {K : ℕ} {l : Expr O Γ (.list t)} {p : Expr O (t :: Γ) .bool}
    {ul : AbsVal B (.list t)} {Pl : Env Γ → List t.denote → Prop}
    (hK : Fits w K)
    (hl : AutoExprOKRel w enc B opW ε RelTrue l ul Pl 0)
    (hp : AutoExprOKRel w enc B opW (.cons ul.2 ε) RelTrue p .top PostTrue 0) :
    AutoExprOKRel w enc B opW ε RelTrue (.anyB K l p) .top PostTrue 0 :=
  autoExprRel_anyB hK hl hp (by simp)

theorem letE_cost0 {S : Sig} {O : Ops S} {w : ℕ}
    {enc : ∀ b : S.Base, S.den b → List Bool} {B : BaseAbs S enc}
    {opW : (o : O.Op) → (O.dom o).denote → ℕ}
    {Γ : List (Ty S)} {t u : Ty S} {ε : AbsEnv B Γ}
    {x : Expr O Γ t} {body : Expr O (t :: Γ) u}
    {ux : AbsVal B t} {ub : AbsVal B u}
    {Px : Env Γ → t.denote → Prop}
    (hx : AutoExprOKRel w enc B opW ε RelTrue x ux Px 0)
    (hb : AutoExprOKRel w enc B opW (.cons ux ε) RelTrue body ub PostTrue 0) :
    AutoExprOKRel w enc B opW ε RelTrue (.letE x body) ub PostTrue 0 :=
  autoExprRel_letE hx (fun _ _ _ _ _ _ => trivial) hb (by simp)

theorem fits_of_hFio_le {w nIO X : ℕ} (hWin : RAMWordWindow w)
    (hFio : Fits w (w * (nIO + 2 ^ 20))) (hX : X ≤ 64 * (nIO + 2 ^ 20)) : Fits w X :=
  fits_mono hFio (hX.trans (Nat.mul_le_mul_right _ hWin.1))

theorem fits_opFitsK_of_hFio {w nIO X : ℕ} (hFio : Fits w (w * (nIO + 2 ^ 20)))
    (hX : 16 * (X + 1) ≤ nIO + 2 ^ 20) : Fits w (opFitsK * w * (X + 1)) := by
  refine fits_mono hFio ?_
  dsimp only [opFitsK]
  rw [Nat.mul_comm 16 w, Nat.mul_assoc]
  exact Nat.mul_le_mul_left w hX

@[expose] def guardOpVal (ℓ : ℕ) (Pt : Type) [BitCodec Pt] :
    (o : AtomicPureOp) → AbsVal (kindBaseAbs ℓ Pt) ((atomicPureOps ℓ Pt).dom o) →
      AbsVal (kindBaseAbs ℓ Pt) ((atomicPureOps ℓ Pt).cod o)
  | .finEq _, _ | .pu32Eq, _ | .pbytesEq _ _, _ | .bytesEq _ _, _ => BoolAbs.top
  | .finVal n, _ => { cap := n - 1 }
  | .pu32ToNat, _ => { cap := 2 ^ 32 - 1 }
  | .pu32OfNat, _ => (1, 32)
  | o, _ => AbsVal.bot (kindBaseAbs ℓ Pt) ((atomicPureOps ℓ Pt).cod o)

@[expose] def guardOpIo (ℓ : ℕ) (Pt : Type) [BitCodec Pt] :
    (o : AtomicPureOp) → AbsVal (kindBaseAbs ℓ Pt) ((atomicPureOps ℓ Pt).dom o) → ℕ
  | .finEq _, _ | .pu32Eq, _ => 4
  | .finVal _, _ | .pu32ToNat, _ | .pu32OfNat, _ => 2
  | .pbytesEq m₁ m₂, a => kindPureOpIo ℓ Pt (.pbytesEq m₁ m₂) a
  | .bytesEq m₁ m₂, a => kindPureOpIo ℓ Pt (.bytesEq m₁ m₂) a
  | _, _ => 0

@[expose] def guardOpCond (ℓ : ℕ) (Pt : Type) [BitCodec Pt] :
    (o : AtomicPureOp) → AbsVal (kindBaseAbs ℓ Pt) ((atomicPureOps ℓ Pt).dom o) → Prop
  | .finEq n, _ | .finVal n, _ => n ≤ 2 ^ 32
  | .pu32Eq, _ | .pu32ToNat, _ => True
  | .pu32OfNat, a => a.cap ≤ 2 ^ 32
  | .pbytesEq m₁ m₂, a => 35 + 13 * (min a.1.2 a.2.2 / 64) ≤ 27200 * (m₁.val + m₂.val)
  | .bytesEq m₁ m₂, a => 35 + 13 * (min a.1.2 a.2.2 / 64) ≤ 27200 * (m₁.val + m₂.val)
  | _, _ => False

@[expose] def guardOpHooks (ℓ : ℕ) (Pt : Type) [BitCodec Pt] :
    OpAbsHooks (atomicPureOps ℓ Pt) (kindBaseAbs ℓ Pt) where
  opVal := guardOpVal ℓ Pt
  opIo := guardOpIo ℓ Pt
  opWork _ _ := 0
  opCond := guardOpCond ℓ Pt

theorem guardOpHooks_sound (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (hWin : RAMWordWindow w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) :
    (guardOpHooks ℓ Pt).Sound w (costGateOpW ℓ w 27200 Pt) := by
  intro o a x hfx hsat hc
  cases o with
  | finEq n =>
    have hb : bits n ≤ 33 := bits_le32 hc
    have hkc : (kindPureCostHooks ℓ 27200 Pt).opCond (.finEq n) a := by
      dsimp only [kindPureCostHooks, kindPureOpWork, kindPureOpIo, atomicPureOps, AtomicPureOp.cost]
      omega
    have ⟨_, hio, hw⟩ := kindPureCostHooks_sound ℓ w 27200 Pt hWin hPt (.finEq n) a x hfx hsat hkc
    refine ⟨trivial, hio.trans (by dsimp only [kindPureCostHooks, kindPureOpIo, guardOpHooks, guardOpIo]; omega), hw⟩
  | finVal n =>
    have hb : bits n ≤ 33 := bits_le32 hc
    have hkc : (kindPureCostHooks ℓ 27200 Pt).opCond (.finVal n) a := by
      dsimp only [kindPureCostHooks, kindPureOpWork, kindPureOpIo, atomicPureOps, AtomicPureOp.cost]
      omega
    have ⟨_, hio, hw⟩ := kindPureCostHooks_sound ℓ w 27200 Pt hWin hPt (.finVal n) a x hfx hsat hkc
    refine ⟨Nat.le_pred_of_lt x.isLt,
      hio.trans (by dsimp only [kindPureCostHooks, kindPureOpIo, guardOpHooks, guardOpIo]; omega), hw⟩
  | pu32Eq =>
    have hkc : (kindPureCostHooks ℓ 27200 Pt).opCond .pu32Eq a := by
      dsimp only [kindPureCostHooks, kindPureOpWork, kindPureOpIo, atomicPureOps, AtomicPureOp.cost]
      omega
    have ⟨_, hio, hw⟩ := kindPureCostHooks_sound ℓ w 27200 Pt hWin hPt .pu32Eq a x hfx hsat hkc
    exact ⟨trivial, hio, hw⟩
  | pu32ToNat =>
    have hkc : (kindPureCostHooks ℓ 27200 Pt).opCond .pu32ToNat a := by
      dsimp only [kindPureCostHooks, kindPureOpWork, kindPureOpIo, atomicPureOps, AtomicPureOp.cost]
      omega
    have ⟨_, hio, hw⟩ := kindPureCostHooks_sound ℓ w 27200 Pt hWin hPt .pu32ToNat a x hfx hsat hkc
    exact ⟨Nat.le_pred_of_lt x.toNat_lt, hio, hw⟩
  | pu32OfNat =>
    have hb : bits a.cap ≤ 33 := bits_le32 hc
    have hkc : (kindPureCostHooks ℓ 27200 Pt).opCond .pu32OfNat a := by
      dsimp only [kindPureCostHooks, kindPureOpWork, kindPureOpIo, atomicPureOps, AtomicPureOp.cost]
      omega
    have ⟨_, hio, hw⟩ := kindPureCostHooks_sound ℓ w 27200 Pt hWin hPt .pu32OfNat a x hfx hsat hkc
    refine ⟨⟨le_rfl, by change (BitCodec.encode (BitVec.ofNat 32 x)).length ≤ 32; rw [encode_bv_length]⟩,
      hio.trans (by dsimp only [kindPureCostHooks, kindPureOpIo, guardOpHooks, guardOpIo]; omega), hw⟩
  | pbytesEq _ _ | bytesEq _ _ =>
    have ⟨_, hio, hw⟩ := kindPureCostHooks_sound ℓ w 27200 Pt hWin hPt _ a x hfx hsat hc
    exact ⟨trivial, hio, hw⟩
  | _ => exact hc.elim

private def guardOpkAvailE (S : Setup) (ℓ : ℕ) (P : Primitives) (C : Crypto) (K : MlKem)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (b : QueryBudget) (qStart : ℕ) :
    Expr (e2eOps ℓ P C K decT encT)
      [.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
        (CryptoVerification.E2E.Costed.FinT S.N_recv),
        Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eMirrorSendEntryTy S ℓ,
        .prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.sidT S)] .bool :=
  guardOpkAvailableE (min qStart (min b.q_total S.N_send_tot)) b.q_total
    (drvInstMeta (.fst (.var (.succ (.succ .zero)))))
    (drvConsumedOpks (.fst (.var (.succ (.succ .zero)))))
    (.var .zero) (.fst (.snd (.var (.succ .zero))))

private def guardCorrOkSubE (S : Setup) (ℓ : ℕ) (P : Primitives) (C : Crypto) (K : MlKem)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (b : QueryBudget) :
    Expr (e2eOps ℓ P C K decT encT)
      [.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
        (CryptoVerification.E2E.Costed.FinT S.N_recv),
        Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eMirrorSendEntryTy S ℓ,
        .prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.sidT S)] .bool :=
  guardCorrOkE b.q_total (drvCorrPrins (.fst (.var (.succ (.succ .zero)))))
    (.fst (.var .zero)) (.fst (.snd (.var (.succ .zero))))

private theorem guardOpkAvail_pure (b : QueryBudget) (qStart : ℕ) :
    ExprOps IsPureE2EOp (liftE2EExpr (Pt := Pt)
      (guardOpkAvailE S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT b qStart)) := by
  refine exprOps_mono (fun o ho => by rcases o with (o | _) | _ <;> [exact trivial; exact ho.elim; exact ho.elim])
    _ (exprOps_liftE2EExpr_pure (fun _ => True) _ ?_)
  simp [guardOpkAvailE, guardOpkAvailableE, drvInstMeta, drvConsumedOpks, imRespPrin, imRespSpkIdx,
    imOpkId, bndOpkB, eLet, eAny, eCaseOpt, v, e2ePureOp, ExprOps]

private theorem guardCorrOkSub_pure (b : QueryBudget) :
    ExprOps IsPureE2EOp (liftE2EExpr (Pt := Pt)
      (guardCorrOkSubE S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT b)) := by
  refine exprOps_mono (fun o ho => by rcases o with (o | _) | _ <;> [exact trivial; exact ho.elim; exact ho.elim])
    _ (exprOps_liftE2EExpr_pure (fun _ => True) _ ?_)
  simp [guardCorrOkSubE, guardCorrOkE, drvCorrPrins, bndOpkB, eLet, eAny, eCaseOpt, v, e2ePureOp,
    ExprOps]

private theorem guardOpkAvail_auto [BitCodec Pt] (hWin : RAMWordWindow w)
    {b : QueryBudget} {qStart nIO nInst k : ℕ}
    (hS : SetupFits32 S) (hqF : Fits w b.q_total)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) :
    let psU := absValOfShp (enc := aEnc ℓ Pt)
      (.prod (drvTy S ℓ Pt) (sidT (ℓ := ℓ) (Pt := Pt) S))
      (tightShp _ (kindDrvShp S ℓ nIO nInst k (Pt := Pt)),
        codecShp 0 (sidT (ℓ := ℓ) (Pt := Pt) S))
    AutoExprOKRel w (aEnc ℓ Pt) (kindBaseAbs ℓ Pt) (costGateOpW ℓ w 27200 Pt)
      (.cons psU.1.1.2.1.2.1 (.cons psU.1.1.2.2.2.2 (.cons psU .nil))) RelTrue
      (pureifyExpr (liftE2EExpr (Pt := Pt)
        (guardOpkAvailE S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT b qStart))
        (guardOpkAvail_pure b qStart))
      BoolAbs.top PostTrue 0 := by
  have := hS.1; have := hS.2.1; have := hS.2.2.1
  have hqI : Fits w (min qStart (min b.q_total S.N_send_tot)) :=
    fits_mono (fits_mono hqF (min_le_left _ _)) (min_le_right _ _)
  dsimp only [guardOpkAvailE, guardOpkAvailableE, drvInstMeta, drvConsumedOpks, imRespPrin,
    imRespSpkIdx, imOpkId, bndOpkB, eLet, eAny, eCaseOpt, e2ePureOp, v, Ext.wk, Ext.refl, Ext.step,
    liftE2EExpr, liftE2EOp, liftPureOp, liftVar, pureifyExpr, exprUnInl, drvTy, e2eDrvStateTy,
    e2eInstMetaTy, Computational.Proofs.E2E.Dsl.M3Interfaces.e2eMirrorBaseTy,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eMirrorSendEntryTy, bundleT, hdrT, sidT,
    CryptoVerification.E2E.Costed.sidT,
    Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.sidT,
    CryptoVerification.E2E.Costed.FinT, CryptoVerification.E2E.Costed.PB,
    CryptoVerification.E2E.Costed.PU32, liftCtx, liftTy, absValOfShp, tightShp, tightB,
    kindDrvShp, kindUniformShp, codecShp, baseCap]
  auto_expr_v2 (guardOpHooks ℓ Pt) (guardOpHooks_sound ℓ w Pt hWin hPt)
    join:= (dsimp only [Computational.Proofs.WordRAM.Compile.Auto.AbsDomain.AbsVal.join,
      BoolAbs.join, NatAbs.join, OptTag.join, kindBaseAbs, shpBaseAbs])
    lemmas:=[@anyB_cost0, @letE_cost0]
    leaf:= (
      (try dsimp only [guardOpHooks, guardOpVal, guardOpIo, guardOpCond, kindPureOpWork,
          kindPureOpIo, liftPureOp, _root_.ReductionDsl.AtomicPureOp.cost, PNat.val_ofNat])
      first
        | (apply fits_opFitsK_of_le40 hWin; omega)
        | (apply fits_of_lt64 hWin; omega))

private theorem guardCorrOk_auto [BitCodec Pt] (hWin : RAMWordWindow w)
    {b : QueryBudget} {nIO nInst k : ℕ}
    (hS : SetupFits32 S) (hqF : Fits w b.q_total)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) :
    let psU := absValOfShp (enc := aEnc ℓ Pt)
      (.prod (drvTy S ℓ Pt) (sidT (ℓ := ℓ) (Pt := Pt) S))
      (tightShp _ (kindDrvShp S ℓ nIO nInst k (Pt := Pt)),
        codecShp 0 (sidT (ℓ := ℓ) (Pt := Pt) S))
    AutoExprOKRel w (aEnc ℓ Pt) (kindBaseAbs ℓ Pt) (costGateOpW ℓ w 27200 Pt)
      (.cons psU.1.1.2.1.2.1 (.cons psU.1.1.2.2.2.2 (.cons psU .nil))) RelTrue
      (pureifyExpr (liftE2EExpr (Pt := Pt)
        (guardCorrOkSubE S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT b))
        (guardCorrOkSub_pure b))
      BoolAbs.top PostTrue 0 := by
  have := hS.1
  dsimp only [guardCorrOkSubE, guardCorrOkE, drvCorrPrins, bndOpkB, eLet, eAny, eCaseOpt,
    e2ePureOp, v, Ext.wk, Ext.refl, Ext.step, liftE2EExpr, liftE2EOp, liftPureOp, liftVar,
    pureifyExpr, exprUnInl, drvTy, e2eDrvStateTy,
    Computational.Proofs.E2E.Dsl.M3Interfaces.e2eMirrorBaseTy,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eMirrorSendEntryTy, bundleT, hdrT, sidT,
    CryptoVerification.E2E.Costed.sidT,
    Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.sidT,
    CryptoVerification.E2E.Costed.FinT, CryptoVerification.E2E.Costed.PB,
    CryptoVerification.E2E.Costed.PU32, liftCtx, liftTy, absValOfShp, tightShp, tightB,
    kindDrvShp, kindUniformShp, codecShp, baseCap]
  auto_expr_v2 (guardOpHooks ℓ Pt) (guardOpHooks_sound ℓ w Pt hWin hPt)
    lemmas:=[@anyB_cost0, @letE_cost0]
    leaf:= (
      (try dsimp only [guardOpHooks, guardOpVal, guardOpIo, guardOpCond, liftPureOp])
      apply fits_opFitsK_of_le40 hWin; omega)

@[expose] def fsGuardRen {S : Setup} {ℓ : ℕ} {Pt : Type} {Γ : List (Ty (e2eSig ℓ))} :
    ∀ ⦃u⦄, Var (liftCtx (Pt := Pt) [.prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.sidT S)]) u →
      Var (liftTy (Pt := Pt) (.prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.sidT S)) ::
        liftCtx (Pt := Pt) Γ) u
  | _, .zero => .zero

theorem guardBody_keok [BitCodec Pt] {cap : ℕ} (hWin : RAMWordWindow w)
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {b : QueryBudget} {qStart nIO nInst k : ℕ}
    (hS : SetupFits32 S) (hqF : Fits w b.q_total) (_hFio : Fits w (w * (nIO + 2 ^ 20)))
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (eSid1 : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      [.prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.sidT S)] .bool)
    (eFindSend : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      [.prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.sidT S)]
      (.opt (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eMirrorSendEntryTy S ℓ)))
    (eFindBnd : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      [Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eMirrorSendEntryTy S ℓ,
        .prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.sidT S)]
      (.opt (.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
        (CryptoVerification.E2E.Costed.FinT S.N_recv))))
    (eChkOpk : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      [.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
        (CryptoVerification.E2E.Costed.FinT S.N_recv),
        Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eMirrorSendEntryTy S ℓ,
        .prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.sidT S)] .bool)
    (hPure : ExprOps IsPureE2EOp (liftE2EExpr (Pt := Pt)
      (guardBodyRaw S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT b qStart eSid1 eFindSend eFindBnd
        eChkOpk)))
    (hSid1Pure : ExprOps IsPureE2EOp (liftE2EExpr (Pt := Pt) eSid1))
    (hFindSendPure : ExprOps IsPureE2EOp (liftE2EExpr (Pt := Pt) eFindSend))
    (hFindPure : ExprOps IsPureE2EOp (liftE2EExpr (Pt := Pt) eFindBnd))
    (hChkPure : ExprOps IsPureE2EOp (liftE2EExpr (Pt := Pt) eChkOpk))
    (hSid1 :
      let psU := absValOfShp (enc := aEnc ℓ Pt)
        (.prod (drvTy S ℓ Pt) (sidT (ℓ := ℓ) (Pt := Pt) S))
        (tightShp _ (kindDrvShp S ℓ nIO nInst k (Pt := Pt)),
          codecShp 0 (sidT (ℓ := ℓ) (Pt := Pt) S))
      AutoExprOKRel w (aEnc ℓ Pt) (kindBaseAbs ℓ Pt) (costGateOpW ℓ w 27200 Pt)
        (.cons psU .nil) RelTrue
        (pureifyExpr (liftE2EExpr (Pt := Pt) eSid1) hSid1Pure)
        BoolAbs.top PostTrue 0)
    (hFindSend :
      let psU := absValOfShp (enc := aEnc ℓ Pt)
        (.prod (drvTy S ℓ Pt) (sidT (ℓ := ℓ) (Pt := Pt) S))
        (tightShp _ (kindDrvShp S ℓ nIO nInst k (Pt := Pt)),
          codecShp 0 (sidT (ℓ := ℓ) (Pt := Pt) S))
      AutoExprOKRel w (aEnc ℓ Pt) (kindBaseAbs ℓ Pt) (costGateOpW ℓ w 27200 Pt)
        (.cons psU .nil) RelTrue
        (pureifyExpr (liftE2EExpr (Pt := Pt) eFindSend) hFindSendPure)
        (.any, psU.1.1.2.2.2.2) PostTrue 0)
    (hFindBnd :
      let psU := absValOfShp (enc := aEnc ℓ Pt)
        (.prod (drvTy S ℓ Pt) (sidT (ℓ := ℓ) (Pt := Pt) S))
        (tightShp _ (kindDrvShp S ℓ nIO nInst k (Pt := Pt)),
          codecShp 0 (sidT (ℓ := ℓ) (Pt := Pt) S))
      AutoExprOKRel w (aEnc ℓ Pt) (kindBaseAbs ℓ Pt) (costGateOpW ℓ w 27200 Pt)
        (.cons psU.1.1.2.2.2.2 (.cons psU .nil)) RelTrue
        (pureifyExpr (liftE2EExpr (Pt := Pt) eFindBnd) hFindPure)
        (.any, psU.1.1.2.1.2.1) PostTrue 0)
    (hChkOpk :
      let psU := absValOfShp (enc := aEnc ℓ Pt)
        (.prod (drvTy S ℓ Pt) (sidT (ℓ := ℓ) (Pt := Pt) S))
        (tightShp _ (kindDrvShp S ℓ nIO nInst k (Pt := Pt)),
          codecShp 0 (sidT (ℓ := ℓ) (Pt := Pt) S))
      AutoExprOKRel w (aEnc ℓ Pt) (kindBaseAbs ℓ Pt) (costGateOpW ℓ w 27200 Pt)
        (.cons psU.1.1.2.1.2.1 (.cons psU.1.1.2.2.2.2 (.cons psU .nil))) RelTrue
        (pureifyExpr (liftE2EExpr (Pt := Pt) eChkOpk) hChkPure)
        BoolAbs.top PostTrue 0) :
    KEOK S ℓ w cap MP hWin qc Q_dom
      (Γ := liftCtx (Pt := Pt) [.prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.sidT S)])
      (fun ρ₁ => Sat (aEnc ℓ Pt) (drvTy S ℓ Pt)
        (tightShp _ (kindDrvShp S ℓ nIO nInst k)) (envHd ρ₁).1)
      (liftE2EExpr (Pt := Pt)
        (guardBodyRaw S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT b qStart eSid1 eFindSend
          eFindBnd eChkOpk))
      (fun ρ₁ y => y = (liftE2EExpr (Pt := Pt)
        (guardBodyRaw S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT b qStart eSid1 eFindSend
          eFindBnd eChkOpk)).eval ρ₁)
      (27200 * (liftE2EExpr (Pt := Pt)
        (guardBodyRaw S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT b qStart eSid1 eFindSend
          eFindBnd eChkOpk)).cost) := by
  have hqSend : Fits w (min b.q_total S.N_send_tot) := fits_mono hqF (min_le_left _ _)
  have hqI : Fits w (min qStart (min b.q_total S.N_send_tot)) :=
    fits_mono hqSend (min_le_right _ _)
  let inShp := (tightShp _ (kindDrvShp S ℓ nIO nInst k (Pt := Pt)),
    codecShp 0 (sidT (ℓ := ℓ) (Pt := Pt) S))
  let psU := absValOfShp (enc := aEnc ℓ Pt)
    (.prod (drvTy S ℓ Pt) (sidT (ℓ := ℓ) (Pt := Pt) S)) inShp
  let sbhU := psU.1.1.2.2.2.2
  let ujU := psU.1.1.2.1.2.1
  let outU : AbsVal (kindBaseAbs ℓ Pt) (liftTy (Pt := Pt) (.opt (.prod hdrT (.prod bundleT
      (.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
        (CryptoVerification.E2E.Costed.FinT S.N_recv)))))) :=
    (.any, (sbhU.2.2, (sbhU.2.1, ujU)))
  have hAuto : AutoExprOKRel w (aEnc ℓ Pt) (kindBaseAbs ℓ Pt) (costGateOpW ℓ w 27200 Pt)
      (.cons psU .nil) RelTrue
      (pureifyExpr (liftE2EExpr (Pt := Pt)
        (guardBodyRaw S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT b qStart eSid1 eFindSend
          eFindBnd eChkOpk))
        hPure) outU PostTrue 0 := by
    dsimp only [guardBodyRaw, eCaseOpt, eAny, eFind, liftE2EExpr, pureifyExpr, exprUnInl]
    refine autoExprRel_ite_simple (bc := BoolAbs.top) (Pc := fun _ _ => True) (wc := 0) (wa := 0)
      (wb := 0) hSid1 (autoExprRel_none_check (wOut := 0) trivial) ?_ le_rfl le_rfl
    refine autoExprRel_caseOpt_check (tg := .any) (ae := sbhU) (Pe := fun _ _ => True)
      (Rn := RelTrue) (Rs := RelTrue) (we := 0) (wn := 0) (ws := 0) hFindSend
      (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ => trivial)
      (autoExprRel_none_check (wOut := 0) trivial) ?_ le_rfl le_rfl
    refine autoExprRel_ite_simple (bc := BoolAbs.top) (Pc := fun _ _ => True) (wc := 0) (wa := 0)
      (wb := 0) ?_ (autoExprRel_none_check (wOut := 0) trivial) ?_ le_rfl le_rfl
    · dsimp only [drvInsts, miHdr, hdrEkA, e2ePureOp, v, Ext.wk, Ext.refl, Ext.step,
        liftE2EExpr, liftE2EOp, liftPureOp, liftVar, pureifyExpr, exprUnInl, sbhU, psU, inShp,
        drvTy, e2eDrvStateTy, e2eModelInstTy,
        Computational.Proofs.E2E.Dsl.M3Interfaces.e2eMirrorBaseTy,
        Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eMirrorSendEntryTy, bundleT, hdrT, sidT,
        CryptoVerification.E2E.Costed.sidT,
        Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.sidT,
        CryptoVerification.E2E.Costed.FinT, CryptoVerification.E2E.Costed.PB,
        CryptoVerification.E2E.Costed.PU32, liftCtx, liftTy, absValOfShp, tightShp, tightB,
        kindDrvShp, kindUniformShp, codecShp, baseCap]
      auto_expr_v2 (guardOpHooks ℓ Pt) (guardOpHooks_sound ℓ w Pt hWin hPt)
        lemmas:=[@anyB_cost0]
        leaf:= (
          (try dsimp only [guardOpHooks, guardOpVal, guardOpIo, guardOpCond, kindPureOpWork,
              kindPureOpIo, liftPureOp, _root_.ReductionDsl.AtomicPureOp.cost, PNat.val_ofNat])
          (try simp only [Nat.add_eq, Nat.succ_eq_add_one])
          first
            | (apply fits_opFitsK_of_le40 hWin; omega)
            | omega)
    · refine autoExprRel_caseOpt_check (tg := .any) (ae := ujU) (Pe := fun _ _ => True)
        (Rn := RelTrue) (Rs := RelTrue) (we := 0) (wn := 0) (ws := 0) hFindBnd
        (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ => trivial)
        (autoExprRel_none_check (wOut := 0) trivial) ?_ le_rfl le_rfl
      refine autoExprRel_ite_simple (bc := BoolAbs.top) (Pc := fun _ _ => True) (wc := 0) (wa := 0)
        (wb := 0) (autoExprRel_and (ab := BoolAbs.top) (Pa := fun _ _ => True)
          (Pb := fun _ _ => True) (wa := 0) (wb := 0) (wOut := 0)
          (autoExprRel_and (ab := BoolAbs.top) (Pa := fun _ _ => True) (Pb := fun _ _ => True)
            (wa := 0) (wb := 0) (wOut := 0) hChkOpk ?_ le_rfl) ?_ le_rfl) ?_
        (autoExprRel_none_check (wOut := 0) trivial) le_rfl le_rfl
      · exact guardOpkAvail_auto (MP := MP) hWin hS hqF hPt
      · exact guardCorrOk_auto (MP := MP) hWin hS hqF hPt
      · dsimp only [v, Ext.wk, Ext.refl, Ext.step, liftE2EExpr, liftVar, pureifyExpr,
          exprUnInl, outU]
        have hV0 := autoExprRel_var (O := atomicPureOps ℓ Pt) (w := w) (enc := aEnc ℓ Pt)
          (B := kindBaseAbs ℓ Pt) (opW := costGateOpW ℓ w 27200 Pt)
          (ε := .cons ujU (.cons sbhU (.cons psU .nil))) (R := RelTrue) Var.zero
        have hV1 := autoExprRel_var (O := atomicPureOps ℓ Pt) (w := w) (enc := aEnc ℓ Pt)
          (B := kindBaseAbs ℓ Pt) (opW := costGateOpW ℓ w 27200 Pt)
          (ε := .cons ujU (.cons sbhU (.cons psU .nil))) (R := RelTrue) (.succ Var.zero)
        exact autoExprRel_some_check (autoExprRel_pair
          (autoExprRel_snd (autoExprRel_snd hV1))
          (autoExprRel_pair (autoExprRel_fst (autoExprRel_snd hV1)) hV0 le_rfl)
          le_rfl) trivial
  exact keok_of_costGate (C := 27200) (U := outU) (Post := PostTrue) _ hPure hAuto
    (fun ρ hP _ => by
      rcases ρ with _ | ⟨x, ρ0⟩; cases ρ0
      exact ⟨⟨sat_absValOfShp_of_natRange w _ _ _ ⟨hP, sat_sid hS 0 x.2⟩, trivial⟩, trivial⟩)
    (fun _ _ _ _ _ => rfl) le_rfl


private theorem natLit_cost0 [BitCodec Pt] (hWin : RAMWordWindow w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {ε : AbsEnv (kindBaseAbs ℓ Pt) Γ}
    (k : ℕ) (hk : k ≤ 2 ^ 32) :
    AutoExprOKRel (O := atomicPureOps ℓ Pt) w (aEnc ℓ Pt) (kindBaseAbs ℓ Pt)
      (costGateOpW ℓ w 27200 Pt) ε RelTrue
      (.nat k) { cap := 2 ^ 32 } PostTrue 0 :=
  fun _ _ _ _ => ⟨fits_of_lt64 hWin (by omega), hk, trivial, le_rfl⟩

private theorem finVal_cost0 [BitCodec Pt] (hWin : RAMWordWindow w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    {Γ : List (Ty (atomicSig ℓ Pt))} {ε : AbsEnv (kindBaseAbs ℓ Pt) Γ}
    {n : ℕ} (hn : n ≤ 2 ^ 32) {e : Expr (atomicPureOps ℓ Pt) Γ (.base (.fin n))}
    {a : AbsVal (kindBaseAbs ℓ Pt) (.base (.fin n))}
    (he : AutoExprOKRel (O := atomicPureOps ℓ Pt) w (aEnc ℓ Pt) (kindBaseAbs ℓ Pt)
      (costGateOpW ℓ w 27200 Pt) ε RelTrue e a PostTrue 0) :
    AutoExprOKRel (O := atomicPureOps ℓ Pt) w (aEnc ℓ Pt) (kindBaseAbs ℓ Pt)
      (costGateOpW ℓ w 27200 Pt) ε RelTrue
      (.op (O := atomicPureOps ℓ Pt) (AtomicPureOp.finVal n) e)
      { cap := 2 ^ 32 } PostTrue 0 := fun ρ hF hSat hR => by
  have h := Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.RelAbsDomain.autoExprRel_op_hook
    (guardOpHooks ℓ Pt) (guardOpHooks_sound ℓ w Pt hWin hPt) (AtomicPureOp.finVal n)
    he { cap := n - 1 } 2 0 hn rfl rfl rfl (fits_of_lt64 hWin (by show n - 1 < 2 ^ 64; omega))
    (fits_opFitsK_of_le40 hWin (by omega)) le_rfl ρ hF hSat hR
  exact ⟨h.1, h.2.1.trans (Nat.sub_le n 1 |>.trans hn), trivial, h.2.2.2⟩

private theorem psSidKey_auto [BitCodec Pt] (hWin : RAMWordWindow w)
    (hS : SetupFits32 S) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    {Δ : List (Ty (e2eSig ℓ))} {εΔ : AbsEnv (kindBaseAbs ℓ Pt) (liftCtx (Pt := Pt) Δ)}
    {s : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Δ
      (CryptoVerification.E2E.Costed.sidT S)}
    {a : AbsVal (kindBaseAbs ℓ Pt) (sidT (ℓ := ℓ) (Pt := Pt) S)}
    (hsP : ExprOps IsPureE2EOp (liftE2EExpr (Pt := Pt) s))
    (hs : AutoExprOKRel w (aEnc ℓ Pt) (kindBaseAbs ℓ Pt) (costGateOpW ℓ w 27200 Pt)
      εΔ RelTrue (pureifyExpr (liftE2EExpr (Pt := Pt) s) hsP) a PostTrue 0)
    (hP : ExprOps IsPureE2EOp (liftE2EExpr (Pt := Pt)
      (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.sidKeyE
        (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.mkStepAPqxdhHooks ℓ MP.P MP.sp.C MP.sp.K
          MP.sp.decT MP.sp.encT
          (Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eSessionTargetIface ℓ))
        s))) :
    AutoExprOKRel w (aEnc ℓ Pt) (kindBaseAbs ℓ Pt) (costGateOpW ℓ w 27200 Pt)
      εΔ RelTrue
      (pureifyExpr (liftE2EExpr (Pt := Pt)
        (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.sidKeyE
          (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.mkStepAPqxdhHooks ℓ MP.P MP.sp.C MP.sp.K
            MP.sp.decT MP.sp.encT
            (Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eSessionTargetIface ℓ))
          s)) hP)
      ({ cap := 2 ^ 32 }, ({ cap := 2 ^ 32 }, ({ cap := 2 ^ 32 }, { cap := 2 ^ 32 })))
      PostTrue 0 := by
  dsimp only [Computational.Proofs.E2E.Dsl.PqxdhSimTypes.sidKeyE,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.finValE,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.mkStepAPqxdhHooks, eCaseSum, e2ePureOp, v,
    Ext.wk, Ext.refl, Ext.step, liftE2EExpr, liftE2EOp, liftPureOp, liftVar,
    Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.castExprTy, pureifyExpr, exprUnInl]
  refine autoExprRel_caseSum_check (tg := a.1) (al := a.2.1) (ar := a.2.2)
    (Pe := fun _ _ => True) (Rl := RelTrue) (Rr := RelTrue) (we := 0) (wl := 0) (wr := 0) hs
    (fun _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ => trivial) ?_ ?_ le_rfl le_rfl
  · exact autoExprRel_pair (Pa := PostTrue) (natLit_cost0 hWin 0 (by omega))
      (autoExprRel_pair (Pa := PostTrue)
        (finVal_cost0 hWin hPt hS.1 (autoExprRel_fst (autoExprRel_var Var.zero)))
        (autoExprRel_pair (Pa := PostTrue)
          (finVal_cost0 hWin hPt hS.2.2.2.2.1 (autoExprRel_snd (autoExprRel_var Var.zero)))
          (natLit_cost0 hWin 0 (by omega)) le_rfl) le_rfl) le_rfl
  · refine autoExprRel_caseSum_check (tg := a.2.2.1) (al := a.2.2.2.1) (ar := a.2.2.2.2)
      (Pe := fun _ _ => True) (Rl := RelTrue) (Rr := RelTrue) (we := 0) (wl := 0) (wr := 0)
      (autoExprRel_var Var.zero)
      (fun _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ => trivial) ?_ ?_ le_rfl le_rfl
    · exact autoExprRel_pair (Pa := PostTrue) (natLit_cost0 hWin 1 (by omega))
        (autoExprRel_pair (Pa := PostTrue)
          (finVal_cost0 hWin hPt hS.1 (autoExprRel_fst (autoExprRel_var Var.zero)))
          (autoExprRel_pair (Pa := PostTrue)
            (finVal_cost0 hWin hPt hS.2.2.2.2.2 (autoExprRel_snd (autoExprRel_var Var.zero)))
            (natLit_cost0 hWin 0 (by omega)) le_rfl) le_rfl) le_rfl
    · refine autoExprRel_caseSum_check (tg := a.2.2.2.2.1) (al := a.2.2.2.2.2.1)
        (ar := a.2.2.2.2.2.2) (Pe := fun _ _ => True) (Rl := RelTrue) (Rr := RelTrue)
        (we := 0) (wl := 0) (wr := 0) (autoExprRel_var Var.zero)
        (fun _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ => trivial) ?_ ?_ le_rfl le_rfl
      · exact autoExprRel_pair (Pa := PostTrue) (natLit_cost0 hWin 2 (by omega))
          (autoExprRel_pair (Pa := PostTrue)
            (finVal_cost0 hWin hPt hS.1 (autoExprRel_fst (autoExprRel_var Var.zero)))
            (autoExprRel_pair (Pa := PostTrue)
              (finVal_cost0 hWin hPt hS.2.1 (autoExprRel_fst (autoExprRel_snd (autoExprRel_var Var.zero))))
              (finVal_cost0 hWin hPt hS.2.2.1 (autoExprRel_snd (autoExprRel_snd (autoExprRel_var Var.zero))))
              le_rfl) le_rfl) le_rfl
      · exact autoExprRel_pair (Pa := PostTrue) (natLit_cost0 hWin 3 (by omega))
          (autoExprRel_pair (Pa := PostTrue)
            (finVal_cost0 hWin hPt hS.1 (autoExprRel_fst (autoExprRel_var Var.zero)))
            (autoExprRel_pair (Pa := PostTrue)
              (finVal_cost0 hWin hPt hS.2.1 (autoExprRel_fst (autoExprRel_snd (autoExprRel_var Var.zero))))
              (finVal_cost0 hWin hPt hS.2.2.2.1 (autoExprRel_snd (autoExprRel_snd (autoExprRel_var Var.zero))))
              le_rfl) le_rfl) le_rfl

private theorem psSidEq_pure {Δ : List (Ty (e2eSig ℓ))} :
    ExprOps IsPureE2EOp (liftE2EExpr (Pt := Pt)
      (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.sidEqE
        (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.mkStepAPqxdhHooks ℓ MP.P MP.sp.C MP.sp.K
          MP.sp.decT MP.sp.encT
          (Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eSessionTargetIface ℓ))
        (.fst (.var (Var.zero : Var (.prod (CryptoVerification.E2E.Costed.sidT S)
          (CryptoVerification.E2E.Costed.sidT S) :: Δ) _)))
        (.snd (.var (Var.zero : Var (.prod (CryptoVerification.E2E.Costed.sidT S)
          (CryptoVerification.E2E.Costed.sidT S) :: Δ) _))))) := by
  refine exprOps_mono (fun o ho => by rcases o with (o | _) | _ <;> [exact trivial; exact ho.elim; exact ho.elim])
    _ (exprOps_liftE2EExpr_pure (fun _ => True) _ ?_)
  simp [Computational.Proofs.E2E.Dsl.PqxdhSimTypes.sidEqE,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.nat4EqE,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.nat3EqE,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.nat2EqE,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.sidKeyE,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.finValE, eCaseSum, v, e2ePureOp, ExprOps]

private theorem psSidEqBody_auto [BitCodec Pt] (hWin : RAMWordWindow w)
    (hS : SetupFits32 S) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    {Δ : List (Ty (e2eSig ℓ))} {εΔ : AbsEnv (kindBaseAbs ℓ Pt) (liftCtx (Pt := Pt) Δ)}
    {a1 a2 : AbsVal (kindBaseAbs ℓ Pt) (sidT (ℓ := ℓ) (Pt := Pt) S)}
    (hP : ExprOps IsPureE2EOp (liftE2EExpr (Pt := Pt)
      (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.sidEqE
        (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.mkStepAPqxdhHooks ℓ MP.P MP.sp.C MP.sp.K
          MP.sp.decT MP.sp.encT
          (Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eSessionTargetIface ℓ))
        (.fst (.var (Var.zero : Var (.prod (CryptoVerification.E2E.Costed.sidT S)
          (CryptoVerification.E2E.Costed.sidT S) :: Δ) _)))
        (.snd (.var (Var.zero : Var (.prod (CryptoVerification.E2E.Costed.sidT S)
          (CryptoVerification.E2E.Costed.sidT S) :: Δ) _)))))) :
    AutoExprOKRel w (aEnc ℓ Pt) (kindBaseAbs ℓ Pt) (costGateOpW ℓ w 27200 Pt)
      (.cons (a1, a2) εΔ) RelTrue
      (pureifyExpr (liftE2EExpr (Pt := Pt)
        (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.sidEqE
          (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.mkStepAPqxdhHooks ℓ MP.P MP.sp.C MP.sp.K
            MP.sp.decT MP.sp.encT
            (Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eSessionTargetIface ℓ))
          (.fst (.var (Var.zero : Var (.prod (CryptoVerification.E2E.Costed.sidT S)
            (CryptoVerification.E2E.Costed.sidT S) :: Δ) _)))
          (.snd (.var (Var.zero : Var (.prod (CryptoVerification.E2E.Costed.sidT S)
            (CryptoVerification.E2E.Costed.sidT S) :: Δ) _))))) hP)
      BoolAbs.top PostTrue 0 := by
  dsimp only [Computational.Proofs.E2E.Dsl.PqxdhSimTypes.sidEqE,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.nat4EqE,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.nat3EqE,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.nat2EqE, liftE2EExpr, pureifyExpr, exprUnInl]
  let εP : AbsEnv (kindBaseAbs ℓ Pt)
      (liftCtx (Pt := Pt) (.prod (CryptoVerification.E2E.Costed.sidT S)
        (CryptoVerification.E2E.Costed.sidT S) :: Δ)) := .cons (a1, a2) εΔ
  have hV0 := autoExprRel_var (O := atomicPureOps ℓ Pt) (w := w) (enc := aEnc ℓ Pt)
    (B := kindBaseAbs ℓ Pt) (opW := costGateOpW ℓ w 27200 Pt)
    (ε := εP) (R := RelTrue) Var.zero
  have hK1 := psSidKey_auto (MP := MP) hWin hS hPt (εΔ := εP)
    (s := .fst (.var (Var.zero : Var (.prod (CryptoVerification.E2E.Costed.sidT S)
      (CryptoVerification.E2E.Costed.sidT S) :: Δ) _))) (a := a1)
    (by simp [liftE2EExpr, ExprOps])
    (by dsimp only [liftE2EExpr, liftVar, pureifyExpr, exprUnInl]; exact autoExprRel_fst hV0) (by
      refine exprOps_mono (fun o ho => by rcases o with (o | _) | _ <;> [exact trivial; exact ho.elim; exact ho.elim])
        _ (exprOps_liftE2EExpr_pure (fun _ => True) _ ?_)
      simp [Computational.Proofs.E2E.Dsl.PqxdhSimTypes.sidKeyE,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.finValE, eCaseSum, v, e2ePureOp, ExprOps])
  have hK2 := psSidKey_auto (MP := MP) hWin hS hPt (εΔ := εP)
    (s := .snd (.var (Var.zero : Var (.prod (CryptoVerification.E2E.Costed.sidT S)
      (CryptoVerification.E2E.Costed.sidT S) :: Δ) _))) (a := a2)
    (by simp [liftE2EExpr, ExprOps])
    (by dsimp only [liftE2EExpr, liftVar, pureifyExpr, exprUnInl]; exact autoExprRel_snd hV0) (by
      refine exprOps_mono (fun o ho => by rcases o with (o | _) | _ <;> [exact trivial; exact ho.elim; exact ho.elim])
        _ (exprOps_liftE2EExpr_pure (fun _ => True) _ ?_)
      simp [Computational.Proofs.E2E.Dsl.PqxdhSimTypes.sidKeyE,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.finValE, eCaseSum, v, e2ePureOp, ExprOps])
  exact autoExprRel_and (ab := BoolAbs.top) (Pa := fun _ _ => True) (Pb := fun _ _ => True)
    (wa := 0) (wb := 0) (wOut := 0) (autoExprRel_eqN (autoExprRel_fst hK1) (autoExprRel_fst hK2) le_rfl)
    (autoExprRel_and (ab := BoolAbs.top) (Pa := fun _ _ => True) (Pb := fun _ _ => True)
      (wa := 0) (wb := 0) (wOut := 0)
      (autoExprRel_eqN (autoExprRel_fst (autoExprRel_snd hK1)) (autoExprRel_fst (autoExprRel_snd hK2)) le_rfl)
      (autoExprRel_and (ab := BoolAbs.top) (Pa := fun _ _ => True) (Pb := fun _ _ => True)
        (wa := 0) (wb := 0) (wOut := 0)
        (autoExprRel_eqN (autoExprRel_fst (autoExprRel_snd (autoExprRel_snd hK1)))
          (autoExprRel_fst (autoExprRel_snd (autoExprRel_snd hK2))) le_rfl)
        (autoExprRel_eqN (autoExprRel_snd (autoExprRel_snd (autoExprRel_snd hK1)))
          (autoExprRel_snd (autoExprRel_snd (autoExprRel_snd hK2))) le_rfl) le_rfl) le_rfl) le_rfl

private theorem psSid1_auto [BitCodec Pt] (hWin : RAMWordWindow w)
    {b : QueryBudget} {qStart nIO nInst k : ℕ}
    (hS : SetupFits32 S) (hqF : Fits w b.q_total)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hP : ExprOps IsPureE2EOp (liftE2EExpr (Pt := Pt)
      (psSid1E S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT b qStart))) :
    let psU := absValOfShp (enc := aEnc ℓ Pt)
      (.prod (drvTy S ℓ Pt) (sidT (ℓ := ℓ) (Pt := Pt) S))
      (tightShp _ (kindDrvShp S ℓ nIO nInst k (Pt := Pt)),
        codecShp 0 (sidT (ℓ := ℓ) (Pt := Pt) S))
    AutoExprOKRel w (aEnc ℓ Pt) (kindBaseAbs ℓ Pt) (costGateOpW ℓ w 27200 Pt)
      (.cons psU .nil) RelTrue
      (pureifyExpr (liftE2EExpr (Pt := Pt)
        (psSid1E S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT b qStart)) hP)
      BoolAbs.top PostTrue 0 := by
  have hqI : Fits w (min qStart (min b.q_total S.N_send_tot)) :=
    fits_mono (fits_mono hqF (min_le_left _ _)) (min_le_right _ _)
  dsimp only [psSid1E, Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eSidEqE, drvInsts, miSid,
    eLet, eAny, v, Ext.wk, Ext.refl, Ext.step, liftE2EExpr, liftVar, pureifyExpr, exprUnInl]
  have hV0 := autoExprRel_var (O := atomicPureOps ℓ Pt) (w := w) (enc := aEnc ℓ Pt)
    (B := kindBaseAbs ℓ Pt) (opW := costGateOpW ℓ w 27200 Pt)
    (ε := .cons (absValOfShp (enc := aEnc ℓ Pt)
      (.prod (drvTy S ℓ Pt) (sidT (ℓ := ℓ) (Pt := Pt) S))
      (tightShp _ (kindDrvShp S ℓ nIO nInst k (Pt := Pt)),
        codecShp 0 (sidT (ℓ := ℓ) (Pt := Pt) S))) .nil) (R := RelTrue) Var.zero
  refine anyB_cost0 hqI
    (autoExprRel_fst (autoExprRel_snd (autoExprRel_snd (autoExprRel_snd (autoExprRel_fst hV0))))) ?_
  exact letE_cost0
    (autoExprRel_pair (Pa := PostTrue)
      (autoExprRel_fst (autoExprRel_var Var.zero))
      (autoExprRel_snd (autoExprRel_var (.succ Var.zero))) le_rfl)
    (psSidEqBody_auto (MP := MP) (Δ := [e2eModelInstTy S ℓ,
      .prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.sidT S)]) hWin hS hPt
      (psSidEq_pure (S := S) (MP := MP)))

private theorem psFindSend_auto [BitCodec Pt] (hWin : RAMWordWindow w)
    {b : QueryBudget} {nIO nInst k : ℕ}
    (hS : SetupFits32 S) (hqF : Fits w b.q_total)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hP : ExprOps IsPureE2EOp (liftE2EExpr (Pt := Pt)
      (psFindSendE S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT b))) :
    let psU := absValOfShp (enc := aEnc ℓ Pt)
      (.prod (drvTy S ℓ Pt) (sidT (ℓ := ℓ) (Pt := Pt) S))
      (tightShp _ (kindDrvShp S ℓ nIO nInst k (Pt := Pt)),
        codecShp 0 (sidT (ℓ := ℓ) (Pt := Pt) S))
    AutoExprOKRel w (aEnc ℓ Pt) (kindBaseAbs ℓ Pt) (costGateOpW ℓ w 27200 Pt)
      (.cons psU .nil) RelTrue
      (pureifyExpr (liftE2EExpr (Pt := Pt)
        (psFindSendE S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT b)) hP)
      (.any, psU.1.1.2.2.2.2) PostTrue 0 := by
  have hqSend : Fits w (min b.q_total S.N_send_tot) := fits_mono hqF (min_le_left _ _)
  dsimp only [psFindSendE, Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eSidEqE, drvBase, mbSends,
    eLet, eFind, v, Ext.wk, Ext.refl, Ext.step, liftE2EExpr, liftVar, pureifyExpr, exprUnInl]
  have hV0 := autoExprRel_var (O := atomicPureOps ℓ Pt) (w := w) (enc := aEnc ℓ Pt)
    (B := kindBaseAbs ℓ Pt) (opW := costGateOpW ℓ w 27200 Pt)
    (ε := .cons (absValOfShp (enc := aEnc ℓ Pt)
      (.prod (drvTy S ℓ Pt) (sidT (ℓ := ℓ) (Pt := Pt) S))
      (tightShp _ (kindDrvShp S ℓ nIO nInst k (Pt := Pt)),
        codecShp 0 (sidT (ℓ := ℓ) (Pt := Pt) S))) .nil) (R := RelTrue) Var.zero
  refine findB_cost0 hqSend
    (autoExprRel_snd (autoExprRel_snd (autoExprRel_snd (autoExprRel_fst (autoExprRel_fst hV0))))) ?_
  exact letE_cost0
    (autoExprRel_pair (Pa := PostTrue)
      (autoExprRel_fst (autoExprRel_var Var.zero))
      (autoExprRel_snd (autoExprRel_var (.succ Var.zero))) le_rfl)
    (psSidEqBody_auto (MP := MP) (Δ := [Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eMirrorSendEntryTy S ℓ,
      .prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.sidT S)]) hWin hS hPt
      (psSidEq_pure (S := S) (MP := MP)))

private theorem psFindBnd_auto [BitCodec Pt] (hWin : RAMWordWindow w)
    {b : QueryBudget} {nIO nInst k : ℕ}
    (hS : SetupFits32 S) (hqF : Fits w b.q_total) (hFio : Fits w (w * (nIO + 2 ^ 20)))
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hP : ExprOps IsPureE2EOp (liftE2EExpr (Pt := Pt)
      (psFindBndE S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT b))) :
    let psU := absValOfShp (enc := aEnc ℓ Pt)
      (.prod (drvTy S ℓ Pt) (sidT (ℓ := ℓ) (Pt := Pt) S))
      (tightShp _ (kindDrvShp S ℓ nIO nInst k (Pt := Pt)),
        codecShp 0 (sidT (ℓ := ℓ) (Pt := Pt) S))
    AutoExprOKRel w (aEnc ℓ Pt) (kindBaseAbs ℓ Pt) (costGateOpW ℓ w 27200 Pt)
      (.cons psU.1.1.2.2.2.2 (.cons psU .nil)) RelTrue
      (pureifyExpr (liftE2EExpr (Pt := Pt)
        (psFindBndE S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT b)) hP)
      (.any, psU.1.1.2.1.2.1) PostTrue 0 := by
  have := hS.1; have := hS.2.1; have := hS.2.2.1
  have hqSpk : Fits w (min b.q_total S.N_spk_tot) := fits_mono hqF (min_le_left _ _)
  dsimp only [psFindBndE, Computational.Proofs.E2E.Dsl.E2EStateRepr.guardFindBundleE, optMapE,
    eCaseOpt, eFind, eLet, drvBase, mbBundles, bndSpkB, bndPqB, hdrSpkId, hdrPqId, e2ePureOp, v,
    Ext.wk, Ext.refl, Ext.step, liftE2EExpr, liftE2EOp, liftPureOp, liftVar, pureifyExpr,
    exprUnInl, drvTy, e2eDrvStateTy, Computational.Proofs.E2E.Dsl.M3Interfaces.e2eMirrorBaseTy,
    Computational.Proofs.E2E.Dsl.M3Interfaces.e2eMirrorBundleEntryTy,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eMirrorSendEntryTy, bundleT, hdrT, sidT,
    CryptoVerification.E2E.Costed.sidT,
    Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.sidT,
    CryptoVerification.E2E.Costed.FinT, CryptoVerification.E2E.Costed.PB,
    CryptoVerification.E2E.Costed.PU32, liftCtx, liftTy, absValOfShp, tightShp, tightB,
    kindDrvShp, kindUniformShp, codecShp, baseCap]
  auto_expr_v2 (guardOpHooks ℓ Pt) (guardOpHooks_sound ℓ w Pt hWin hPt)
    lemmas:=[@findB_cost0, @letE_cost0]
    leaf:= (
      (try dsimp only [kindBaseAbs, shpBaseAbs, guardOpHooks, guardOpVal, guardOpIo, guardOpCond,
          kindPureOpWork, kindPureOpIo, liftPureOp, _root_.ReductionDsl.AtomicPureOp.cost,
          PNat.val_ofNat])
      (try simp only [Nat.add_eq, Nat.succ_eq_add_one])
      first
        | (apply fits_opFitsK_of_le40 hWin; omega)
        | (apply fits_opFitsK_of_hFio hFio; omega)
        | (apply fits_of_lt64 hWin; omega)
        | omega)

private theorem psChkOpk_auto [BitCodec Pt] (hWin : RAMWordWindow w)
    {b : QueryBudget} {nIO nInst k : ℕ}
    (hS : SetupFits32 S) (hqF : Fits w b.q_total) (hFio : Fits w (w * (nIO + 2 ^ 20)))
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hP : ExprOps IsPureE2EOp (liftE2EExpr (Pt := Pt)
      (psChkOpkE S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT b))) :
    let psU := absValOfShp (enc := aEnc ℓ Pt)
      (.prod (drvTy S ℓ Pt) (sidT (ℓ := ℓ) (Pt := Pt) S))
      (tightShp _ (kindDrvShp S ℓ nIO nInst k (Pt := Pt)),
        codecShp 0 (sidT (ℓ := ℓ) (Pt := Pt) S))
    AutoExprOKRel w (aEnc ℓ Pt) (kindBaseAbs ℓ Pt) (costGateOpW ℓ w 27200 Pt)
      (.cons psU.1.1.2.1.2.1 (.cons psU.1.1.2.2.2.2 (.cons psU .nil))) RelTrue
      (pureifyExpr (liftE2EExpr (Pt := Pt)
        (psChkOpkE S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT b)) hP)
      BoolAbs.top PostTrue 0 := by
  have := hS.1; have := hS.2.1; have := hS.2.2.1
  have hqOpk : Fits w (min b.q_total S.N_opk_tot) := fits_mono hqF (min_le_left _ _)
  dsimp only [psChkOpkE, Computational.Proofs.E2E.Dsl.E2EStateRepr.guardCheckPrinOpkE,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.bhBaseOpkOkE,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.mbPrins,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.mbOpks, drvBase, bndIkB, bndOpkB, eLet, eAny,
    eCaseOpt, e2ePureOp, v, Ext.wk, Ext.refl, Ext.step, liftE2EExpr, liftE2EOp, liftPureOp,
    liftVar, pureifyExpr, exprUnInl, drvTy, e2eDrvStateTy,
    Computational.Proofs.E2E.Dsl.M3Interfaces.e2eMirrorBaseTy,
    Computational.Proofs.E2E.Dsl.M3Interfaces.e2eMirrorPrinEntryTy,
    Computational.Proofs.E2E.Dsl.M3Interfaces.e2eMirrorOpkEntryTy,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eMirrorSendEntryTy, bundleT, hdrT, sidT,
    CryptoVerification.E2E.Costed.sidT,
    Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.sidT,
    CryptoVerification.E2E.Costed.FinT, CryptoVerification.E2E.Costed.PB,
    CryptoVerification.E2E.Costed.PU32, liftCtx, liftTy, absValOfShp, tightShp, tightB,
    kindDrvShp, kindUniformShp, codecShp, baseCap]
  auto_expr_v2 (guardOpHooks ℓ Pt) (guardOpHooks_sound ℓ w Pt hWin hPt)
    join:= (dsimp only [Computational.Proofs.WordRAM.Compile.Auto.AbsDomain.AbsVal.join,
      BoolAbs.join, NatAbs.join, OptTag.join, kindBaseAbs, shpBaseAbs])
    lemmas:=[@anyB_cost0, @letE_cost0]
    leaf:= (
      (try dsimp only [kindBaseAbs, shpBaseAbs, guardOpHooks, guardOpVal, guardOpIo, guardOpCond,
          kindPureOpWork, kindPureOpIo, liftPureOp, _root_.ReductionDsl.AtomicPureOp.cost,
          PNat.val_ofNat])
      (try simp only [Nat.add_eq, Nat.succ_eq_add_one])
      first
        | (apply fits_opFitsK_of_le40 hWin; omega)
        | (apply fits_opFitsK_of_hFio hFio; omega)
        | (apply fits_of_lt64 hWin; omega)
        | omega)

private theorem psGuardInner_keok [BitCodec Pt] {cap : ℕ} (hWin : RAMWordWindow w)
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {b : QueryBudget} {qStart nIO nInst k : ℕ}
    (hS : SetupFits32 S) (hqF : Fits w b.q_total) (hFio : Fits w (w * (nIO + 2 ^ 20)))
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) :
    KEOK S ℓ w cap MP hWin qc Q_dom
      (Γ := liftCtx (Pt := Pt) [.prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.sidT S)])
      (fun ρ₁ => Sat (aEnc ℓ Pt) (drvTy S ℓ Pt)
        (tightShp _ (kindDrvShp S ℓ nIO nInst k)) (envHd ρ₁).1)
      (psGuardInner S ℓ Pt MP b qStart)
      (fun ρ₁ y => y = (psGuardInner S ℓ Pt MP b qStart).eval ρ₁)
      (27200 * (psGuardInner S ℓ Pt MP b qStart).cost) :=
  guardBody_keok hWin hS hqF hFio hPt _ _ _ _ (psGuardInner_pure b qStart)
    (by
      refine exprOps_mono (fun o ho => by rcases o with (o | _) | _ <;> [exact trivial; exact ho.elim; exact ho.elim])
        _ (exprOps_liftE2EExpr_pure (fun _ => True) _ ?_)
      simp [psSid1E, Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eSidEqE,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.sidEqE,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.nat4EqE,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.nat3EqE,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.nat2EqE,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.sidKeyE,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.finValE, drvInsts, miSid, eLet,
        eCaseSum, eAny, v, e2ePureOp, ExprOps])
    (by
      refine exprOps_mono (fun o ho => by rcases o with (o | _) | _ <;> [exact trivial; exact ho.elim; exact ho.elim])
        _ (exprOps_liftE2EExpr_pure (fun _ => True) _ ?_)
      simp [psFindSendE, Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eSidEqE,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.sidEqE,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.nat4EqE,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.nat3EqE,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.nat2EqE,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.sidKeyE,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.finValE, drvBase, mbSends, eLet,
        eCaseSum, eFind, v, e2ePureOp, ExprOps])
    (by
      refine exprOps_mono (fun o ho => by rcases o with (o | _) | _ <;> [exact trivial; exact ho.elim; exact ho.elim])
        _ (exprOps_liftE2EExpr_pure (fun _ => True) _ ?_)
      simp [psFindBndE, Computational.Proofs.E2E.Dsl.E2EStateRepr.guardFindBundleE, drvBase,
        mbBundles, bndSpkB, bndPqB, hdrSpkId, hdrPqId, optMapE, eLet, eCaseOpt, eFind, v,
        e2ePureOp, ExprOps])
    (by
      refine exprOps_mono (fun o ho => by rcases o with (o | _) | _ <;> [exact trivial; exact ho.elim; exact ho.elim])
        _ (exprOps_liftE2EExpr_pure (fun _ => True) _ ?_)
      simp [psChkOpkE, Computational.Proofs.E2E.Dsl.E2EStateRepr.guardCheckPrinOpkE,
        Computational.Proofs.E2E.Dsl.E2EStateRepr.bhBaseOpkOkE,
        Computational.Proofs.E2E.Dsl.E2EStateRepr.mbPrins,
        Computational.Proofs.E2E.Dsl.E2EStateRepr.mbOpks, drvBase, bndIkB, bndOpkB, eLet, eAny,
        eCaseOpt, v, e2ePureOp, ExprOps])
    (psSid1_auto (MP := MP) hWin hS hqF hPt _)
    (psFindSend_auto (MP := MP) hWin hS hqF hPt _)
    (psFindBnd_auto (MP := MP) hWin hS hqF hFio hPt _)
    (psChkOpk_auto (MP := MP) hWin hS hqF hFio hPt _)

private theorem psGuardE_raw_eq_let_ren {Γ : List (Ty (e2eSig ℓ))} (b : QueryBudget) (qStart : ℕ)
    (σE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (e2eDrvStateTy S ℓ))
    (sidE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (CryptoVerification.E2E.Costed.sidT S)) :
    Computational.Proofs.E2E.Dsl.E2EStateRepr.bhE2EGuardE (min qStart (min b.q_total S.N_send_tot))
      b.q_total (min b.q_total S.N_spk_tot) (min b.q_total S.N_opk_tot)
      (min b.q_total S.N_send_tot) σE sidE =
    .letE (.pair σE sidE)
      ((psGuardInnerRaw (S := S) (ℓ := ℓ) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT b qStart).renameM
        (fun ⦃_⦄ v => match v with | .zero => .zero | .succ v => nomatch v)) :=
  rfl

private theorem renameM_castExprTy {S₀ : Sig} {O : Ops S₀} {Γ Δ : List (Ty S₀)} {t u : Ty S₀}
    (h : t = u) (f : ∀ ⦃v⦄, Var Γ v → Var Δ v) (e : Expr O Γ t) :
    (Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.castExprTy h e).renameM f =
      Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.castExprTy h (e.renameM f) := by
  cases h; rfl

theorem liftE2EExpr_renameM {Γ Δ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (e : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t)
    (f : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    (g : ∀ ⦃u⦄, Var (liftCtx (Pt := Pt) Γ) u → Var (liftCtx (Pt := Pt) Δ) u)
    (hfg : ∀ ⦃u⦄ (v : Var Γ u), g (liftVar (Pt := Pt) v) = liftVar (Pt := Pt) (f v)) :
    liftE2EExpr (Pt := Pt) (e.renameM f) = (liftE2EExpr (Pt := Pt) e).renameM g := by
  have hLift : ∀ {Δ' Γ'} {a : Ty (e2eSig ℓ)} {f : ∀ ⦃u⦄, Var Γ' u → Var Δ' u}
      {g : ∀ ⦃u⦄, Var (liftCtx (Pt := Pt) Γ') u → Var (liftCtx (Pt := Pt) Δ') u},
      (∀ ⦃u⦄ (v : Var Γ' u), g (liftVar (Pt := Pt) v) = liftVar (Pt := Pt) (f v)) →
      ∀ ⦃u⦄ (v : Var (a :: Γ') u),
        _root_.ReductionDsl.liftRen g (liftVar (Pt := Pt) v) =
          liftVar (Pt := Pt) (_root_.ReductionDsl.liftRen f v) :=
    fun h _ v => by
      cases v with
      | zero => rfl
      | succ v => simp only [liftVar, _root_.ReductionDsl.liftRen, h]
  induction e generalizing Δ with
  | var v => simp only [liftE2EExpr, Expr.renameM, hfg]
  | unit | bool _ | nat _ | none | nil => rfl
  | op _ _ ih => simp only [liftE2EExpr, Expr.renameM, renameM_castExprTy, ih f g hfg]
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih =>
      simp only [liftE2EExpr, Expr.renameM, ih f g hfg]
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb
  | tget _ _ iha ihb =>
      simp only [liftE2EExpr, Expr.renameM, iha f g hfg, ihb f g hfg]
  | ite _ _ _ ihc iha ihb | tset _ _ _ ihc iha ihb =>
      simp only [liftE2EExpr, Expr.renameM, ihc f g hfg, iha f g hfg, ihb f g hfg]
  | letE _ _ iha ihb =>
      simp only [liftE2EExpr, Expr.renameM, iha f g hfg]; congr 1; exact ihb _ _ (hLift hfg)
  | caseOpt _ _ _ ihe ihn ihs =>
      simp only [liftE2EExpr, Expr.renameM, ihe f g hfg, ihn f g hfg]; congr 1
      exact ihs _ _ (hLift hfg)
  | caseSum _ _ _ ihe ihl ihr =>
      simp only [liftE2EExpr, Expr.renameM, ihe f g hfg]; congr 1
      · exact ihl _ _ (hLift hfg)
      · exact ihr _ _ (hLift hfg)
  | anyB _ _ _ ihl ihp =>
      simp only [liftE2EExpr, Expr.renameM, ihl f g hfg]; congr 1; exact ihp _ _ (hLift hfg)
  | findB _ _ _ ihl ihp =>
      simp only [liftE2EExpr, Expr.renameM, ihl f g hfg]; congr 1; exact ihp _ _ (hLift hfg)
  | mapB _ _ _ ihl ihb =>
      simp only [liftE2EExpr, Expr.renameM, ihl f g hfg]; congr 1; exact ihb _ _ (hLift hfg)
  | foldrB _ _ _ _ ihl ihz ihf =>
      simp only [liftE2EExpr, Expr.renameM, ihl f g hfg, ihz f g hfg]; congr 1
      exact ihf _ _ (hLift (Δ' := _ :: Δ) (hLift hfg))

private theorem psGuardE_eq_let_ren {Γ : List (Ty (e2eSig ℓ))} (b : QueryBudget) (qStart : ℕ)
    (σE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (e2eDrvStateTy S ℓ))
    (sidE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (CryptoVerification.E2E.Costed.sidT S)) :
    liftE2EExpr (Pt := Pt) (Computational.Proofs.E2E.Dsl.E2EStateRepr.bhE2EGuardE
      (min qStart (min b.q_total S.N_send_tot)) b.q_total
      (min b.q_total S.N_spk_tot) (min b.q_total S.N_opk_tot) (min b.q_total S.N_send_tot)
      σE sidE) =
    .letE (.pair (liftE2EExpr (Pt := Pt) σE) (liftE2EExpr (Pt := Pt) sidE))
      ((psGuardInner S ℓ Pt MP b qStart).renameM (fsGuardRen (S := S) (ℓ := ℓ) (Pt := Pt) (Γ := Γ))) := by
  rw [psGuardE_raw_eq_let_ren (MP := MP) b qStart σE sidE]
  dsimp only [liftE2EExpr, psGuardInner]
  rw [liftE2EExpr_renameM (MP := MP) _ _ (fsGuardRen (S := S) (ℓ := ℓ) (Pt := Pt) (Γ := Γ))
    (fun _ v => by cases v with | zero => rfl | succ v => cases v)]


theorem keok_renameM [BitCodec Pt] {cap : ℕ} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (f : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    {P : Env Γ → Prop} {P' : Env Δ → Prop}
    {e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t}
    {Q : Env Γ → t.denote → Prop} {Q' : Env Δ → t.denote → Prop} {B : ℕ}
    (he : KEOK S ℓ w cap MP hWin qc Q_dom P e Q B)
    (hpull : ∀ ρ', P' ρ' → EnvFitsW w (aEnc ℓ Pt) ρ' →
      ∃ ρ, P ρ ∧ EnvFitsW w (aEnc ℓ Pt) ρ ∧
        (∀ ⦃u⦄ (v : Var Γ u), ρ'.get (f v) = ρ.get v) ∧
        (∀ y, Q ρ y → Q' ρ' y)) :
    KEOK S ℓ w cap MP hWin qc Q_dom P' (e.renameM f) Q' B := by
  unfold KEOK
  rw [Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD.lowerKindE_renameM]
  exact he.renameM f hpull


/-- **`prepStartSpk_kindOK`**: derived directly from `bhE2EGuardE_keok` via `optMapE`. -/
theorem prepStartSpk_kindOK {w cap : ℕ} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ' : List (Ty (atomicSig ℓ Pt))} {m qTot nIO qStart : ℕ} {b : QueryBudget} {B : ℕ}
    (hS : SetupFits32 S) (hqF : Fits w (min b.q_on b.q_total))
    (hFio : Fits w (w * (nIO + 2 ^ 20)))
    (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hB : 27200 * (prepStartSpkClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C)
        (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) (onlineClampedBudget b) qStart
        (Γ := .prod (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)))
          (sidT (ℓ := ℓ) (Pt := Pt) S) :: Γ')
        (.fst (.fst (.var .zero))) (.snd (.var .zero))).cost ≤ B) :
    KEOK S ℓ w cap MP hWin qc Q_dom
      (Γ := .prod (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))) (sidT (ℓ := ℓ) (Pt := Pt) S) :: Γ')
      (fun ρ => m < qTot ∧ KindReach S ℓ nIO b qStart qTot (m + 1) (envHd ρ).1)
      (prepStartSpkClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C)
        (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) (onlineClampedBudget b) qStart
        (.fst (.fst (.var .zero))) (.snd (.var .zero)))
      (fun _ _ => True) B := by
  have hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768 := by
    obtain ⟨k, hk, h⟩ := hPtW; intro p; rw [h p]; omega
  let b' := onlineClampedBudget b
  have hCost : 27200 * (psGuardInner S ℓ Pt MP b' qStart).cost ≤ B := by
    have h1 : (psGuardInner S ℓ Pt MP b' qStart).cost ≤
        (prepStartSpkClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P)
          (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) b' qStart
          (Γ := .prod (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)))
            (sidT (ℓ := ℓ) (Pt := Pt) S) :: Γ')
          (.fst (.fst (.var .zero))) (.snd (.var .zero))).cost := by
      dsimp only [prepStartSpkClampedE, liftLet1E, Expr.wkTop1]
      rw [Expr.cost, _root_.ReductionDsl.Expr.renameM_cost, liftE2EExpr_cost]
      dsimp only [Computational.Proofs.E2E.Dsl.E2EStateRepr.prepStartSpkE, optMapE, eCaseOpt]
      rw [psGuardE_raw_eq_let_ren (MP := MP) b' qStart]
      have hL : (psGuardInner S ℓ Pt MP b' qStart).cost =
          (psGuardInnerRaw (S := S) (ℓ := ℓ) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT b' qStart).cost :=
        liftE2EExpr_cost _
      rw [hL]
      simp only [Expr.cost, _root_.ReductionDsl.Expr.renameM_cost]; omega
    exact (Nat.mul_le_mul_left 27200 h1).trans hB
  let nInst := min qStart (min (min b.q_on b.q_total) S.N_send_tot) + 1
  let k := qTot - (m + 1)
  dsimp only [prepStartSpkClampedE]
  refine keok_triv
    (KEOK.liftLet1 (Qb := fun _ _ => True) (Bb := 27200 * (psGuardInner S ℓ Pt MP b' qStart).cost + 0)
      (KEOK.zeroWork_eq (B := 0) (.pair (.fst (.fst (.var .zero))) (.snd (.var .zero))) rfl)
      ?_ (fun _ _ _ _ _ _ => trivial)) (by omega)
  dsimp only [Computational.Proofs.E2E.Dsl.E2EStateRepr.prepStartSpkE, optMapE, eCaseOpt, v,
    liftE2EExpr]
  refine KEOK.caseOpt (Qe := fun _ _ => True) (Bbody := 0) ?_
    (KEOK.zeroWork (B := 0) .none rfl (fun _ _ => trivial))
    (KEOK.zeroWork (B := 0) (.some (.snd (.snd (.var .zero)))) rfl (fun _ _ => trivial))
  rw [psGuardE_eq_let_ren (MP := MP) b' qStart]
  refine keok_mono (B := 0 + 27200 * (psGuardInner S ℓ Pt MP b' qStart).cost)
    (KEOK.letE (KEOK.zeroWork_eq (B := 0)
      (.pair (.fst (.var .zero)) (.snd (.var .zero))) rfl) ?_) (by omega)
  refine keok_renameM
    (P := fun (ρ₁ : Env (liftCtx (Pt := Pt) [.prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.sidT S)])) =>
      Sat (aEnc ℓ Pt) (drvTy S ℓ Pt) (tightShp _ (kindDrvShp S ℓ nIO nInst k)) (envHd ρ₁).1)
    (e := psGuardInner S ℓ Pt MP b' qStart)
    (Q := fun ρ₁ y => y = (psGuardInner S ℓ Pt MP b' qStart).eval ρ₁)
    (Q' := fun _ _ => True)
    (fsGuardRen (S := S) (ℓ := ℓ) (Pt := Pt)
      (Γ := [.prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.sidT S)]))
    (psGuardInner_keok (MP := MP) (b := b') (qStart := qStart) (nIO := nIO) (nInst := nInst)
      (k := k) hWin hS hqF hFio hPt) ?_
  intro ρ₂ ⟨⟨ρ', ⟨_, hR⟩, hxEq⟩, hpsEq⟩ hρ₂
  cases ρ₂ with | cons ps ρ₁ =>
  cases ρ₁ with | cons x ρ₀ =>
  cases ρ₀
  cases ρ' with | cons x' ρ₀' =>
  simp only [envHd, envTl, Expr.eval, Env.get] at hxEq hpsEq ⊢
  refine ⟨.cons ps .nil, ?_, ⟨hρ₂.1, trivial⟩,
    (fun _ v => by cases v with | zero => rfl | succ v => cases v), fun _ _ => trivial⟩
  rw [hpsEq, hxEq]; exact sat_tightShp _ _ _ hR.2.1


end SharedGuard

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindV2PrepStart
