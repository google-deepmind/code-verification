/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfHonestBase  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn

/-!
# Honest-Run State Preservation & Response Bit-Length `≤ n` for Audit-M5 PRF Arms (`AuthM5WPrfHonest`)

Untrusted, proof-side only (`Computational/Proofs/WordRAM/Form1/Pqxdh/`, `std3` axioms only).
Discharges `stHon_init` and `stHon_step` for all 4 Audit-M5 PRF arms (`ckSend`, `ckRecv`,
`mkSend`, `mkRecv`) atop `AuthM5WPrfHonestBase`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfHonest

open Classical (propDecidable)
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec)
open _root_.ReductionDsl (Comp CostedReduction Env Expr Iface PB Ty Var pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery Bytes PreKeyMsg QueryBudget Setup authSpec)
open _root_.SignalPqxdh.Costed (authCodec pqAuthPrimIface pqPrfMkIface)
open _root_.SignalPqxdh.LegacyCosted (B bundleV msgKeyPrfOracle pqPrimIface pqSig pqxdhOps preKeyMsgV)
open _root_.SignalPqxdh.Security.RAM (authGame authWireMin)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (Ext aNone bindV caseOptV idealShadowTy letV
  liftPrimComp pkmAeadCt recvQTy sendQTy v)
open Computational.Proofs.SignalPqxdh.AtomicLift (AtomicIface aiAuthPrim aiPrfMk embedEnv embedTy
  embedVal embedVal_projVal projVal projVal_embedVal)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  authQueryAtomicTy roBothAvlTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (shadowArmC
  shadowInitC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (RSM5
  authM5StateTy evalRecvScheduleG3_7KC finishAuthM5RecvKC m5CorruptB m5GenOpkB m5GenSpkB
  m5InitPrin1KeyB m5RegisterB preparedM5RecvTy preparedM5SendTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH (shA)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend
  (ckAtomRebuildShadowE ckAtomSetMstE ckSendBaseArmC ckSendInitDslK ckSendKindInitC ckSendStTy
   evalRecvScheduleMkChalKC evalTypeARecvMkChalKC mkSendBaseArmC mkSendInitDslK mkSendKindInitC
   mkSendStTy slotOfSidTy syncCkSendShadowRespC syncMkSendShadowRespC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendH
  (ckSendArm_recvH ckSendArm_sendH ckSendKindFinishCH ckSendKindHandleCH ckSendKindInitCH
   ckSendLegRecvHC ckSendLegSendHC ckSendShadowStHTy finishPreparedSendMkChalHC mkSendArm_recvH
   mkSendArm_sendH mkSendKindHandleCH mkSendKindInitCH mkSendLegRecvHC mkSendLegSendHC
   mkSendShadowStHTy prfCkSend1KeyKindProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlot
  (m5SlotMetaTy m5SlotResLegTy prfCkRecvInitLegC prfCkRecvKindInitC prfMkRecvInitLegC
   prfMkRecvKindInitC slotBaseArmChalC slotBaseArmPrimC slotRoArmC slotRoRootArmC slotSyncMetaC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotH
  (ckRecvArm_recvH ckRecvArm_sendH m5SlotRecvChalClosedHC m5SlotRecvChalHC m5SlotRecvPrimClosedHC
   m5SlotRecvPrimHC m5SlotSendClosedHC m5SlotSendHC m5SlotShadowStHTy mkRecvArm_recvH
   mkRecvArm_sendH prfCkRecv1KeyKindProgH prfCkRecvKindFinishCH prfCkRecvKindHandleCH
   prfCkRecvKindInitCH prfMkRecvKindHandleCH prfMkRecvKindInitCH)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfDefs (canonM5CkRecvR canonM5CkSendR
  canonM5MkRecvR canonM5MkSendR)
open Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfStatsSend (ckSendH_inRange mkSendH_inRange)
open Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfStatsSlot (ckRecvH_inRange mkRecvH_inRange)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI reSampR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkResBase (gsupp_canonAuCk_init_to_raw_gen
  gsupp_canonAuCk_subset gsupp_raw_init_mk)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthLegWP (LegWP)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimHonestBase (HonestMkAns HonestPrimAns
  LegWPH RespFit encode_rdec_le_of_respFit eval_v_refl eval_v_step gsupp_canonAuMk_subset
  honest_aeadDec honest_aeadEnc honest_spqrInitSend legWP_bindV_triv legWP_caseOptV legWP_ite
  legWP_letE legWP_letU legWP_letas legWP_query pullMkDom_true)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimWP (MkLegWP mkLegWP_liftPrimComp
  mkLegWP_sound pullMkAns pullMkDom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampFixedVal clampIn1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthPTagInRange canonAuthPrimR tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach (RoBothAvlInv roBothAvlInv_empty)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfHonestBase (GsuppOK M5SchedResOK M5ShadowInv
  M5StateInv PreparedM5RecvOK PreparedM5SendOK eval_m5RoCacheE eval_m5RootRoCacheE
  honest_aeadEnc_len_ge legWPH_sound legWP_bindV legWP_evalRecvScheduleG3_7KC
  legWP_evalSlotRecvSchedPreKC legWP_finishAuthM5RecvKC legWP_finishAuthM5SendNoPHC
  legWP_finishPreparedSendCkHC legWP_finishUnifSendHC legWP_m5CorruptB legWP_m5GenOpkB
  legWP_m5GenSpkB legWP_m5InitPrin1KeyB legWP_m5RegisterB legWP_prepareAuthM5RecvHC
  legWP_prepareAuthM5SendHC legWP_sampleCkG3_7KC legWP_sampleCkSendKC m5CkSendHonSt m5MkSendHonSt
  m5SlotHonSt m5StateInv_empty m5StateInv_persistPreparedSend respFit_aRecvUnfresh)

attribute [local instance] propDecidable

/-! ## §4. Structural `projVal` Splitters & Arm-Specific `LegWPH` / `MkLegWP` Lemmas -/

section ArmLegWPH

private theorem projVal_prod (a b : Ty pqSig) (x : (embedTy (.prod a b)).denote) :
    projVal (.prod a b) x = (projVal a x.1, projVal b x.2) := rfl

private theorem projVal_ckSendSt (x : (embedTy ckSendStTy).denote) :
    projVal ckSendStTy x =
      (x.1, (x.2.1, (x.2.2.1, ((x.2.2.2.1.1, x.2.2.2.1.2), projVal authM5StateTy x.2.2.2.2)))) := rfl

private theorem projVal_mkSendSt (x : (embedTy mkSendStTy).denote) :
    projVal mkSendStTy x =
      (x.1, (x.2.1, (x.2.2.1, (projVal slotOfSidTy x.2.2.2.1, projVal authM5StateTy x.2.2.2.2)))) := rfl

private theorem mkLegWP_letV {Γ : List (Ty pqSig)} {a b : Ty pqSig} (e : Expr pqxdhOps Γ a)
    (k : Var (a :: Γ) a → Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface (a :: Γ) b)
    (ρ : Env Γ) {P : b.denote → Prop} (val : a.denote) (hval : e.eval ρ = val)
    (hk : MkLegWP (pullMkAns HonestMkAns) (pullMkDom (fun _ _ => True)) (k .zero) (.cons val ρ) P) :
    MkLegWP (pullMkAns HonestMkAns) (pullMkDom (fun _ _ => True)) (letV e k) ρ P := by
  dsimp only [letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, MkLegWP]; rwa [hval]

private theorem mkLegWP_bindV {Γ : List (Ty pqSig)} {a b : Ty pqSig}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface Γ a)
    (k : Var (a :: Γ) a → Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface (a :: Γ) b)
    {ρ : Env Γ} (Q : a.denote → Prop) {P : b.denote → Prop}
    (hc : MkLegWP (pullMkAns HonestMkAns) (pullMkDom (fun _ _ => True)) c ρ Q)
    (hk : ∀ x : a.denote, Q x →
      MkLegWP (pullMkAns HonestMkAns) (pullMkDom (fun _ _ => True)) (k .zero) (.cons x ρ) P) :
    MkLegWP (pullMkAns HonestMkAns) (pullMkDom (fun _ _ => True)) (bindV c k) ρ P :=
  Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimWP.MkLegWP.mono c hk hc

private theorem mkLegWP_ite {Γ : List (Ty pqSig)} {a : Ty pqSig}
    {b : Expr pqxdhOps Γ .bool}
    {ct cf : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface Γ a}
    {ρ : Env Γ} {P : a.denote → Prop}
    (ht : b.eval ρ = true → MkLegWP (pullMkAns HonestMkAns) (pullMkDom (fun _ _ => True)) ct ρ P)
    (hf : b.eval ρ = false → MkLegWP (pullMkAns HonestMkAns) (pullMkDom (fun _ _ => True)) cf ρ P) :
    MkLegWP (pullMkAns HonestMkAns) (pullMkDom (fun _ _ => True)) (.ite b ct cf) ρ P := by
  dsimp only [MkLegWP]; cases hb : b.eval ρ with
  | true => simp only [ite_true]; exact ht hb
  | false => simp only [Bool.false_eq_true, ite_false]; exact hf hb

private theorem mkLegWP_caseOptV {Γ : List (Ty pqSig)} {a b : Ty pqSig}
    {e : Expr pqxdhOps Γ (.opt a)}
    {cn : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface Γ b}
    {cs : Var (a :: Γ) a → Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface (a :: Γ) b}
    {ρ : Env Γ} {P : b.denote → Prop}
    (hn : e.eval ρ = none → MkLegWP (pullMkAns HonestMkAns) (pullMkDom (fun _ _ => True)) cn ρ P)
    (hs : ∀ x, e.eval ρ = some x →
      MkLegWP (pullMkAns HonestMkAns) (pullMkDom (fun _ _ => True)) (cs .zero) (.cons x ρ) P) :
    MkLegWP (pullMkAns HonestMkAns) (pullMkDom (fun _ _ => True)) (caseOptV e cn cs) ρ P := by
  dsimp only [caseOptV, MkLegWP]; cases he : e.eval ρ with
  | none => exact hn he
  | some x => exact hs x he

private theorem mkLegWP_liftPrim {Γ : List (Ty pqSig)} {a : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ a) (ρ : Env Γ) {P : a.denote → Prop}
    (h : LegWPH c ρ P) :
    MkLegWP (pullMkAns HonestMkAns) (pullMkDom (fun _ _ => True))
      (liftPrimComp (C := msgKeyPrfOracle) c) ρ P := by
  rw [pullMkDom_true]; exact mkLegWP_liftPrimComp _ _ _ h

private theorem mkLegWP_triv {Γ : List (Ty pqSig)} {a : Ty pqSig}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface Γ a) (ρ : Env Γ) :
    MkLegWP (pullMkAns HonestMkAns) (pullMkDom (fun _ _ => True)) c ρ (fun _ => True) := by
  rw [pullMkDom_true]
  induction c with
  | ret _ => trivial
  | sample _ _ => exact fun _ _ => trivial
  | query _ _ => exact ⟨trivial, fun _ _ => trivial⟩
  | bind c k ihc ihk =>
      exact Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimWP.MkLegWP.mono c
        (fun x _ => ihk (.cons x ρ)) (ihc ρ)
  | ite b c d ihc ihd => dsimp only [MkLegWP]; split_ifs <;> [exact ihc ρ; exact ihd ρ]
  | caseOpt e n s ihn ihs => dsimp only [MkLegWP]; cases e.eval ρ <;> [exact ihn ρ; exact ihs (.cons _ ρ)]
  | caseSum e l r ihl ihr => dsimp only [MkLegWP]; cases e.eval ρ <;> [exact ihl (.cons _ ρ); exact ihr (.cons _ ρ)]
  | findM _ _ _ ih => exact ⟨fun x _ => ih (.cons x ρ), trivial, fun _ _ => trivial⟩
  | anyM _ _ _ ih => exact ⟨fun x _ => ih (.cons x ρ), trivial, trivial⟩
  | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih => exact ⟨fun x _ => ih (.cons x ρ), fun _ => trivial⟩
  | iter _ _ _ ih => exact ⟨fun x => ih (.cons x ρ), fun _ => trivial⟩
  | foldM _ _ _ _ ih => exact ⟨fun x _ acc => ih (.cons x (.cons acc ρ)), fun _ => trivial⟩

private theorem legWP_ckSendLegSendHC {S : Setup} {K_on K_ro : ℕ} {opk : Bool}
    (s0 : ckSendStTy.denote) (x0 : sendQTy.denote) (sh0 : idealShadowTy.denote) (q : AuthQuery S)
    (hq : (∃ u i bu, q = .sendOPK u i bu x0.2.2.2.1 x0.2.2.2.2) ∨
          (∃ u i bu, q = .sendNoOPK u i bu x0.2.2.2.1 x0.2.2.2.2))
    (hChal : s0.2.2.2.1.1.length ≤ 32 ∧ s0.2.2.2.1.2.length ≤ 32)
    (hM : M5StateInv s0.2.2.2.2) (hSh : M5ShadowInv sh0) :
    LegWPH (ckSendLegSendHC S K_on K_ro opk) (.cons ((s0, x0), sh0) .nil)
      (fun rs => RespFit q rs.1.1 ∧
        (rs.1.2.2.2.2.1.1.length ≤ 32 ∧ rs.1.2.2.2.2.1.2.length ≤ 32) ∧
        M5StateInv rs.1.2.2.2.2.2 ∧ M5ShadowInv rs.2) := by
  unfold ckSendLegSendHC
  refine legWP_letas s0 rfl <| legWP_letas x0 rfl <| legWP_letas sh0 rfl <|
    legWP_letas s0.1 rfl <| legWP_letas s0.2.1 (by simp only [eval_v_step, eval_v_refl, Expr.eval, Env.get]) <|
    legWP_letas s0.2.2.1 (by simp only [eval_v_step, eval_v_refl, Expr.eval, Env.get]) <|
    legWP_letas s0.2.2.2.1 (by simp only [eval_v_step, eval_v_refl, Expr.eval, Env.get]) <|
    legWP_letas s0.2.2.2.2 (by simp only [eval_v_step, eval_v_refl, Expr.eval, Env.get]) <|
    legWP_letas (s0.2.2.1 + 1) (by simp only [eval_v_step, eval_v_refl, Expr.eval, Env.get]) <|
    legWP_letas (s0.1, (s0.2.1, (s0.2.2.1 + 1, (s0.2.2.2.1, s0.2.2.2.2))))
      (by simp only [eval_v_step, eval_v_refl, Expr.eval, Env.get]) <|
    legWP_letU fun _ =>
    legWP_ite (fun _ => by dsimp only [LegWPH, LegWP, Expr.eval, v, Ext.wk, Env.get]; exact ⟨trivial, hChal, hM, hSh⟩) fun _ =>
    legWP_bindV _ _ _
      (Q := fun p? => ∀ p, p? = some p → PreparedM5SendOK q p)
      (legWP_prepareAuthM5SendHC true opk _ _ _ _ q
        (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hq)
        (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hM)
        (fun _ h => by cases h) fun p hp _ he => by cases he; exact hp)
      fun p? hp? =>
        legWP_caseOptV (fun _ => by dsimp only [LegWPH, LegWP, Expr.eval, v, Ext.wk, Env.get]; exact ⟨trivial, hChal, hM, hSh⟩) fun p hp0 =>
          have hp := hp? p (by dsimp only [v, Ext.wk, Expr.eval, Env.get] at hp0; exact hp0)
          legWP_bindV _ _ _
            (Q := fun (ckPair : Bytes × Bytes) => ckPair.1.length ≤ 32 ∧ ckPair.2.length ≤ 32)
            (legWP_sampleCkSendKC _ _ _ _ _
              (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hChal)
              fun _ h => h)
            fun ckPair hCk =>
              legWP_bindV _ _ _
                (Q := fun (res : RSM5.denote × idealShadowTy.denote) => RespFit q res.1.1 ∧ M5StateInv res.1.2 ∧ M5ShadowInv res.2)
                (legWP_finishPreparedSendCkHC _ _ _ _ _ q
                  (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hp)
                  (by dsimp only [v, Ext.wk, Expr.eval, Env.get]; exact hCk)
                  (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hM)
                  (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hSh)
                  fun _ h => h)
                fun res hres => by dsimp only [LegWPH, LegWP, Expr.eval, v, Ext.wk, Env.get]; exact ⟨hres.1, hChal, hres.2.1, hres.2.2⟩

private theorem legWP_ckSendLegRecvHC {S : Setup} {K_on K_ro : ℕ} {opk : Bool}
    (mst0 : authM5StateTy.denote) (x0 : recvQTy.denote) (sh0 : idealShadowTy.denote)
    (q : AuthQuery S) (msg0 : PreKeyMsg) (hMsg : x0.2.2.2 = preKeyMsgV msg0)
    (hq : (∃ u j o, q = .recvOPK u j o msg0) ∨ (∃ u j l, q = .recvNoOPK u j l msg0))
    (hM : M5StateInv mst0) (hSh : M5ShadowInv sh0) :
    LegWPH (ckSendLegRecvHC S K_on K_ro opk) (.cons ((mst0, x0), sh0) .nil)
      (fun rs => RespFit q rs.1.1 ∧ M5StateInv rs.1.2 ∧ M5ShadowInv rs.2) := by
  unfold ckSendLegRecvHC
  refine legWP_letas mst0 rfl <| legWP_letas x0 rfl <| legWP_letas sh0 rfl <|
    legWP_bindV _ _ _
      (Q := fun p? => ∀ p, p? = some p → PreparedM5RecvOK msg0 p)
      (legWP_prepareAuthM5RecvHC true opk _ _ _ _ msg0
        (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hMsg)
        (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hM)
        (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hSh)
        (fun _ h => by cases h) fun p hp _ he => by cases he; exact hp)
      fun p? hp? =>
        legWP_caseOptV (fun _ => by dsimp only [LegWPH, LegWP, Expr.eval, v, Ext.wk, Env.get]; exact ⟨trivial, hM, hSh⟩) fun p hp0 =>
          have hp := hp? p (by dsimp only [v, Ext.wk, Expr.eval, Env.get] at hp0; exact hp0)
          legWP_letE fun mstDec hmstDec =>
          legWP_bindV _ _ _
            (legWP_evalRecvScheduleG3_7KC _ _ _ q msg0 hq
              (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hp)
              (by dsimp only [v, Ext.wk, Expr.eval, Env.get]; rw [hmstDec]; exact hM.2))
            fun sr hsr =>
              legWP_letE fun tag htag =>
                legWP_bindV _ _ _
                  (Q := fun (res : RSM5.denote) => RespFit q res.1 ∧ M5StateInv res.2)
                  (legWP_finishAuthM5RecvKC true _ _ _ q
                    (by dsimp only [v, Ext.wk, Expr.eval, Env.get]; rw [htag]; exact hp.2.2.2.2)
                    (by dsimp only [v, Ext.wk, Expr.eval, Env.get]; exact hsr)
                    fun _ h => h)
                  fun res hres => by dsimp only [LegWPH, LegWP, Expr.eval, v, Ext.wk, Env.get]; exact ⟨hres.1, hres.2, hSh⟩

private theorem legWP_m5SlotSendClosedHC {S : Setup} {K_on K_ro : ℕ} {opk : Bool}
    (mst0 : authM5StateTy.denote) (meta0 : m5SlotMetaTy.denote)
    (x0 : sendQTy.denote) (sh0 : idealShadowTy.denote) (q : AuthQuery S)
    (hq : (∃ u i bu, q = .sendOPK u i bu x0.2.2.2.1 x0.2.2.2.2) ∨
          (∃ u i bu, q = .sendNoOPK u i bu x0.2.2.2.1 x0.2.2.2.2))
    (hM : M5StateInv mst0) (hSh : M5ShadowInv sh0) :
    LegWPH (m5SlotSendClosedHC S K_on K_ro opk) (.cons (((mst0, meta0), x0), sh0) .nil)
      (fun rs => RespFit q rs.1.1.1 ∧ M5StateInv rs.1.1.2 ∧ M5ShadowInv rs.2) := by
  unfold m5SlotSendClosedHC m5SlotSendHC
  refine legWP_letas mst0 rfl <| legWP_letas meta0 rfl <| legWP_letas x0 rfl <|
    legWP_letas sh0 rfl <| legWP_letU fun _ =>
    legWP_ite (fun _ => by dsimp only [LegWPH, LegWP, Expr.eval, v, Ext.wk, Env.get]; exact ⟨trivial, hM, hSh⟩) fun _ =>
    legWP_bindV _ _ _
      (Q := fun p? => ∀ p, p? = some p → PreparedM5SendOK q p)
      (legWP_prepareAuthM5SendHC false opk _ _ _ _ q
        (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hq)
        (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hM)
        (fun _ h => by cases h) fun p hp _ he => by cases he; exact hp)
      fun p? hp? =>
        legWP_caseOptV (fun _ => by dsimp only [LegWPH, LegWP, Expr.eval, v, Ext.wk, Env.get]; exact ⟨trivial, hM, hSh⟩) fun p hp0 =>
          have hp := hp? p (by dsimp only [v, Ext.wk, Expr.eval, Env.get] at hp0; exact hp0)
          legWP_ite (fun _ => by dsimp only [LegWPH, LegWP, Expr.eval, v, Ext.wk, Env.get]; exact ⟨trivial, hM, hSh⟩) fun _ =>
            legWP_letU fun _ =>
              legWP_bindV _ _ _
                (Q := fun (r : (RSM5.denote × List Bytes) × idealShadowTy.denote) =>
                  RespFit q r.1.1.1 ∧ M5StateInv r.1.1.2 ∧ M5ShadowInv r.2)
                (legWP_finishUnifSendHC _ _ _ _ _ q
                  (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hp)
                  (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hM)
                  (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hSh)
                  fun _ h => h)
                fun r hr => by dsimp only [LegWPH, LegWP, Expr.eval, v, Ext.wk, Env.get]; exact ⟨hr.1, hr.2.1, hr.2.2⟩

private theorem legWP_m5SlotRecvPrimClosedHC {S : Setup} {K_on K_ro : ℕ} {opk : Bool}
    (mst0 : authM5StateTy.denote) (meta0 : m5SlotMetaTy.denote)
    (x0 : recvQTy.denote) (sh0 : idealShadowTy.denote)
    (q : AuthQuery S) (msg0 : PreKeyMsg) (hMsg : x0.2.2.2 = preKeyMsgV msg0)
    (hq : (∃ u j o, q = .recvOPK u j o msg0) ∨ (∃ u j l, q = .recvNoOPK u j l msg0))
    (hM : M5StateInv mst0) (hSh : M5ShadowInv sh0) :
    LegWPH (m5SlotRecvPrimClosedHC S K_on K_ro opk) (.cons (((mst0, meta0), x0), sh0) .nil)
      (fun rs => RespFit q rs.1.1.1 ∧ M5StateInv rs.1.1.2 ∧ M5ShadowInv rs.2) := by
  unfold m5SlotRecvPrimClosedHC m5SlotRecvPrimHC
  refine legWP_letas mst0 rfl <| legWP_letas meta0 rfl <| legWP_letas x0 rfl <|
    legWP_letas sh0 rfl <|
    legWP_bindV _ _ _
      (Q := fun p? => ∀ p, p? = some p → PreparedM5RecvOK msg0 p)
      (legWP_prepareAuthM5RecvHC false opk _ _ _ _ msg0
        (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hMsg)
        (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hM)
        (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hSh)
        (fun _ h => by cases h) fun p hp _ he => by cases he; exact hp)
      fun p? hp? =>
        legWP_caseOptV (fun _ => by dsimp only [LegWPH, LegWP, Expr.eval, v, Ext.wk, Env.get]; exact ⟨trivial, hM, hSh⟩) fun p hp0 =>
          have hp := hp? p (by dsimp only [v, Ext.wk, Expr.eval, Env.get] at hp0; exact hp0)
          legWP_bindV _ _ _
            (legWP_evalSlotRecvSchedPreKC _ _ _ _ q msg0 hq
              (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hp)
              (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hM.2))
            fun pre? hpre =>
              legWP_caseOptV (fun _ => by dsimp only [LegWPH, LegWP, Expr.eval, v, Ext.wk, Env.get]; exact ⟨trivial, hM, hSh⟩) fun pre hpre0 =>
                legWP_letE fun sr hsr => legWP_letU fun _ => legWP_letU fun _ =>
                legWP_bindV_triv _ fun _ => legWP_letE fun tag htag =>
                  legWP_bindV _ _ _
                    (Q := fun (fin : RSM5.denote) => RespFit q fin.1 ∧ M5StateInv fin.2)
                    (legWP_finishAuthM5RecvKC false _ _ _ q
                      (by dsimp only [v, Ext.wk, Expr.eval, Env.get]; rw [htag]; exact hp.2.2.2.2)
                      (by dsimp only [v, Ext.wk, Expr.eval, Env.get]; rw [hsr]
                          exact hpre pre (by dsimp only [v, Ext.wk, Expr.eval, Env.get] at hpre0; exact hpre0))
                      fun _ h => h)
                    fun fin hfin => by dsimp only [LegWPH, LegWP, Expr.eval, v, Ext.wk, Env.get]; exact ⟨hfin.1, hfin.2, hSh⟩

private theorem mkLegWP_m5SlotRecvChalClosedHC {S : Setup} {K_on K_ro : ℕ} {opk : Bool}
    (mst0 : authM5StateTy.denote) (meta0 : m5SlotMetaTy.denote)
    (x0 : recvQTy.denote) (sh0 : idealShadowTy.denote)
    (q : AuthQuery S) (msg0 : PreKeyMsg) (hMsg : x0.2.2.2 = preKeyMsgV msg0)
    (hq : (∃ u j o, q = .recvOPK u j o msg0) ∨ (∃ u j l, q = .recvNoOPK u j l msg0))
    (hM : M5StateInv mst0) (hSh : M5ShadowInv sh0) :
    MkLegWP (pullMkAns HonestMkAns) (pullMkDom (fun _ _ => True))
      (m5SlotRecvChalClosedHC S K_on K_ro opk) (.cons (((mst0, meta0), x0), sh0) .nil)
      (fun rs => RespFit q rs.1.1.1 ∧ M5StateInv rs.1.1.2 ∧ M5ShadowInv rs.2) := by
  unfold m5SlotRecvChalClosedHC m5SlotRecvChalHC
  refine mkLegWP_letV _ _ _ mst0 rfl <| mkLegWP_letV _ _ _ meta0 rfl <|
    mkLegWP_letV _ _ _ x0 rfl <| mkLegWP_letV _ _ _ sh0 rfl <|
    mkLegWP_bindV _ _ (fun (p? : Option preparedM5RecvTy.denote) => ∀ p, p? = some p → PreparedM5RecvOK msg0 p)
      (mkLegWP_liftPrim _ _ (legWP_prepareAuthM5RecvHC false opk _ _ _ _ msg0
        (by simpa [Env.get] using hMsg) (by simpa [Env.get] using hM)
        (by simpa [Env.get] using hSh) (fun _ h => by cases h)
        fun p hp _ he => by cases he; exact hp))
      fun p? hp? =>
        mkLegWP_caseOptV
          (fun _ => by dsimp only [MkLegWP, Expr.eval, v, Ext.wk, Env.get]; exact ⟨trivial, hM, hSh⟩)
          fun p hp0 =>
          have hp := hp? p (by dsimp only [v, Ext.wk, Expr.eval, Env.get] at hp0; exact hp0)
          mkLegWP_bindV _ _ (fun pre? => ∀ pre, pre? = some pre → M5SchedResOK q pre.1)
            (mkLegWP_liftPrim _ _ (legWP_evalSlotRecvSchedPreKC _ _ _ _ q msg0 hq
              (by simpa [Env.get] using hp) (by simpa [Env.get] using hM.2)))
            fun pre? hpre? =>
              mkLegWP_caseOptV
                (fun _ => by dsimp only [MkLegWP, Expr.eval, v, Ext.wk, Env.get]; exact ⟨trivial, hM, hSh⟩)
                fun pre hpre0 =>
                  have hsr := hpre? pre (by dsimp only [v, Ext.wk, Expr.eval, Env.get] at hpre0; exact hpre0)
                  mkLegWP_letV _ _ _ pre.1 rfl <| mkLegWP_letV _ _ _ pre.2.1 rfl <|
                    mkLegWP_letV _ _ _ pre.2.2 rfl <|
                    mkLegWP_bindV _ _ (fun _ => True) (mkLegWP_triv _ _) fun _ _ =>
                    mkLegWP_letV _ _ _ p.2.2.2.2.2.2.2.2.2.2.2 (by simp [Expr.eval]) <|
                    mkLegWP_bindV _ _ (fun (fin : RSM5.denote) => RespFit q fin.1 ∧ M5StateInv fin.2)
                      (mkLegWP_liftPrim _ _ (legWP_finishAuthM5RecvKC false _ _ _ q
                        (by simpa [Expr.eval, eval_v_step, eval_v_refl, Env.get] using hp.2.2.2.2)
                        (by dsimp only [v, Ext.wk, Expr.eval, Env.get]; exact hsr) fun fin hfin => hfin))
                      fun fin hfin => by dsimp only [MkLegWP, Expr.eval, v, Ext.wk, Env.get]; exact ⟨hfin.1, hfin.2, hSh⟩

set_option linter.unusedSimpArgs false in
private theorem mkLegWP_finishPreparedSendMkChalHC {S : Setup}
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List (Ty pqSig)}
    (sV : Var Γ₁ mkSendStTy) (pV : Var Γ₂ preparedM5SendTy)
    (mkSeedV : Var Γ₃ (B 32)) (ck1V : Var Γ₄ (B 32)) (shV : Var Γ₅ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (ρ : Env Δ) (q : AuthQuery S)
    (hp : PreparedM5SendOK q ((v pV).eval ρ))
    (hCk : ((v ck1V).eval ρ).length ≤ 32)
    (hM : M5StateInv ((v sV).eval ρ).2.2.2.2)
    (hSh : M5ShadowInv ((v shV).eval ρ)) :
    MkLegWP (pullMkAns HonestMkAns) (pullMkDom (fun _ _ => True))
      (finishPreparedSendMkChalHC sV pV mkSeedV ck1V shV) ρ
      (fun rs => RespFit q rs.1.1 ∧ M5StateInv rs.1.2.2.2.2.2 ∧ M5ShadowInv rs.2) := by
  set s0 := (v sV).eval ρ
  set p0 := (v pV).eval ρ
  set ck1 := (v ck1V).eval ρ
  set sh0 := (v shV).eval ρ
  unfold finishPreparedSendMkChalHC
  refine mkLegWP_letV _ _ _ s0.1 rfl <|
    mkLegWP_letV _ _ _ s0.2.1 (by simp only [eval_v_step, Expr.eval]; rfl) <|
    mkLegWP_letV _ _ _ s0.2.2.1 (by simp only [eval_v_step, Expr.eval]; rfl) <|
    mkLegWP_letV _ _ _ s0.2.2.2.1 (by simp only [eval_v_step, Expr.eval]; rfl) <|
    mkLegWP_letV _ _ _ s0.2.2.2.2 (by simp only [eval_v_step, Expr.eval]; rfl) <|
    mkLegWP_letV _ _ _ (s0.2.2.1 + 1) (by simp only [eval_v_step, eval_v_refl, Expr.eval, Env.get]) <|
    mkLegWP_bindV _ _ (fun (sp? : Option (Bytes × Option Bytes × Bytes)) => ∀ sp, sp? = some sp → sp.2.2.length ≤ 8192)
      (mkLegWP_liftPrim _ _ ⟨trivial, fun y hsp ⟨a, b, c⟩ hsp0 =>
        honest_spqrInitSend hsp
          (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hp.2.2.2.2.2.2.2.2.1.2.2)
          (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hp.2.2.2.2.2.2.2.1) hsp0⟩)
      fun sp? hsp? =>
        mkLegWP_caseOptV
          (fun _ => by
            dsimp only [MkLegWP, Expr.eval, v, Ext.wk, Env.get]
            refine ⟨trivial, ?_, hSh⟩
            exact m5StateInv_persistPreparedSend _ _ _
              (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hM)
              (by simpa only [Expr.eval, Env.get, p0, v] using hp))
          fun sp hsp0 =>
          have hpq := hsp? sp (by dsimp only [v, Ext.wk, Expr.eval, Env.get] at hsp0; exact hsp0)
          mkLegWP_letV _ _ _ sp.2.1 rfl <|
            mkLegWP_letV _ _ _ sp.2.2 (by simp only [eval_v_step, eval_v_refl, Expr.eval, Env.get]) <|
            mkLegWP_letV _ _ _ p0.2.2.2.1.2.1 (by simp only [eval_v_step, eval_v_refl, Expr.eval, Env.get]; rfl) <|
            mkLegWP_bindV _ _ (fun _ => True) (mkLegWP_triv _ _) fun mk _ =>
            mkLegWP_letV _ _ _ _ rfl <|
            mkLegWP_bindV _ _
              (fun (ct : Bytes) => ct.length ≤ p0.2.2.2.2.2.1.1.length + 24 ∧ p0.2.2.2.2.2.2.2.2.2.1.length ≤ ct.length)
              (mkLegWP_liftPrim _ _ ⟨trivial, fun ct hct =>
                ⟨by have h0 := honest_aeadEnc hct
                    simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get, p0, hp.2.2.1] using h0,
                 by have h0 := honest_aeadEnc_len_ge hct
                    simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using h0⟩⟩)
              fun ct ⟨hCtLe, hCtGe⟩ =>
            mkLegWP_bindV _ _ (fun (out : RSM5.denote × idealShadowTy.denote) =>
                RespFit q out.1.1 ∧ M5StateInv out.1.2 ∧ M5ShadowInv out.2)
              (mkLegWP_liftPrim _ _ (legWP_finishAuthM5SendNoPHC _ _ _ _ _ _ _ _ _ _ _ _ q
                (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hp)
                (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hM)
                (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hSh)
                (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hCk)
                (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hpq)
                (by dsimp only [v, Ext.wk, Expr.eval, Env.get]; exact hCtLe)
                (by dsimp only [v, Ext.wk, Expr.eval, Env.get]; exact hCtGe)
                fun out h => h))
              fun rsh hrsh => mkLegWP_letV _ _ _ _ rfl (by dsimp only [MkLegWP, Expr.eval, v, Ext.wk, Env.get]; exact ⟨hrsh.1, hrsh.2.1, hrsh.2.2⟩)

private theorem mkLegWP_mkSendLegSendHC {S : Setup} {K_on K_ro : ℕ} {opk : Bool}
    (s0 : mkSendStTy.denote) (x0 : sendQTy.denote) (sh0 : idealShadowTy.denote) (q : AuthQuery S)
    (hq : (∃ u i bu, q = .sendOPK u i bu x0.2.2.2.1 x0.2.2.2.2) ∨
          (∃ u i bu, q = .sendNoOPK u i bu x0.2.2.2.1 x0.2.2.2.2))
    (hM : M5StateInv s0.2.2.2.2) (hSh : M5ShadowInv sh0) :
    MkLegWP (pullMkAns HonestMkAns) (pullMkDom (fun _ _ => True))
      (mkSendLegSendHC S K_on K_ro opk) (.cons ((s0, x0), sh0) .nil)
      (fun rs => RespFit q rs.1.1 ∧ M5StateInv rs.1.2.2.2.2.2 ∧ M5ShadowInv rs.2) := by
  unfold mkSendLegSendHC
  refine mkLegWP_letV _ _ _ s0 rfl <| mkLegWP_letV _ _ _ x0 rfl <| mkLegWP_letV _ _ _ sh0 rfl <|
    mkLegWP_letV _ _ _ s0.1 rfl <|
    mkLegWP_letV _ _ _ s0.2.1 (by simp only [eval_v_step, eval_v_refl, Expr.eval, Env.get]) <|
    mkLegWP_letV _ _ _ s0.2.2.1 (by simp only [eval_v_step, eval_v_refl, Expr.eval, Env.get]) <|
    mkLegWP_letV _ _ _ s0.2.2.2.1 (by simp only [eval_v_step, eval_v_refl, Expr.eval, Env.get]) <|
    mkLegWP_letV _ _ _ s0.2.2.2.2 (by simp only [eval_v_step, eval_v_refl, Expr.eval, Env.get]) <|
    mkLegWP_letV _ _ _ (s0.2.2.1 + 1) (by simp only [eval_v_step, eval_v_refl, Expr.eval, Env.get]) <|
    mkLegWP_letV _ _ _ (s0.1, (s0.2.1, (s0.2.2.1 + 1, (s0.2.2.2.1, s0.2.2.2.2))))
      (by simp only [eval_v_step, eval_v_refl, Expr.eval, Env.get]) <|
    mkLegWP_letV _ _ _ x0.2.2.1 (by simp only [eval_v_step, eval_v_refl, Expr.eval, Env.get]) <|
    mkLegWP_ite
      (fun _ => by dsimp only [MkLegWP, Expr.eval, v, Ext.wk, Env.get]; exact ⟨trivial, hM, hSh⟩)
      fun _ =>
      mkLegWP_bindV _ _ (fun (p? : Option preparedM5SendTy.denote) => ∀ p, p? = some p → PreparedM5SendOK q p)
        (mkLegWP_liftPrim _ _ (legWP_prepareAuthM5SendHC true opk _ _ _ _ q
          (by simpa [Expr.eval, Env.get] using hq) (by simpa [Env.get] using hM)
          (fun _ h => by cases h) fun p hp _ he => by cases he; exact hp))
        fun p? hp? =>
          mkLegWP_caseOptV
            (fun _ => by dsimp only [MkLegWP, Expr.eval, v, Ext.wk, Env.get]; exact ⟨trivial, hM, hSh⟩)
            fun p hp0 =>
            have hp := hp? p (by dsimp only [v, Ext.wk, Expr.eval, Env.get] at hp0; exact hp0)
            mkLegWP_letV _ _ _ p.2.2.2.1.2.1 (by simp only [eval_v_refl, Expr.eval, Env.get]) <|
              mkLegWP_letV _ _ _ p.2.2.2.2.2.2.2.2.1.2 (by simp only [eval_v_step, eval_v_refl, Expr.eval, Env.get]) <|
              mkLegWP_bindV _ _ (fun (ck : Bytes × Bytes) => ck.1.length ≤ 32 ∧ ck.2.length ≤ 32)
                (mkLegWP_liftPrim _ _ (legWP_sampleCkG3_7KC _ _ _ fun ck h => h))
                fun ck hCk =>
              mkLegWP_letV _ _ _ ck.1 rfl <|
              mkLegWP_letV _ _ _ ck.2 (by simp only [eval_v_step, eval_v_refl, Expr.eval, Env.get]) <|
              mkLegWP_finishPreparedSendMkChalHC _ _ _ _ _ _ q
                (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hp)
                (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hCk.2)
                (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hM)
                (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hSh)

private theorem mkLegWP_evalRecvScheduleMkChalKC {S : Setup} {K_on K_ro : ℕ}
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)}
    (idxV : Var Γ₁ .nat) (slotsV : Var Γ₂ slotOfSidTy)
    (mstV : Var Γ₃ authM5StateTy) (pV : Var Γ₄ preparedM5RecvTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    (ρ : Env Δ) (q : AuthQuery S) (msg0 : PreKeyMsg)
    (hq : (∃ u j o, q = .recvOPK u j o msg0) ∨ (∃ u j l, q = .recvNoOPK u j l msg0))
    (hp : PreparedM5RecvOK msg0 ((v pV).eval ρ))
    (hM : M5StateInv ((v mstV).eval ρ)) :
    MkLegWP (pullMkAns HonestMkAns) (pullMkDom (fun _ _ => True))
      (evalRecvScheduleMkChalKC K_on K_ro idxV slotsV mstV pV) ρ (M5SchedResOK q) := by
  set mst0 := (v mstV).eval ρ
  set p0 := (v pV).eval ρ
  have hCtEq : p0.2.2.2.2.2.2.1.2.2.2 = msg0.aeadCt := by rw [hp.2.1]; rfl
  unfold evalRecvScheduleMkChalKC
  refine mkLegWP_letV _ _ _ (p0.2.2.2.2.2.2.2.2.2.2.1, mst0.2) rfl <|
    mkLegWP_caseOptV
      (fun _ => mkLegWP_liftPrim _ _ (legWP_evalRecvScheduleG3_7KC _ _ _ q msg0 hq
        (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hp)
        (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hM.2)))
      fun sess hmat =>
      have hsOK := hp.2.2.2.1 sess (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hmat)
      mkLegWP_ite
        (fun _ => by
          unfold evalTypeARecvMkChalKC
          refine mkLegWP_letV _ _ _ mst0.1.1 (by dsimp only [v, Ext.wk, Expr.eval, Env.get]; rfl) <|
            mkLegWP_bindV _ _ (fun _ => True) (mkLegWP_triv _ _) fun sp? _ =>
            mkLegWP_caseOptV
              (fun _ => by dsimp only [MkLegWP, Expr.eval, v, Ext.wk, Env.get]; exact ⟨(fun _ _ _ _ hc => by cases hc), hM.1.ro_ok, hM.1.root_ok, hM.2⟩)
              fun sp _ =>
              mkLegWP_letV _ _ _ sp.2 rfl <|
                mkLegWP_bindV _ _ (fun _ => True) (mkLegWP_triv _ _) fun mkPair _ =>
                mkLegWP_bindV _ _ (fun (pt? : Option Bytes) => ∀ pt, pt? = some pt → pt.length ≤ msg0.aeadCt.length)
                  (mkLegWP_liftPrim _ _ ⟨trivial, fun pt? hdec pt hpt0 => by
                    have h0 := honest_aeadDec hdec hpt0
                    simpa only [pkmAeadCt,
                      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.pmrMsg,
                      Expr.eval, eval_v_step, eval_v_refl, Env.get, p0, hCtEq] using h0⟩)
                  fun pt? hpt? =>
                    mkLegWP_caseOptV
                      (fun _ => by dsimp only [MkLegWP, Expr.eval, v, Ext.wk, Env.get]; exact ⟨(fun _ _ _ _ hc => by cases hc), hM.1.ro_ok, hM.1.root_ok, hM.2⟩)
                      fun pt hpt0 => by
                        dsimp only [MkLegWP, Expr.eval, v, Ext.wk, Env.get]
                        refine ⟨fun dk' rk' ck' pt' hc => ?_, hM.1.ro_ok, hM.1.root_ok, hM.2⟩
                        cases hc
                        exact respFit_aRecvUnfresh q msg0 hq hp.1 hsOK.1 hsOK.2.1 hsOK.2.2.1
                          (hpt? pt (by dsimp only [v, Ext.wk, Expr.eval, Env.get] at hpt0; exact hpt0)))
        (fun _ => mkLegWP_liftPrim _ _ (legWP_evalRecvScheduleG3_7KC _ _ _ q msg0 hq
          (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hp)
          (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hM.2)))

private theorem mkLegWP_mkSendLegRecvHC {S : Setup} {K_on K_ro : ℕ} {opk : Bool}
    (s0 : mkSendStTy.denote) (x0 : recvQTy.denote) (sh0 : idealShadowTy.denote)
    (q : AuthQuery S) (msg0 : PreKeyMsg) (hMsg : x0.2.2.2 = preKeyMsgV msg0)
    (hq : (∃ u j o, q = .recvOPK u j o msg0) ∨ (∃ u j l, q = .recvNoOPK u j l msg0))
    (hM : M5StateInv s0.2.2.2.2) (hSh : M5ShadowInv sh0) :
    MkLegWP (pullMkAns HonestMkAns) (pullMkDom (fun _ _ => True))
      (mkSendLegRecvHC S K_on K_ro opk) (.cons ((s0, x0), sh0) .nil)
      (fun rs => RespFit q rs.1.1 ∧ M5StateInv rs.1.2.2.2.2.2 ∧ M5ShadowInv rs.2) := by
  unfold mkSendLegRecvHC
  refine mkLegWP_letV _ _ _ s0 rfl <| mkLegWP_letV _ _ _ x0 rfl <| mkLegWP_letV _ _ _ sh0 rfl <|
    mkLegWP_letV _ _ _ s0.1 rfl <|
    mkLegWP_letV _ _ _ s0.2.1 (by simp only [eval_v_step, eval_v_refl, Expr.eval, Env.get]) <|
    mkLegWP_letV _ _ _ s0.2.2.1 (by simp only [eval_v_step, eval_v_refl, Expr.eval, Env.get]) <|
    mkLegWP_letV _ _ _ s0.2.2.2.1 (by simp only [eval_v_step, eval_v_refl, Expr.eval, Env.get]) <|
    mkLegWP_letV _ _ _ s0.2.2.2.2 (by simp only [eval_v_step, eval_v_refl, Expr.eval, Env.get]) <|
    mkLegWP_bindV _ _ (fun (p? : Option preparedM5RecvTy.denote) => ∀ p, p? = some p → PreparedM5RecvOK msg0 p)
      (mkLegWP_liftPrim _ _ (legWP_prepareAuthM5RecvHC true opk _ _ _ _ msg0
        (by simpa [Env.get] using hMsg) (by simpa [Env.get] using hM)
        (by simpa [Env.get] using hSh) (fun _ h => by cases h)
        fun p hp _ he => by cases he; exact hp))
      fun p? hp? =>
        mkLegWP_caseOptV
          (fun _ => by dsimp only [MkLegWP, Expr.eval, v, Ext.wk, Env.get]; exact ⟨trivial, hM, hSh⟩)
          fun p hp0 =>
          have hp := hp? p (by dsimp only [v, Ext.wk, Expr.eval, Env.get] at hp0; exact hp0)
          mkLegWP_bindV _ _ (M5SchedResOK q)
            (mkLegWP_evalRecvScheduleMkChalKC _ _ _ _ _ q msg0 hq
              (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hp)
              (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hM))
            fun sr hsr =>
            mkLegWP_letV _ _ _ p.2.2.2.2.2.2.2.2.2.2.2 (by simp only [eval_v_step, eval_v_refl, Expr.eval, Env.get]) <|
            mkLegWP_bindV _ _ (fun (res : RSM5.denote) => RespFit q res.1 ∧ M5StateInv res.2)
              (mkLegWP_liftPrim _ _ (legWP_finishAuthM5RecvKC true _ _ _ q
                (by simpa only [Expr.eval, eval_v_step, eval_v_refl, Env.get] using hp.2.2.2.2)
                (by dsimp only [v, Ext.wk, Expr.eval, Env.get]; exact hsr) fun res hres => hres))
              fun res hres => by dsimp only [MkLegWP, Expr.eval, v, Ext.wk, Env.get]; exact ⟨hres.1, hres.2, hSh⟩

end ArmLegWPH

/-! ## §5. Exported `stHon_init` & `stHon_step` for All 4 Audit-M5 PRF Arms -/

private theorem clampFixedVal_pb32_len (x : (@Ty.prod pqAtomicSig (PB 32) (PB 32)).denote) :
    (clampFixedVal (@Ty.prod pqAtomicSig (PB 32) (PB 32)) x).1.length ≤ 32 ∧
    (clampFixedVal (@Ty.prod pqAtomicSig (PB 32) (PB 32)) x).2.length ≤ 32 := by
  dsimp only [clampFixedVal]
  exact ⟨Nat.le_trans (List.length_take_le 32 x.1) le_rfl,
         Nat.le_trans (List.length_take_le 32 x.2) le_rfl⟩

private theorem gsupp_canonAuCk_handle_at_loc {S : Setup} {w : ℕ} (hw : 0 < w) {σ0 : Ty pqAtomicSig}
    {initC : Comp pqAtomicOps pqAuthPrimIface [@Ty.prod pqAtomicSig (PB 32) (PB 32)] (.prod .unit σ0)}
    {handleC : Comp pqAtomicOps pqAuthPrimIface [σ0, (authCodec S).Q] (.prod (authCodec S).R σ0)}
    {finishC : Comp pqAtomicOps pqAuthPrimIface [σ0, .bool] .bool}
    {R : CostedReduction pqAtomicOps pqAuthPrimIface (authSpec S) (authCodec S)
      (@Ty.prod pqAtomicSig (PB 32) (PB 32)) .unit .bool .bool}
    {C : CostedReduction pqAtomicOps (reSampI pqAuthPrimIface (pqBaseSampFn w hw)) (authSpec S) (authCodec S)
      (@Ty.prod pqAtomicSig (PB 32) (PB 32)) .unit .bool .bool}
    (hR_eq : R = { σ := σ0, init := initC, handle := handleC, finish := finishC })
    (hC : C = reSampR (pqBaseSampFn w hw) (canonAuthPrimR tightWidths (clampIn1 R)))
    (hQ : RedQueriesIn (AuthPTagInRange tightWidths) R)
    (P0 : σ0.denote → Prop) (P : C.σ.denote → Prop) (hP : HEq P P0) (t : AuthQuery S)
    (Q : (authCodec S).R.denote → Prop)
    (hH : ∀ s : σ0.denote, P0 s → ∀ vr ∈ gsupp pqAuthPrimIface HonestPrimAns
      (wireEval handleC (.cons s (.cons ((authCodec S).qenc t) .nil))), Q vr.1 ∧ P0 vr.2)
    (s : C.σ.denote) (hSt : P s) {vr : ((authCodec S).R.prod C.σ).denote}
    (hv : vr ∈ gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw)) HonestPrimAns
      (wireEval C.handle (.cons s (.cons ((authCodec S).qenc t) .nil)))) : Q vr.1 ∧ P vr.2 := by
  subst hC; subst hR_eq; cases hP
  exact hH s hSt vr (gsupp_canonAuCk_subset hw handleC hQ.handle (.cons s (.cons ((authCodec S).qenc t) .nil)) hv)

/-! ### Arm 1: `ckSend` (`canonM5CkSendR`) -/

private theorem ckSendInitCH_raw_honest (S : Setup) (b : QueryBudget)
    (x' : (@Ty.prod pqAtomicSig (PB 32) (PB 32)).denote)
    (hx' : x'.1.length ≤ 32 ∧ x'.2.length ≤ 32)
    (out : (Ty.unit.prod ckSendShadowStHTy).denote)
    (hout : out ∈ gsupp pqAuthPrimIface HonestPrimAns (wireEval (ckSendKindInitCH S b) (.cons x' .nil))) :
    m5CkSendHonSt out.2 := by
  unfold ckSendKindInitCH shadowInitC at hout
  obtain ⟨p, hp, hv1⟩ := mem_gsupp_bind hout
  rw [congrArg Prod.snd (mem_gsupp_pure hv1)]
  simp only [Expr.eval, Env.get]
  unfold ckSendKindInitC at hp
  obtain ⟨u0, hu0, hp'⟩ := mem_gsupp_bind hp
  have hp2 := mem_gsupp_pure hp'
  have hwp : LegWPH (ckSendInitDslK S b.q_total) (.cons (projVal (.prod (B 32) (B 32)) x') .nil)
      (fun q => (q.2.2.2.2.1.1.length ≤ 32 ∧ q.2.2.2.2.1.2.length ≤ 32) ∧ M5StateInv q.2.2.2.2.2) := by
    dsimp only [ckSendInitDslK, bindV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.samplePrim,
      LegWPH, LegWP, Expr.eval, Env.get, v]
    exact fun _ _ secb _ => ⟨hx', m5StateInv_empty secb⟩
  have hEnv : embedEnv (.cons (projVal (.prod (B 32) (B 32)) x') .nil) =
      Env.cons (t := embedTy (.prod (B 32) (B 32))) x' .nil :=
    congrArg (fun z => Env.cons (t := embedTy (.prod (B 32) (B 32))) z .nil)
      (embedVal_projVal (.prod (B 32) (B 32)) x')
  have hPost := legWPH_sound HonestPrimAns (ckSendInitDslK S b.q_total) _ hwp u0 (hEnv ▸ hu0)
  rw [congrArg Prod.snd hp2]
  exact ⟨hPost.1, hPost.2, fun _ h => False.elim (List.not_mem_nil h),
    0, 0, 0, roBothAvlInv_empty 0 (.cons u0 (.cons x' .nil))⟩

private theorem ckSendBaseArm_honest {S : Setup} {arg : Ty pqSig}
    (step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5)
    {n : ℕ} (hn : authWireMin ≤ n) (t : AuthQuery S) (ht : ((authGame S).encQ t).length ≤ n)
    (xv : (embedTy arg).denote) (s : ckSendShadowStHTy.denote) (qV : (authCodec S).Q.denote)
    (hSt : m5CkSendHonSt s)
    (hWP : LegWPH (letV (.fst (.var .zero)) fun m => letV (.snd (.var (.succ .zero))) fun x => step m x)
      (.cons (projVal authM5StateTy s.1.1.2.2.2.2, projVal arg xv) .nil)
      (fun rsm => RespFit t rsm.1 ∧ M5StateInv rsm.2)) :
    GsuppOK pqAuthPrimIface HonestPrimAns (shadowArmC (sh := shA) (ckSendBaseArmC S step))
      (.cons xv (.cons s (.cons qV .nil)))
      (fun vr => (BitCodec.encode ((authCodec S).rdec t vr.1)).length ≤ n ∧ m5CkSendHonSt vr.2) := by
  refine GsuppOK.shadowArmC
    (R := fun out => (BitCodec.encode ((authCodec S).rdec t out.1)).length ≤ n ∧ m5CkSendHonSt (out.2, s.2))
    ?_ (fun _ h => h)
  unfold ckSendBaseArmC
  refine GsuppOK.bind (GsuppOK.liftPrim1 _ _ _ (by
    dsimp only [Expr.eval, Env.get, Expr.v0, Expr.v1,
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend.ckAtomMstE]
    rw [projVal_prod]; exact hWP)) fun rsm hrsm => ?_
  rw [projVal_prod] at hrsm
  exact GsuppOK.ret ⟨encode_rdec_le_of_respFit hn t ht _ hrsm.1,
    hSt.1, hrsm.2, hSt.2.2.1, hSt.2.2.2⟩

private theorem ckSendArm_sendH_honest (S : Setup) (F : AuthKindFuels) (opk : Bool)
    {n : ℕ} (hn : authWireMin ≤ n) (t : AuthQuery S) (ht : ((authGame S).encQ t).length ≤ n)
    (x0 : sendQTy.denote) (s : ckSendShadowStHTy.denote) (qV : authQueryAtomicTy.denote)
    (hq : (∃ u i bu, t = .sendOPK u i bu x0.2.2.2.1 x0.2.2.2.2) ∨
          (∃ u i bu, t = .sendNoOPK u i bu x0.2.2.2.1 x0.2.2.2.2))
    (hSt : m5CkSendHonSt s) :
    GsuppOK pqAuthPrimIface HonestPrimAns (ckSendArm_sendH S F opk)
      (.cons (embedVal sendQTy x0) (.cons s (.cons qV .nil)))
      (fun vr => (BitCodec.encode ((authCodec S).rdec t vr.1)).length ≤ n ∧ m5CkSendHonSt vr.2) := by
  unfold ckSendArm_sendH
  refine GsuppOK.shadowBindC
    (GsuppOK.liftPrim1 (ckSendLegSendHC S F.K_on F.K_ro opk) _ _ (by
      simp only [Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get]
      rw [projVal_prod, projVal_prod, projVal_ckSendSt, projVal_embedVal]
      exact legWP_ckSendLegSendHC _ _ _ t hq hSt.1 hSt.2.1 hSt.2.2.1))
    fun out hout => ?_
  rw [projVal_prod, projVal_prod, projVal_ckSendSt] at hout
  unfold syncCkSendShadowRespC
  refine GsuppOK.letC (GsuppOK.bind (GsuppOK.syncRoBoth _ _ _ _ hSt.2.2.2
    (by rw [eval_m5RoCacheE]; exact hout.2.2.1.1.ro_ok)
    (by rw [eval_m5RootRoCacheE]; exact hout.2.2.1.1.root_ok))
    fun both' hAvl' => GsuppOK.ret ⟨encode_rdec_le_of_respFit hn t ht _ hout.1,
      hout.2.1, hout.2.2.1, hout.2.2.2, hAvl'⟩)

private theorem ckSendArm_recvH_honest (S : Setup) (F : AuthKindFuels) (opk : Bool)
    {n : ℕ} (hn : authWireMin ≤ n) (t : AuthQuery S) (ht : ((authGame S).encQ t).length ≤ n)
    (x0 : recvQTy.denote) (msg0 : PreKeyMsg) (hMsg : x0.2.2.2 = preKeyMsgV msg0)
    (hq : (∃ u j o, t = .recvOPK u j o msg0) ∨ (∃ u j l, t = .recvNoOPK u j l msg0))
    (s : ckSendShadowStHTy.denote) (qV : authQueryAtomicTy.denote) (hSt : m5CkSendHonSt s) :
    GsuppOK pqAuthPrimIface HonestPrimAns (ckSendArm_recvH S F opk)
      (.cons (embedVal recvQTy x0) (.cons s (.cons qV .nil)))
      (fun vr => (BitCodec.encode ((authCodec S).rdec t vr.1)).length ≤ n ∧ m5CkSendHonSt vr.2) := by
  unfold ckSendArm_recvH
  refine GsuppOK.shadowBindC
    (GsuppOK.liftPrim1 (ckSendLegRecvHC S F.K_on F.K_ro opk) _ _ (by
      simp only [Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get]
      rw [projVal_prod, projVal_prod, projVal_embedVal]
      exact legWP_ckSendLegRecvHC _ _ _ t msg0 hMsg hq hSt.2.1 hSt.2.2.1))
    fun out hout => ?_
  rw [projVal_prod, projVal_prod] at hout
  refine GsuppOK.bind (GsuppOK.syncM5ShadowResp F.K_cap .v0 (.snd .v2) _ hout.2.1 hSt.2.2.2)
    fun q0 ⟨hq1, hq2, hAvl'⟩ => GsuppOK.ret
      ⟨by change (BitCodec.encode ((authCodec S).rdec t q0.1)).length ≤ n
          simp only [Expr.eval, Expr.v0, Env.get] at hq1; rw [hq1]
          exact encode_rdec_le_of_respFit hn t ht _ hout.1,
       hSt.1,
       by change M5StateInv (projVal authM5StateTy q0.2.1)
          simp only [Expr.eval, Expr.v0, Env.get] at hq2; rw [hq2]; exact hout.2.1,
       hout.2.2, hAvl'⟩

private theorem ckSendHandleCH_raw_honest (S : Setup) (b : QueryBudget) {n : ℕ}
    (hn : authWireMin ≤ n) (s : ckSendShadowStHTy.denote) (t : AuthQuery S)
    (ht : ((authGame S).encQ t).length ≤ n) (hSt : m5CkSendHonSt s)
    (v : ((authCodec S).R.prod ckSendShadowStHTy).denote)
    (hvRaw : v ∈ gsupp pqAuthPrimIface HonestPrimAns
      (wireEval (ckSendKindHandleCH S (AuthKindFuels.ofBudget S b))
        (.cons s (.cons ((authCodec S).qenc t) .nil)))) :
    (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ n ∧ m5CkSendHonSt v.2 := by
  set F := AuthKindFuels.ofBudget S b
  refine (?_ : GsuppOK pqAuthPrimIface HonestPrimAns (ckSendKindHandleCH S F)
    (.cons s (.cons ((authCodec S).qenc t) .nil))
    (fun vr => (BitCodec.encode ((authCodec S).rdec t vr.1)).length ≤ n ∧ m5CkSendHonSt vr.2)).run hvRaw
  unfold ckSendKindHandleCH
  refine GsuppOK.dispAuthQ s t _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro u rfl
    exact ckSendBaseArm_honest (arg := .nat) (fun mst u => m5InitPrin1KeyB true F.K_on mst u)
      hn (.initPrin u) ht u.val s _ hSt (legWP_m5InitPrin1KeyB true u _ hSt.2.1)
  · rintro u rfl
    exact ckSendBaseArm_honest (arg := .nat) (fun mst u => m5CorruptB true F.K_on mst u)
      hn (.corruptIK u) ht u.val s _ hSt (legWP_m5CorruptB true u _ hSt.2.1)
  · rintro u j rfl
    exact ckSendBaseArm_honest (arg := .prod .nat .nat) (fun mst x => m5GenSpkB true F.K_on mst x)
      hn (.genSPK u j) ht (u.val, j.val) s _ hSt (legWP_m5GenSpkB true u j _ hSt.2.1)
  · rintro u j o rfl
    exact ckSendBaseArm_honest (arg := .prod .nat (.prod .nat .nat)) (fun mst x => m5GenOpkB true F.K_on mst x)
      hn (.genOPK u j o) ht (u.val, (j.val, o.val)) s _ hSt (legWP_m5GenOpkB true u j o _ hSt.2.1)
  · rintro u i bu m0 m1 rfl
    exact ckSendArm_sendH_honest S F true hn _ ht _ s _ (Or.inl ⟨u, i, bu, rfl⟩) hSt
  · rintro u i bu m0 m1 rfl
    exact ckSendArm_sendH_honest S F false hn _ ht _ s _ (Or.inr ⟨u, i, bu, rfl⟩) hSt
  · rintro u j o msg rfl
    exact ckSendArm_recvH_honest S F true hn _ ht _ msg rfl (Or.inl ⟨u, j, o, rfl⟩) s _ hSt
  · rintro u j l msg rfl
    exact ckSendArm_recvH_honest S F false hn _ ht _ msg rfl (Or.inr ⟨u, j, l, rfl⟩) s _ hSt
  · rintro sec rfl
    refine GsuppOK.shadowArmC
      (R := fun out => (BitCodec.encode ((authCodec S).rdec (.roQuery sec) out.1)).length ≤ n ∧ m5CkSendHonSt (out.2, s.2))
      ?_ (fun _ h => h)
    unfold Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend.ckSendArm_roQuery
    exact GsuppOK.bind (GsuppOK.roM5Arm aiAuthPrim HonestPrimAns true F.K_cap hn sec ht _ _ _ rfl hSt.2.1 hSt.2.2.2)
      fun r0 hr0 => GsuppOK.ret ⟨hr0.1, hSt.1, hr0.2.1, hSt.2.2.1, hr0.2.2⟩
  · rintro rk dh rfl
    refine GsuppOK.shadowArmC
      (R := fun out => (BitCodec.encode ((authCodec S).rdec (.roRootQuery rk dh) out.1)).length ≤ n ∧ m5CkSendHonSt (out.2, s.2))
      ?_ (fun _ h => h)
    unfold Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend.ckSendArm_roRootQuery
    exact GsuppOK.bind (GsuppOK.roRootM5Arm aiAuthPrim HonestPrimAns true F.K_cap hn rk dh ht _ _ _ rfl hSt.2.1 hSt.2.2.2)
      fun r0 hr0 => GsuppOK.ret ⟨hr0.1, hSt.1, hr0.2.1, hSt.2.2.1, hr0.2.2⟩
  · rintro rfl
    exact GsuppOK.shadowArmC (R := fun out => out = (Sum.inl (), s.1)) (GsuppOK.ret rfl)
      fun _ hout => by cases hout; exact ⟨encode_rdec_le_of_respFit hn .revealDhSecrets ht _ trivial, hSt⟩
  · rintro sk rfl
    exact ckSendBaseArm_honest (arg := B 32) (fun mst sk => m5RegisterB true mst sk)
      hn (.registerKey sk) ht sk s _ hSt (legWP_m5RegisterB true sk _ hSt.2.1)

section CkSendHonTop

private theorem progCkSend_eq_mk (S : Setup) (b : QueryBudget) :
    prfCkSend1KeyKindProgH S b =
      { σ := ckSendShadowStHTy
        init := ckSendKindInitCH S b
        handle := ckSendKindHandleCH S (AuthKindFuels.ofBudget S b)
        finish := ckSendKindFinishCH S (AuthKindFuels.ofBudget S b) } := rfl

private theorem canonCkSend_eq_mk (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w) :
    canonM5CkSendR S b w hw =
      reSampR (pqBaseSampFn w hw) (canonAuthPrimR tightWidths (clampIn1 (prfCkSend1KeyKindProgH S b))) := rfl

private def M5CkSendHonStMid {S : Setup} {b : QueryBudget} :
    (prfCkSend1KeyKindProgH S b).σ.denote → Prop := m5CkSendHonSt

private theorem m5CkSendHonStMid_heq (S : Setup) (b : QueryBudget) :
    HEq (@M5CkSendHonStMid S b) m5CkSendHonSt := HEq.rfl

attribute [local irreducible] prfCkSend1KeyKindProgH M5CkSendHonStMid

private theorem m5CkSend_raw_init (S : Setup) (b : QueryBudget)
    (x' : (@Ty.prod pqAtomicSig (PB 32) (PB 32)).denote)
    (hx' : x'.1.length ≤ 32 ∧ x'.2.length ≤ 32)
    (v : (Ty.unit.prod (prfCkSend1KeyKindProgH S b).σ).denote)
    (hv' : v ∈ gsupp pqAuthPrimIface HonestPrimAns
      (wireEval (prfCkSend1KeyKindProgH S b).init (.cons x' .nil))) :
    @M5CkSendHonStMid S b v.2 :=
  gsupp_raw_init_mk (progCkSend_eq_mk S b) m5CkSendHonSt (@M5CkSendHonStMid S b)
    (m5CkSendHonStMid_heq S b) (ckSendInitCH_raw_honest S b) x' hx' hv'

def M5CkSendHonStTop {S : Setup} {b : QueryBudget} {w : ℕ} (hw : 0 < w) :
    (canonM5CkSendR S b w hw).σ.denote → Prop := @M5CkSendHonStMid S b

private theorem m5CkSendHonStTop_heq (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w) :
    HEq (@M5CkSendHonStTop S b w hw) (@M5CkSendHonStMid S b) := HEq.rfl

attribute [local irreducible] canonM5CkSendR M5CkSendHonStTop

theorem m5CkSend_stHon_init (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w)
    (x : Bytes × Bytes) (v : (Ty.unit.prod (canonM5CkSendR S b w hw).σ).denote)
    (hv : v ∈ gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw)) HonestPrimAns
      (wireEval (canonM5CkSendR S b w hw).init (.cons x .nil))) :
    @M5CkSendHonStTop S b w hw v.2 :=
  gsupp_canonAuCk_init_to_raw_gen hw (canonCkSend_eq_mk S b hw) (ckSendH_inRange S b)
    (@M5CkSendHonStMid S b) (@M5CkSendHonStTop S b w hw) (m5CkSendHonStTop_heq S b hw) x
    (m5CkSend_raw_init S b (clampFixedVal (@Ty.prod pqAtomicSig (PB 32) (PB 32)) x)
      (clampFixedVal_pb32_len x)) v hv

theorem m5CkSend_stHon_step (S : Setup) (b : QueryBudget) {w n : ℕ} (hw : 0 < w)
    (hn : authWireMin ≤ n) (s : (canonM5CkSendR S b w hw).σ.denote) (t : AuthQuery S)
    (ht : ((authGame S).encQ t).length ≤ n) (hSt : @M5CkSendHonStTop S b w hw s)
    (v : ((authCodec S).R.prod (canonM5CkSendR S b w hw).σ).denote)
    (hv : v ∈ gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw)) HonestPrimAns
      (wireEval (canonM5CkSendR S b w hw).handle (.cons s (.cons ((authCodec S).qenc t) .nil)))) :
    (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ n ∧ @M5CkSendHonStTop S b w hw v.2 :=
  gsupp_canonAuCk_handle_at_loc hw (progCkSend_eq_mk S b) (canonCkSend_eq_mk S b hw)
    (ckSendH_inRange S b) m5CkSendHonSt (@M5CkSendHonStTop S b w hw)
    ((m5CkSendHonStTop_heq S b hw).trans (m5CkSendHonStMid_heq S b)) t
    (fun r => (BitCodec.encode ((authCodec S).rdec t r)).length ≤ n)
    (fun s0 hs0 vr hvr => ckSendHandleCH_raw_honest S b hn s0 t ht hs0 vr hvr) s hSt hv

end CkSendHonTop

/-! ### Arm 2: `mkSend` (`canonM5MkSendR`) -/

theorem m5MkSend_stHon_init (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w)
    (out : (Ty.unit.prod (canonM5MkSendR S b w hw).σ).denote)
    (hout : out ∈ gsupp (reSampI pqPrfMkIface (pqBaseSampFn w hw)) HonestMkAns
      (wireEval (canonM5MkSendR S b w hw).init (.cons () .nil))) :
    m5MkSendHonSt out.2 := by
  have hvRaw : out ∈ gsupp pqPrfMkIface HonestMkAns (wireEval (mkSendKindInitCH S b) (.cons () .nil)) :=
    gsupp_canonAuMk_subset hw (mkSendKindInitCH S b) (RedQueriesIn.init (mkSendH_inRange S b)) (.cons () .nil) hout
  unfold mkSendKindInitCH shadowInitC at hvRaw
  obtain ⟨p, hp, hv1⟩ := mem_gsupp_bind hvRaw
  rw [congrArg Prod.snd (mem_gsupp_pure hv1)]
  simp only [Expr.eval, Env.get]
  unfold mkSendKindInitC at hp
  obtain ⟨u0, hu0, hp'⟩ := mem_gsupp_bind hp
  have hp2 := mem_gsupp_pure hp'
  have hwp : MkLegWP (pullMkAns HonestMkAns) (pullMkDom (fun _ _ => True))
      (mkSendInitDslK S b.q_total) (.cons () .nil) (fun q => M5StateInv q.2.2.2.2.2) := by
    dsimp only [mkSendInitDslK, bindV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sampleChal,
      MkLegWP, Expr.eval, Env.get, v]
    exact fun _ _ secb _ => m5StateInv_empty secb
  have hPost := (mkLegWP_sound HonestMkAns (fun _ _ => True) (mkSendInitDslK S b.q_total) (.cons () .nil) _ hwp).2 u0 hu0
  rw [congrArg Prod.snd hp2]
  exact ⟨hPost, fun _ h => False.elim (List.not_mem_nil h),
    0, 0, 0, roBothAvlInv_empty 0 (.cons u0 (.cons (t := .unit) () .nil))⟩

private theorem mkSendBaseArm_honest {S : Setup} {arg : Ty pqSig}
    (step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5)
    {n : ℕ} (hn : authWireMin ≤ n) (t : AuthQuery S) (ht : ((authGame S).encQ t).length ≤ n)
    (xv : (embedTy arg).denote) (s : mkSendShadowStHTy.denote) (qV : (authCodec S).Q.denote)
    (hSt : m5MkSendHonSt s)
    (hWP : LegWPH (letV (.fst (.var .zero)) fun m => letV (.snd (.var (.succ .zero))) fun x => step m x)
      (.cons (projVal authM5StateTy s.1.1.2.2.2.2, projVal arg xv) .nil)
      (fun rsm => RespFit t rsm.1 ∧ M5StateInv rsm.2)) :
    GsuppOK pqPrfMkIface HonestMkAns (shadowArmC (sh := shA) (mkSendBaseArmC S step))
      (.cons xv (.cons s (.cons qV .nil)))
      (fun vr => (BitCodec.encode ((authCodec S).rdec t vr.1)).length ≤ n ∧ m5MkSendHonSt vr.2) := by
  refine GsuppOK.shadowArmC
    (R := fun out => (BitCodec.encode ((authCodec S).rdec t out.1)).length ≤ n ∧ m5MkSendHonSt (out.2, s.2))
    ?_ (fun _ h => h)
  unfold mkSendBaseArmC
  refine GsuppOK.bind (GsuppOK.liftPrimChal1 _ _ _ (by
    dsimp only [Expr.eval, Env.get, Expr.v0, Expr.v1,
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend.mkAtomMstE]
    rw [projVal_prod]; exact hWP)) fun rsm hrsm => ?_
  rw [projVal_prod] at hrsm
  exact GsuppOK.ret ⟨encode_rdec_le_of_respFit hn t ht _ hrsm.1,
    hrsm.2, hSt.2.1, hSt.2.2⟩

private theorem mkSendArm_sendH_honest (S : Setup) (F : AuthKindFuels) (opk : Bool)
    {n : ℕ} (hn : authWireMin ≤ n) (t : AuthQuery S) (ht : ((authGame S).encQ t).length ≤ n)
    (x0 : sendQTy.denote) (s : mkSendShadowStHTy.denote) (qV : (authCodec S).Q.denote)
    (hq : (∃ u i bu, t = .sendOPK u i bu x0.2.2.2.1 x0.2.2.2.2) ∨
          (∃ u i bu, t = .sendNoOPK u i bu x0.2.2.2.1 x0.2.2.2.2))
    (hSt : m5MkSendHonSt s) :
    GsuppOK pqPrfMkIface HonestMkAns (mkSendArm_sendH S F opk)
      (.cons (embedVal sendQTy x0) (.cons s (.cons qV .nil)))
      (fun vr => (BitCodec.encode ((authCodec S).rdec t vr.1)).length ≤ n ∧ m5MkSendHonSt vr.2) := by
  unfold mkSendArm_sendH
  refine GsuppOK.shadowBindC
    (GsuppOK.liftMk1 (mkSendLegSendHC S F.K_on F.K_ro opk) _ _ (by
      simp only [Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get]
      rw [projVal_prod, projVal_prod, projVal_mkSendSt, projVal_embedVal]
      exact mkLegWP_mkSendLegSendHC _ _ _ t hq hSt.1 hSt.2.1))
    fun out hout => ?_
  rw [projVal_prod, projVal_prod, projVal_mkSendSt] at hout
  unfold syncMkSendShadowRespC
  refine GsuppOK.letC (GsuppOK.bind (GsuppOK.syncRoBoth _ _ _ _ hSt.2.2
    (by rw [eval_m5RoCacheE]; exact hout.2.1.1.ro_ok)
    (by rw [eval_m5RootRoCacheE]; exact hout.2.1.1.root_ok))
    fun both' hAvl' => GsuppOK.ret ⟨encode_rdec_le_of_respFit hn t ht _ hout.1,
      hout.2.1, hout.2.2, hAvl'⟩)

private theorem mkSendArm_recvH_honest (S : Setup) (F : AuthKindFuels) (opk : Bool)
    {n : ℕ} (hn : authWireMin ≤ n) (t : AuthQuery S) (ht : ((authGame S).encQ t).length ≤ n)
    (x0 : recvQTy.denote) (msg0 : PreKeyMsg) (hMsg : x0.2.2.2 = preKeyMsgV msg0)
    (hq : (∃ u j o, t = .recvOPK u j o msg0) ∨ (∃ u j l, t = .recvNoOPK u j l msg0))
    (s : mkSendShadowStHTy.denote) (qV : (authCodec S).Q.denote) (hSt : m5MkSendHonSt s) :
    GsuppOK pqPrfMkIface HonestMkAns (mkSendArm_recvH S F opk)
      (.cons (embedVal recvQTy x0) (.cons s (.cons qV .nil)))
      (fun vr => (BitCodec.encode ((authCodec S).rdec t vr.1)).length ≤ n ∧ m5MkSendHonSt vr.2) := by
  unfold mkSendArm_recvH
  refine GsuppOK.shadowBindC
    (GsuppOK.liftMk1 (mkSendLegRecvHC S F.K_on F.K_ro opk) _ _ (by
      simp only [Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get]
      rw [projVal_prod, projVal_prod, projVal_mkSendSt, projVal_embedVal]
      exact mkLegWP_mkSendLegRecvHC _ _ _ t msg0 hMsg hq hSt.1 hSt.2.1))
    fun out hout => ?_
  rw [projVal_prod, projVal_prod, projVal_mkSendSt] at hout
  unfold syncMkSendShadowRespC
  refine GsuppOK.letC (GsuppOK.bind (GsuppOK.syncRoBoth _ _ _ _ hSt.2.2
    (by rw [eval_m5RoCacheE]; exact hout.2.1.1.ro_ok)
    (by rw [eval_m5RootRoCacheE]; exact hout.2.1.1.root_ok))
    fun both' hAvl' => GsuppOK.ret ⟨encode_rdec_le_of_respFit hn t ht _ hout.1,
      hout.2.1, hout.2.2, hAvl'⟩)

theorem m5MkSend_stHon_step (S : Setup) (b : QueryBudget) {w n : ℕ} (hw : 0 < w)
    (hn : authWireMin ≤ n) (s : (canonM5MkSendR S b w hw).σ.denote) (t : AuthQuery S)
    (ht : ((authGame S).encQ t).length ≤ n) (hSt : m5MkSendHonSt s)
    (v : ((authCodec S).R.prod (canonM5MkSendR S b w hw).σ).denote)
    (hv : v ∈ gsupp (reSampI pqPrfMkIface (pqBaseSampFn w hw)) HonestMkAns
      (wireEval (canonM5MkSendR S b w hw).handle (.cons s (.cons ((authCodec S).qenc t) .nil)))) :
    (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ n ∧ m5MkSendHonSt v.2 := by
  have hvRaw : v ∈ gsupp pqPrfMkIface HonestMkAns
      (wireEval (mkSendKindHandleCH S (AuthKindFuels.ofBudget S b))
        (.cons s (.cons ((authCodec S).qenc t) .nil))) :=
    gsupp_canonAuMk_subset hw (mkSendKindHandleCH S (AuthKindFuels.ofBudget S b))
      (RedQueriesIn.handle (mkSendH_inRange S b)) (.cons s (.cons ((authCodec S).qenc t) .nil)) hv
  set F := AuthKindFuels.ofBudget S b
  refine (?_ : GsuppOK pqPrfMkIface HonestMkAns (mkSendKindHandleCH S F)
    (.cons s (.cons ((authCodec S).qenc t) .nil))
    (fun vr => (BitCodec.encode ((authCodec S).rdec t vr.1)).length ≤ n ∧ m5MkSendHonSt vr.2)).run hvRaw
  unfold mkSendKindHandleCH
  refine GsuppOK.dispAuthQ s t _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro u rfl
    exact mkSendBaseArm_honest (arg := .nat) (fun mst u => m5InitPrin1KeyB true F.K_on mst u)
      hn (.initPrin u) ht u.val s _ hSt (legWP_m5InitPrin1KeyB true u _ hSt.1)
  · rintro u rfl
    exact mkSendBaseArm_honest (arg := .nat) (fun mst u => m5CorruptB true F.K_on mst u)
      hn (.corruptIK u) ht u.val s _ hSt (legWP_m5CorruptB true u _ hSt.1)
  · rintro u j rfl
    exact mkSendBaseArm_honest (arg := .prod .nat .nat) (fun mst x => m5GenSpkB true F.K_on mst x)
      hn (.genSPK u j) ht (u.val, j.val) s _ hSt (legWP_m5GenSpkB true u j _ hSt.1)
  · rintro u j o rfl
    exact mkSendBaseArm_honest (arg := .prod .nat (.prod .nat .nat)) (fun mst x => m5GenOpkB true F.K_on mst x)
      hn (.genOPK u j o) ht (u.val, (j.val, o.val)) s _ hSt (legWP_m5GenOpkB true u j o _ hSt.1)
  · rintro u i bu m0 m1 rfl
    exact mkSendArm_sendH_honest S F true hn _ ht _ s _ (Or.inl ⟨u, i, bu, rfl⟩) hSt
  · rintro u i bu m0 m1 rfl
    exact mkSendArm_sendH_honest S F false hn _ ht _ s _ (Or.inr ⟨u, i, bu, rfl⟩) hSt
  · rintro u j o msg rfl
    exact mkSendArm_recvH_honest S F true hn _ ht _ msg rfl (Or.inl ⟨u, j, o, rfl⟩) s _ hSt
  · rintro u j l msg rfl
    exact mkSendArm_recvH_honest S F false hn _ ht _ msg rfl (Or.inr ⟨u, j, l, rfl⟩) s _ hSt
  · rintro sec rfl
    refine GsuppOK.shadowArmC
      (R := fun out => (BitCodec.encode ((authCodec S).rdec (.roQuery sec) out.1)).length ≤ n ∧ m5MkSendHonSt (out.2, s.2))
      ?_ (fun _ h => h)
    unfold Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend.mkSendArm_roQuery
    exact GsuppOK.bind (GsuppOK.roM5Arm aiPrfMk HonestMkAns true F.K_cap hn sec ht _ _ _ rfl hSt.1 hSt.2.2)
      fun r0 hr0 => GsuppOK.ret ⟨hr0.1, hr0.2.1, hSt.2.1, hr0.2.2⟩
  · rintro rk dh rfl
    refine GsuppOK.shadowArmC
      (R := fun out => (BitCodec.encode ((authCodec S).rdec (.roRootQuery rk dh) out.1)).length ≤ n ∧ m5MkSendHonSt (out.2, s.2))
      ?_ (fun _ h => h)
    unfold Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend.mkSendArm_roRootQuery
    exact GsuppOK.bind (GsuppOK.roRootM5Arm aiPrfMk HonestMkAns true F.K_cap hn rk dh ht _ _ _ rfl hSt.1 hSt.2.2)
      fun r0 hr0 => GsuppOK.ret ⟨hr0.1, hr0.2.1, hSt.2.1, hr0.2.2⟩
  · rintro rfl
    exact GsuppOK.shadowArmC (R := fun out => out = (Sum.inl (), s.1)) (GsuppOK.ret rfl)
      fun _ hout => by cases hout; exact ⟨encode_rdec_le_of_respFit hn .revealDhSecrets ht _ trivial, hSt⟩
  · rintro sk rfl
    exact mkSendBaseArm_honest (arg := B 32) (fun mst sk => m5RegisterB true mst sk)
      hn (.registerKey sk) ht sk s _ hSt (legWP_m5RegisterB true sk _ hSt.1)

/-! ### Shared Slot Helpers & Arms 3 & 4: `ckRecv` (`canonM5CkRecvR`) and `mkRecv` (`canonM5MkRecvR`) -/

private theorem slotRoArm_honest {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
    (Ans : AnsPred A.toIface) {S : Setup} {F : AuthKindFuels} {n : ℕ} (hn : authWireMin ≤ n)
    (sec : Bytes) (ht : ((authGame S).encQ (.roQuery sec)).length ≤ n)
    (s : m5SlotShadowStHTy.denote) (qV : (authCodec S).Q.denote) (hSt : m5SlotHonSt s) :
    GsuppOK A.toIface Ans (shadowArmC (sh := shA) (slotRoArmC A F.K_cap))
      (.cons sec (.cons s (.cons qV .nil)))
      (fun vr => (BitCodec.encode ((authCodec S).rdec (.roQuery sec) vr.1)).length ≤ n ∧ m5SlotHonSt vr.2) := by
  refine GsuppOK.shadowArmC
    (R := fun out => (BitCodec.encode ((authCodec S).rdec (.roQuery sec) out.1)).length ≤ n ∧ m5SlotHonSt (out.2, s.2))
    ?_ (fun _ h => h)
  unfold slotRoArmC
  exact GsuppOK.bind (GsuppOK.roM5Arm A Ans false F.K_cap hn sec ht _ _ _ rfl hSt.1 hSt.2.2)
    fun r0 hr0 => GsuppOK.ret ⟨hr0.1, hr0.2.1, hSt.2.1, hr0.2.2⟩

private theorem slotRoRootArm_honest {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
    (Ans : AnsPred A.toIface) {S : Setup} {F : AuthKindFuels} {n : ℕ} (hn : authWireMin ≤ n)
    (rk dh : Bytes) (ht : ((authGame S).encQ (.roRootQuery rk dh)).length ≤ n)
    (s : m5SlotShadowStHTy.denote) (qV : (authCodec S).Q.denote) (hSt : m5SlotHonSt s) :
    GsuppOK A.toIface Ans (shadowArmC (sh := shA) (slotRoRootArmC A F.K_cap))
      (.cons (rk, dh) (.cons s (.cons qV .nil)))
      (fun vr => (BitCodec.encode ((authCodec S).rdec (.roRootQuery rk dh) vr.1)).length ≤ n ∧ m5SlotHonSt vr.2) := by
  refine GsuppOK.shadowArmC
    (R := fun out => (BitCodec.encode ((authCodec S).rdec (.roRootQuery rk dh) out.1)).length ≤ n ∧ m5SlotHonSt (out.2, s.2))
    ?_ (fun _ h => h)
  unfold slotRoRootArmC
  exact GsuppOK.ite
    (fun _ => GsuppOK.ret ⟨encode_rdec_le_of_respFit hn (.roRootQuery rk dh) ht _ trivial, hSt⟩)
    (fun _ => GsuppOK.bind (GsuppOK.roRootM5Arm A Ans false F.K_cap hn rk dh ht _ _ _ rfl hSt.1 hSt.2.2)
      fun r0 hr0 => GsuppOK.ret ⟨hr0.1, hr0.2.1, hSt.2.1, hr0.2.2⟩)

private theorem slotSyncMetaC_honest {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} (cap : ℕ) {S : Setup} {n : ℕ} (hn : authWireMin ≤ n)
    (t : AuthQuery S) (ht : ((authGame S).encQ t).length ≤ n)
    {Γ : List (Ty pqAtomicSig)}
    (resE : Expr pqAtomicOps Γ (embedTy m5SlotResLegTy)) (roBothE : Expr pqAtomicOps Γ roBothAvlTy)
    (ρ : Env Γ) (sh' : shA.denote)
    (hResp : RespFit t (projVal _root_.SignalPqxdh.LegacyCosted.authRT (resE.eval ρ).1.1))
    (hM : M5StateInv (projVal authM5StateTy (resE.eval ρ).1.2))
    (hSh : M5ShadowInv (projVal idealShadowTy sh'))
    (hAvl : ∃ L m hBnd, RoBothAvlInv L m hBnd (roBothE.eval ρ)) :
    GsuppOK I A (slotSyncMetaC (I := I) cap resE roBothE) ρ
      (fun q => (BitCodec.encode ((authCodec S).rdec t q.1)).length ≤ n ∧ m5SlotHonSt (q.2, sh')) := by
  unfold slotSyncMetaC
  refine GsuppOK.letC (GsuppOK.bind (GsuppOK.syncM5ShadowResp cap (.fst (.fst .v0)) (.snd .v0) _ hM hAvl)
    fun out ⟨ho1, ho2, hAvl'⟩ => GsuppOK.ret
      ⟨by simp only [Expr.eval, Expr.v0, Expr.v1, Env.get] at ho1 ⊢; rw [ho1]; exact encode_rdec_le_of_respFit hn t ht _ hResp,
       by simp only [Expr.eval, Expr.v0, Expr.v1, Env.get] at ho2 ⊢; rw [ho2]; exact hM, hSh, hAvl'⟩)

private theorem ckRecvInitCH_raw_honest (S : Setup) (b : QueryBudget)
    (x' : (@Ty.prod pqAtomicSig (PB 32) (PB 32)).denote)
    (out : (Ty.unit.prod m5SlotShadowStHTy).denote)
    (hout : out ∈ gsupp pqAuthPrimIface HonestPrimAns (wireEval (prfCkRecvKindInitCH S b) (.cons x' .nil))) :
    m5SlotHonSt out.2 := by
  unfold prfCkRecvKindInitCH shadowInitC at hout
  obtain ⟨p, hp, hv1⟩ := mem_gsupp_bind hout
  rw [congrArg Prod.snd (mem_gsupp_pure hv1)]
  simp only [Expr.eval, Env.get]
  unfold prfCkRecvKindInitC at hp
  obtain ⟨u0, hu0, hp'⟩ := mem_gsupp_bind hp
  have hp2 := mem_gsupp_pure hp'
  have hwp : LegWPH (prfCkRecvInitLegC S b) (.cons (projVal (.prod (B 32) (B 32)) x') .nil)
      (fun q => M5StateInv q.1) := by
    dsimp only [prfCkRecvInitLegC, bindV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.samplePrim,
      LegWPH, LegWP, Expr.eval, Env.get, v]
    exact fun _ _ secb _ => m5StateInv_empty secb
  have hEnv : embedEnv (.cons (projVal (.prod (B 32) (B 32)) x') .nil) =
      Env.cons (t := embedTy (.prod (B 32) (B 32))) x' .nil :=
    congrArg (fun z => Env.cons (t := embedTy (.prod (B 32) (B 32))) z .nil)
      (embedVal_projVal (.prod (B 32) (B 32)) x')
  have hPost := legWPH_sound HonestPrimAns (prfCkRecvInitLegC S b) _ hwp u0 (hEnv ▸ hu0)
  rw [congrArg Prod.snd hp2]
  exact ⟨hPost, fun _ h => False.elim (List.not_mem_nil h),
    0, 0, 0, roBothAvlInv_empty 0 (.cons u0 (.cons x' .nil))⟩

private theorem slotBaseArmPrim_honest {S : Setup} {arg : Ty pqSig}
    (step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5)
    {n : ℕ} (hn : authWireMin ≤ n) (t : AuthQuery S) (ht : ((authGame S).encQ t).length ≤ n)
    (xv : (embedTy arg).denote) (s : m5SlotShadowStHTy.denote) (qV : (authCodec S).Q.denote)
    (hSt : m5SlotHonSt s)
    (hWP : LegWPH (letV (.fst (.var .zero)) fun m => letV (.snd (.var (.succ .zero))) fun x => step m x)
      (.cons (projVal authM5StateTy s.1.1.1, projVal arg xv) .nil)
      (fun rsm => RespFit t rsm.1 ∧ M5StateInv rsm.2)) :
    GsuppOK pqAuthPrimIface HonestPrimAns (shadowArmC (sh := shA) (slotBaseArmPrimC step))
      (.cons xv (.cons s (.cons qV .nil)))
      (fun vr => (BitCodec.encode ((authCodec S).rdec t vr.1)).length ≤ n ∧ m5SlotHonSt vr.2) := by
  refine GsuppOK.shadowArmC
    (R := fun out => (BitCodec.encode ((authCodec S).rdec t out.1)).length ≤ n ∧ m5SlotHonSt (out.2, s.2))
    ?_ (fun _ h => h)
  unfold slotBaseArmPrimC
  refine GsuppOK.bind (GsuppOK.liftPrim1 _ _ _ (by
    dsimp only [Expr.eval, Env.get, Expr.v0, Expr.v1]
    rw [projVal_prod]; exact hWP)) fun rsm hrsm => ?_
  rw [projVal_prod] at hrsm
  exact GsuppOK.ret ⟨encode_rdec_le_of_respFit hn t ht _ hrsm.1,
    hrsm.2, hSt.2.1, hSt.2.2⟩

private theorem ckRecvArm_sendH_honest (S : Setup) (F : AuthKindFuels) (opk : Bool)
    {n : ℕ} (hn : authWireMin ≤ n) (t : AuthQuery S) (ht : ((authGame S).encQ t).length ≤ n)
    (x0 : sendQTy.denote) (s : m5SlotShadowStHTy.denote) (qV : (authCodec S).Q.denote)
    (hq : (∃ u i bu, t = .sendOPK u i bu x0.2.2.2.1 x0.2.2.2.2) ∨
          (∃ u i bu, t = .sendNoOPK u i bu x0.2.2.2.1 x0.2.2.2.2))
    (hSt : m5SlotHonSt s) :
    GsuppOK pqAuthPrimIface HonestPrimAns (ckRecvArm_sendH S F opk)
      (.cons (embedVal sendQTy x0) (.cons s (.cons qV .nil)))
      (fun vr => (BitCodec.encode ((authCodec S).rdec t vr.1)).length ≤ n ∧ m5SlotHonSt vr.2) := by
  unfold ckRecvArm_sendH
  refine GsuppOK.shadowBindC
    (GsuppOK.liftPrim1 (m5SlotSendClosedHC S F.K_on F.K_ro opk) _ _ (by
      simp only [Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get]
      rw [projVal_prod, projVal_prod, projVal_prod, projVal_embedVal]
      exact legWP_m5SlotSendClosedHC _ _ _ _ t hq hSt.1 hSt.2.1))
    fun out hout => ?_
  rw [projVal_prod, projVal_prod, projVal_prod] at hout
  exact slotSyncMetaC_honest F.K_cap hn t ht .v0 (.snd (.fst .v2)) _ out.2
    hout.1 hout.2.1 hout.2.2 hSt.2.2

private theorem ckRecvArm_recvH_honest (S : Setup) (F : AuthKindFuels) (opk : Bool)
    {n : ℕ} (hn : authWireMin ≤ n) (t : AuthQuery S) (ht : ((authGame S).encQ t).length ≤ n)
    (x0 : recvQTy.denote) (msg0 : PreKeyMsg) (hMsg : x0.2.2.2 = preKeyMsgV msg0)
    (hq : (∃ u j o, t = .recvOPK u j o msg0) ∨ (∃ u j l, t = .recvNoOPK u j l msg0))
    (s : m5SlotShadowStHTy.denote) (qV : (authCodec S).Q.denote) (hSt : m5SlotHonSt s) :
    GsuppOK pqAuthPrimIface HonestPrimAns (ckRecvArm_recvH S F opk)
      (.cons (embedVal recvQTy x0) (.cons s (.cons qV .nil)))
      (fun vr => (BitCodec.encode ((authCodec S).rdec t vr.1)).length ≤ n ∧ m5SlotHonSt vr.2) := by
  unfold ckRecvArm_recvH
  refine GsuppOK.shadowBindC
    (GsuppOK.liftPrim1 (m5SlotRecvPrimClosedHC S F.K_on F.K_ro opk) _ _ (by
      simp only [Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get]
      rw [projVal_prod, projVal_prod, projVal_prod, projVal_embedVal]
      exact legWP_m5SlotRecvPrimClosedHC _ _ _ _ t msg0 hMsg hq hSt.1 hSt.2.1))
    fun out hout => ?_
  rw [projVal_prod, projVal_prod, projVal_prod] at hout
  exact slotSyncMetaC_honest F.K_cap hn t ht .v0 (.snd (.fst .v2)) _ out.2
    hout.1 hout.2.1 hout.2.2 hSt.2.2

private theorem ckRecvHandleCH_raw_honest (S : Setup) (b : QueryBudget) {n : ℕ}
    (hn : authWireMin ≤ n) (s : m5SlotShadowStHTy.denote) (t : AuthQuery S)
    (ht : ((authGame S).encQ t).length ≤ n) (hSt : m5SlotHonSt s)
    (v : ((authCodec S).R.prod m5SlotShadowStHTy).denote)
    (hvRaw : v ∈ gsupp pqAuthPrimIface HonestPrimAns
      (wireEval (prfCkRecvKindHandleCH S (AuthKindFuels.ofBudget S b))
        (.cons s (.cons ((authCodec S).qenc t) .nil)))) :
    (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ n ∧ m5SlotHonSt v.2 := by
  set F := AuthKindFuels.ofBudget S b
  refine (?_ : GsuppOK pqAuthPrimIface HonestPrimAns (prfCkRecvKindHandleCH S F)
    (.cons s (.cons ((authCodec S).qenc t) .nil))
    (fun vr => (BitCodec.encode ((authCodec S).rdec t vr.1)).length ≤ n ∧ m5SlotHonSt vr.2)).run hvRaw
  unfold prfCkRecvKindHandleCH
  refine GsuppOK.ite
    (fun _ => GsuppOK.ret ⟨encode_rdec_le_of_respFit hn t ht _ trivial, hSt⟩)
    (fun _ => GsuppOK.dispAuthQ s t _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · rintro u rfl
    exact slotBaseArmPrim_honest (arg := .nat) (fun mst u => m5InitPrin1KeyB false F.K_on mst u)
      hn (.initPrin u) ht u.val s _ hSt (legWP_m5InitPrin1KeyB false u _ hSt.1)
  · rintro u rfl
    exact slotBaseArmPrim_honest (arg := .nat) (fun mst u => m5CorruptB false F.K_on mst u)
      hn (.corruptIK u) ht u.val s _ hSt (legWP_m5CorruptB false u _ hSt.1)
  · rintro u j rfl
    exact slotBaseArmPrim_honest (arg := .prod .nat .nat) (fun mst x => m5GenSpkB false F.K_on mst x)
      hn (.genSPK u j) ht (u.val, j.val) s _ hSt (legWP_m5GenSpkB false u j _ hSt.1)
  · rintro u j o rfl
    exact slotBaseArmPrim_honest (arg := .prod .nat (.prod .nat .nat)) (fun mst x => m5GenOpkB false F.K_on mst x)
      hn (.genOPK u j o) ht (u.val, (j.val, o.val)) s _ hSt (legWP_m5GenOpkB false u j o _ hSt.1)
  · rintro u i bu m0 m1 rfl
    exact ckRecvArm_sendH_honest S F true hn _ ht _ s _ (Or.inl ⟨u, i, bu, rfl⟩) hSt
  · rintro u i bu m0 m1 rfl
    exact ckRecvArm_sendH_honest S F false hn _ ht _ s _ (Or.inr ⟨u, i, bu, rfl⟩) hSt
  · rintro u j o msg rfl
    exact ckRecvArm_recvH_honest S F true hn _ ht _ msg rfl (Or.inl ⟨u, j, o, rfl⟩) s _ hSt
  · rintro u j l msg rfl
    exact ckRecvArm_recvH_honest S F false hn _ ht _ msg rfl (Or.inr ⟨u, j, l, rfl⟩) s _ hSt
  · rintro sec rfl; exact slotRoArm_honest aiAuthPrim HonestPrimAns hn sec ht s _ hSt
  · rintro rk dh rfl; exact slotRoRootArm_honest aiAuthPrim HonestPrimAns hn rk dh ht s _ hSt
  · rintro rfl
    exact GsuppOK.shadowArmC (R := fun out => out = (Sum.inl (), s.1)) (GsuppOK.ret rfl)
      fun _ hout => by cases hout; exact ⟨encode_rdec_le_of_respFit hn .revealDhSecrets ht _ trivial, hSt⟩
  · rintro sk rfl
    exact slotBaseArmPrim_honest (arg := B 32) (fun mst sk => m5RegisterB false mst sk)
      hn (.registerKey sk) ht sk s _ hSt (legWP_m5RegisterB false sk _ hSt.1)

section CkRecvHonTop

private theorem progCkRecv_eq_mk (S : Setup) (b : QueryBudget) :
    prfCkRecv1KeyKindProgH S b =
      { σ := m5SlotShadowStHTy
        init := prfCkRecvKindInitCH S b
        handle := prfCkRecvKindHandleCH S (AuthKindFuels.ofBudget S b)
        finish := prfCkRecvKindFinishCH } := rfl

private theorem canonCkRecv_eq_mk (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w) :
    canonM5CkRecvR S b w hw =
      reSampR (pqBaseSampFn w hw) (canonAuthPrimR tightWidths (clampIn1 (prfCkRecv1KeyKindProgH S b))) := rfl

private def M5CkRecvHonStMid {S : Setup} {b : QueryBudget} :
    (prfCkRecv1KeyKindProgH S b).σ.denote → Prop := m5SlotHonSt

private theorem m5CkRecvHonStMid_heq (S : Setup) (b : QueryBudget) :
    HEq (@M5CkRecvHonStMid S b) m5SlotHonSt := HEq.rfl

attribute [local irreducible] prfCkRecv1KeyKindProgH M5CkRecvHonStMid

private theorem m5CkRecv_raw_init (S : Setup) (b : QueryBudget)
    (x' : (@Ty.prod pqAtomicSig (PB 32) (PB 32)).denote)
    (hx' : x'.1.length ≤ 32 ∧ x'.2.length ≤ 32)
    (v : (Ty.unit.prod (prfCkRecv1KeyKindProgH S b).σ).denote)
    (hv' : v ∈ gsupp pqAuthPrimIface HonestPrimAns
      (wireEval (prfCkRecv1KeyKindProgH S b).init (.cons x' .nil))) :
    @M5CkRecvHonStMid S b v.2 :=
  gsupp_raw_init_mk (progCkRecv_eq_mk S b) m5SlotHonSt (@M5CkRecvHonStMid S b)
    (m5CkRecvHonStMid_heq S b) (fun y _ => ckRecvInitCH_raw_honest S b y) x' hx' hv'

def M5CkRecvHonStTop {S : Setup} {b : QueryBudget} {w : ℕ} (hw : 0 < w) :
    (canonM5CkRecvR S b w hw).σ.denote → Prop := @M5CkRecvHonStMid S b

private theorem m5CkRecvHonStTop_heq (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w) :
    HEq (@M5CkRecvHonStTop S b w hw) (@M5CkRecvHonStMid S b) := HEq.rfl

attribute [local irreducible] canonM5CkRecvR M5CkRecvHonStTop

theorem m5CkRecv_stHon_init (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w)
    (x : Bytes × Bytes) (v : (Ty.unit.prod (canonM5CkRecvR S b w hw).σ).denote)
    (hv : v ∈ gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw)) HonestPrimAns
      (wireEval (canonM5CkRecvR S b w hw).init (.cons x .nil))) :
    @M5CkRecvHonStTop S b w hw v.2 :=
  gsupp_canonAuCk_init_to_raw_gen hw (canonCkRecv_eq_mk S b hw) (ckRecvH_inRange S b)
    (@M5CkRecvHonStMid S b) (@M5CkRecvHonStTop S b w hw) (m5CkRecvHonStTop_heq S b hw) x
    (m5CkRecv_raw_init S b (clampFixedVal (@Ty.prod pqAtomicSig (PB 32) (PB 32)) x)
      (clampFixedVal_pb32_len x)) v hv

theorem m5CkRecv_stHon_step (S : Setup) (b : QueryBudget) {w n : ℕ} (hw : 0 < w)
    (hn : authWireMin ≤ n) (s : (canonM5CkRecvR S b w hw).σ.denote) (t : AuthQuery S)
    (ht : ((authGame S).encQ t).length ≤ n) (hSt : @M5CkRecvHonStTop S b w hw s)
    (v : ((authCodec S).R.prod (canonM5CkRecvR S b w hw).σ).denote)
    (hv : v ∈ gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw)) HonestPrimAns
      (wireEval (canonM5CkRecvR S b w hw).handle (.cons s (.cons ((authCodec S).qenc t) .nil)))) :
    (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ n ∧ @M5CkRecvHonStTop S b w hw v.2 :=
  gsupp_canonAuCk_handle_at_loc hw (progCkRecv_eq_mk S b) (canonCkRecv_eq_mk S b hw)
    (ckRecvH_inRange S b) m5SlotHonSt (@M5CkRecvHonStTop S b w hw)
    ((m5CkRecvHonStTop_heq S b hw).trans (m5CkRecvHonStMid_heq S b)) t
    (fun r => (BitCodec.encode ((authCodec S).rdec t r)).length ≤ n)
    (fun s0 hs0 vr hvr => ckRecvHandleCH_raw_honest S b hn s0 t ht hs0 vr hvr) s hSt hv

end CkRecvHonTop

theorem m5MkRecv_stHon_init (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w)
    (out : (Ty.unit.prod (canonM5MkRecvR S b w hw).σ).denote)
    (hout : out ∈ gsupp (reSampI pqPrfMkIface (pqBaseSampFn w hw)) HonestMkAns
      (wireEval (canonM5MkRecvR S b w hw).init (.cons () .nil))) :
    m5SlotHonSt out.2 := by
  have hvRaw : out ∈ gsupp pqPrfMkIface HonestMkAns (wireEval (prfMkRecvKindInitCH S b) (.cons () .nil)) :=
    gsupp_canonAuMk_subset hw (prfMkRecvKindInitCH S b) (RedQueriesIn.init (mkRecvH_inRange S b)) (.cons () .nil) hout
  unfold prfMkRecvKindInitCH shadowInitC at hvRaw
  obtain ⟨p, hp, hv1⟩ := mem_gsupp_bind hvRaw
  rw [congrArg Prod.snd (mem_gsupp_pure hv1)]
  simp only [Expr.eval, Env.get]
  unfold prfMkRecvKindInitC at hp
  obtain ⟨u0, hu0, hp'⟩ := mem_gsupp_bind hp
  have hp2 := mem_gsupp_pure hp'
  have hwp : MkLegWP (pullMkAns HonestMkAns) (pullMkDom (fun _ _ => True))
      (prfMkRecvInitLegC S b) (.cons () .nil) (fun q => M5StateInv q.1) := by
    dsimp only [prfMkRecvInitLegC, bindV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sampleChal,
      MkLegWP, Expr.eval, Env.get, v]
    exact fun _ _ secb _ => m5StateInv_empty secb
  have hPost := (mkLegWP_sound HonestMkAns (fun _ _ => True) (prfMkRecvInitLegC S b) (.cons () .nil) _ hwp).2 u0 hu0
  rw [congrArg Prod.snd hp2]
  exact ⟨hPost, fun _ h => False.elim (List.not_mem_nil h),
    0, 0, 0, roBothAvlInv_empty 0 (.cons u0 (.cons (t := .unit) () .nil))⟩

private theorem slotBaseArmChal_honest {S : Setup} {arg : Ty pqSig}
    (step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5)
    {n : ℕ} (hn : authWireMin ≤ n) (t : AuthQuery S) (ht : ((authGame S).encQ t).length ≤ n)
    (xv : (embedTy arg).denote) (s : m5SlotShadowStHTy.denote) (qV : (authCodec S).Q.denote)
    (hSt : m5SlotHonSt s)
    (hWP : LegWPH (letV (.fst (.var .zero)) fun m => letV (.snd (.var (.succ .zero))) fun x => step m x)
      (.cons (projVal authM5StateTy s.1.1.1, projVal arg xv) .nil)
      (fun rsm => RespFit t rsm.1 ∧ M5StateInv rsm.2)) :
    GsuppOK pqPrfMkIface HonestMkAns (shadowArmC (sh := shA) (slotBaseArmChalC step))
      (.cons xv (.cons s (.cons qV .nil)))
      (fun vr => (BitCodec.encode ((authCodec S).rdec t vr.1)).length ≤ n ∧ m5SlotHonSt vr.2) := by
  refine GsuppOK.shadowArmC
    (R := fun out => (BitCodec.encode ((authCodec S).rdec t out.1)).length ≤ n ∧ m5SlotHonSt (out.2, s.2))
    ?_ (fun _ h => h)
  unfold slotBaseArmChalC
  refine GsuppOK.bind (GsuppOK.liftPrimChal1 _ _ _ (by
    dsimp only [Expr.eval, Env.get, Expr.v0, Expr.v1]
    rw [projVal_prod]; exact hWP)) fun rsm hrsm => ?_
  rw [projVal_prod] at hrsm
  exact GsuppOK.ret ⟨encode_rdec_le_of_respFit hn t ht _ hrsm.1,
    hrsm.2, hSt.2.1, hSt.2.2⟩

private theorem mkRecvArm_sendH_honest (S : Setup) (F : AuthKindFuels) (opk : Bool)
    {n : ℕ} (hn : authWireMin ≤ n) (t : AuthQuery S) (ht : ((authGame S).encQ t).length ≤ n)
    (x0 : sendQTy.denote) (s : m5SlotShadowStHTy.denote) (qV : (authCodec S).Q.denote)
    (hq : (∃ u i bu, t = .sendOPK u i bu x0.2.2.2.1 x0.2.2.2.2) ∨
          (∃ u i bu, t = .sendNoOPK u i bu x0.2.2.2.1 x0.2.2.2.2))
    (hSt : m5SlotHonSt s) :
    GsuppOK pqPrfMkIface HonestMkAns (mkRecvArm_sendH S F opk)
      (.cons (embedVal sendQTy x0) (.cons s (.cons qV .nil)))
      (fun vr => (BitCodec.encode ((authCodec S).rdec t vr.1)).length ≤ n ∧ m5SlotHonSt vr.2) := by
  unfold mkRecvArm_sendH
  refine GsuppOK.shadowBindC
    (GsuppOK.liftPrimChal1 (m5SlotSendClosedHC S F.K_on F.K_ro opk) _ _ (by
      simp only [Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get]
      rw [projVal_prod, projVal_prod, projVal_prod, projVal_embedVal]
      exact legWP_m5SlotSendClosedHC _ _ _ _ t hq hSt.1 hSt.2.1))
    fun out hout => ?_
  rw [projVal_prod, projVal_prod, projVal_prod] at hout
  exact slotSyncMetaC_honest F.K_cap hn t ht .v0 (.snd (.fst .v2)) _ out.2
    hout.1 hout.2.1 hout.2.2 hSt.2.2

private theorem mkRecvArm_recvH_honest (S : Setup) (F : AuthKindFuels) (opk : Bool)
    {n : ℕ} (hn : authWireMin ≤ n) (t : AuthQuery S) (ht : ((authGame S).encQ t).length ≤ n)
    (x0 : recvQTy.denote) (msg0 : PreKeyMsg) (hMsg : x0.2.2.2 = preKeyMsgV msg0)
    (hq : (∃ u j o, t = .recvOPK u j o msg0) ∨ (∃ u j l, t = .recvNoOPK u j l msg0))
    (s : m5SlotShadowStHTy.denote) (qV : (authCodec S).Q.denote) (hSt : m5SlotHonSt s) :
    GsuppOK pqPrfMkIface HonestMkAns (mkRecvArm_recvH S F opk)
      (.cons (embedVal recvQTy x0) (.cons s (.cons qV .nil)))
      (fun vr => (BitCodec.encode ((authCodec S).rdec t vr.1)).length ≤ n ∧ m5SlotHonSt vr.2) := by
  unfold mkRecvArm_recvH
  refine GsuppOK.shadowBindC
    (GsuppOK.liftMk1 (m5SlotRecvChalClosedHC S F.K_on F.K_ro opk) _ _ (by
      simp only [Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get]
      rw [projVal_prod, projVal_prod, projVal_prod, projVal_embedVal]
      exact mkLegWP_m5SlotRecvChalClosedHC _ _ _ _ t msg0 hMsg hq hSt.1 hSt.2.1))
    fun out hout => ?_
  rw [projVal_prod, projVal_prod, projVal_prod] at hout
  exact slotSyncMetaC_honest F.K_cap hn t ht .v0 (.snd (.fst .v2)) _ out.2
    hout.1 hout.2.1 hout.2.2 hSt.2.2

theorem m5MkRecv_stHon_step (S : Setup) (b : QueryBudget) {w n : ℕ} (hw : 0 < w)
    (hn : authWireMin ≤ n) (s : (canonM5MkRecvR S b w hw).σ.denote) (t : AuthQuery S)
    (ht : ((authGame S).encQ t).length ≤ n) (hSt : m5SlotHonSt s)
    (v : ((authCodec S).R.prod (canonM5MkRecvR S b w hw).σ).denote)
    (hv : v ∈ gsupp (reSampI pqPrfMkIface (pqBaseSampFn w hw)) HonestMkAns
      (wireEval (canonM5MkRecvR S b w hw).handle (.cons s (.cons ((authCodec S).qenc t) .nil)))) :
    (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ n ∧ m5SlotHonSt v.2 := by
  have hvRaw : v ∈ gsupp pqPrfMkIface HonestMkAns
      (wireEval (prfMkRecvKindHandleCH S (AuthKindFuels.ofBudget S b))
        (.cons s (.cons ((authCodec S).qenc t) .nil))) :=
    gsupp_canonAuMk_subset hw (prfMkRecvKindHandleCH S (AuthKindFuels.ofBudget S b))
      (RedQueriesIn.handle (mkRecvH_inRange S b)) (.cons s (.cons ((authCodec S).qenc t) .nil)) hv
  set F := AuthKindFuels.ofBudget S b
  refine (?_ : GsuppOK pqPrfMkIface HonestMkAns (prfMkRecvKindHandleCH S F)
    (.cons s (.cons ((authCodec S).qenc t) .nil))
    (fun vr => (BitCodec.encode ((authCodec S).rdec t vr.1)).length ≤ n ∧ m5SlotHonSt vr.2)).run hvRaw
  unfold prfMkRecvKindHandleCH
  refine GsuppOK.ite
    (fun _ => GsuppOK.ret ⟨encode_rdec_le_of_respFit hn t ht _ trivial, hSt⟩)
    (fun _ => GsuppOK.dispAuthQ s t _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · rintro u rfl
    exact slotBaseArmChal_honest (arg := .nat) (fun mst u => m5InitPrin1KeyB false F.K_on mst u)
      hn (.initPrin u) ht u.val s _ hSt (legWP_m5InitPrin1KeyB false u _ hSt.1)
  · rintro u rfl
    exact slotBaseArmChal_honest (arg := .nat) (fun mst u => m5CorruptB false F.K_on mst u)
      hn (.corruptIK u) ht u.val s _ hSt (legWP_m5CorruptB false u _ hSt.1)
  · rintro u j rfl
    exact slotBaseArmChal_honest (arg := .prod .nat .nat) (fun mst x => m5GenSpkB false F.K_on mst x)
      hn (.genSPK u j) ht (u.val, j.val) s _ hSt (legWP_m5GenSpkB false u j _ hSt.1)
  · rintro u j o rfl
    exact slotBaseArmChal_honest (arg := .prod .nat (.prod .nat .nat)) (fun mst x => m5GenOpkB false F.K_on mst x)
      hn (.genOPK u j o) ht (u.val, (j.val, o.val)) s _ hSt (legWP_m5GenOpkB false u j o _ hSt.1)
  · rintro u i bu m0 m1 rfl
    exact mkRecvArm_sendH_honest S F true hn _ ht _ s _ (Or.inl ⟨u, i, bu, rfl⟩) hSt
  · rintro u i bu m0 m1 rfl
    exact mkRecvArm_sendH_honest S F false hn _ ht _ s _ (Or.inr ⟨u, i, bu, rfl⟩) hSt
  · rintro u j o msg rfl
    exact mkRecvArm_recvH_honest S F true hn _ ht _ msg rfl (Or.inl ⟨u, j, o, rfl⟩) s _ hSt
  · rintro u j l msg rfl
    exact mkRecvArm_recvH_honest S F false hn _ ht _ msg rfl (Or.inr ⟨u, j, l, rfl⟩) s _ hSt
  · rintro sec rfl; exact slotRoArm_honest aiPrfMk HonestMkAns hn sec ht s _ hSt
  · rintro rk dh rfl; exact slotRoRootArm_honest aiPrfMk HonestMkAns hn rk dh ht s _ hSt
  · rintro rfl
    exact GsuppOK.shadowArmC (R := fun out => out = (Sum.inl (), s.1)) (GsuppOK.ret rfl)
      fun _ hout => by cases hout; exact ⟨encode_rdec_le_of_respFit hn .revealDhSecrets ht _ trivial, hSt⟩
  · rintro sk rfl
    exact slotBaseArmChal_honest (arg := B 32) (fun mst sk => m5RegisterB false mst sk)
      hn (.registerKey sk) ht sk s _ hSt (legWP_m5RegisterB false sk _ hSt.1)

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfHonest
