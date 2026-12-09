/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5GdhRecvReach  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonRecvRej  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonTransfer  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.NatRangeCut
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonAns
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonCertsN
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonQOut
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonQShp
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonRespLenN
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonSendRej
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonestReach
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonestReachN
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhInitSplit
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLevQN
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore

/-!
# Honest-Run State & Response-Length Certificate for Audit-M5 `Auth.gdhRecv` (`AuthM5GdhRecvHonest`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).

Proves honest-run state preservation and response-length `≤ n` on `canonAuTGdhRecvR`:
* `IdealPlainLe q_cap s`: every stored `idealSessions` entry has `msgPlain.length ≤ q_cap / 18`.
* `AuTGdhRecvHonestSt q_cap s`: `ValLev 0 0 0 (q_cap / 9) a1g2RecvShadowStTy auGdhRecvHonStShp s ∧
  IdealPlainLe q_cap s`.
* `auTGdhRecv_honInit_gsupp`: `canonAuTGdhRecvR.init` lands in `AuTGdhRecvHonestSt q_cap` (empty
  `idealSessions` + `auGdhRecv_cert_init_hon`).
* `auTGdhRecv_honStep`: on any honest-oracle `canonAuTGdhRecvR.handle` step under
  `AuthGdhSideNoWireMax S b w n` and `((authGame S).encQ t).length ≤ n`, the encoded response is
  `≤ n` bits and the next state satisfies `AuTGdhRecvHonestSt n`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5GdhRecvHonest

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec)
open _root_.ReductionDsl (Comp Env Expr PB Ty Var pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery Bytes QueryBudget Setup)
open _root_.SignalPqxdh.Costed (authCodec authRdec authRT pqAuthSigAndDdhIface)
open _root_.SignalPqxdh.LegacyCosted (pqGapDhIface pqSig pqxdhOps)
open _root_.SignalPqxdh.Security.RAM (authGame)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (fgSimTy recvQTy sendQTy)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (liftGdhComp)
open Computational.Proofs.SignalPqxdh.AtomicLift (embedEnv embedTy embedVal embedVal_projVal mapComp
  mapExpr projVal tlAuthSigDdh)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  authQueryAtomicTy authRecvQAtomicTy authRespAtomicTy authSendQAtomicTy dispatchAuthQ)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (a1g2ShadowStTy
  a1gArm_corrupt a1gArm_genOPK a1gArm_initPrin a1gArm_registerKey a1gArm_revealDh a1gArm_roQuery
  sessAuxLegTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH (a1gArm_genSPKH
  a1gArm_roRootQueryH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecv
  (a1g2RecvKindInit a1g2RecvShadowStTy a1gRecvLiftA1gArm m5RecvExtraTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvH
  (a1g2RecvKindHandleH a1g2RecvKindProgH a1gRecvArm_recvH a1gRecvArm_sendH fgM5RecvSendShadowCH
   fgM5RecvSendShadowLegCH fgM5RecvShadowBH fgM5RecvShadowCH)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.PqMFAuthM5GdhRecv (a1g2RecvH_inRange canonAuTGdhRecvR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXArms (AuthGdhSideNoWireMax auTGdhAns
  pqBaseSampFn_support_subsetG valLev_mono)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonAns (auHonAnsP_of_sigDdhHonest)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonCertsN (auGdhHonRespShpN)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonQOut (auHonAnsP qOutHon qOutHon_sound)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonQShp (AuSendLenEq auHonQShp auQL1 auQL1_mul18_le
  auQL2 auQL2_kem_le auRecvKemLen auTGdh_qencLevHon)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonRecvRej (AllG RecvBadKem allG_bind
  allG_caseOpt allG_caseOpt_none allG_ite allG_kemDecaps allG_let allG_ret auHonRejP auKemRejP
  auKemRejP_of_honW auKemRejP_truncVal gsupp_liftGdh1 wireEval_dispatchAuthQ_recvNoOpk
  wireEval_dispatchAuthQ_recvOpk wireEval_dispatchAuthQ_sendNoOpk wireEval_dispatchAuthQ_sendOpk)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonRespLenN (auHonC5 auHonC8 auHonCo
  authRdec_encode_le_N)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonSendRej (SendBadLen wl_ite wl_letC wl_ret)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonTransfer (auHonAnsP_truncVal auTGdhHonAns
  gsupp_canonKiTruncReSamp_hon)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonest (auGdhHonStShp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonestReach (forall_gsupp_honAns hw0_of_side
  le_authNIO)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonestReachN (rdec_aNone_len recvBadKem_of_not
  sendBadLen_of_not two19_le_of_side)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhInitSplit (wireEval_clampPhase1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhRespSound (wireEval_dispatchAuthQ_ro
  wireEval_dispatchAuthQ_roRoot)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5GdhRecvReach (auGdhRecv_handle_noDh_raw
  auGdhRecv_init_post_gen auTGdhRecv_fits_of_side auTGdhRecv_init_gsupp_raw)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5GdhRecvReachCerts (auGdhRecvHonExtraShp
  auGdhRecvHonExtraShpL1 auGdhRecvHonHdlPostShpN auGdhRecvHonHdlPostShpRecv
  auGdhRecvHonRespShpRecv auGdhRecvHonStShp auGdhRecvHonStShpRecv auGdhRecvHonStShp_noL123
  auGdhRecv_certHonN_arm1 auGdhRecv_certHonN_arm10 auGdhRecv_certHonN_arm11
  auGdhRecv_certHonN_arm12 auGdhRecv_certHonN_arm2 auGdhRecv_certHonN_arm3 auGdhRecv_certHonN_arm4
  auGdhRecv_certHonN_arm5 auGdhRecv_certHonN_arm6 auGdhRecv_certHonN_arm7 auGdhRecv_certHonN_arm8
  auGdhRecv_certHonN_arm9 auGdhRecv_cert_init_hon auRecvHonArgShp auRecvHonQShp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev (BLen TyLev ValLev
  auAuthSigDdhCapG_canon_eq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLevQ (QOutSound)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLevQN (CheckPostGenQN tyLevNoL123
  valLev_zero_of_noL123)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampIn1 redQueriesIn_clampIn1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiSdJ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsAuth)

/-! ## §1. Honest State Predicate and `init` -/

/-- Every stored ideal session's plaintext has byte length `≤ q_cap / 18`. -/
@[expose] def IdealPlainLe (q_cap : ℕ) (s : a1g2RecvShadowStTy.denote) : Prop :=
  ∀ e ∈ s.2.1, e.2.2.2.2.2.2.2.2.2.2.2.2.2.1.length ≤ q_cap / 18

/-- Honest-run state predicate for `canonAuTGdhRecvR`. -/
@[expose] def AuTGdhRecvHonestSt (q_cap : ℕ) (s : a1g2RecvShadowStTy.denote) : Prop :=
  ValLev 0 0 0 (q_cap / 9) a1g2RecvShadowStTy auGdhRecvHonStShp s ∧ IdealPlainLe q_cap s

private theorem mem_gsupp_wireEval_bind {ι : Type} {T : OracleSpec ι}
    {I : _root_.ReductionDsl.Iface pqAtomicSig T} {A : AnsPred I}
    {Γ : List (Ty pqAtomicSig)} {U V : Ty pqAtomicSig}
    {c₁ : Comp pqAtomicOps I Γ U} {c₂ : Comp pqAtomicOps I (U :: Γ) V}
    {ρ : Env Γ} {v : V.denote}
    (hv : v ∈ gsupp I A (wireEval (.bind c₁ c₂) ρ)) :
    ∃ u ∈ gsupp I A (wireEval c₁ ρ), v ∈ gsupp I A (wireEval c₂ (.cons u ρ)) :=
  mem_gsupp_bind hv

private theorem mem_gsupp_wireEval_ret {ι : Type} {T : OracleSpec ι}
    {I : _root_.ReductionDsl.Iface pqAtomicSig T} {A : AnsPred I}
    {Γ : List (Ty pqAtomicSig)} {U : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ U} {ρ : Env Γ} {v : U.denote}
    (hv : v ∈ gsupp I A (wireEval (.ret e) ρ)) :
    v = e.eval ρ :=
  mem_gsupp_pure hv

private theorem mem_gsupp_wireEval_ite {ι : Type} {T : OracleSpec ι}
    {I : _root_.ReductionDsl.Iface pqAtomicSig T} {A : AnsPred I}
    {Γ : List (Ty pqAtomicSig)} {U : Ty pqAtomicSig}
    {cond : Expr pqAtomicOps Γ .bool}
    {t f : Comp pqAtomicOps I Γ U} {ρ : Env Γ} {v : U.denote}
    (hv : v ∈ gsupp I A (wireEval (.ite cond t f) ρ)) :
    (cond.eval ρ = true ∧ v ∈ gsupp I A (wireEval t ρ)) ∨
    (cond.eval ρ = false ∧ v ∈ gsupp I A (wireEval f ρ)) := by
  dsimp only [wireEval] at hv
  cases h : cond.eval ρ
  · rw [h] at hv; exact Or.inr ⟨rfl, hv⟩
  · rw [h] at hv; exact Or.inl ⟨rfl, hv⟩

private theorem auTGdhRecv_init_extra_nil_raw (S : Setup) (b : QueryBudget) (uv : Bytes × Bytes) :
    ∀ v ∈ gsupp pqAuthSigAndDdhIface
      (Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG.nativeAnsAG
        Computational.Proofs.WordRAM.Native.PqAnsBridge.pqAuthSigDdhAnsBridge
        (Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG.auAuthSigDdhCapG authAnsCap))
      (wireEval (clampIn1 (a1g2RecvKindProgH S b)).init (.cons uv .nil)),
      v.2.2 = ([], []) := by
  intro v hraw
  have hcl : wireEval (clampIn1 (a1g2RecvKindProgH S b)).init (.cons uv .nil) =
      wireEval (a1g2RecvKindInit S b)
        (.cons (Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn.clampFixedVal
          (.prod (PB 32) (PB 32)) uv) .nil) :=
    wireEval_clampPhase1 (a1g2RecvKindProgH S b).init uv
  rw [hcl] at hraw
  unfold a1g2RecvKindInit at hraw
  obtain ⟨_, -, hpure⟩ := mem_gsupp_wireEval_bind hraw
  rw [mem_gsupp_wireEval_ret hpure]
  rfl

/-- Every `canonAuTGdhRecvR.init` output has empty `extra` (`idealSessions = []`, `sendRecs = []`). -/
theorem auTGdhRecv_init_extra_nil (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w)
    (uv : Bytes × Bytes) :
    ∀ v ∈ gsupp (kiSdJ w hw0) (auTGdhAns w hw0)
      (wireEval (canonAuTGdhRecvR S b w hw0).init (.cons uv .nil)),
      v.2.2 = ([], []) := fun v hv =>
  auTGdhRecv_init_extra_nil_raw S b uv v (auTGdhRecv_init_gsupp_raw S b hw0 uv hv)

private theorem auTGdhRecv_honInit_of_raw (S : Setup) (b : QueryBudget) (uv : Bytes × Bytes)
    (q_cap : ℕ) :
    ∀ v ∈ gsupp pqAuthSigAndDdhIface
      (Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG.nativeAnsAG
        Computational.Proofs.WordRAM.Native.PqAnsBridge.pqAuthSigDdhAnsBridge
        (Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG.auAuthSigDdhCapG authAnsCap))
      (wireEval (clampIn1 (a1g2RecvKindProgH S b)).init (.cons uv .nil)),
      AuTGdhRecvHonestSt q_cap v.2 := by
  intro v hraw
  have hV := (auGdhRecv_init_post_gen S b auGdhRecvHonStShp
    (.leaf (auGdhRecv_cert_init_hon S b)) uv (q_cap / 9) v hraw).1
  have hnil : v.2.2.1 = [] := congrArg Prod.fst (auTGdhRecv_init_extra_nil_raw S b uv v hraw)
  exact ⟨hV, fun _ he => by rw [hnil] at he; exact False.elim (List.not_mem_nil he)⟩

/-- **Honest state at `init`** for `canonAuTGdhRecvR` (under `auTGdhAns` and hence `auTGdhHonAns`). -/
theorem auTGdhRecv_honInit_gsupp (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w)
    (uv : Bytes × Bytes) (q_cap : ℕ) :
    ∀ v ∈ gsupp (kiSdJ w hw0) (auTGdhAns w hw0)
      (wireEval (canonAuTGdhRecvR S b w hw0).init (.cons uv .nil)),
      AuTGdhRecvHonestSt q_cap v.2 := fun v hv =>
  auTGdhRecv_honInit_of_raw S b uv q_cap v (auTGdhRecv_init_gsupp_raw S b hw0 uv hv)

/-- **Honest state at `init`** under `auTGdhHonAns`. -/
theorem auTGdhRecv_honInit_gsupp_hon (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w)
    (uv : Bytes × Bytes) (q_cap : ℕ) :
    ∀ v ∈ gsupp (kiSdJ w hw0) (auTGdhHonAns w hw0)
      (wireEval (canonAuTGdhRecvR S b w hw0).init (.cons uv .nil)),
      AuTGdhRecvHonestSt q_cap v.2 :=
  forall_gsupp_honAns hw0 _ _ (auTGdhRecv_honInit_gsupp S b hw0 uv q_cap)

/-! ## §2. Canonical→Raw Honest Transfer with KEM Rejection -/

/-- **Honest handle transfer with KEM rejection** for `canonAuTGdhRecvR`. -/
theorem auTGdhRecv_honHandle_gsupp_rawRej (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w)
    (s : a1g2RecvShadowStTy.denote) (x : authQueryAtomicTy.denote) :
    gsupp (kiSdJ w hw0) (auTGdhHonAns w hw0)
        (wireEval (canonAuTGdhRecvR S b w hw0).handle (.cons s (.cons x .nil))) ⊆
      gsupp pqAuthSigAndDdhIface auHonRejP
        (wireEval (clampIn1 (a1g2RecvKindProgH S b)).handle (.cons s (.cons x .nil))) :=
  gsupp_canonKiTruncReSamp_hon tightWidths _ (fun g x y => auHonAnsP g x y ∧ auKemRejP g x y)
    (pqBaseSampFn w hw0) (pqBaseSampFn_support_subsetG w hw0)
    (fun g => (auAuthSigDdhCapG_canon_eq tightWidths authAnsCap g).le)
    (fun g x _ ⟨a, ha, hy⟩ =>
      ⟨hy ▸ auHonAnsP_of_sigDdhHonest tightWidths g x a ha,
        auKemRejP_of_honW tightWidths g x _ ⟨a, ha, hy⟩⟩)
    (fun g x y h => ⟨auHonAnsP_truncVal g x y h.1, auKemRejP_truncVal g x y h.2⟩) _
    (redQueriesIn_clampIn1 _ _ (a1g2RecvH_inRange S b)).handle _

/-! ## §3. Dispatch Reductions & Structural `extra`-Preservation -/

section Dispatch

private theorem wireEval_caseSum_inl' {ι : Type} {T : OracleSpec ι}
    {I : _root_.ReductionDsl.Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {U V R : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ (.sum U V)}
    {l : Comp pqAtomicOps I (U :: Γ) R} {r : Comp pqAtomicOps I (V :: Γ) R}
    {ρ : Env Γ} {x : U.denote} (he : e.eval ρ = .inl x) :
    wireEval (.caseSum e l r) ρ = wireEval l (.cons x ρ) := by
  dsimp only [wireEval]; rw [he]

private theorem wireEval_caseSum_inr' {ι : Type} {T : OracleSpec ι}
    {I : _root_.ReductionDsl.Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {U V R : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ (.sum U V)}
    {l : Comp pqAtomicOps I (U :: Γ) R} {r : Comp pqAtomicOps I (V :: Γ) R}
    {ρ : Env Γ} {y : V.denote} (he : e.eval ρ = .inr y) :
    wireEval (.caseSum e l r) ρ = wireEval r (.cons y ρ) := by
  dsimp only [wireEval]; rw [he]

variable {ι : Type} {T : OracleSpec ι} {I : _root_.ReductionDsl.Iface pqAtomicSig T}
  {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig}
  {qE : Expr pqAtomicOps Γ authQueryAtomicTy} {ρ : Env Γ}
  {a1 a2 : Comp pqAtomicOps I (.nat :: Γ) out}
  {a3 : Comp pqAtomicOps I (.prod .nat .nat :: Γ) out}
  {a4 : Comp pqAtomicOps I (.prod .nat (.prod .nat .nat) :: Γ) out}
  {a5 a6 : Comp pqAtomicOps I (authSendQAtomicTy :: Γ) out}
  {a7 a8 : Comp pqAtomicOps I (authRecvQAtomicTy :: Γ) out}
  {a9 : Comp pqAtomicOps I (PB 192 :: Γ) out}
  {a10 : Comp pqAtomicOps I (.prod (PB 32) (PB 32) :: Γ) out}
  {a11 : Comp pqAtomicOps I (.unit :: Γ) out}
  {a12 : Comp pqAtomicOps I (PB 32 :: Γ) out}

private theorem wireEval_dispatchAuthQ_initPrin {x : ℕ}
    (hq : qE.eval ρ = .inl x) :
    wireEval (dispatchAuthQ qE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12) ρ =
      wireEval a1 (.cons x ρ) := by
  unfold dispatchAuthQ; rw [wireEval_caseSum_inl' hq]

private theorem wireEval_dispatchAuthQ_corrupt {x : ℕ}
    (hq : qE.eval ρ = .inr (.inl x)) :
    wireEval (dispatchAuthQ qE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12) ρ =
      wireEval a2 (.cons x ρ) := by
  unfold dispatchAuthQ; rw [wireEval_caseSum_inr' hq, wireEval_caseSum_inl' rfl]
  exact Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore.wireEval_compRename _ _ _ _
    (fun v => by cases v <;> rfl)

private theorem wireEval_dispatchAuthQ_genSPK {x : ℕ × ℕ}
    (hq : qE.eval ρ = .inr (.inr (.inl x))) :
    wireEval (dispatchAuthQ qE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12) ρ =
      wireEval a3 (.cons x ρ) := by
  unfold dispatchAuthQ
  rw [wireEval_caseSum_inr' hq, wireEval_caseSum_inr' rfl, wireEval_caseSum_inl' rfl]
  exact Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore.wireEval_compRename _ _ _ _
    (fun v => by cases v <;> rfl)

private theorem wireEval_dispatchAuthQ_genOPK {x : ℕ × (ℕ × ℕ)}
    (hq : qE.eval ρ = .inr (.inr (.inr (.inl x)))) :
    wireEval (dispatchAuthQ qE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12) ρ =
      wireEval a4 (.cons x ρ) := by
  unfold dispatchAuthQ
  rw [wireEval_caseSum_inr' hq, wireEval_caseSum_inr' rfl, wireEval_caseSum_inr' rfl,
    wireEval_caseSum_inl' rfl]
  exact Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore.wireEval_compRename _ _ _ _
    (fun v => by cases v <;> rfl)

private theorem wireEval_dispatchAuthQ_revealDh {x : Unit}
    (hq : qE.eval ρ = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))))))) :
    wireEval (dispatchAuthQ qE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12) ρ =
      wireEval a11 (.cons x ρ) := by
  unfold dispatchAuthQ
  rw [wireEval_caseSum_inr' hq, wireEval_caseSum_inr' rfl, wireEval_caseSum_inr' rfl,
    wireEval_caseSum_inr' rfl, wireEval_caseSum_inr' rfl, wireEval_caseSum_inr' rfl,
    wireEval_caseSum_inr' rfl, wireEval_caseSum_inr' rfl, wireEval_caseSum_inr' rfl,
    wireEval_caseSum_inr' rfl, wireEval_caseSum_inl' rfl]
  exact Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore.wireEval_compRename _ _ _ _
    (fun v => by cases v <;> rfl)

private theorem wireEval_dispatchAuthQ_registerKey {x : Bytes}
    (hq : qE.eval ρ = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr x))))))))))) :
    wireEval (dispatchAuthQ qE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12) ρ =
      wireEval a12 (.cons x ρ) := by
  unfold dispatchAuthQ
  rw [wireEval_caseSum_inr' hq, wireEval_caseSum_inr' rfl, wireEval_caseSum_inr' rfl,
    wireEval_caseSum_inr' rfl, wireEval_caseSum_inr' rfl, wireEval_caseSum_inr' rfl,
    wireEval_caseSum_inr' rfl, wireEval_caseSum_inr' rfl, wireEval_caseSum_inr' rfl,
    wireEval_caseSum_inr' rfl, wireEval_caseSum_inr' rfl]
  exact Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore.wireEval_compRename _ _ _ _
    (fun v => by cases v <;> rfl)

end Dispatch

private theorem gsupp_a1gRecvLiftA1gArm_extra_eq {A : AnsPred pqAuthSigAndDdhIface}
    {qTy : Ty pqAtomicSig}
    (arm : Comp pqAtomicOps pqAuthSigAndDdhIface [qTy, a1g2ShadowStTy, authQueryAtomicTy]
      (.prod authRespAtomicTy a1g2ShadowStTy))
    (x : qTy.denote) (s : a1g2RecvShadowStTy.denote) (q : authQueryAtomicTy.denote)
    {v : authRespAtomicTy.denote × a1g2RecvShadowStTy.denote}
    (hv : v ∈ gsupp pqAuthSigAndDdhIface A
      (wireEval (a1gRecvLiftA1gArm arm) (.cons x (.cons s (.cons q .nil))))) :
    v.2.2 = s.2 := by
  unfold a1gRecvLiftA1gArm at hv
  obtain ⟨_, h1, hv⟩ := mem_gsupp_wireEval_bind hv
  obtain rfl := mem_gsupp_wireEval_ret h1
  obtain ⟨_, -, hv⟩ := mem_gsupp_wireEval_bind hv
  rw [mem_gsupp_wireEval_ret hv]
  rfl

private theorem gsupp_recvArm_template {A : AnsPred pqAuthSigAndDdhIface} (K : ℕ)
    (body : Comp pqxdhOps pqGapDhIface
      [.prod fgSimTy (.prod sessAuxLegTy (.prod m5RecvExtraTy recvQTy))]
      (.prod _root_.SignalPqxdh.Security.ReductionDsl.authRespTy (.prod fgSimTy sessAuxLegTy)))
    (x : authRecvQAtomicTy.denote) (s : a1g2RecvShadowStTy.denote) (q : authQueryAtomicTy.denote)
    {P : authRespAtomicTy.denote → Prop} (hNone : P (.inl ()))
    (hBody : AllG A body
      (.cons
        ((Expr.pair (.snd (.fst (.fst (.fst (.v1 : Expr pqAtomicOps
            [authRecvQAtomicTy, a1g2RecvShadowStTy, authQueryAtomicTy] _)))))
          (.pair (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.auxSessSliceE
              (.snd (.fst .v1))) (.pair (.snd .v1) .v0))).eval (.cons x (.cons s (.cons q .nil))) :
          (embedTy (.prod fgSimTy (.prod sessAuxLegTy (.prod m5RecvExtraTy recvQTy)))).denote)
        .nil)
      (fun z => P z.1))
    {v : authRespAtomicTy.denote × a1g2RecvShadowStTy.denote}
    (hv : v ∈ gsupp pqAuthSigAndDdhIface A
      (wireEval
        (.ite (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.a1gHaltGuard2E
            K (.fst (.fst (.fst (.fst .v1)))) (.snd (.fst (.fst (.fst .v1)))))
          (.ret (.pair Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.aNoneAtomicE .v1))
          (.bind
            (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.liftGdh1 body
              (.pair (.snd (.fst (.fst (.fst .v1))))
                (.pair (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.auxSessSliceE
                    (.snd (.fst .v1))) (.pair (.snd .v1) .v0))))
            (.ret (.pair (.fst .v0)
              (.pair
                (.pair
                  (.pair (.pair (.fst (.fst (.fst (.fst .v2)))) (.fst (.snd .v0)))
                    (.snd (.fst (.fst .v2))))
                  (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.auxPutSessSliceE
                    (.snd (.fst .v2)) (.snd (.snd .v0))))
                (.snd .v2))))))
        (.cons x (.cons s (.cons q .nil))))) :
    P v.1 ∧ v.2.2 = s.2 := by
  rcases mem_gsupp_wireEval_ite hv with ⟨-, hv⟩ | ⟨-, hv⟩
  · rw [mem_gsupp_wireEval_ret hv]; exact ⟨hNone, rfl⟩
  · obtain ⟨z, hz, hv⟩ := mem_gsupp_wireEval_bind hv
    rw [mem_gsupp_wireEval_ret hv]
    exact ⟨hBody z (gsupp_liftGdh1 _ _ _ hz), rfl⟩

private theorem gsupp_a1gRecvArm_recvH_extra_eq {A : AnsPred pqAuthSigAndDdhIface}
    (S : Setup) (F : AuthKindFuels) (opk : Bool)
    (x : authRecvQAtomicTy.denote) (s : a1g2RecvShadowStTy.denote) (q : authQueryAtomicTy.denote)
    {v : authRespAtomicTy.denote × a1g2RecvShadowStTy.denote}
    (hv : v ∈ gsupp pqAuthSigAndDdhIface A
      (wireEval (a1gRecvArm_recvH S F opk) (.cons x (.cons s (.cons q .nil))))) :
    v.2.2 = s.2 :=
  (gsupp_recvArm_template F.K_on (fgM5RecvShadowBH S F opk) x s q
    (P := fun _ => True) trivial (fun _ _ => trivial) hv).2

/-! ## §4. Shape Bridge Lemmas for `recv` Arms -/

private theorem valLev_swap_noL123 {a1 a2 a3 b1 b2 b3 L4 : ℕ} {t : Ty pqAtomicSig}
    (sh : TyLev t) (hno : tyLevNoL123 t sh = true) {x : t.denote}
    (hx : ValLev a1 a2 a3 L4 t sh x) : ValLev b1 b2 b3 L4 t sh x :=
  valLev_mono (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) le_rfl t sh
    (valLev_zero_of_noL123 t sh hno hx)

private theorem blen_eval_0_to_L1 {L1 c a4 L4 : ℕ} {x : Bytes}
    (h : x.length ≤ BLen.eval 0 0 0 L4 ⟨c, 0, 0, 0, a4⟩) :
    x.length ≤ BLen.eval L1 0 0 L4 ⟨c, 0, 0, 0, a4⟩ := by
  simp only [BLen.eval] at h ⊢; omega

private theorem blen_eval_0_to_L1_opt {L1 c a4 L4 : ℕ} {x : Option Bytes}
    (h : ValLev 0 0 0 L4 (.opt (PB 32)) ⟨c, 0, 0, 0, a4⟩ x) :
    ValLev L1 0 0 L4 (.opt (PB 32)) ⟨c, 0, 0, 0, a4⟩ x := by
  cases x with
  | none => trivial
  | some bs => exact blen_eval_0_to_L1 h

/-- Under `IdealPlainLe q_cap s` and `q_cap / 18 ≤ L1`, `auGdhRecvHonStShp` lifts to
`auGdhRecvHonStShpRecv` at levels `(L1, 0, 0, q_cap / 9)`. -/
private theorem valLev_honSt_to_honStRecv {q_cap L1 : ℕ} (h18 : q_cap / 18 ≤ L1)
    {s : a1g2RecvShadowStTy.denote}
    (hv : ValLev 0 0 0 (q_cap / 9) a1g2RecvShadowStTy auGdhRecvHonStShp s)
    (hi : IdealPlainLe q_cap s) :
    ValLev L1 0 0 (q_cap / 9) a1g2RecvShadowStTy auGdhRecvHonStShpRecv s := by
  refine ⟨valLev_mono (Nat.zero_le L1) le_rfl le_rfl le_rfl a1g2ShadowStTy auGdhHonStShp hv.1,
    ?_, fun p hp => ⟨(hv.2.2 p hp).1, blen_eval_0_to_L1 (hv.2.2 p hp).2⟩⟩
  intro e he
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, _,
      ⟨a1, a2, a3⟩, b1, b2, b3, b4, c1, c2, c3⟩ := hv.2.1 e he
  have h2 := hi e he
  refine ⟨valLev_mono (Nat.zero_le L1) le_rfl le_rfl le_rfl
      (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sessionIdTy)
      (Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev.tyLevConst (BLen.const 0) _) f1,
    blen_eval_0_to_L1 f2, blen_eval_0_to_L1 f3, blen_eval_0_to_L1 f4,
    blen_eval_0_to_L1_opt f5, blen_eval_0_to_L1 f6, blen_eval_0_to_L1 f7,
    blen_eval_0_to_L1 f8, blen_eval_0_to_L1 f9, blen_eval_0_to_L1_opt f10,
    blen_eval_0_to_L1 f11, blen_eval_0_to_L1 f12, blen_eval_0_to_L1 f13,
    ?_,
    ⟨blen_eval_0_to_L1 a1, blen_eval_0_to_L1 a2, blen_eval_0_to_L1 a3⟩,
    blen_eval_0_to_L1 b1, blen_eval_0_to_L1 b2, blen_eval_0_to_L1 b3, blen_eval_0_to_L1 b4,
    blen_eval_0_to_L1 c1, blen_eval_0_to_L1 c2, blen_eval_0_to_L1 c3⟩
  change e.2.2.2.2.2.2.2.2.2.2.2.2.2.1.length ≤ BLen.eval L1 0 0 (q_cap / 9) ⟨0, 1, 0, 0, 0⟩
  simp only [BLen.eval]; omega

/-- Swaps `L2` to `L1` on `recvOPK` / `recvNoOPK` query shapes (`auHonQShp` → `auRecvHonQShp`). -/
private theorem valLev_recvQ_to_recvHon {L1 L2 L4 : ℕ} (h12 : L2 ≤ L1)
    {x : authRecvQAtomicTy.denote}
    (hx : ValLev 0 L2 0 L4 authRecvQAtomicTy auHonQShp.2.2.2.2.2.2.1 x) :
    ValLev L1 0 0 L4 authRecvQAtomicTy auRecvHonArgShp x := by
  obtain ⟨h1, h2, h3, hh, heph, hpq, hct⟩ := hx
  refine ⟨h1, h2, h3,
    valLev_swap_noL123 _ (by kernel_rfl) hh,
    valLev_swap_noL123 _ rfl heph,
    valLev_swap_noL123 _ rfl hpq, ?_⟩
  change x.2.2.2.2.2.2.length ≤ BLen.eval L1 0 0 L4 ⟨0, 1, 0, 0, 0⟩
  change x.2.2.2.2.2.2.length ≤ BLen.eval 0 L2 0 L4 ⟨0, 0, 1, 0, 0⟩ at hct
  simp only [BLen.eval] at hct ⊢; omega

/-- Every `auGdhRecvHonRespShpRecv` value at `(L1, 0, 0, L4)` satisfies `auGdhHonRespShpN` at
`(0, L1, 0, L4)` (reusing `AuthGdhHonRespLenN.authRdec_encode_le_N`). -/
private theorem valLev_recvHonResp_to_honRespN {L1 L4 : ℕ} (r : authRT.denote)
    (hv : ValLev L1 0 0 L4 authRespAtomicTy auGdhRecvHonRespShpRecv r) :
    ValLev 0 L1 0 L4 authRespAtomicTy auGdhHonRespShpN r := by
  rcases r with u0 | ⟨a, b⟩ | pk | ⟨a, b⟩ | bnd | msg | ⟨dk, rk, ck, msg⟩ | u7 |
      ⟨dk, rk, ck, pt⟩ | dk | ⟨rk, ck⟩ | dh
  · exact hv
  · exact hv
  · exact hv
  · exact hv
  · change ValLev L1 0 0 L4 _ auGdhRecvHonRespShpRecv.2.2.2.2.1 bnd at hv
    change ValLev 0 L1 0 L4 _ auGdhHonRespShpN.2.2.2.2.1 bnd
    exact valLev_swap_noL123 _ (by kernel_rfl) hv
  · change ValLev L1 0 0 L4 _ auGdhRecvHonRespShpRecv.2.2.2.2.2.1 msg at hv
    change ValLev 0 L1 0 L4 _ auGdhHonRespShpN.2.2.2.2.2.1 msg
    obtain ⟨h1, h2, h3, h4⟩ := hv
    refine ⟨valLev_swap_noL123 _ (by kernel_rfl) h1,
      valLev_swap_noL123 _ rfl h2, valLev_swap_noL123 _ rfl h3, ?_⟩
    change msg.2.2.2.length ≤ BLen.eval 0 L1 0 L4 ⟨64, 1, 0, 0, 0⟩
    change msg.2.2.2.length ≤ BLen.eval L1 0 0 L4 (BLen.const 0) at h4
    simp only [BLen.eval, BLen.const] at h4 ⊢; omega
  · change ValLev L1 0 0 L4 _ auGdhRecvHonRespShpRecv.2.2.2.2.2.2.1 (dk, rk, ck, msg) at hv
    change ValLev 0 L1 0 L4 _ auGdhHonRespShpN.2.2.2.2.2.2.1 (dk, rk, ck, msg)
    obtain ⟨hd, hrk, hck, h1, h2, h3, h4⟩ := hv
    refine ⟨valLev_swap_noL123 _ (by kernel_rfl) hd,
      valLev_swap_noL123 _ rfl hrk, valLev_swap_noL123 _ rfl hck,
      valLev_swap_noL123 _ (by kernel_rfl) h1,
      valLev_swap_noL123 _ rfl h2, valLev_swap_noL123 _ rfl h3, ?_⟩
    change msg.2.2.2.length ≤ BLen.eval 0 L1 0 L4 ⟨64, 1, 0, 0, 0⟩
    change msg.2.2.2.length ≤ BLen.eval L1 0 0 L4 (BLen.const 0) at h4
    simp only [BLen.eval, BLen.const] at h4 ⊢; omega
  · exact hv
  · change ValLev L1 0 0 L4 _ auGdhRecvHonRespShpRecv.2.2.2.2.2.2.2.2.1 (dk, rk, ck, pt) at hv
    change ValLev 0 L1 0 L4 _ auGdhHonRespShpN.2.2.2.2.2.2.2.2.1 (dk, rk, ck, pt)
    obtain ⟨hd, hrk, hck, hpt⟩ := hv
    refine ⟨valLev_swap_noL123 _ (by kernel_rfl) hd,
      valLev_swap_noL123 _ rfl hrk, valLev_swap_noL123 _ rfl hck, ?_⟩
    change pt.length ≤ BLen.eval 0 L1 0 L4 ⟨64, 0, 1, 0, 0⟩
    change pt.length ≤ BLen.eval L1 0 0 L4 ⟨64, 1, 0, 0, 0⟩ at hpt
    simp only [BLen.eval] at hpt ⊢; omega
  · exact hv
  · exact hv
  · exact hv

/-! ## §5. Send-Arm Walks (`SendBadLen` Rejection & `IdealPlainLe` Preservation) -/

private theorem ite_true' {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by
  simp [h]

private theorem fgM5RecvSend_lenRej (S : Setup) (F : AuthKindFuels) (opk : Bool)
    (inp : (Ty.prod fgSimTy (.prod sessAuxLegTy (.prod m5RecvExtraTy sendQTy))).denote)
    (hlen : inp.2.2.2.2.2.2.1.length ≠ inp.2.2.2.2.2.2.2.length) :
    ∃ r, wireEval (mapComp tlAuthSigDdh (liftGdhComp (fgM5RecvSendShadowLegCH S F opk)))
        (embedEnv (.cons inp .nil)) = pure r ∧ r.1 = .inl () ∧ r.2.2.2 = embedVal m5RecvExtraTy inp.2.2.1 := by
  simp only [fgM5RecvSendShadowLegCH, fgM5RecvSendShadowCH,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV, Comp.iteC]
  rw [wl_letC, wl_letC, wl_letC, wl_letC, wl_ite]
  split
  · exact ⟨_, wl_ret _ _, rfl, rfl⟩
  · rw [wl_ite]
    split
    · exact ⟨_, wl_ret _ _, rfl, rfl⟩
    · rw [wl_letC, wl_letC, wl_letC, wl_letC, wl_letC, wl_letC, wl_letC, wl_letC, wl_ite]
      rw [ite_true' ?_]
      · exact ⟨_, wl_ret _ _, rfl, rfl⟩
      · cases opk <;>
          (simp [Expr.eval, _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.v,
            _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.natEq, Expr.bytesLen]
           exact (decide_eq_false hlen :
             decide (inp.2.2.2.2.2.2.1.length = inp.2.2.2.2.2.2.2.length) = false))

private theorem a1gRecvArm_sendH_lenRej (A : AnsPred pqAuthSigAndDdhIface) (S : Setup)
    (F : AuthKindFuels) (opk : Bool)
    (x : authSendQAtomicTy.denote) (s : a1g2RecvShadowStTy.denote) (q : authQueryAtomicTy.denote)
    (hlen : x.2.2.2.1.length ≠ x.2.2.2.2.length) :
    ∀ v ∈ gsupp pqAuthSigAndDdhIface A
      (wireEval (a1gRecvArm_sendH S F opk) (.cons x (.cons s (.cons q .nil)))),
      v.1 = .inl () ∧ v.2.2 = s.2 := by
  intro v hv
  unfold a1gRecvArm_sendH at hv
  rcases mem_gsupp_wireEval_ite hv with ⟨-, hv⟩ | ⟨-, hv⟩
  · rw [mem_gsupp_wireEval_ret hv]; exact ⟨rfl, rfl⟩
  · obtain ⟨z, hz, hv⟩ := mem_gsupp_wireEval_bind hv
    rw [mem_gsupp_wireEval_ret hv]
    have hz' := gsupp_liftGdh1 _ _ _ hz
    let a := (Expr.pair (.snd (.fst (.fst (.fst (.v1 : Expr pqAtomicOps
        [authSendQAtomicTy, a1g2RecvShadowStTy, authQueryAtomicTy] _)))))
      (.pair (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.auxSessSliceE
          (.snd (.fst .v1))) (.pair (.snd .v1) .v0))).eval (.cons x (.cons s (.cons q .nil)))
    have hdet := fgM5RecvSend_lenRej S F opk (projVal _ a) hlen
    simp only [embedEnv, embedVal_projVal] at hdet
    obtain ⟨r, hr, hr1, hr2⟩ := hdet
    have hz'' : z ∈ gsupp pqAuthSigAndDdhIface A (pure r) :=
      Eq.mp (congrArg (fun w => z ∈ gsupp pqAuthSigAndDdhIface A w) hr) hz'
    rw [mem_gsupp_pure hz'']
    have hex : embedVal m5RecvExtraTy
        (projVal (.prod fgSimTy (.prod sessAuxLegTy (.prod m5RecvExtraTy sendQTy))) a).2.2.1 = s.2 :=
      embedVal_projVal m5RecvExtraTy s.2
    exact ⟨hr1, hr2.trans hex⟩

private theorem allG_fgM5RecvSendShadowLegCH_idealPlain {A : AnsPred pqAuthSigAndDdhIface}
    (S : Setup) (F : AuthKindFuels) (opk : Bool) {B : ℕ}
    (a : (embedTy (.prod fgSimTy (.prod sessAuxLegTy (.prod m5RecvExtraTy sendQTy)))).denote)
    (hEx : ∀ e ∈ a.2.2.1.1, e.2.2.2.2.2.2.2.2.2.2.2.2.2.1.length ≤ B)
    (hm0 : a.2.2.2.2.2.2.1.length ≤ B) (hm1 : a.2.2.2.2.2.2.2.length ≤ B) :
    AllG A (fgM5RecvSendShadowLegCH S F opk) (.cons a .nil)
      (fun z => ∀ e ∈ z.2.2.2.1, e.2.2.2.2.2.2.2.2.2.2.2.2.2.1.length ≤ B) := by
  unfold fgM5RecvSendShadowLegCH
  refine allG_let (allG_let (allG_let (allG_let ?_)))
  unfold fgM5RecvSendShadowCH
  refine allG_ite (allG_ret hEx) (allG_ite (allG_ret hEx) ?_)
  refine allG_let (allG_let (allG_let (allG_let (allG_let (allG_let (allG_let (allG_let ?_)))))))
  refine allG_ite (allG_ret hEx) (allG_ite (allG_ret hEx) ?_)
  refine allG_caseOpt (allG_ret hEx) fun _ => allG_bind fun _ => allG_let ?_
  refine allG_ite (allG_ret hEx) (allG_bind fun _ => allG_ite (allG_ret hEx) ?_)
  refine allG_bind fun _ => allG_bind fun _ => allG_bind fun _ => allG_bind fun _ => ?_
  refine allG_bind fun _ => allG_bind fun _ => allG_bind fun _ => allG_ite (allG_ret hEx) ?_
  refine allG_bind fun _ => allG_caseOpt (allG_ret hEx) fun _ => allG_bind fun _ => allG_bind fun _ => ?_
  refine allG_bind fun _ => allG_bind fun _ => allG_let (allG_let ?_)
  refine allG_ite ?_ ?_
  · refine allG_bind fun _ => allG_bind fun _ => allG_bind fun _ => allG_bind fun _ =>
      allG_bind fun _ => allG_bind fun _ => allG_caseOpt (allG_ret hEx) fun _ =>
      allG_bind fun _ => allG_let (allG_bind fun _ => allG_let (allG_let (allG_let (allG_ret ?_))))
    intro e he
    rcases List.mem_cons.mp he with rfl | he'
    · dsimp only [Expr.eval, mapExpr]
      split_ifs <;> assumption
    · exact hEx e he'
  · refine allG_let (allG_bind fun _ => allG_bind fun _ => allG_bind fun _ =>
      allG_bind fun _ => allG_bind fun _ => allG_let (allG_bind fun _ => allG_bind fun _ =>
      allG_bind fun _ => allG_bind fun _ => allG_bind fun _ => allG_bind fun _ =>
      allG_bind fun _ => allG_caseOpt (allG_ret hEx) fun _ => allG_bind fun _ =>
      allG_let (allG_bind fun _ => allG_let (allG_let (allG_ret hEx)))))

private theorem a1gRecvArm_sendH_idealPlain {A : AnsPred pqAuthSigAndDdhIface}
    (S : Setup) (F : AuthKindFuels) (opk : Bool) {q_cap : ℕ}
    (x : authSendQAtomicTy.denote) (s : a1g2RecvShadowStTy.denote) (q : authQueryAtomicTy.denote)
    (hs : IdealPlainLe q_cap s)
    (hm0 : x.2.2.2.1.length ≤ q_cap / 18) (hm1 : x.2.2.2.2.length ≤ q_cap / 18) :
    ∀ v ∈ gsupp pqAuthSigAndDdhIface A
      (wireEval (a1gRecvArm_sendH S F opk) (.cons x (.cons s (.cons q .nil)))),
      IdealPlainLe q_cap v.2 := by
  intro v hv
  unfold a1gRecvArm_sendH at hv
  rcases mem_gsupp_wireEval_ite hv with ⟨-, hv⟩ | ⟨-, hv⟩
  · rw [mem_gsupp_wireEval_ret hv]; exact hs
  · obtain ⟨z, hz, hv⟩ := mem_gsupp_wireEval_bind hv
    rw [mem_gsupp_wireEval_ret hv]
    let a : (embedTy (.prod fgSimTy (.prod sessAuxLegTy (.prod m5RecvExtraTy sendQTy)))).denote :=
      (Expr.pair (.snd (.fst (.fst (.fst (.v1 : Expr pqAtomicOps
          [authSendQAtomicTy, a1g2RecvShadowStTy, authQueryAtomicTy] _)))))
        (.pair (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.auxSessSliceE
            (.snd (.fst .v1))) (.pair (.snd .v1) .v0))).eval (.cons x (.cons s (.cons q .nil)))
    exact allG_fgM5RecvSendShadowLegCH_idealPlain S F opk a hs hm0 hm1 z (gsupp_liftGdh1 _ _ _ hz)

/-! ## §6. Recv-Arm KEM Rejection Walk (`RecvBadKem` → `aNone`) -/

private theorem allG_fgM5RecvShadowBH_aNone {A : AnsPred pqAuthSigAndDdhIface}
    (S : Setup) (F : AuthKindFuels) (opk : Bool)
    (hA : ∀ g x y, A g x y → auKemRejP g x y)
    (a : (embedTy (.prod fgSimTy (.prod sessAuxLegTy (.prod m5RecvExtraTy recvQTy)))).denote)
    (hlen : a.2.2.2.2.2.2.1.2.2.2.2.2.length ≠ 1568) :
    AllG A (fgM5RecvShadowBH S F opk) (.cons a .nil) (fun v => v.1 = .inl ()) := by
  unfold fgM5RecvShadowBH
  refine allG_let (allG_let (allG_let (allG_let (allG_let (allG_let ?_)))))
  unfold fgM5RecvShadowCH
  refine allG_let (allG_let (allG_let (allG_let (allG_let ?_))))
  refine allG_ite (allG_ret rfl) (allG_let (allG_let (allG_let ?_)))
  refine allG_ite (allG_ret rfl) (allG_bind fun _ => allG_ite (allG_ret rfl) ?_)
  refine allG_caseOpt (allG_ret rfl) fun _ => allG_caseOpt (allG_ret rfl) fun _ => ?_
  refine allG_bind fun _ => allG_caseOpt (allG_ret rfl) fun _ => ?_
  refine allG_let (allG_bind fun _ => allG_bind fun _ => allG_ite (allG_ret rfl) ?_)
  exact allG_kemDecaps hA hlen (allG_caseOpt_none rfl (allG_ret rfl))

private theorem a1gRecvArm_recvH_kemRej {A : AnsPred pqAuthSigAndDdhIface}
    (S : Setup) (F : AuthKindFuels) (opk : Bool)
    (hA : ∀ g x y, A g x y → auKemRejP g x y)
    (x : authRecvQAtomicTy.denote) (s : a1g2RecvShadowStTy.denote) (q : authQueryAtomicTy.denote)
    (hlen : x.2.2.2.1.2.2.2.2.2.length ≠ 1568) :
    ∀ v ∈ gsupp pqAuthSigAndDdhIface A
      (wireEval (a1gRecvArm_recvH S F opk) (.cons x (.cons s (.cons q .nil)))),
      v.1 = .inl () := fun _ hv =>
  (gsupp_recvArm_template F.K_on (fgM5RecvShadowBH S F opk) x s q
    (P := fun r => r = .inl ()) rfl
    (allG_fgM5RecvShadowBH_aNone S F opk hA _ hlen) hv).1

/-! ## §7. Full Honest Handle Step (`auTGdhRecv_honStep`) -/

private theorem auTGdhRecv_honStep_send {S : Setup} {b : QueryBudget} {n : ℕ} (opk : Bool)
    {s : a1g2RecvShadowStTy.denote} {t : AuthQuery S}
    (ht : ((authGame S).encQ t).length ≤ n) (hn : 2 ^ 19 ≤ n) (hL : n / 9 ≤ 2 ^ 192)
    (hs : AuTGdhRecvHonestSt n s) {x : authSendQAtomicTy.denote}
    {v : authRespAtomicTy.denote × a1g2RecvShadowStTy.denote}
    (hraw' : v ∈ gsupp pqAuthSigAndDdhIface auHonRejP
      (wireEval (a1gRecvArm_sendH S (AuthKindFuels.ofBudget S b) opk)
        (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil)))))
    (h1 : auQL1 t = max x.2.2.2.1.length x.2.2.2.2.length) (h2 : auQL2 t = 0)
    (hbadOf : ¬ AuSendLenEq t → x.2.2.2.1.length ≠ x.2.2.2.2.length)
    (hcert : CheckPostGenQN qOutHon
      (.cons auHonQShp.2.2.2.2.1 (.cons auGdhRecvHonStShp (.cons auHonQShp .nil)))
      (a1gRecvArm_sendH S (AuthKindFuels.ofBudget S b) opk) auGdhRecvHonHdlPostShpN)
    (hxV : ValLev (auQL1 t) (auQL2 t) 0 (n / 9) authSendQAtomicTy auHonQShp.2.2.2.2.1 x)
    (hqV : ValLev (auQL1 t) (auQL2 t) 0 (n / 9) authQueryAtomicTy auHonQShp ((authCodec S).qenc t))
    (hsumQ : auQL1 t + auQL2 t ≤ n / 9)
    (hno : NoDhSecretsAuth v.1) :
    (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ n ∧ AuTGdhRecvHonestSt n v.2 := by
  have hL200 : auQL1 t + auQL2 t + 0 + n / 9 ≤ 2 ^ 194 := by omega
  have hQ : QOutSound (auQL1 t) (auQL2 t) 0 (n / 9) auHonRejP qOutHon :=
    fun g se sc x y hq hx hy => qOutHon_sound g se sc x y hq hx hy.1.1
  have hS0 : ValLev (auQL1 t) (auQL2 t) 0 (n / 9) a1g2RecvShadowStTy auGdhRecvHonStShp s :=
    valLev_mono (Nat.zero_le _) (Nat.zero_le _) le_rfl le_rfl _ _ hs.1
  have hpost := CheckPostGenQN.sound hL200 (by omega) auHonRejP hQ hcert
    (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil))) ⟨hxV, hS0, hqV, trivial⟩ v hraw'
  have hstV := valLev_zero_of_noL123 _ _ auGdhRecvHonStShp_noL123 hpost.2
  by_cases hlenEq : AuSendLenEq t
  · have h18 := auQL1_mul18_le t ht hlenEq
    have hlen := authRdec_encode_le_N v.1 hno hpost.1
    have hm0 : x.2.2.2.1.length ≤ n / 18 := by omega
    have hm1 : x.2.2.2.2.length ≤ n / 18 := by omega
    refine ⟨?_, hstV, a1gRecvArm_sendH_idealPlain S _ opk x s _ hs.2 hm0 hm1 v hraw'⟩
    change (BitCodec.encode (authRdec v.1)).length ≤ n
    simp only [auHonC5, auHonC8, auHonCo, h2] at hlen; omega
  · obtain ⟨hv1, hex⟩ := a1gRecvArm_sendH_lenRej auHonRejP S _ opk x s _ (hbadOf hlenEq) v hraw'
    refine ⟨?_, hstV, fun e he => hs.2 e (by rwa [← hex])⟩
    rw [hv1]; have := rdec_aNone_len S t; omega

private theorem auTGdhRecv_honStep_recv {S : Setup} {b : QueryBudget} {n : ℕ} (opk : Bool)
    {s : a1g2RecvShadowStTy.denote} {t : AuthQuery S}
    (ht : ((authGame S).encQ t).length ≤ n) (hn : 2 ^ 19 ≤ n) (hL : n / 9 ≤ 2 ^ 192)
    (hs : AuTGdhRecvHonestSt n s) {x : authRecvQAtomicTy.denote}
    {v : authRespAtomicTy.denote × a1g2RecvShadowStTy.denote}
    (hraw' : v ∈ gsupp pqAuthSigAndDdhIface auHonRejP
      (wireEval (a1gRecvArm_recvH S (AuthKindFuels.ofBudget S b) opk)
        (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil)))))
    (h1 : auQL1 t = 0)
    (hbadOf : ¬ (auQL2 t = 0 ∨ 1568 ≤ auRecvKemLen t) → x.2.2.2.1.2.2.2.2.2.length ≠ 1568)
    (hcert : CheckPostGenQN qOutHon
      (.cons auRecvHonArgShp (.cons auGdhRecvHonStShpRecv (.cons auRecvHonQShp .nil)))
      (a1gRecvArm_recvH S (AuthKindFuels.ofBudget S b) opk) auGdhRecvHonHdlPostShpRecv)
    (hxV : ValLev 0 (auQL2 t) 0 (n / 9) authRecvQAtomicTy auHonQShp.2.2.2.2.2.2.1 x)
    (hQEq : ValLev (max (auQL2 t) (n / 18)) 0 0 (n / 9) authQueryAtomicTy auRecvHonQShp
      ((authCodec S).qenc t))
    (hsumQ : auQL1 t + auQL2 t ≤ n / 9)
    (hno : NoDhSecretsAuth v.1) :
    (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ n ∧ AuTGdhRecvHonestSt n v.2 := by
  let L1 := max (auQL2 t) (n / 18)
  have hQR : QOutSound L1 0 0 (n / 9) auHonRejP qOutHon :=
    fun g se sc x y hq hx hy => qOutHon_sound g se sc x y hq hx hy.1.1
  have hArgV : ValLev L1 0 0 (n / 9) authRecvQAtomicTy auRecvHonArgShp x :=
    valLev_recvQ_to_recvHon (le_max_left _ _) hxV
  have hStV : ValLev L1 0 0 (n / 9) a1g2RecvShadowStTy auGdhRecvHonStShpRecv s :=
    valLev_honSt_to_honStRecv (le_max_right _ _) hs.1 hs.2
  have hpost := CheckPostGenQN.sound (L1 := L1) (L2 := 0) (L3 := 0) (L4 := n / 9)
    (by dsimp only [L1]; omega) (by dsimp only [L1]; omega) auHonRejP hQR hcert
    (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil))) ⟨hArgV, hStV, hQEq, trivial⟩ v hraw'
  have hstV := valLev_zero_of_noL123 _ _ auGdhRecvHonStShp_noL123 hpost.2
  have hex := gsupp_a1gRecvArm_recvH_extra_eq S _ opk x s _ hraw'
  refine ⟨?_, hstV, fun e he => hs.2 e (by rwa [← hex])⟩
  by_cases hkem : auQL2 t = 0 ∨ 1568 ≤ auRecvKemLen t
  · have hlen := authRdec_encode_le_N v.1 hno (valLev_recvHonResp_to_honRespN v.1 hpost.1)
    have hkemLe := auQL2_kem_le t ht
    change (BitCodec.encode (authRdec v.1)).length ≤ n
    simp only [auHonC5, auHonC8, auHonCo] at hlen
    dsimp only [L1] at hlen
    rcases hkem with h0 | h1568 <;> omega
  · have hv1 := a1gRecvArm_recvH_kemRej S _ opk (fun _ _ _ h => h.1.2) x s _ (hbadOf hkem) v hraw'
    rw [hv1]; have := rdec_aNone_len S t; omega

/-- **Honest handle step on `canonAuTGdhRecvR`:** under `AuthGdhSideNoWireMax S b w n`,
`((authGame S).encQ t).length ≤ n`, and `AuTGdhRecvHonestSt n s`, every `auTGdhHonAns`-supported
output has encoded response length `≤ n` and keeps `AuTGdhRecvHonestSt n`. -/
theorem auTGdhRecv_honStep {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hSide : AuthGdhSideNoWireMax S b w n) {s : a1g2RecvShadowStTy.denote} {t : AuthQuery S}
    (ht : ((authGame S).encQ t).length ≤ n) (hs : AuTGdhRecvHonestSt n s) :
    ∀ v ∈ gsupp (kiSdJ w (hw0_of_side hSide)) (auTGdhHonAns w (hw0_of_side hSide))
      (wireEval (canonAuTGdhRecvR S b w (hw0_of_side hSide)).handle
        (.cons s (.cons ((authCodec S).qenc t) .nil))),
      (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ n ∧ AuTGdhRecvHonestSt n v.2 := by
  intro v hv
  have hw0 := hw0_of_side hSide
  have hn : 2 ^ 19 ≤ n := two19_le_of_side hSide
  have hL : n / 9 ≤ 2 ^ 192 := (auTGdhRecv_fits_of_side hSide (le_authNIO n) (k := 0) (Nat.zero_le _)).1
  let v' : authRespAtomicTy.denote × a1g2RecvShadowStTy.denote := v
  have hraw : v' ∈ gsupp pqAuthSigAndDdhIface auHonRejP
      (wireEval (a1g2RecvKindHandleH S b) (.cons s (.cons ((authCodec S).qenc t) .nil))) :=
    auTGdhRecv_honHandle_gsupp_rawRej S b hw0 s _ hv
  have hno : NoDhSecretsAuth v'.1 :=
    auGdhRecv_handle_noDh_raw S b auHonRejP s _ v' hraw
  obtain ⟨hsumQ, hqV⟩ := auTGdh_qencLevHon S t ht
  have hL200 : auQL1 t + auQL2 t + 0 + n / 9 ≤ 2 ^ 194 := by omega
  have hQ : QOutSound (auQL1 t) (auQL2 t) 0 (n / 9) auHonRejP qOutHon :=
    fun g se sc x y hq hx hy => qOutHon_sound g se sc x y hq hx hy.1.1
  have hS0 : ValLev (auQL1 t) (auQL2 t) 0 (n / 9) a1g2RecvShadowStTy auGdhRecvHonStShp s :=
    valLev_mono (Nat.zero_le _) (Nat.zero_le _) le_rfl le_rfl _ _ hs.1
  have hLifted : ∀ {qTy : Ty pqAtomicSig}
      {qSh : TyLev qTy}
      {arm : Comp pqAtomicOps pqAuthSigAndDdhIface [qTy, a1g2ShadowStTy, authQueryAtomicTy]
        (.prod authRespAtomicTy a1g2ShadowStTy)},
      CheckPostGenQN qOutHon (.cons qSh (.cons auGdhRecvHonStShp (.cons auHonQShp .nil)))
        (a1gRecvLiftA1gArm arm) auGdhRecvHonHdlPostShpN →
      ∀ (y : qTy.denote), auQL1 t = 0 → auQL2 t = 0 →
      ValLev (auQL1 t) (auQL2 t) 0 (n / 9) qTy qSh y →
      wireEval (a1g2RecvKindHandleH S b)
          (.cons s (.cons ((authCodec S).qenc t) .nil)) =
        wireEval (a1gRecvLiftA1gArm arm) (.cons y (.cons s (.cons ((authCodec S).qenc t) .nil))) →
      (BitCodec.encode ((authCodec S).rdec t v'.1)).length ≤ n ∧ AuTGdhRecvHonestSt n v'.2 := by
    intro qTy qSh arm hcert y h1 h2 hyV heq
    have hraw' : v' ∈ gsupp pqAuthSigAndDdhIface auHonRejP
        (wireEval (a1gRecvLiftA1gArm arm) (.cons y (.cons s (.cons ((authCodec S).qenc t) .nil)))) := by
      rwa [heq] at hraw
    have hpost := CheckPostGenQN.sound hL200 (by omega) auHonRejP hQ hcert
      (.cons y (.cons s (.cons ((authCodec S).qenc t) .nil))) ⟨hyV, hS0, hqV, trivial⟩ v' hraw'
    have hlen := authRdec_encode_le_N v'.1 hno hpost.1
    have hstV := valLev_zero_of_noL123 _ _ auGdhRecvHonStShp_noL123 hpost.2
    have hex := gsupp_a1gRecvLiftA1gArm_extra_eq arm y s _ hraw'
    refine ⟨?_, hstV, fun e he => hs.2 e (by rwa [← hex])⟩
    change (BitCodec.encode (authRdec v'.1)).length ≤ n
    simp only [auHonC5, auHonC8, auHonCo, h1, h2] at hlen; omega
  cases t with
  | initPrin u =>
      exact hLifted (auGdhRecv_certHonN_arm1 S b) u.val rfl rfl (by exact hqV)
        (wireEval_dispatchAuthQ_initPrin (qE := .v1) rfl)
  | corruptIK u =>
      exact hLifted (auGdhRecv_certHonN_arm2 S b) u.val rfl rfl (by exact hqV)
        (wireEval_dispatchAuthQ_corrupt (qE := .v1) rfl)
  | genSPK u j =>
      exact hLifted (auGdhRecv_certHonN_arm3 S b) (u.val, j.val) rfl rfl (by exact hqV)
        (wireEval_dispatchAuthQ_genSPK (qE := .v1) rfl)
  | genOPK u j o =>
      exact hLifted (auGdhRecv_certHonN_arm4 S b) (u.val, j.val, o.val) rfl rfl (by exact hqV)
        (wireEval_dispatchAuthQ_genOPK (qE := .v1) rfl)
  | sendOPK u i bu m0 m1 =>
      rw [a1g2RecvKindHandleH, wireEval_dispatchAuthQ_sendOpk (qE := .v1) rfl] at hraw
      exact auTGdhRecv_honStep_send true ht hn hL hs hraw rfl rfl
        (sendBadLen_of_not (.sendOPK u i bu m0 m1 : AuthQuery S))
        (auGdhRecv_certHonN_arm5 S b) hqV hqV hsumQ hno
  | sendNoOPK u i bu m0 m1 =>
      rw [a1g2RecvKindHandleH, wireEval_dispatchAuthQ_sendNoOpk (qE := .v1) rfl] at hraw
      exact auTGdhRecv_honStep_send false ht hn hL hs hraw rfl rfl
        (sendBadLen_of_not (.sendNoOPK u i bu m0 m1 : AuthQuery S))
        (auGdhRecv_certHonN_arm6 S b) hqV hqV hsumQ hno
  | recvOPK k j o m =>
      rw [a1g2RecvKindHandleH, wireEval_dispatchAuthQ_recvOpk (qE := .v1) rfl] at hraw
      exact auTGdhRecv_honStep_recv true ht hn hL hs hraw rfl
        (recvBadKem_of_not (.recvOPK k j o m : AuthQuery S))
        (auGdhRecv_certHonN_arm7 S b) hqV (valLev_recvQ_to_recvHon (le_max_left _ _) hqV)
        hsumQ hno
  | recvNoOPK k j l m =>
      rw [a1g2RecvKindHandleH, wireEval_dispatchAuthQ_recvNoOpk (qE := .v1) rfl] at hraw
      exact auTGdhRecv_honStep_recv false ht hn hL hs hraw rfl
        (recvBadKem_of_not (.recvNoOPK k j l m : AuthQuery S))
        (auGdhRecv_certHonN_arm8 S b) hqV (valLev_recvQ_to_recvHon (le_max_left _ _) hqV)
        hsumQ hno
  | roQuery sec =>
      exact hLifted (auGdhRecv_certHonN_arm9 S b) sec rfl rfl (by exact hqV)
        (wireEval_dispatchAuthQ_ro (qE := .v1) rfl)
  | roRootQuery rk dh =>
      exact hLifted (auGdhRecv_certHonN_arm10 S b) (rk, dh) rfl rfl (by exact hqV)
        (wireEval_dispatchAuthQ_roRoot (qE := .v1) rfl)
  | revealDhSecrets =>
      exact hLifted (auGdhRecv_certHonN_arm11 S b) () rfl rfl (by exact hqV)
        (wireEval_dispatchAuthQ_revealDh (qE := .v1) rfl)
  | registerKey sk =>
      exact hLifted (auGdhRecv_certHonN_arm12 S b) sk rfl rfl (by exact hqV)
        (wireEval_dispatchAuthQ_registerKey (qE := .v1) rfl)

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5GdhRecvHonest
