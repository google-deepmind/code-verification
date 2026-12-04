/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonest  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLevQ  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhRespSound  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonGsuppTransfer
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhGsupp

/-!
# `canonAuTGdhR` handle preserves the honest state shape (`AuthGdhHonestPres`)

Untrusted, proof-side only.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonestPres

open _root_.ReductionDsl (Comp Ty pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (QueryBudget Setup)
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev (BLen TyLev auSigQShp tyLevConst
  queryOutLevCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLevQ (QOut qOutConst checkCompPostQ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonest (auGdhHonStShp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhRespEnc (auGdhRespShpK)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (a1g2ShadowStTy
  a1gArm_initPrin a1gArm_corrupt a1gArm_genOPK a1gArm_recv a1gArm_roQuery a1gArm_revealDh
  a1gArm_registerKey)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH (a1gArm_sendH
  a1gArm_genSPKH a1gArm_roRootQueryH)

/-- Byte shape of a `truncVal`-truncated value: declared width on `.pbytes k`, `b` elsewhere. -/
@[expose] def truncLev (b : BLen) : (t : Ty pqAtomicSig) → TyLev t
  | .base (.pbytes k) => BLen.const k
  | .prod t u => (truncLev b t, truncLev b u)
  | .opt t => truncLev b t
  | t => tyLevConst b t

/-- `KiTruncTag` as a `Bool`. -/
@[expose] def kiTruncB : pqAuthSigAndDdhIface.Tag → Bool
  | .inl (.inl _) => true
  | .inr (.inl _) => true
  | _ => false

/-- `qOutConst 932068 false`, with truncated widths on the `KiTruncTag` answers. -/
@[expose] def qOutTight : QOut := fun g se =>
  match qOutConst 932068 false g se with
  | some sc =>
      if kiTruncB g then
        some (truncLev (.const (queryOutLevCap 932068 g)) (pqAuthSigAndDdhIface.cod g))
      else some sc
  | none => none

@[expose] def auGdhHonHdlPostShp :
    TyLev (.prod Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authRespAtomicTy
      a1g2ShadowStTy) :=
  (auGdhRespShpK 30000 932068, auGdhHonStShp)

theorem auGdh_certH_arm1 (S : Setup) (b : QueryBudget) :
    checkCompPostQ qOutTight (.cons auSigQShp.1 (.cons auGdhHonStShp (.cons auSigQShp .nil)))
      (a1gArm_initPrin (AuthKindFuels.ofBudget S b)) auGdhHonHdlPostShp = true := by
  kernel_rfl

theorem auGdh_certH_arm2 (S : Setup) (b : QueryBudget) :
    checkCompPostQ qOutTight (.cons auSigQShp.2.1 (.cons auGdhHonStShp (.cons auSigQShp .nil)))
      (a1gArm_corrupt (AuthKindFuels.ofBudget S b)) auGdhHonHdlPostShp = true := by
  kernel_rfl

theorem auGdh_certH_arm3 (S : Setup) (b : QueryBudget) :
    checkCompPostQ qOutTight (.cons auSigQShp.2.2.1 (.cons auGdhHonStShp (.cons auSigQShp .nil)))
      (a1gArm_genSPKH (AuthKindFuels.ofBudget S b)) auGdhHonHdlPostShp = true := by
  kernel_rfl

theorem auGdh_certH_arm4 (S : Setup) (b : QueryBudget) :
    checkCompPostQ qOutTight (.cons auSigQShp.2.2.2.1 (.cons auGdhHonStShp (.cons auSigQShp .nil)))
      (a1gArm_genOPK (AuthKindFuels.ofBudget S b)) auGdhHonHdlPostShp = true := by
  kernel_rfl

theorem auGdh_certH_arm5 (S : Setup) (b : QueryBudget) :
    checkCompPostQ qOutTight (.cons auSigQShp.2.2.2.2.1 (.cons auGdhHonStShp (.cons auSigQShp .nil)))
      (a1gArm_sendH S (AuthKindFuels.ofBudget S b) true) auGdhHonHdlPostShp = true := by
  kernel_rfl

theorem auGdh_certH_arm6 (S : Setup) (b : QueryBudget) :
    checkCompPostQ qOutTight (.cons auSigQShp.2.2.2.2.2.1 (.cons auGdhHonStShp (.cons auSigQShp .nil)))
      (a1gArm_sendH S (AuthKindFuels.ofBudget S b) false) auGdhHonHdlPostShp = true := by
  kernel_rfl

theorem auGdh_certH_arm7 (S : Setup) (b : QueryBudget) :
    checkCompPostQ qOutTight (.cons auSigQShp.2.2.2.2.2.2.1 (.cons auGdhHonStShp (.cons auSigQShp .nil)))
      (a1gArm_recv S (AuthKindFuels.ofBudget S b) true) auGdhHonHdlPostShp = true := by
  kernel_rfl

theorem auGdh_certH_arm8 (S : Setup) (b : QueryBudget) :
    checkCompPostQ qOutTight (.cons auSigQShp.2.2.2.2.2.2.2.1 (.cons auGdhHonStShp (.cons auSigQShp .nil)))
      (a1gArm_recv S (AuthKindFuels.ofBudget S b) false) auGdhHonHdlPostShp = true := by
  kernel_rfl

theorem auGdh_certH_arm9 (S : Setup) (b : QueryBudget) :
    checkCompPostQ qOutTight (.cons auSigQShp.2.2.2.2.2.2.2.2.1 (.cons auGdhHonStShp (.cons auSigQShp .nil)))
      (a1gArm_roQuery (AuthKindFuels.ofBudget S b)) auGdhHonHdlPostShp = true := by
  kernel_rfl

theorem auGdh_certH_arm10 (S : Setup) (b : QueryBudget) :
    checkCompPostQ qOutTight (.cons auSigQShp.2.2.2.2.2.2.2.2.2.1 (.cons auGdhHonStShp (.cons auSigQShp .nil)))
      (a1gArm_roRootQueryH (AuthKindFuels.ofBudget S b)) auGdhHonHdlPostShp = true := by
  kernel_rfl

theorem auGdh_certH_arm11 (S : Setup) (b : QueryBudget) :
    checkCompPostQ qOutTight (.cons auSigQShp.2.2.2.2.2.2.2.2.2.2.1 (.cons auGdhHonStShp (.cons auSigQShp .nil)))
      (a1gArm_revealDh (AuthKindFuels.ofBudget S b)) auGdhHonHdlPostShp = true := by
  kernel_rfl

theorem auGdh_certH_arm12 (S : Setup) (b : QueryBudget) :
    checkCompPostQ qOutTight (.cons auSigQShp.2.2.2.2.2.2.2.2.2.2.2 (.cons auGdhHonStShp (.cons auSigQShp .nil)))
      (a1gArm_registerKey (AuthKindFuels.ofBudget S b)) auGdhHonHdlPostShp = true := by
  kernel_rfl

/-! ## Answer predicate recording the truncation witness, and its gsupp transfer -/

section AnsT

open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_query_inr_subset mem_gsupp_bind
  mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.QueryG (mem_gsupp_query)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuthLeafOK (canonAuthSigDdhTag
  nativeAnsAG_reSamp_eq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthSigDdhTagInRange CanonWidths
  canonAuthSigDdhQuery ansBridgeReSamp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT (canonAuTruncC canonAuTruncQuery)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc (truncQ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTruncFitsW (layEnc_truncVal_le_of_layNoNat
  truncE_eval_eq_truncVal truncVal)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (nativeAnsAG)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthSigDdhAnsBridge)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXArms (canonAuthSigDdhQuery_gsupp_leafG)
open _root_.ReductionDsl (Env Expr)
open OracleComp

/-- `nativeAnsAG` plus, on `kiTruncB` tags, a witness that the answer is a `truncVal` image of a
`nativeAnsAG` answer. -/
@[expose] def ansT (capG : pqAuthSigAndDdhIface.Tag → ℕ) : AnsPred pqAuthSigAndDdhIface :=
  fun g x y =>
    nativeAnsAG pqAuthSigDdhAnsBridge capG g x y ∧
      (kiTruncB g = true → ∃ y0, nativeAnsAG pqAuthSigDdhAnsBridge capG g x y0 ∧
        y = truncVal (pqAuthSigAndDdhIface.cod g) y0)

private theorem boolLay_len :
    ∀ (L : Computational.Proofs.WordRAM.Native.Layout.Lay (S := pqAtomicSig) .bool)
      (b1 b2 : Bool),
      (Computational.Proofs.WordRAM.Native.Layout.layEnc
        (Computational.Proofs.WordRAM.Compile.MacroWord.Ser.sEnc (S := pqAtomicSig)) L b1).length =
      (Computational.Proofs.WordRAM.Native.Layout.layEnc
        (Computational.Proofs.WordRAM.Compile.MacroWord.Ser.sEnc (S := pqAtomicSig)) L b2).length
  | .bool, _, _ => by simp [Computational.Proofs.WordRAM.Native.Layout.layEnc]
  | .tag (.one L'), b1, b2 => by
      simp [Computational.Proofs.WordRAM.Native.Layout.layEnc,
        Computational.Proofs.WordRAM.Native.Layout.TagLay.idx,
        Computational.Proofs.WordRAM.Native.Layout.tagPay, boolLay_len L' b1 b2]

/-- `canonAuTruncQuery` gsupp transfer, canon `nativeAnsAG` to raw `ansT`. -/
theorem canonKiTruncQuery_gsupp_leafT (W : CanonWidths) (capG : pqAuthSigAndDdhIface.Tag → ℕ)
    (hCap : ∀ g, capG (canonAuthSigDdhTag W g) ≤ capG g)
    {Γ : List (Ty pqAtomicSig)} (g : pqAuthSigAndDdhIface.Tag)
    (hg : AuthSigDdhTagInRange W g) (e : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g))
    (ρ : Env Γ) :
    gsupp pqAuthSigAndDdhIface (nativeAnsAG pqAuthSigDdhAnsBridge capG)
        (wireEval (canonAuTruncQuery W g e) ρ) ⊆
      gsupp pqAuthSigAndDdhIface (ansT capG) (wireEval (.query g e) ρ) := by
  have trunc_sub : kiTruncB g = true →
      gsupp pqAuthSigAndDdhIface (nativeAnsAG pqAuthSigDdhAnsBridge capG)
          (wireEval (truncQ (canonAuthSigDdhQuery W g e)) ρ) ⊆
        gsupp pqAuthSigAndDdhIface (ansT capG) (wireEval (.query g e) ρ) := by
    intro _ z hz
    obtain ⟨y, hy, hz'⟩ := mem_gsupp_bind hz
    have hzeq : z = truncVal (pqAuthSigAndDdhIface.cod g) y := by
      have hp := mem_gsupp_pure hz'
      rw [truncE_eval_eq_truncVal] at hp
      exact hp
    subst hzeq
    have hy' := canonAuthSigDdhQuery_gsupp_leafG W capG hCap g hg e ρ hy
    have hA := gsupp_query_inr_subset (I := pqAuthSigAndDdhIface)
      (nativeAnsAG pqAuthSigDdhAnsBridge capG) g (e.eval ρ) hy'
    exact mem_gsupp_query (I := pqAuthSigAndDdhIface) (ansT capG) g (e.eval ρ) _
      ⟨le_trans (layEnc_truncVal_le_of_layNoNat _ (pqAuthSigDdhAnsBridge.noNat g) y) hA,
        fun _ => ⟨y, hA, rfl⟩⟩
  have plain : kiTruncB g = false →
      gsupp pqAuthSigAndDdhIface (nativeAnsAG pqAuthSigDdhAnsBridge capG)
          (wireEval (.query g e) ρ) ⊆
        gsupp pqAuthSigAndDdhIface (ansT capG) (wireEval (.query g e) ρ) := by
    intro hb z hz
    have hA := gsupp_query_inr_subset (I := pqAuthSigAndDdhIface)
      (nativeAnsAG pqAuthSigDdhAnsBridge capG) g (e.eval ρ) hz
    exact mem_gsupp_query (I := pqAuthSigAndDdhIface) (ansT capG) g (e.eval ρ) z
      ⟨hA, fun h => absurd (hb.symm.trans h) Bool.false_ne_true⟩
  rcases g with (pt | ft) | (m | ⟨⟩)
  · cases pt with
    | isCanonical =>
      intro z hz
      dsimp only [canonAuTruncQuery, wireEval] at hz
      obtain ⟨x, hx, hz1⟩ := mem_gsupp_bind hz
      obtain rfl := mem_gsupp_pure hx
      obtain ⟨ok, hok, hz2⟩ := mem_gsupp_bind hz1
      obtain rfl := mem_gsupp_pure hok
      obtain ⟨y0, hy0, hz3⟩ := mem_gsupp_bind hz2
      obtain rfl := mem_gsupp_pure hz3
      let gCan : pqAuthSigAndDdhIface.Tag := Sum.inl (Sum.inl .isCanonical)
      have hA0 := gsupp_query_inr_subset (I := pqAuthSigAndDdhIface)
        (nativeAnsAG pqAuthSigDdhAnsBridge capG) gCan _ hy0
      have hAz : ∀ b : Bool,
          nativeAnsAG pqAuthSigDdhAnsBridge capG gCan (e.eval ρ) b :=
        fun b => le_of_eq_of_le (boolLay_len (pqAuthSigDdhAnsBridge.codLay gCan) b y0) hA0
      exact mem_gsupp_query (I := pqAuthSigAndDdhIface) (ansT capG)
        gCan (e.eval ρ) _ ⟨hAz _, fun _ => ⟨_, hAz _, rfl⟩⟩
    | _ => exact trunc_sub rfl
  · exact (canonAuthSigDdhQuery_gsupp_leafG W capG hCap _ hg e ρ).trans (plain rfl)
  · exact trunc_sub rfl
  · intro z hz
    dsimp only [canonAuTruncQuery, wireEval] at hz
    obtain ⟨x, hx, hz1⟩ := mem_gsupp_bind hz
    obtain rfl := mem_gsupp_pure hx
    obtain ⟨ok, hok, hz2⟩ := mem_gsupp_bind hz1
    obtain rfl := mem_gsupp_pure hok
    obtain ⟨y0, hy0, hz3⟩ := mem_gsupp_bind hz2
    obtain rfl := mem_gsupp_pure hz3
    let gDdh : pqAuthSigAndDdhIface.Tag := Sum.inr (Sum.inr ())
    have hA0 := gsupp_query_inr_subset (I := pqAuthSigAndDdhIface)
      (nativeAnsAG pqAuthSigDdhAnsBridge capG) gDdh _ hy0
    have hAz : ∀ b : Bool,
        nativeAnsAG pqAuthSigDdhAnsBridge capG gDdh (e.eval ρ) b :=
      fun b => le_of_eq_of_le (boolLay_len (pqAuthSigDdhAnsBridge.codLay gDdh) b y0) hA0
    exact mem_gsupp_query (I := pqAuthSigAndDdhIface) (ansT capG)
      gDdh (e.eval ρ) _ ⟨hAz _, fun h => Bool.noConfusion h⟩

/-- gsupp transfer through `reSampC f (canonAuTruncC W c)` into raw `ansT`. -/
theorem gsupp_canonKiTruncReSamp_authT (W : CanonWidths) (capG : pqAuthSigAndDdhIface.Tag → ℕ)
    (f : SampFn pqAuthSigAndDdhIface)
    (hfs : ∀ s x, support (f s x) ⊆ support (pqAuthSigAndDdhIface.smp.samp s x))
    (hCap : ∀ g, capG (canonAuthSigDdhTag W g) ≤ capG g)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) (hR : QueriesIn (AuthSigDdhTagInRange W) c)
    (ρ : Env Γ) :
    gsupp (reSampI pqAuthSigAndDdhIface f)
        (nativeAnsAG (ansBridgeReSamp pqAuthSigDdhAnsBridge f) capG)
        (wireEval (reSampC f (canonAuTruncC W c)) ρ) ⊆
      gsupp pqAuthSigAndDdhIface (ansT capG) (wireEval c ρ) := by
  rw [nativeAnsAG_reSamp_eq]
  refine (Computational.Proofs.WordRAM.Form1.Pqxdh.CanonGsuppTransfer.gsupp_reSampC_subset f hfs
    _ (canonAuTruncC W c) ρ).trans ?_
  exact Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhGsupp.gsupp_mapQueryComp_subset_in
    (fun g e => canonAuTruncQuery W g e) (AuthSigDdhTagInRange W)
    (ansT capG) (nativeAnsAG pqAuthSigDdhAnsBridge capG)
    (fun g hg e ρ' => canonKiTruncQuery_gsupp_leafT W capG hCap g hg e ρ') c hR ρ

/-- `truncVal` lands in `truncLev` from the constant shape. -/
theorem valLev_truncVal {L1 L2 L3 L4 : ℕ} (b : BLen) :
    ∀ (t : Ty pqAtomicSig) (v : t.denote),
      AuthSigValLev.ValLev L1 L2 L3 L4 t (tyLevConst b t) v →
        AuthSigValLev.ValLev L1 L2 L3 L4 t (truncLev b t) (truncVal t v)
  | .base s, v, h => by
      cases s <;> first
        | exact h
        | (show (List.take _ v).length ≤ (BLen.const _).eval L1 L2 L3 L4
           rw [List.length_take]
           simp [AuthSigValLev.BLen.eval, AuthSigValLev.BLen.const])
  | .unit, _, h => h
  | .bool, _, h => h
  | .nat, _, h => h
  | .opt _, none, _ => trivial
  | .opt t, some x, h => valLev_truncVal b t x h
  | .prod t u, v, h => ⟨valLev_truncVal b t v.1 h.1, valLev_truncVal b u v.2 h.2⟩
  | .sum _ _, _, h => h
  | .list _, _, h => h
  | .tbl _, _, h => h

end AnsT

/-! ## `qOutTight` soundness and the honest-state preservation step -/

section Pres

open Computational.Proofs.WordRAM.Compile.Interface (gsupp wireEval)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev (ValLev queryOutLev_sound
  auAuthSigDdhCapG_canon_eq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLevQ (QOutSound qOutConst_sound
  CheckPostGenQ checkPostGenQ_dispatchAuthQ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthSigDdhCapG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXArms (auGdh_capSend valLev_mono
  pqBaseSampFn_support_subsetG auTGdhAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonest (AuTGdhHonestSt)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhQencLev (auTGdh_qencLev)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampIn1 redQueriesIn_clampIn1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT (canonAuTGdhR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiSdJ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (a1g2H_inRange)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (authQueryAtomicTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH (a1g2KindProgH)
open _root_.SignalPqxdh (AuthQuery)
open _root_.SignalPqxdh.Security.RAM (authGame)
open _root_.SignalPqxdh.Costed (authCodec)

/-- `qOutTight` is sound for `ansT` at the `authAnsCap` caps. -/
theorem qOutTight_sound {L1 L2 L3 L4 : ℕ} :
    QOutSound L1 L2 L3 L4 (ansT (auAuthSigDdhCapG authAnsCap)) qOutTight := by
  intro g se sc x y hq hx hy
  have hC := qOutConst_sound (L1 := L1) (L2 := L2) (L3 := L3) (L4 := L4) false
    auGdh_capSend (fun _ => le_rfl)
  unfold qOutTight at hq
  split at hq
  · rename_i sc0 hsc0
    split at hq
    · rename_i hb
      cases hq
      obtain ⟨y0, hy0, rfl⟩ := hy.2 hb
      exact valLev_truncVal _ _ y0
        (queryOutLev_sound (spqrSendCap := 932068) auGdh_capSend (fun _ => le_rfl) g x y0 hy0)
    · cases hq
      exact hC g se sc x y hsc0 hx hy.1
  · cases hq

/-- `CheckPostGenQ` for the raw `handle` at the honest state shape. -/
theorem auGdh_checkPostGenH_handle (S : Setup) (b : QueryBudget) :
    CheckPostGenQ qOutTight (.cons auGdhHonStShp (.cons auSigQShp .nil))
      (clampIn1 (a1g2KindProgH S b)).handle auGdhHonHdlPostShp :=
  checkPostGenQ_dispatchAuthQ
    (.leaf (auGdh_certH_arm1 S b)) (.leaf (auGdh_certH_arm2 S b)) (.leaf (auGdh_certH_arm3 S b))
    (.leaf (auGdh_certH_arm4 S b)) (.leaf (auGdh_certH_arm5 S b)) (.leaf (auGdh_certH_arm6 S b))
    (.leaf (auGdh_certH_arm7 S b)) (.leaf (auGdh_certH_arm8 S b)) (.leaf (auGdh_certH_arm9 S b))
    (.leaf (auGdh_certH_arm10 S b)) (.leaf (auGdh_certH_arm11 S b))
    (.leaf (auGdh_certH_arm12 S b))

/-- `canonAuTGdhR` `handle` guarded support lands in the raw `handle` support under `ansT`. -/
theorem auTGdh_handle_gsupp_rawT (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w)
    (s : (a1g2KindProgH S b).σ.denote) (x : authQueryAtomicTy.denote) :
    gsupp (kiSdJ w hw0) (auTGdhAns w hw0)
        (wireEval (canonAuTGdhR S b w hw0).handle (.cons s (.cons x .nil))) ⊆
      gsupp pqAuthSigAndDdhIface (ansT (auAuthSigDdhCapG authAnsCap))
        (wireEval (clampIn1 (a1g2KindProgH S b)).handle (.cons s (.cons x .nil))) :=
  gsupp_canonKiTruncReSamp_authT tightWidths _ (pqBaseSampFn w hw0)
    (pqBaseSampFn_support_subsetG w hw0)
    (fun g => (auAuthSigDdhCapG_canon_eq tightWidths authAnsCap g).le) _
    (redQueriesIn_clampIn1 _ _ (a1g2H_inRange S b)).handle _

/-- **Honest-state preservation:** every `canonAuTGdhR` `handle` output from an honest-shaped
state on an in-budget query has an honest-shaped state. -/
theorem auTGdh_honPres (S : Setup) (b : QueryBudget) {w q_cap : ℕ} (hw0 : 0 < w)
    (hL : q_cap / 9 ≤ 2 ^ 192) (t : AuthQuery S) (ht : ((authGame S).encQ t).length ≤ q_cap)
    {s : (a1g2KindProgH S b).σ.denote} (hs : AuTGdhHonestSt q_cap s) :
    ∀ v ∈ gsupp (kiSdJ w hw0) (auTGdhAns w hw0)
      (wireEval (canonAuTGdhR S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil))),
      AuTGdhHonestSt q_cap v.2 := by
  intro v hv
  obtain ⟨L1, L2, L3, hsum, hxV⟩ := auTGdh_qencLev S t ht
  have H := AuthSigValLevQ.CheckPostGenQ.sound (L4 := q_cap / 9)
    (by have := hsum; have := hL; omega) hsum _ qOutTight_sound
    (auGdh_checkPostGenH_handle S b) (.cons s (.cons ((authCodec S).qenc t) .nil))
    ⟨valLev_mono (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) le_rfl _ _ hs, hxV, trivial⟩
    v (auTGdh_handle_gsupp_rawT S b hw0 s _ hv)
  exact H.2

end Pres

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonestPres
