/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.LoweringPipe  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiInitFin  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.MasterCert
import Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.UnifiedWalker
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidCost
import Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqAuthSigGdhDX

/-!
# Shared `AutoAbsIntV2` Domain, Pipe, `Auth.sig` Init/Finish Certs, & RO Renaming (`AuthSigV2Certs`)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigV2Certs

open OracleComp OracleSpec
open _root_.MainSecurity (Fits RAMMacros)
open _root_.ReductionDsl (AtomicPureOp AtomicSort B Comp Env Expr Iface Ops PB Sig Ty Var pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (Bytes QueryBudget Setup SetupFits32)
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface)
open _root_.SignalPqxdh.Security (authKindCounts)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (a1sFg eCaseOpt emptyAuthStE emptySimE fgSimTy v)
open SignalPqxdh.AtomicLift (compRename embedCtx embedTy exprRename liftRen mapExpr)
open SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels liftExpr1 wk1)
open SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (a1s2KindFinish a1s2KindInit a1s2ShadowStTy
  emptyFgAuthShadowAuxE fgAuthShadowAuxTy fgCoreArm_roQuery fgCoreOutTy liftCs0 liftCs1 liftGdh0 liftGdh1 wk0)
open SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH (a1s2KindProgH fgCoreArm_roRootQueryH)
open SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (aop)
open Compile.Auto.AbsDomain (AbsEnv AbsVal BaseAbs BoolAbs NatAbs OptTag SumTag)
open Compile.AutoAbsIntV2.LoweringPipe (PipeBundle astCompM_reSampC_inv cDepth_reSampC compFitsW_reSampC_of
  compQFit_reSampC_of gsupp_reSampC_subset unReSampAst unReSampSiteD)
open Compile.AutoAbsIntV2.RelAbsDomain (AutoExprOKRel AutoOKRel LevBaseDom PostTrue RelTrue
  autoOKRelAcc_bind_ret_acc autoOKRelAcc_of_autoOKRel autoOKRelAcc_renameM autoOKRel_of_acc levBaseAbs)
open Compile.CompCompile (compLen compReq)
open Compile.CompCompileOpsOn (redOpsB redOps_of_redOpsB)
open Compile.CompXBExact (exactX)
open Compile.DynSites (SiteD dynX)
open Compile.InlineFixedLitOps (sEnc_bv128_length sEnc_bv256_length sEnc_u32_length sEnc_u64_length sEnc_u8_length)
open Compile.Interface (AnsPred EnvFitsW ValFitsW opFitsK wireEval)
open Compile.MacroWord.Ser (sEnc)
open Compile.PqAuthMFTable (pqAuthEMF pqAuthMFOpB)
open Compile.PqMFTightAuth (a1s2H_finish_pb a1s2H_handle_pb a1s2H_init_pb authPhaseB authPhaseB_clampPhase1
  compNB_clampPhase1 compNodes_reSampC of_authPhaseB pqAuthTightCompLen_reSampC)
open Compile.ReSamp (SampFn reSampC reSampI)
open AuthGapDhReach (sEnc_bytes_len sEnc_pbytes_len)
open CanonAuFuelsT (canonAuTSigR canonAuTruncC)
open CanonComp (pqAuthSigDdhWireSecW tightWidths)
open Form1.Pqxdh.Link (pqBaseSampFn)
open PqCanonClampIn (clampFixedE clampIn1 clampPhase1 needsClamp redOpsB_pqAuthMFOpB_clampIn1 renClamp1)
open PqCanonKiInitFin (mapQueryComp_eq_self_of_noQB noQB)
open PqCanonSimHoles (authAnsCap)
open PqCanonTouchedAt (RedGenOK1HT pqCanon1HpOffOn pqCanonHm)
open PqQuerySerG (auAuthSigDdhCapG nativeAnsAG)
open Native.PqAnsBridge (pqAuthSigDdhAnsBridge)

abbrev IAu := pqAuthSigAndDdhIface
abbrev AuComp Γ t := Comp pqAtomicOps pqAuthSigAndDdhIface Γ t
abbrev AuExpr Γ t := Expr pqAtomicOps Γ t
abbrev RawAns := nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG authAnsCap)
abbrev auTSigAns (w : ℕ) (hw0 : 0 < w) :=
  nativeAnsAG (CanonComp.ansBridgeReSamp pqAuthSigDdhAnsBridge (pqBaseSampFn w hw0)) (auAuthSigDdhCapG authAnsCap)
abbrev SigEC (w : ℕ) (hw0 : 0 < w) := PqQuerySerG.pqECNatAuthSigDdhCapG w hw0 authAnsCap
private abbrev RSite (w : ℕ) := AutoPqAuthSigGdhDX.auSigDdhRawSiteD w

/-! ## §1. Shared `AutoAbsIntV2` Domain (`pqBaseAbs`), Operator Hooks, & `reSampPipeEq` -/

@[expose] def pqLevPred : (b : AtomicSort) → ℕ → pqAtomicSig.den b → Prop
  | .pbytes _, k, bs | .bytes _, k, bs => bs.length ≤ k | _, _, _ => True

theorem pqLevPred_mono (b : AtomicSort) (k₁ k₂ : ℕ) (v : pqAtomicSig.den b) (h : k₁ ≤ k₂) :
    pqLevPred b k₁ v → pqLevPred b k₂ v := by
  cases b with | pbytes _ | bytes _ => exact (·.trans h) | _ => exact id

@[expose] def pqBaseAbs : BaseAbs pqAtomicSig sEnc := levBaseAbs pqAtomicSig sEnc pqLevPred pqLevPred_mono
@[expose] def pbDom (L : ℕ) : LevBaseDom := ⟨L, L, 9 * L + 1⟩
@[expose] def fixDom (sz enc : ℕ) : LevBaseDom := ⟨0, sz, enc⟩
@[expose] def pbIo (L : ℕ) : ℕ := L / 32 + 2

private theorem blocks_div_le (x : ℕ) (w₀ : ℕ+) : (x + w₀.val - 1) / w₀.val ≤ x := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · rw [Nat.zero_add, Nat.div_eq_of_lt (by have := w₀.pos; omega)]
  · exact Nat.div_le_of_le_mul (Nat.sub_le_iff_le_add.mpr (by have := w₀.pos; nlinarith))

private theorem sat_pbDom {w L : ℕ} {m : ℕ+} {bs : Bytes} (h : bs.length ≤ L) :
    AbsVal.Sat pqBaseAbs w (PB m) (pbDom L) bs :=
  ⟨h, (blocks_div_le bs.length m).trans h, by change (sEnc (S := pqAtomicSig) (.pbytes m) bs).length ≤ 9 * L + 1; rw [sEnc_pbytes_len]; omega⟩

private theorem sat_bytesDom {w L : ℕ} {m : ℕ+} {bs : List (BitVec 8)} (h : bs.length ≤ L) :
    AbsVal.Sat pqBaseAbs w (B m) (pbDom L) bs :=
  ⟨h, (blocks_div_le bs.length m).trans h, by change (sEnc (S := pqAtomicSig) (.bytes m) bs).length ≤ 9 * L + 1; rw [sEnc_bytes_len]; omega⟩

@[expose] def pqOpVal : (o : AtomicPureOp) → AbsVal pqBaseAbs (pqAtomicOps.dom o) → AbsVal pqBaseAbs (pqAtomicOps.cod o)
  | .pbytesLit _ v, _ | .bytesLit _ v, _ => pbDom v.length
  | .pbytesTakeK _ k, _ => pbDom k.val | o, _ => AbsVal.bot pqBaseAbs (pqAtomicOps.cod o)

@[expose] def pqOpIo : (o : AtomicPureOp) → AbsVal pqBaseAbs (pqAtomicOps.dom o) → ℕ
  | .pbytesLit _ v, _ | .bytesLit _ v, _ => 1 + pbIo v.length
  | .pbytesTakeK _ k, a => pbIo a.lev + pbIo k.val | _, _ => 6

@[expose] def pqOpWork : (o : AtomicPureOp) → AbsVal pqBaseAbs (pqAtomicOps.dom o) → ℕ
  | .pbytesTakeK _ _, a => 38 * a.lev + 66 | o, a => 1377 * pqAtomicOps.cost o + 1377 * pqOpIo o a

@[expose] def pqOpSupported : (o : AtomicPureOp) → AbsVal pqBaseAbs (pqAtomicOps.dom o) → Prop
  | .pbytesLit w v, _ => pqAuthMFOpB (.pbytesLit w v) = true
  | .bytesLit w v, _ => pqAuthMFOpB (.bytesLit w v) = true
  | .pbytesTakeK _ _, _ => True | _, _ => False

@[expose] def pqOpHooks : Compile.Auto.Analyzer.OpAbsHooks pqAtomicOps pqBaseAbs where
  opVal := pqOpVal; opIo := pqOpIo; opWork := pqOpWork; opCond := pqOpSupported

theorem pqOpHooks_sound {w : ℕ} (hw : 64 ≤ w) : pqOpHooks.Sound w (pqAuthEMF w).opX := by
  intro o a x _ hsat hc
  have hB : pqAuthMFOpB o = true := by cases o with | pbytesLit _ _ | bytesLit _ _ => exact hc | pbytesTakeK _ _ => rfl | _ => exact hc.elim
  have hGen := Compile.PqAuthMFTable.pqAuthEMF_opTableOKSize_opB w hw o hB x
  cases o with
  | pbytesLit _ _ | bytesLit _ _ =>
      have hio : pqAtomicOps.ioW _ x ≤ pqOpIo _ a := by dsimp only [Ops.ioW, Ty.io, pqAtomicOps, AtomicSort.io, AtomicPureOp.eval, pqOpIo, pbIo]; omega
      exact ⟨by first | exact sat_pbDom le_rfl | exact sat_bytesDom le_rfl, hio, hGen.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 1377 hio) _)⟩
  | pbytesTakeK n k =>
      have h1 : x.length ≤ a.lev := hsat.1; have h2 := List.length_take_le k.val x
      refine ⟨sat_pbDom h2, by dsimp only [Ops.ioW, Ty.io, pqAtomicOps, AtomicSort.io, AtomicPureOp.eval, pqOpHooks, pqOpIo, pbIo]; omega, ?_⟩
      have hE : (pqAuthEMF w).opX (.pbytesTakeK n k) x = 38 * x.length + 66 := PqSigDdhQueryXTight.pqEMF_opX_pbytesTakeK w n k x
      dsimp only [pqOpHooks, pqOpWork]; omega
  | _ => exact hc.elim

@[expose] def absValAll (c lcap : ℕ) : (t : Ty pqAtomicSig) → AbsVal pqBaseAbs t
  | .base (.pbytes _) | .base (.bytes _) => pbDom c
  | .base .pu32 | .base .u32 => fixDom 1 32 | .base .u8 => fixDom 1 8 | .base .u64 => fixDom 1 64
  | .base .bv128 => fixDom 1 128 | .base .bv256 => fixDom 1 256 | .base .bv512 => fixDom 2 512
  | .base _ => ⟨0, 1, c⟩ | .unit => () | .bool => BoolAbs.top | .nat => NatAbs.mk c false
  | .opt t => (OptTag.any, absValAll c lcap t) | .prod t u => (absValAll c lcap t, absValAll c lcap u)
  | .sum t u => (SumTag.any, absValAll c lcap t, absValAll c lcap u)
  | .list t => (lcap, absValAll c lcap t) | .tbl t => absValAll c lcap t

@[expose] def pqSmpVal : (s : IAu.smp.Samp) → AbsVal pqBaseAbs (IAu.smp.sTy s)
  | .bool => BoolAbs.top | .index N => NatAbs.mk N false
  | .base .bv128 => fixDom 1 128 | .base .bv256 => fixDom 1 256 | .base .bv512 => fixDom 2 512

theorem pqBaseSmp_sat (w : ℕ) (s : IAu.smp.Samp) (x : (IAu.smp.sDom s).denote) (y : (IAu.smp.sTy s).denote)
    (hy : y ∈ support (IAu.smp.samp s x)) : AbsVal.Sat pqBaseAbs w (IAu.smp.sTy s) (pqSmpVal s) y := by
  cases s with
  | bool => trivial | index N => exact AuthMkSimDynXHooks.sampleIndex_le N y hy
  | base b => cases b with
    | bv128 => exact ⟨trivial, le_rfl, (sEnc_bv128_length 0 Empty y).le⟩
    | bv256 => exact ⟨trivial, le_rfl, (sEnc_bv256_length 0 Empty y).le⟩
    | bv512 => exact ⟨trivial, le_rfl, (Compile.InlineWordConvExtra.sEnc_bv512_length 0 Empty y).le⟩

private def pqSigDdhIfHooksNoQ (capG : IAu.Tag → ℕ) : Compile.Auto.Analyzer.IfAbsHooks IAu pqBaseAbs where
  smpVal s _ := pqSmpVal s; smpWork _ _ := 6; smpCond _ _ := True
  ansVal g _ := absValAll (capG g / 9) 0 (IAu.cod g); qDomCond _ _ := False; qWork _ _ := 0

private theorem pqSigDdhIfHooksNoQ_smpSound (w : ℕ) (capG : IAu.Tag → ℕ) :
    (pqSigDdhIfHooksNoQ capG).SmpSound w (RSite w).s :=
  fun s _ x _ _ _ => ⟨fun y hy => pqBaseSmp_sat w s x y hy, le_rfl⟩

theorem dynX_reSampC_eq_of_suppEq {S₀ O₀ ι₀ T₀} {I₀ : Iface (ι := ι₀) S₀ T₀} (f : SampFn I₀)
    (hEq : ∀ s x, support (f s x) = support (I₀.smp.samp s x)) (A : AnsPred (reSampI I₀ f))
    (W : SiteD O₀ (reSampI I₀ f)) {Γ t} (c : Comp O₀ I₀ Γ t) (ρ : Env Γ) :
    dynX (I := reSampI I₀ f) A W (reSampC f c) ρ = dynX (I := I₀) A (unReSampSiteD W) c ρ := by
  have hG {Γ' t'} (cm : Comp O₀ I₀ Γ' t') (ρ' : Env Γ') := RoBothAvlReach.gsupp_reSampC_eq f hEq A cm ρ'
  induction c with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind c _ ih1 ih2 => simp only [reSampC, dynX, ih1, ih2, hG c ρ]
  | ite _ _ _ ih1 ih2 => simp only [reSampC, dynX, ih1, ih2]; rfl
  | caseOpt e _ _ ih1 ih2 | caseSum e _ _ ih1 ih2 => simp only [reSampC, dynX]; cases e.eval ρ <;> simp [unReSampSiteD, ih1, ih2]
  | iter _ e bd ih => have hS (k) := hG (.iter k e bd) ρ; simp only [reSampC, dynX, wireEval] at hS ⊢; simp only [hS, ih]; rfl
  | foldM _ l z bd ih => have hS (k) := hG (.foldM k l z bd) ρ; simp only [reSampC, dynX, wireEval] at hS ⊢; simp only [hS, ih]; rfl
  | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih => simp only [reSampC, dynX, ih]; rfl

/-- Exact-support `reSampC` `PipeBundle` (unconditionally inhabited without `GsuppFiniteAll`). -/
@[expose] def reSampPipeEq {S₀ O₀ ι₀ T₀} {I₀ : Iface (ι := ι₀) S₀ T₀} (f : SampFn I₀)
    (hEq : ∀ s x, support (f s x) = support (I₀.smp.samp s x)) : PipeBundle S₀ S₀ O₀ O₀ I₀ (reSampI I₀ f) :=
  let hSub (s x y) (h : y ∈ support (f s x)) := (hEq s x) ▸ h
  { Pre _ := True, mapCtx := id, mapTy := id, mapEnv := id, mapVal _ := id
    liftComp c _ := reSampC f c, pullAns := id, pullQDom := id, pullSiteD := unReSampSiteD
    pullAst := unReSampAst, EncRel _ e₁ e₂ := e₁ = e₂, depthMul := 1, depthAdd := 0, pullQWt wt _ := wt
    pullSWt _ ws := ws, envFitsW_transport h _ hE := h ▸ hE
    gsupp_transport A c _ ρ y hy := ⟨y, gsupp_reSampC_subset f hSub A c ρ y hy, rfl⟩
    compFitsW_transport h A c _ ρ _ hF _ := h ▸ compFitsW_reSampC_of f hSub A c ρ hF
    compQFit_transport A Q c _ ρ hQ := compQFit_reSampC_of f hSub A Q c ρ hQ
    dynX_transport A W c _ ρ := (dynX_reSampC_eq_of_suppEq f hEq A W c ρ).le
    astCompM_transport sp c _ := (astCompM_reSampC_inv f sp c).le
    cDepth_transport c _ := by rw [cDepth_reSampC f c]; omega
    queries_transport wt ws c _ := by
      have hq : ∀ {Γ t} (cm : Comp O₀ I₀ Γ t), Comp.queries (I := reSampI I₀ f) wt ws (reSampC f cm) = Comp.queries (I := I₀) wt ws cm := by
        intro _ _ cm; induction cm <;> simp only [reSampC, Comp.queries, *]
      exact (hq c).le }

theorem fits_of_ge64 {w c : ℕ} (hw : 64 ≤ w) (hc : c < 2 ^ 64) : Fits w c :=
  lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide) hw)

theorem fits_of_le_mul_w {w c : ℕ} (hw : 64 ≤ w) (hc : c ≤ 2 ^ 55 * w) : Fits w c := by
  have hpow : w < 2 ^ (w - 55) := by
    have h : ∀ k, k + 64 < 2 ^ (k + 9) := fun k => by
      induction k with
      | zero => decide
      | succ k ih => rw [Nat.pow_succ]; omega
    simpa [Nat.sub_add_cancel hw, show w - 64 + 9 = w - 55 by omega] using h (w - 64)
  change c < 2 ^ w
  have h1 : 2 ^ 55 * w < 2 ^ 55 * 2 ^ (w - 55) := Nat.mul_lt_mul_of_pos_left hpow (by decide)
  rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega : 55 ≤ w)] at h1
  exact lt_of_le_of_lt hc h1

theorem queries_zero_of_noQB {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ t} (c : Comp pqAtomicOps I Γ t) (h : noQB c = true) : c.queries (fun _ => 1) (fun _ => 0) = 0 := by
  induction c with
  | ret _ | sample _ _ => rfl | query _ _ => cases h
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      simp only [noQB, Bool.and_eq_true] at h; simp [Comp.queries, ih1 h.1, ih2 h.2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => simp only [noQB] at h; simp [Comp.queries, ih h]

/-! ## §2. Syntactic Tail-Context Invariance for `fgCoreArm_roQuery` & `fgCoreArm_roRootQueryH` -/

private theorem liftRen_comp {S : Sig} {Γ Δ Ε : List (Ty S)} {a} (ξ₁ : ∀ {u}, Var Δ u → Var Ε u) (ξ₂ : ∀ {u}, Var Γ u → Var Δ u) :
    (fun {u} (v : Var (a :: Γ) u) => liftRen ξ₁ (liftRen ξ₂ v)) = (fun {u} (v : Var (a :: Γ) u) => liftRen (fun v' => ξ₁ (ξ₂ v')) v) := by funext u v; cases v <;> rfl
private theorem exprRename_comp {S O Γ Δ Ε t} (ξ₁ : ∀ {a}, Var Δ a → Var Ε a) (ξ₂ : ∀ {a}, Var Γ a → Var Δ a) (e : Expr (S := S) O Γ t) :
    exprRename ξ₁ (exprRename ξ₂ e) = exprRename (fun v => ξ₁ (ξ₂ v)) e := by induction e generalizing Δ Ε <;> simp only [exprRename, liftRen_comp, *]
private theorem compRename_comp {S O ι T} {I : Iface (ι := ι) S T} {Γ Δ Ε t} (ξ₁ : ∀ {a}, Var Δ a → Var Ε a) (ξ₂ : ∀ {a}, Var Γ a → Var Δ a) (c : Comp O I Γ t) :
    compRename ξ₁ (compRename ξ₂ c) = compRename (fun v => ξ₁ (ξ₂ v)) c := by induction c generalizing Δ Ε <;> simp only [compRename, exprRename_comp, liftRen_comp, *]
private theorem compRename_liftGdh1 {a out Γ Δ} (ξ : ∀ {u}, Var Γ u → Var Δ u) (c : Comp _ _ [a] out) (e : AuExpr Γ (embedTy a)) :
    compRename ξ (liftGdh1 c e) = liftGdh1 c (exprRename ξ e) := by
  dsimp only [liftGdh1, liftCs1, compRename]; congr 1
  exact (compRename_comp (I := IAu) (liftRen ξ) wk1 _).trans (by congr 1; funext u v; cases v with | zero => rfl | succ v => nomatch v)
private theorem compRename_liftGdh0 {out Γ Δ} (ξ : ∀ {u}, Var Γ u → Var Δ u) (c : Comp _ _ [] out) :
    compRename ξ (liftGdh0 (Γ := Γ) c) = liftGdh0 (Γ := Δ) c := by
  dsimp only [liftGdh0, liftCs0]; exact (compRename_comp (I := IAu) ξ wk0 _).trans (by congr 1; funext u v; nomatch v)

theorem fgCoreArm_roQuery_eq_ren (F : AuthKindFuels) :
    ∃ body : AuComp [.prod (embedTy fgSimTy) (.prod .nat (.prod fgAuthShadowAuxTy (.prod (PB 192) (B 192))))] fgCoreOutTy,
      ∀ {Γ} (s1 b1 a1 q1), fgCoreArm_roQuery F (Γ := Γ) s1 b1 a1 q1 =
        .bind (.ret (.pair s1 (.pair b1 (.pair a1 (.pair q1 (aop (.pbytesToBytes 192) q1)))))) (compRename wk1 body) := by
  obtain ⟨_, b, hb⟩ : ∃ (e0 : AuExpr [] _) (b : AuComp [_] fgCoreOutTy),
      fgCoreArm_roQuery F (Γ := []) (mapExpr (emptySimE (Γ := []) (.bool false))) (.nat 0) emptyFgAuthShadowAuxE (aop (.pbytesLit 192 []) .unit) = .bind (.ret e0) b := ⟨_, _, rfl⟩
  dsimp only [fgCoreArm_roQuery] at hb; injection hb with _ _ _ _ hb
  exact ⟨b, fun _ _ _ _ => by rw [← hb]; dsimp only [fgCoreArm_roQuery, compRename]; simp only [compRename_liftGdh1, compRename_liftGdh0]; rfl⟩

theorem fgCoreArm_roRootQueryH_eq_ren (F : AuthKindFuels) :
    ∃ body : AuComp [.prod (embedTy fgSimTy) (.prod .nat (.prod fgAuthShadowAuxTy (.prod (.prod (PB 32) (PB 32)) (.prod (B 32) (B 32)))))] fgCoreOutTy,
      ∀ {Γ} (s1 b1 a1 q1), fgCoreArm_roRootQueryH F (Γ := Γ) s1 b1 a1 q1 =
        .bind (.ret (.pair s1 (.pair b1 (.pair a1 (.pair q1 (.letE q1 (.pair (aop (.pbytesToBytes 32) (.fst .v0)) (aop (.pbytesToBytes 32) (.snd .v0))))))))) (compRename wk1 body) := by
  obtain ⟨_, b, hb⟩ : ∃ (e0 : AuExpr [] _) (b : AuComp [_] fgCoreOutTy),
      fgCoreArm_roRootQueryH F (Γ := []) (mapExpr (emptySimE (Γ := []) (.bool false))) (.nat 0) emptyFgAuthShadowAuxE (.pair (aop (.pbytesLit 32 []) .unit) (aop (.pbytesLit 32 []) .unit)) = .bind (.ret e0) b := ⟨_, _, rfl⟩
  dsimp only [fgCoreArm_roRootQueryH] at hb; injection hb with _ _ _ _ hb
  exact ⟨b, fun _ _ _ _ => by rw [← hb]; dsimp only [fgCoreArm_roRootQueryH, compRename]; simp only [compRename_liftGdh1, compRename_liftGdh0]; rfl⟩

/-! ## §3. Static `RedGenOK1HT` / `compLen` / `hp_le_hm` & `AutoAbsIntV2` `init`/`finish` Certs -/

private abbrev reSampSigP (w : ℕ) (hw0 : 0 < w) := reSampPipeEq (O₀ := pqAtomicOps) (I₀ := IAu) (pqBaseSampFn w hw0) (AuthCanonDomShort.pqBaseSampFn_support_eq w hw0)
private abbrev SigQF (w : ℕ) (hw0 : 0 < w) := fun g x => True ∧ (reSampSigP w hw0).fitQ w sEnc sEnc g x

theorem a1s2H_redOps (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) :
    redOpsB pqAuthMFOpB (canonAuTSigR S b w hw0) = true := by
  dsimp only [canonAuTSigR]
  rw [KernelSimCompile.redOpsB_reSampR, CanonAuFuelsT.redOpsB_canonAuTruncR_pqAuthMFOpB, redOpsB_pqAuthMFOpB_clampIn1]
  exact PqCanonMFOps.a1s2H_pqAuthMFOpB S b

theorem canonAuTSig_redGenOK1HT_cap (S : Setup) (b : QueryBudget) {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192) :
    let hw0 : 0 < w := by omega
    letI := ((pqAuthSigDdhWireSecW tightWidths).reSamp (pqBaseSampFn w hw0)).domCodec
    letI := ((pqAuthSigDdhWireSecW tightWidths).reSamp (pqBaseSampFn w hw0)).pairCodec
    RedGenOK1HT (I := reSampI IAu (pqBaseSampFn w hw0)) 35 w RAMMacros.none sEnc
      (auTSigAns w hw0) (pqAuthEMF w) (SigEC w hw0) (canonAuTSigR S b w hw0) :=
  AuthGdhSimMidCost.canonKiTrunc_pqAuthEMFG_redGenOK1HT tightWidths w authAnsCap hw64 hw192
    (by unfold authAnsCap; decide) (fits_of_ge64 hw64 (by unfold authAnsCap; decide))
    (clampIn1 (a1s2KindProgH S b)) (by rw [redOpsB_pqAuthMFOpB_clampIn1]; exact PqCanonMFOps.a1s2H_pqAuthMFOpB S b)

theorem canonAuTSig_phases_le_cap (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) :
    let hw0 : 0 < w := by omega
    let R := canonAuTSigR S b w hw0; let E := pqAuthEMF w; let EC := SigEC w hw0
    (compLen E EC R.init ≤ 4150000 ∧ compReq E EC R.init ≤ 2000000) ∧
    (compLen E EC R.handle ≤ 4150000 ∧ compReq E EC R.handle ≤ 2000000) ∧
    (compLen E EC R.finish ≤ 4150000 ∧ compReq E EC R.finish ≤ 2000000) := by
  have hw0 : 0 < w := by omega
  let f : SampFn IAu := pqBaseSampFn w hw0
  let qs := CanonComp.querySerReSamp (Native.PqQuerySer.pqAuthSigDdhQuerySer (w := w) hw0) f
  let qc := PqQuerySerG.nativeQueryCodeG qs hw0 (auAuthSigDdhCapG authAnsCap)
  have ph {L0 S0 Q0 N0 Γ t} (c0 : AuComp Γ t) (hPB : authPhaseB L0 S0 Q0 c0 = true)
      (hNB : Compile.PqMFNodesKeyInd.compNB N0 c0 = true) (_ : L0 + 900 * Q0 ≤ 4150000) (_ : 7 * (N0 + 40 * Q0) ≤ 2000000) :
      let c1 := reSampC f (canonAuTruncC tightWidths c0)
      compLen (pqAuthEMF w) (SigEC w hw0) c1 ≤ 4150000 ∧ compReq (pqAuthEMF w) (SigEC w hw0) c1 ≤ 2000000 := by
    obtain ⟨pL, _, pQ⟩ := of_authPhaseB hPB; have mN := Compile.PqMFNodesKeyInd.compNodes_le_of_nb hNB
    obtain ⟨_, _, _, hN, hT⟩ := CanonAuFuelsT.canonKiTruncC_auth_stats tightWidths c0
    let c1 := reSampC f (canonAuTruncC tightWidths c0)
    have cL := Compile.PqMFTightAuthCodec.compLen_asmExtCodeC_le hw hw0 f rfl qc (PqQuerySerG.queryLG qs hw0 _) c1
    have cR := Compile.PqMFTightAuthCodec.compReq_asmExtCodeC_le_7_nodes hw hw0 f rfl qc (PqQuerySerG.queryRG qs hw0 _) c1
    simp only [c1, pqAuthTightCompLen_reSampC] at cL; simp only [c1, compNodes_reSampC] at cR
    have := hT.trans (Nat.add_le_add pL (Nat.mul_le_mul_left _ pQ)); have := hN.trans (Nat.add_le_add mN (Nat.mul_le_mul_left _ pQ))
    change compLen _ (Compile.ExtAssembleC.asmExtCodeC _ qc _) _ ≤ _ ∧ compReq _ (Compile.ExtAssembleC.asmExtCodeC _ qc _) _ ≤ _
    exact ⟨by omega, by omega⟩
  exact ⟨ph _ (authPhaseB_clampPhase1 (a1s2H_init_pb S b)) (compNB_clampPhase1 (Compile.PqMFNodesAuth1.a1s2H_init_nb S b)) (by decide) (by decide),
    ph _ (a1s2H_handle_pb S b) (Compile.PqMFNodesAuth1.a1s2H_handle_nb S b) (by decide) (by decide),
    ph _ (a1s2H_finish_pb S b) (Compile.PqMFNodesAuth1.a1s2H_finish_nb S b) (by decide) (by decide)⟩

private theorem noQB_a1s2Init (S : Setup) (b : QueryBudget) : noQB (clampPhase1 (a1s2KindInit S b)) = true := by kernel_rfl
private theorem noQB_a1s2Finish : noQB a1s2KindFinish = true := by kernel_rfl
private theorem canonAuTSigR_eq_pipe {w : ℕ} (hw0 : 0 < w) {Γ t} (c : AuComp Γ t) (h : noQB c = true) :
    reSampC (pqBaseSampFn w hw0) (canonAuTruncC tightWidths c) = (reSampSigP w hw0).liftComp c trivial := by
  dsimp only [reSampSigP, reSampPipeEq, canonAuTruncC]; rw [mapQueryComp_eq_self_of_noQB _ _ h]

theorem canonAuTSig_hp_le_hm (S : Setup) (b : QueryBudget) {w n c0 c1 : ℕ}
    (hw0 : 0 < w) (hq192 : b.q_total ≤ 2 ^ 192) (hc0 : c0 ≤ authKindCounts b 0) (hc1 : c1 ≤ authKindCounts b 1) :
    let R := canonAuTSigR S b w hw0
    pqCanon1HpOffOn w (UnboundedAssembly.authNIO n) R.init.cost R.finish.cost
      (PqCanonFuels.canonAuthNatFuels b n (PqCanonHeadline.canonAuthSplitNums S b)).sigXF 10850 (authKindCounts b 0) n 280 100 6800050000
      (PqCanonHeadline.canonAuthSplitNums S b).sig c0 c1 ≤ pqCanonHm S b (b.q_ro + b.q_roRoot) (UnboundedAssembly.authNIO n) n := by
  have hEq {Γ t} (c : AuComp Γ t) (h : noQB c = true) :
      (reSampC (pqBaseSampFn w hw0) (canonAuTruncC tightWidths c)).cost = (reSampC (pqBaseSampFn w hw0) (CanonComp.canonAuthSigDdhC tightWidths c)).cost := by
    dsimp only [canonAuTruncC, CanonComp.canonAuthSigDdhC]; rw [mapQueryComp_eq_self_of_noQB _ _ h, mapQueryComp_eq_self_of_noQB _ _ h]
  dsimp only
  rw [show (canonAuTSigR S b w hw0).init.cost = (KeyIndKernelSim.canonAuSigR S b w hw0).init.cost from hEq _ (noQB_a1s2Init S b),
      show (canonAuTSigR S b w hw0).finish.cost = (KeyIndKernelSim.canonAuSigR S b w hw0).finish.cost from hEq _ noQB_a1s2Finish]
  exact PqCanonTouchedAt.canonAuSig_hp_le_hm_offOn S b hw0 hq192 hc0 hc1

private def isPqTy : Ty pqAtomicSig → Bool
  | .base (.pbytes _) | .base (.bytes _) | .base .pu32 | .base .u8 | .base .u32 | .base .u64
  | .base .bv128 | .base .bv256 | .base .bv512 | .unit | .bool | .nat => true
  | .base _ => false | .opt t | .list t | .tbl t => isPqTy t | .prod t u | .sum t u => isPqTy t && isPqTy u

private theorem absValAll_sat_of_valFitsW {w : ℕ} :
    ∀ (t : Ty pqAtomicSig) (_ : isPqTy t = true) (v : t.denote), ValFitsW w sEnc t v → AbsVal.Sat pqBaseAbs w t (absValAll (2 ^ w) (2 ^ w) t) v
  | .base b, ht, v, hv => by
      cases b with
      | pbytes k => have h1 : (sEnc (S := pqAtomicSig) (.pbytes k) v).length < 2 ^ w := hv; rw [sEnc_pbytes_len] at h1; exact sat_pbDom (by omega)
      | bytes k => have h1 : (sEnc (S := pqAtomicSig) (.bytes k) v).length < 2 ^ w := hv; rw [sEnc_bytes_len] at h1; exact sat_bytesDom (by omega)
      | pu32 => exact ⟨trivial, le_rfl, (Compile.InlineWordOps2.sEnc_pu32_length 0 Empty v).le⟩
      | u8 => exact ⟨trivial, le_rfl, (sEnc_u8_length 0 Empty v).le⟩
      | u32 => exact ⟨trivial, le_rfl, (sEnc_u32_length 0 Empty v).le⟩
      | u64 => exact ⟨trivial, le_rfl, (sEnc_u64_length 0 Empty v).le⟩
      | bv128 => exact ⟨trivial, le_rfl, (sEnc_bv128_length 0 Empty v).le⟩
      | bv256 => exact ⟨trivial, le_rfl, (sEnc_bv256_length 0 Empty v).le⟩
      | bv512 => exact ⟨trivial, le_rfl, (Compile.InlineWordConvExtra.sEnc_bv512_length 0 Empty v).le⟩
      | fin _ | pk | idKey | plain | pt | ghostSt | binSt => cases ht
  | .unit, _, _, _ | .bool, _, _, _ => trivial | .nat, _, _, hv => Nat.le_of_lt hv
  | .opt t, ht, v, hv => by cases v with | none => trivial | some x => exact absValAll_sat_of_valFitsW t ht x hv
  | .prod t u, ht, v, hv => by simp only [isPqTy, Bool.and_eq_true] at ht; exact ⟨absValAll_sat_of_valFitsW t ht.1 v.1 hv.1, absValAll_sat_of_valFitsW u ht.2 v.2 hv.2⟩
  | .sum t u, ht, v, hv => by simp only [isPqTy, Bool.and_eq_true] at ht; cases v with | inl x => exact absValAll_sat_of_valFitsW t ht.1 x hv | inr y => exact absValAll_sat_of_valFitsW u ht.2 y hv
  | .list t, ht, _, hv => ⟨Nat.le_of_lt hv.1, fun x hx => absValAll_sat_of_valFitsW t ht x (hv.2 x hx)⟩
  | .tbl t, ht, f, hv => fun i hi => absValAll_sat_of_valFitsW t ht (f i) (hv i hi)

local macro "pq_hooks_dsimp" : tactic =>
  `(tactic| dsimp only [pqOpHooks, pqOpVal, pqOpIo, pqOpWork, pqOpSupported, pqSigDdhIfHooksNoQ,
    pqSmpVal, pbDom, pbIo, fixDom, pqAtomicOps, AtomicPureOp.cost, List.length_nil, List.length_cons, PNat.val_ofNat, PNat.mk_coe])
local macro "pq_base_dsimp" : tactic => `(tactic| dsimp only [pqBaseAbs, levBaseAbs, pbDom, fixDom, absValAll])

private theorem emptyFgAuthShadowAuxE_auto {w : ℕ} (hw64 : 64 ≤ w) {Γ} (ε : AbsEnv pqBaseAbs Γ) :
    AutoExprOKRel w sEnc pqBaseAbs (RSite w).f ε RelTrue (emptyFgAuthShadowAuxE (Γ := Γ)) (absValAll (2 ^ 32) 0 _) PostTrue 2000000 := by
  auto_expr_v2 pqOpHooks (pqOpHooks_sound hw64) hooks:= pq_hooks_dsimp base:= pq_base_dsimp
    leaf:= first | (dsimp only [opFitsK]; apply fits_of_le_mul_w hw64; omega) | (apply fits_of_ge64 hw64; omega) rel:= trivial

private theorem emptySimE_auto {w : ℕ} (_hw64 : 64 ≤ w) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (ε : AbsEnv pqBaseAbs (embedCtx Γ)) (v : Var Γ .bool) :
    AutoExprOKRel w sEnc pqBaseAbs (RSite w).f ε RelTrue (mapExpr (emptySimE (.var v))) (absValAll (2 ^ 32) 0 _) PostTrue 200000 := by
  have he : AutoExprOKRel w sEnc pqBaseAbs (RSite w).f ε RelTrue (mapExpr (.var v)) BoolAbs.top PostTrue 0 := fun _ _ _ _ => ⟨trivial, trivial, trivial, le_rfl⟩
  have hSt : AutoExprOKRel w sEnc pqBaseAbs (RSite w).f ε RelTrue (mapExpr (emptyAuthStE (.var v))) (absValAll (2 ^ 32) 0 _) PostTrue 100000 := by
    auto_expr_v2 pqOpHooks (pqOpHooks_sound _hw64) base:= pq_base_dsimp lemmas:=[he] rel:= trivial
  auto_expr_v2 pqOpHooks (pqOpHooks_sound _hw64) base:= pq_base_dsimp lemmas:=[hSt] rel:= trivial

private theorem compRename_eq_renameM {S₀ O₀ ι T} {I : Iface S₀ T} {Γ Δ : List (Ty S₀)} {t} (ξ : ∀ {u}, Var Γ u → Var Δ u) (c : Comp (ι := ι) O₀ I Γ t) :
    compRename ξ c = c.renameM (fun ⦃_u⦄ v => ξ v) := by
  have hl {Γ' Δ' : List (Ty S₀)} {a} (ξ' : ∀ {u}, Var Γ' u → Var Δ' u) :
      (fun ⦃u⦄ (v : Var (a :: Γ') u) => liftRen ξ' v) = (fun ⦃u⦄ (v : Var (a :: Γ') u) => _root_.ReductionDsl.liftRen (fun ⦃_u⦄ v => ξ' v) v) := by funext u v; cases v <;> rfl
  have he : ∀ {Γ' Δ' : List (Ty S₀)} {u} (ξ' : ∀ {a}, Var Γ' a → Var Δ' a) (e : Expr O₀ Γ' u), exprRename ξ' e = e.renameM (fun ⦃_a⦄ v => ξ' v) := by
    intro _ Δ' _ _ e; induction e generalizing Δ' <;> simp only [exprRename, Expr.renameM, *]
  induction c generalizing Δ <;> simp only [compRename, Comp.renameM, *]

noncomputable abbrev exSig (w : ℕ) (hw0 : 0 < w) {Γ t} := exactX (I := reSampI IAu (pqBaseSampFn w hw0)) (auTSigAns w hw0) (pqAuthEMF w) (SigEC w hw0) (Γ := Γ) (t := t)

private theorem exactX_of_noQB_autoOKRel {w cap : ℕ} (hw0 : 0 < w) {Γ t} {ε : AbsEnv pqBaseAbs Γ} {outA : AbsVal pqBaseAbs t}
    (c : AuComp Γ t) (hno : noQB c = true) (ρ : Env Γ)
    (hOps : Compile.CodeSizeDepth.CompOps (fun o => pqAuthMFOpB o = true) (reSampC (pqBaseSampFn w hw0) (canonAuTruncC tightWidths c)))
    (hSrc : AutoOKRel w sEnc pqBaseAbs RawAns (SigQF w hw0) (RSite w) ε RelTrue c outA PostTrue cap) (hEnv : EnvFitsW w sEnc ρ) (hSat : AbsEnv.Sat pqBaseAbs w ε ρ) :
    exSig w hw0 (reSampC (pqBaseSampFn w hw0) (canonAuTruncC tightWidths c)) ρ ≤ cap := by
  have hAuto := (reSampSigP w hw0).autoOKRel_of_source (w := w) (enc₁ := sEnc) (enc₂ := sEnc) rfl
    (A₂ := auTSigAns w hw0) (Q₂ := fun _ _ => True) (W₂ := AutoPqAuthSigGdhDX.auSigDdhSiteD w hw0) (c := c) trivial
    (Rel₁ := RelTrue) (Rel₂ := RelTrue) (fun ρ hF hS' hR => ⟨ρ, rfl, hF, hS', hR⟩) (fun _ _ hS' hP => ⟨hS', hP⟩) hSrc
  rw [canonAuTSigR_eq_pipe hw0 c hno] at hOps ⊢
  exact (AutoPqAuthSigGdhDX.auSigDdh_exactX_le_dynX hw0 _ hOps ρ).trans (hAuto.toDynXLe hEnv hSat trivial)

/-- **`AutoAbsIntV2` (`auto_comp_v2` + `reSampPipeEq.autoOKRel_of_source`)**: `auTSig_xInit`. -/
theorem auTSig_xInit (S : Setup) (b : QueryBudget) {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hS : SetupFits32 S) {pk : Bytes} (hpk : pk.length ≤ 200000) :
    let hw0 : 0 < w := by omega
    exSig w hw0 (canonAuTSigR S b w hw0).init (.cons pk .nil) ≤ 1000000000 := by
  intro hw0
  have hMin : min b.q_total (min S.N_spk_tot S.N_recv) ≤ 2 ^ 32 := (Nat.min_le_right _ _).trans ((Nat.min_le_right _ _).trans hS.2.1)
  have hAux := @emptyFgAuthShadowAuxE_auto w hw64; have hSim := @emptySimE_auto w hw64
  have hInit : AutoOKRel w sEnc pqBaseAbs RawAns (SigQF w hw0) (RSite w) (AbsEnv.cons (pbDom 32) AbsEnv.nil) RelTrue (a1s2KindInit S b)
      ((), (((((pbDom 32, (pbDom 32, (BoolAbs.top, (NatAbs.mk (2 ^ 32) false, NatAbs.mk (2 ^ 32) false)))),
        absValAll (2 ^ 32) 0 _), NatAbs.mk (2 ^ 32) false),
        (NatAbs.mk (2 ^ 32) false, (pbDom 32, (OptTag.any, (pbDom 0, pbDom 0))))), absValAll (2 ^ 32) 0 _)) PostTrue 9000000 := by
    have hNid : S.N_id ≤ 2 ^ 32 := hS.1
    auto_comp_v2 pqOpHooks (pqSigDdhIfHooksNoQ (auAuthSigDdhCapG authAnsCap)) (pqOpHooks_sound hw64)
      (pqSigDdhIfHooksNoQ_smpSound w (auAuthSigDdhCapG authAnsCap)) (fun _ _ _ _ _ hc => False.elim hc)
      hooks:= pq_hooks_dsimp base:= pq_base_dsimp lemmas:=[hSim, hAux]
      leaf:= first | exact hMin | (apply fits_of_ge64 hw64; have := hMin; omega) rel:= trivial
  have hClamp : AutoExprOKRel w sEnc pqBaseAbs (RSite w).f (AbsEnv.cons (pbDom 200000) AbsEnv.nil) RelTrue (clampFixedE (PB 32) .v0) (pbDom 32) PostTrue (1377 * 200000 + 1000000) := by
    have hF : Fits w (16 * w * (200000 / 32 + 2 + (32 / 32 + 2) + 1)) := fits_of_ge64 hw64 (by have := Nat.mul_le_mul_left 16 hw192; omega)
    auto_expr_v2 pqOpHooks (pqOpHooks_sound hw64) hooks:= pq_hooks_dsimp base:= pq_base_dsimp
      leaf:= first | (dsimp only [opFitsK]; exact hF) | (apply fits_of_ge64 hw64; omega)
  have hSrc := autoOKRel_of_acc (c := clampPhase1 (a1s2KindInit S b)) (cap := 1377 * 200000 + 10000000) (by
    dsimp only [clampPhase1, needsClamp, ite_true]; rw [compRename_eq_renameM]
    exact autoOKRelAcc_bind_ret_acc (Rk := RelTrue) (P := PostTrue) (used' := 1377 * 200000 + 1000000) hClamp (fun _ _ _ _ _ _ => trivial) (Nat.zero_add _).le
      (autoOKRelAcc_renameM (ε := AbsEnv.cons (pbDom 32) AbsEnv.nil) (R := RelTrue) (P := PostTrue) (fun ⦃_u⦄ v => renClamp1 v)
        (fun _ v => by cases v with | zero => exact ⟨le_rfl, le_rfl, le_rfl⟩ | succ v => nomatch v) (fun _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial)
        (autoOKRelAcc_of_autoOKRel hInit (AbsVal.le_refl _ _ _) (fun _ _ _ _ _ _ _ => trivial) (by omega))))
  have hEnv : EnvFitsW w sEnc (Env.cons (S := pqAtomicSig) (t := PB 32) pk .nil) :=
    ⟨by change Fits w (sEnc (S := pqAtomicSig) (.pbytes 32) pk).length; rw [sEnc_pbytes_len]; exact fits_of_ge64 hw64 (by omega), trivial⟩
  exact (exactX_of_noQB_autoOKRel hw0 (clampPhase1 (a1s2KindInit S b)) (noQB_a1s2Init S b) (.cons pk .nil)
    (redOps_of_redOpsB (O := pqAtomicOps) pqAuthMFOpB _ (a1s2H_redOps S b hw0)).1 hSrc hEnv ⟨sat_pbDom hpk, trivial⟩).trans (by omega)

/-- **`AutoAbsIntV2` (`auto_expr_v2` + `auto_comp_v2` + `reSampPipeEq.autoOKRel_of_source`)**: `auTSig_xFin`. -/
theorem auTSig_xFin (S : Setup) (b : QueryBudget) {w : ℕ} (hw64 : 64 ≤ w) (s : a1s2ShadowStTy.denote) (bv : Bool)
    (hEnv : EnvFitsW w sEnc (Env.cons (t := a1s2ShadowStTy) s (Env.cons (t := .bool) bv .nil))) :
    let hw0 : 0 < w := by omega
    exSig w hw0 (canonAuTSigR S b w hw0).finish (.cons s (.cons bv .nil)) ≤ 1000000000 := by
  intro hw0
  let A := absValAll (2 ^ w) (2 ^ w)
  let εFin : AbsEnv pqBaseAbs [a1s2ShadowStTy, .bool] :=
    AbsEnv.cons (((A _, (A _, (A _, (OptTag.any, (pbDom (2 ^ w), pbDom (2 ^ w)))))), A _) : AbsVal pqBaseAbs a1s2ShadowStTy) (AbsEnv.cons BoolAbs.top AbsEnv.nil)
  have hE : AutoExprOKRel w sEnc pqBaseAbs (RSite w).f εFin RelTrue (liftExpr1 (eCaseOpt (a1sFg (.var .vz)) (.pair (.litBytes 1569 []) (.litBytes 64 [])) fun f => v f) (.fst .v0))
      (pbDom (2 ^ w), pbDom (2 ^ w)) PostTrue 5000000 := by
    auto_expr_v2 pqOpHooks (pqOpHooks_sound hw64) hooks:= pq_hooks_dsimp base:= pq_base_dsimp
      leaf:= first | (dsimp only [opFitsK, pqOpHooks, pqOpSupported, pqAuthMFOpB, pbDom, pbIo]; exact fits_of_le_mul_w hw64 (by omega)) | exact fits_of_ge64 hw64 (by omega)
  have hSrc : AutoOKRel w sEnc pqBaseAbs RawAns (SigQF w hw0) (RSite w) εFin RelTrue a1s2KindFinish (pbDom (2 ^ w), pbDom (2 ^ w)) PostTrue 5000000 := by
    auto_comp_v2 pqOpHooks (pqSigDdhIfHooksNoQ (auAuthSigDdhCapG authAnsCap)) (pqOpHooks_sound hw64)
      (pqSigDdhIfHooksNoQ_smpSound w (auAuthSigDdhCapG authAnsCap)) (fun _ _ _ _ _ hc => False.elim hc) lemmas:=[hE]
  exact (exactX_of_noQB_autoOKRel hw0 a1s2KindFinish noQB_a1s2Finish (.cons s (.cons bv .nil))
    (redOps_of_redOpsB (O := pqAtomicOps) pqAuthMFOpB _ (a1s2H_redOps S b hw0)).2.2
    hSrc hEnv ⟨absValAll_sat_of_valFitsW a1s2ShadowStTy (by kernel_rfl) s hEnv.1, trivial, trivial⟩).trans (by omega)

private theorem nq_le_of_noQB {w M : ℕ} (hw : 0 < w) {Γ t} (c : AuComp Γ t) (hno : noQB c = true) (ρ : Env Γ) :
    IsQueryBoundP (wireEval (reSampC (pqBaseSampFn w hw) (canonAuTruncC tightWidths c)) ρ) (fun q => q.isRight = true) M := by
  rw [canonAuTSigR_eq_pipe hw c hno]
  exact (Compile.AutoAbsIntV2.MasterCert.wireEval_isQueryBoundP_right _ _).mono
    ((((reSampSigP w hw).queries_transport (fun _ => 1) (fun _ => 0) c trivial).trans (le_of_eq (queries_zero_of_noQB c hno))).trans (Nat.zero_le _))

/-- `MasterCert.wireEval_isQueryBoundP_right` + `reSampPipeEq.queries_transport` on `init` & `finish`. -/
theorem canonAuTSig_init_nq_le (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w) (pk : Bytes) :
    IsQueryBoundP (wireEval (canonAuTSigR S b w hw).init (.cons pk .nil))
      (fun q => q.isRight = true) (PqCanonRes.pqCanonQFix S b (b.q_ro + b.q_roRoot)) := nq_le_of_noQB hw _ (noQB_a1s2Init S b) _

theorem canonAuTSig_finish_nq_le (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w) (s : a1s2ShadowStTy.denote) (bv : Bool) :
    IsQueryBoundP (wireEval (canonAuTSigR S b w hw).finish (.cons s (.cons bv .nil)))
      (fun q => q.isRight = true) (PqCanonRes.pqCanonQFix S b (b.q_ro + b.q_roRoot)) := nq_le_of_noQB hw _ noQB_a1s2Finish _

/-- **`AutoAbsIntV2` (`auto_static_v2`)**: static node bounds on `a1s2KindFinish` & `a1s2KindInit`. -/
theorem a1s2KindFinish_compNodes_le : Compile.CodeSize.compNodes a1s2KindFinish ≤ 40 := by auto_static_v2
theorem a1s2KindInit_compNodes_le (S : Setup) (b : QueryBudget) : Compile.CodeSize.compNodes (a1s2KindInit S b) ≤ 250 := by auto_static_v2

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigV2Certs
