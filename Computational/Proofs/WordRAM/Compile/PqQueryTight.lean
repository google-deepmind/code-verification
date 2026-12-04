/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.QueryTight  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqXV  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompXBExactV  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroOpSlope  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileSimOn  -- proof-setup: allow-public-import

/-!
# Tight PQ query code (`PqQueryTight`, E8.3 (b))

Untrusted, proof-side only. The PQ instance of the tight query primitives of `QueryTight` (port of
`bf4b776`'s `SessionQuery` §1 / `AuthQueryCodeCX` §2):

* `pqQueryTagCodeT I w B tagEnc g := valFlatQueryTagCodeTight I w (capTag w tagEnc) g
    (pqLenGuardBlk B) 5 (fun _ => 4) B` and `pqECT := concreteExtCodeC sc (ofTagCodeTight w …)`;
* `pqQueryTagOKTight_wire`: per-tag `QueryTagOKTight` on word-sized tags (unclamped codecs);
* `queryCodeOKOn_ofTagCode_tight`, `pq_genT`: tag-relativized `RedGenOK1` (`B = 35`) for `pqECT`;
* `pqQueryXQT_le_ioCap`: `XQ + 6 ≤ (2w + 429) · ioCap dom + 636` for `64 ≤ w`
  (vs `17084 · ioCap dom` for the bit-serial `pqEC`);
* `pqQueryXQT_le_splitQ`: the split-weight query bound for any `κq` with `2w + 429 ≤ κq` and
  `2w + 1065 ≤ 2κq` (e.g. `κq = 813` on `64 ≤ w ≤ 192`, `κq = 597` at `w = 64`);
* `pqSwLinT`, `pq_xV_linT`: the `pq_xV_lin` analogue for `pqECT` at
  `splitV kappaLin kappaLin kappaLin κq`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqQueryTight

section SplitSites
open OracleComp OracleSpec
open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX SitesOK exprExtra_eq_exprWork exprOps_true)
open Computational.Proofs.WordRAM.Compile.CompXBExactV (exactX_le_compSumR)
open Computational.Proofs.ReductionDsl.CostAlg.CompSites (SiteW compSum compSum_add_le compSum_smul
  compSum_costSites_le compSum_mono)
open Computational.Proofs.ReductionDsl.CostAlg.RunCalls (compExprs_of_forall)
open Computational.Proofs.ReductionDsl.CostAlg.Work (ExprOps exprWork exprWork_le_add exprWork_le_cost_on exprWork_mul)
open Computational.Proofs.ReductionDsl.CostAlg.IoWork (ExprCalls exprWork_mono_calls)
open Computational.Proofs.ReductionDsl.CostAlg.OpTableHonest (exprIO OpTableOKHonestOn)
open Computational.Proofs.ReductionDsl.CostAlg.CompSitesV (CallFitsV capWV opCharge Ty.ioCapV exprIO_le_opCharge)

section
variable {S : Sig} {O : Ops S}

@[expose] def OpTableOKSplitOn (opX : (o : O.Op) → (O.dom o).denote → ℕ) (P : O.Op → Prop) (κc κw : ℕ) : Prop :=
  ∀ (o : O.Op), P o → ∀ (x : (O.dom o).denote), opX o x ≤ κc * O.cost o + κw * O.ioW o x

theorem OpTableOKSplitOn.mono {opX : (o : O.Op) → (O.dom o).denote → ℕ} {P : O.Op → Prop}
    {κc κw κc' κw' : ℕ} (h : OpTableOKSplitOn opX P κc κw) (hc : κc ≤ κc') (hw : κw ≤ κw') :
    OpTableOKSplitOn opX P κc' κw' := fun o ho x =>
  (h o ho x).trans (Nat.add_le_add (Nat.mul_le_mul_right _ hc) (Nat.mul_le_mul_right _ hw))

theorem exprWork_le_split {opX : (o : O.Op) → (O.dom o).denote → ℕ} {P : O.Op → Prop} {κc κw : ℕ}
    (h : OpTableOKSplitOn opX P κc κw) {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (he : ExprOps P e) (ρ : Env Γ) :
    exprWork opX e ρ ≤ κc * e.cost + κw * exprIO e ρ := by
  have := exprWork_le_add (f₁ := fun o _ => κc * O.cost o) (f₂ := fun o x => κw * O.ioW o x) h e he ρ
  have := exprWork_le_cost_on (opX := fun o _ => κc * O.cost o) (P := P) (cOp := κc) (fun _ _ _ => le_rfl) e he ρ
  have := exprWork_mul O.ioW κw e ρ; unfold exprIO; omega

variable {ι : Type} {T : OracleSpec ι} {I : Iface S T}

@[expose] def SiteW.ioSitesVK (κe κs κq Wb Wn Wl : ℕ) : SiteW O I :=
  ⟨fun e => κe * opCharge (capWV Wb Wn Wl) e,
    fun s => κs * (Ty.ioCapV Wb Wn Wl (I.smp.sDom s) + Ty.ioCapV Wb Wn Wl (I.smp.sTy s)),
    fun g => κq * (Ty.ioCapV Wb Wn Wl (I.dom g) + Ty.ioCapV Wb Wn Wl (I.cod g))⟩

@[expose] def SiteW.splitV (κc κe κs κq Wb Wn Wl : ℕ) : SiteW O I :=
  SiteW.add (SiteW.smul κc SiteW.costSites) (SiteW.ioSitesVK κe κs κq Wb Wn Wl)

theorem SiteW.splitV_e (κc κe κs κq Wb Wn Wl : ℕ) {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    (SiteW.splitV (I := I) κc κe κs κq Wb Wn Wl).e e = κc * e.cost + κe * opCharge (capWV Wb Wn Wl) e := rfl
theorem SiteW.splitV_s (κc κe κs κq Wb Wn Wl : ℕ) (s : I.smp.Samp) :
    (SiteW.splitV (O := O) κc κe κs κq Wb Wn Wl).s s =
      κc * I.smp.sCost s + κs * (Ty.ioCapV Wb Wn Wl (I.smp.sDom s) + Ty.ioCapV Wb Wn Wl (I.smp.sTy s)) := rfl
theorem SiteW.splitV_q (κc κe κs κq Wb Wn Wl : ℕ) (g : I.Tag) :
    (SiteW.splitV (O := O) κc κe κs κq Wb Wn Wl).q g =
      κc * I.qCost g + κq * (Ty.ioCapV Wb Wn Wl (I.dom g) + Ty.ioCapV Wb Wn Wl (I.cod g)) := rfl

theorem compSum_splitV_le (κc κe κs κq Wb Wn Wl : ℕ) {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    compSum (SiteW.splitV κc κe κs κq Wb Wn Wl) c ≤
      κc * c.cost + compSum (SiteW.ioSitesVK (O := O) (I := I) κe κs κq Wb Wn Wl) c := by
  unfold SiteW.splitV
  have h1 := compSum_add_le (SiteW.smul κc SiteW.costSites) (SiteW.ioSitesVK (O := O) (I := I) κe κs κq Wb Wn Wl) c
  rw [compSum_smul] at h1; have := Nat.mul_le_mul_left κc (compSum_costSites_le c); omega

theorem compSum_ioSitesVK_le {κe κs κq κ : ℕ} (he : κe ≤ κ) (hs : κs ≤ κ) (hq : κq ≤ κ)
    (Wb Wn Wl : ℕ) {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    compSum (SiteW.ioSitesVK (O := O) (I := I) κe κs κq Wb Wn Wl) c ≤
      κ * compSum (Computational.Proofs.ReductionDsl.CostAlg.CompSitesV.SiteW.ioSitesV (O := O) (I := I) Wb Wn Wl) c := by
  rw [← compSum_smul]
  exact compSum_mono (fun _ => Nat.mul_le_mul_right _ hs) (fun _ => Nat.mul_le_mul_right _ hq) c
    (compExprs_of_forall (fun _ => Nat.mul_le_mul_right _ he) c)

theorem exprWork_le_splitSites {opX : (o : O.Op) → (O.dom o).denote → ℕ} {P : O.Op → Prop}
    {κc' κw' κc κe : ℕ} (h : OpTableOKSplitOn opX P κc' κw') (hc : κc' ≤ κc) (hw : κw' ≤ κe)
    (κs κq Wb Wn Wl : ℕ) {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (he : ExprOps P e)
    (ρ : Env Γ) (hcall : ExprCalls (CallFitsV Wb Wn Wl) e ρ) :
    exprWork opX e ρ ≤ (SiteW.splitV (I := I) κc κe κs κq Wb Wn Wl).e e := by
  have := exprWork_le_split h e he ρ
  have := Nat.mul_le_mul_left κw' (exprIO_le_opCharge Wb Wn Wl e ρ hcall)
  have := Nat.mul_le_mul_right e.cost hc
  have := Nat.mul_le_mul_right (opCharge (capWV Wb Wn Wl) e) hw
  rw [SiteW.splitV_e]; omega

theorem exprWork_le_splitSites_calls {opX : (o : O.Op) → (O.dom o).denote → ℕ} {P : O.Op → Prop}
    {κop κc κe : ℕ} (h : OpTableOKHonestOn opX P κop) (hc : κop ≤ κc) (hw : κop ≤ κe)
    (κs κq Wb Wn Wl : ℕ) {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (ρ : Env Γ)
    (hcall : ExprCalls (fun o x => P o ∧ CallFitsV Wb Wn Wl o x) e ρ) :
    exprWork opX e ρ ≤ (SiteW.splitV (I := I) κc κe κs κq Wb Wn Wl).e e :=
  (exprWork_mono_calls e ρ (ExprCalls.imp (fun o x hx => by
    have := h o hx.1 x; simp only [_root_.ReductionDsl.Ops.honestCost] at this
    rw [← Nat.mul_add]; exact this) e ρ hcall)).trans <|
    exprWork_le_splitSites (I := I) (fun _ _ _ => le_rfl) hc hw κs κq Wb Wn Wl e (exprOps_true e) ρ
      (ExprCalls.imp (fun _ _ hx => hx.2) e ρ hcall)

theorem exactX_le_split_sites_calls (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    {P : O.Op → Prop} {κop κc κe κs κq : ℕ} (hop : OpTableOKHonestOn E.opX P κop)
    (hc : κop ≤ κc) (hw : κop ≤ κe) (Wb Wn Wl : ℕ)
    (R : ∀ {Γ : List (Ty S)} {t : Ty S}, Expr O Γ t → Env Γ → Prop)
    (hR : ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (ρ : Env Γ), R e ρ →
      ExprCalls (fun o x => P o ∧ CallFitsV Wb Wn Wl o x) e ρ)
    (hsc : ∀ s {Γ : List (Ty S)} (e : Expr O Γ (I.smp.sDom s)) (ρ : Env Γ), R e ρ →
      EC.sampX s (e.eval ρ) ≤ (SiteW.splitV (O := O) (I := I) κc κe κs κq Wb Wn Wl).s s)
    (hqc : ∀ g {Γ : List (Ty S)} (e : Expr O Γ (I.dom g)) (ρ : Env Γ), R e ρ →
      EC.queryX g (e.eval ρ) ≤ (SiteW.splitV (O := O) (I := I) κc κe κs κq Wb Wn Wl).q g)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ) (hS : SitesOK A R cm ρ) :
    exactX A E EC cm ρ ≤ compSum (SiteW.splitV κc κe κs κq Wb Wn Wl) cm :=
  exactX_le_compSumR A E EC _ R (fun e ρ h => by
    rw [exprExtra_eq_exprWork]; exact exprWork_le_splitSites_calls hop hc hw κs κq Wb Wn Wl e ρ (hR e ρ h))
    hsc hqc cm ρ hS
end
end SplitSites

open OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros Fits)
open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface CostedReduction GameCodec SigCodec
  wordSigmaCodec wordAnsCodec pqAtomicSig pqAtomicOps atomicBaseSamplers)
open Computational.Proofs.ReductionDsl.CostAlg.CompSites (compSum SiteW)
open Computational.Proofs.WordRAM.DslBitCodecProofs (tyFlat tyNodes)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred wireSpec)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode ExtOK)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC CompXB)
open Computational.Proofs.WordRAM.Compile.CompileSim (RedGenOK1)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn gen_of_asmOn)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueryCodeOKOn)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (SampCode concreteExtCodeC
  concreteCompMapCfmCode concreteCompMapCfmCode_ok)
open Computational.Proofs.WordRAM.Compile.QueryCodec (NoNatTbl)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (fsWordA wfin_of_wfit)
open Computational.Proofs.WordRAM.Compile.UnifSamp (wordCap atomicSampCode atomicSampCode_ok35')
open Computational.Proofs.WordRAM.Compile.PqOpCode (pqSampId)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (capTag capTag_of_le pqLenGuardBlk
  pqLenGuardBlk_length pqLenGuardOK fsWordA_valFits wordCap_lt_two_pow TagSmall)
open Computational.Proofs.WordRAM.Compile.PqQueryInst (TagCode PqShape tyFlat_of_pbTy
  noNatTbl_of_pbTy)
open Computational.Proofs.WordRAM.Compile.PqSingleStage (pqE pqM pqLawful pq_extOK pqSampImpl)
open Computational.Proofs.WordRAM.Compile.PqHqc (pbTy hasPB wordEnc_le_ioCap le_ioCap_of_hasPB)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX SitesOK compXB_exactX)
open Computational.Proofs.WordRAM.Compile.BlobAIQ (Expr.baseFits_eval_q)
open Computational.Proofs.WordRAM.Compile.PqBlobOps (pq_opsBaseBoundedQ wop_le_Kb)
open Computational.Proofs.WordRAM.Compile.MacroOpSlope (kappaLin pqE_opTableOKHonestOn_lin)
open Computational.Proofs.WordRAM.Compile.PqXV (PqR pqR_callFits exprCalls_and
  ioCapV_of_pbTy fits_of_baseFits_pbTy)
open Computational.Proofs.WordRAM.Compile.PqSitesBudget (opLinB)
open Computational.Proofs.WordRAM.Compile.QueryTight (QueryTagCodeTight QueryTagOKTight
  queryPrimOK_ofTagOKTight valFlatQueryTagCodeTight valFlatQueryTagOKTight valFlatQueryXQ_le_tight
  AGuardOK.atTag)

private theorem opLinB_of_opBlobB (L : Nat) (o : _root_.ReductionDsl.AtomicPureOp)
    (h : Computational.Proofs.WordRAM.Compile.PqBlobOps.opBlobB L o = true) :
    opLinB o = true := by
  cases o <;> first | rfl | (simp [Computational.Proofs.WordRAM.Compile.PqBlobOps.opBlobB, opLinB] at h)

/-! ## 1. Code -/

section Generic

variable {S : Sig} [SigCodec S] {ι : Type} {T : OracleSpec ι}

/-- Tight PQ per-tag query code (word-capped tag, global length guard at bit cap `B`). -/
@[expose] def pqQueryTagCodeT (I : Iface S T) (w B : Nat) (tagEnc : I.Tag → Nat) (g : I.Tag) :
    QueryTagCodeTight I g :=
  valFlatQueryTagCodeTight I w (capTag w tagEnc) g (pqLenGuardBlk B) 5 (fun _ => 4) B

/-- Per-tag `QueryTagOKTight` on word-sized tags under the unclamped word codecs. -/
theorem pqQueryTagOKTight_wire {I : Iface S T} {w B : Nat} {M : RAMMacros}
    (hw : 0 < w) (hS_law : Computational.Proofs.WordRAM.DslBitCodecProofs.SigCodec.Lawful S)
    (tagEnc : I.Tag → Nat) (tagDec : Nat → Option I.Tag) (g : I.Tag)
    (hdec : tagDec (tagEnc g) = some g) (hsmall : tagEnc g ≤ wordCap w)
    (hdomFlat : tyFlat (I.dom g)) (hdomNo : NoNatTbl (I.dom g))
    (hcodFlat : tyFlat (I.cod g)) (hcodNo : NoNatTbl (I.cod g)) (hB : Fits w B) :
    @QueryTagOKTight S ι T I
      (wordSigmaCodec w I.dom tagEnc tagDec)
      (wordAnsCodec w I.dom I.cod tagEnc tagDec)
      w M sEnc (fsWordA w B I) g (pqQueryTagCodeT I w B tagEnc g) := by
  have he : pqQueryTagCodeT I w B tagEnc g =
      valFlatQueryTagCodeTight I w tagEnc g (pqLenGuardBlk B) 5 (fun _ => 4) B := by
    simp only [pqQueryTagCodeT, valFlatQueryTagCodeTight, capTag_of_le hsmall]
  rw [he]
  exact valFlatQueryTagOKTight (A := fsWordA w B I) hw hS_law tagEnc tagDec g
    hdec (lt_of_le_of_lt hsmall (wordCap_lt_two_pow w))
    hdomFlat hdomNo hcodNo.noTbl (pqLenGuardBlk_length B)
    (fun _ _ hblk => pqLenGuardOK tagEnc tagDec hB hblk g)
    (fun _ _ _ => le_rfl)
    (fun x y hy => ⟨hy, fsWordA_valFits hw hB g hcodFlat hcodNo x y hy⟩)

omit [SigCodec S] in
/-- **`QueryCodeOKOn U`** for `QueryCode.ofTagCodeTight w qi` from `QueryTagOKTight` on `U`. -/
theorem queryCodeOKOn_ofTagCode_tight {O : Ops S} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w B : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    (hw : 0 < w) {U : I.Tag → Prop} (qi : (g : I.Tag) → QueryTagCodeTight I g)
    (hqi : ∀ g, U g → QueryTagOKTight w M enc A g (qi g)) :
    QueryCodeOKOn (O := O) w M enc A B U (QueryTight.QueryCode.ofTagCodeTight w qi) := by
  intro g hg
  exact Computational.Proofs.WordRAM.Compile.QueryG.PrimOKC.mono_time
    (queryPrimOK_ofTagOKTight hw (hqi g hg)) (fun _ => Nat.le_add_left _ (B * I.qCost g))

end Generic

variable {ι : Type} {T : OracleSpec ι}

/-- The tight PQ control-hole `ExtCodeC`. -/
@[expose] def pqECT (I : Iface pqAtomicSig T) (hI : I.smp = atomicBaseSamplers 0 Empty)
    (tc : TagCode I.Tag) (w B : Nat) : ExtCodeC pqAtomicOps I :=
  concreteExtCodeC (atomicSampCode w pqSampId hI)
    (QueryTight.QueryCode.ofTagCodeTight w (pqQueryTagCodeT I w B tc.enc))

theorem pqECT_queryX (I : Iface pqAtomicSig T) (hI : I.smp = atomicBaseSamplers 0 Empty)
    (tc : TagCode I.Tag) (w B : Nat) (g : I.Tag) (x : (I.dom g).denote) :
    (pqECT I hI tc w B).queryX g x =
      (QueryTight.QueryCode.ofTagCodeTight w (pqQueryTagCodeT I w B tc.enc)).XQ g x + 6 := by
  simp only [pqECT, concreteExtCodeC, Computational.Proofs.WordRAM.Compile.ExtAssembleC.asmExtCodeC,
    Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles.mkExtCodeC]

/-! ## 2. `RedGenOK1` -/

variable {I : Iface pqAtomicSig T}
variable {κ' : Type} {G : OracleSpec κ'} {Cd : GameCodec pqAtomicSig G}
  {rIn aIn aOut out : Ty pqAtomicSig}

/-- **Codec-side `RedGenOK1`** (`B = 35`) for `pqECT` (the `pq_gen` analogue). -/
theorem pq_genT (hS : PqShape I) (hI : I.smp = atomicBaseSamplers 0 Empty) (tc : TagCode I.Tag)
    (R : CostedReduction pqAtomicOps I G Cd rIn aIn aOut out) (w : Nat) (hw : 64 ≤ w)
    (hw' : w ≤ 192) (B_A : Nat) (hB : Fits w B_A) (hU : RedQueriesIn (TagSmall w tc.enc) R) :
    letI := wordSigmaCodec w I.dom tc.enc tc.dec
    letI : BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q) :=
      wordAnsCodec w I.dom I.cod tc.enc tc.dec
    RedGenOK1 35 w (pqM w) sEnc (fsWordA w B_A I) (pqE w hw) (pqECT I hI tc w B_A) R :=
  letI := wordSigmaCodec w I.dom tc.enc tc.dec
  letI : BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q) :=
    wordAnsCodec w I.dom I.cod tc.enc tc.dec
  gen_of_asmOn (pqE w hw) (atomicSampCode w pqSampId hI)
    (QueryTight.QueryCode.ofTagCodeTight w (pqQueryTagCodeT I w B_A tc.enc))
    concreteCompMapCfmCode (TagSmall w tc.enc) R (pq_extOK w hw)
    (atomicSampCode_ok35' (pqSampImpl w) _ (by omega) hI)
    (queryCodeOKOn_ofTagCode_tight (by omega) _
      (fun g hg => pqQueryTagOKTight_wire (by omega) pqLawful tc.enc tc.dec g (tc.dec_enc g) hg
        (tyFlat_of_pbTy _ (hS.dom g)) (noNatTbl_of_pbTy _ (hS.dom g))
        (tyFlat_of_pbTy _ (hS.cod g)) (noNatTbl_of_pbTy _ (hS.cod g)) hB))
    (concreteCompMapCfmCode_ok le_rfl) hU (by omega) (by omega)

/-! ## 3. Query-site extra time against the io caps -/

/-- Every `pbTy` type has io cap at least `1`. -/
theorem one_le_ioCap_of_pbTy (W : Nat) :
    ∀ (t : Ty pqAtomicSig), pbTy t = true → 1 ≤ t.ioCap W
  | .base b, h => by
    cases b with
    | pbytes n =>
      change 1 ≤ ((n : Nat) * W + 31) / 32 + 1
      omega
    | _ => simp [pbTy] at h
  | .unit, _ => by simp only [Ty.ioCap]; omega
  | .bool, _ => by simp only [Ty.ioCap]; omega
  | .opt t, _ => by simp only [Ty.ioCap]; omega
  | .prod t u, _ => by simp only [Ty.ioCap]; omega
  | .nat, h | .sum _ _, h | .list _, h | .tbl _, h => by simp [pbTy] at h

/-- **Tight per-tag query bound, width part:** for `64 ≤ w`,
`XQ + 6 ≤ (2w + 429) · ioCap (B + w + 66) dom + 636`. -/
theorem pqQueryXQT_le_ioCap (I : Iface pqAtomicSig T) {w : Nat}
    (hw0 : 64 ≤ w) (B : Nat) (tagEnc : I.Tag → Nat) (g : I.Tag)
    (hpb : pbTy (I.dom g) = true) (hhas : hasPB (I.dom g) = true)
    (hdomFlat : tyFlat (I.dom g)) (hdomNo : NoNatTbl (I.dom g))
    (hnd : tyNodes (I.dom g) ≤ 9) (hnc : tyNodes (I.cod g) ≤ 9)
    (x : (I.dom g).denote) (hx : (I.dom g).Fits (B + w + 66) x) :
    (QueryTight.QueryCode.ofTagCodeTight w (pqQueryTagCodeT I w B tagEnc)).XQ g x + 6 ≤
      (2 * w + 429) * (I.dom g).ioCap (B + w + 66) + 636 := by
  have hw : 0 < w := by omega
  have h := valFlatQueryXQ_le_tight I hw (capTag w tagEnc) g hdomFlat hdomNo (pqLenGuardBlk B) 5
    (tG := fun _ => 4) (cG := 4) (fun _ => le_rfl) B x
  have hE := wordEnc_le_ioCap hw (B + w + 66) (I.dom g) hpb x hx
  have hP := le_ioCap_of_hasPB (B + w + 66) (I.dom g) hhas
  have hdivB : B / w ≤ B / 64 := Nat.div_le_div_left hw0 (by omega)
  have h1 : tyNodes (I.dom g) * (2 * tyNodes (I.dom g) + 8) ≤ 9 * (2 * 9 + 8) :=
    Nat.mul_le_mul hnd (by omega)
  have h2 : tyNodes (I.cod g) * (2 * tyNodes (I.cod g) + 28) ≤ 9 * (2 * 9 + 28) :=
    Nat.mul_le_mul hnc (by omega)
  change (pqQueryTagCodeT I w B tagEnc g).tS x + (pqQueryTagCodeT I w B tagEnc g).L x +
      2 * ((pqQueryTagCodeT I w B tagEnc g).L x / w) +
      (pqQueryTagCodeT I w B tagEnc g).tG ((pqQueryTagCodeT I w B tagEnc g).L x) +
      (pqQueryTagCodeT I w B tagEnc g).tD ((pqQueryTagCodeT I w B tagEnc g).L x) + 14 + 6 ≤ _
  simp only [pqQueryTagCodeT] at ⊢
  generalize (I.dom g).ioCap (B + w + 66) = D at *
  generalize ((I.dom g).wordEnc w x).length = E at *
  -- `16 E ≤ 104 D` from `w E ≤ (2w + 288) D` and `64 ≤ w`.
  have h16 : 16 * E ≤ 104 * D := by
    have hm : w * (16 * E) ≤ w * (104 * D) := by
      have : w * (16 * E) = 16 * (w * E) := by ring
      rw [this]
      have h' : 16 * ((2 * w + 288) * D) ≤ w * (104 * D) := by
        have e1 : 16 * ((2 * w + 288) * D) = 32 * (w * D) + 4608 * D := by ring
        have e2 : w * (104 * D) = 32 * (w * D) + 72 * (w * D) := by ring
        have e3 : 4608 * D ≤ 72 * (w * D) := by
          have : 64 * D ≤ w * D := Nat.mul_le_mul_right D hw0
          omega
        omega
      exact le_trans (Nat.mul_le_mul_left 16 hE) h'
    exact Nat.le_of_mul_le_mul_left hm hw
  have e4 : (1 + E) * w = w + w * E := by ring
  have e5 : (2 * w + 288) * D = 2 * (w * D) + 288 * D := by ring
  have e6 : (2 * w + 429) * D = 2 * (w * D) + 429 * D := by ring
  rw [e4] at h
  rw [e5] at hE
  rw [e6]
  omega

/-- **Tight per-tag `hqc` at the split weights**: any `κq` with `2w + 429 ≤ κq` and
`2w + 1065 ≤ 2κq` (any `κc κe κs`). -/
theorem pqQueryXQT_le_splitQ (O : Ops pqAtomicSig) (I : Iface pqAtomicSig T) {w : Nat}
    (hw0 : 64 ≤ w) (B : Nat) (tagEnc : I.Tag → Nat) (g : I.Tag)
    (hpb : pbTy (I.dom g) = true) (hpbc : pbTy (I.cod g) = true) (hhas : hasPB (I.dom g) = true)
    (hdomFlat : tyFlat (I.dom g)) (hdomNo : NoNatTbl (I.dom g))
    (hnd : tyNodes (I.dom g) ≤ 9) (hnc : tyNodes (I.cod g) ≤ 9)
    (κc κe κs κq : Nat) (hq1 : 2 * w + 429 ≤ κq) (hq2 : 2 * w + 1065 ≤ 2 * κq)
    (x : (I.dom g).denote) (hx : (I.dom g).Fits (B + w + 66) x) :
    (QueryTight.QueryCode.ofTagCodeTight w (pqQueryTagCodeT I w B tagEnc)).XQ g x + 6 ≤
      (SiteW.splitV (O := O) (I := I)
        κc κe κs κq (B + w + 66) w 0).q g := by
  have h := pqQueryXQT_le_ioCap I hw0 B tagEnc g hpb hhas hdomFlat hdomNo hnd hnc x hx
  have hD := one_le_ioCap_of_pbTy (B + w + 66) (I.dom g) hpb
  have hDc := one_le_ioCap_of_pbTy (B + w + 66) (I.cod g) hpbc
  rw [SiteW.splitV_q, ioCapV_of_pbTy _ _ _ _ hpb,
    ioCapV_of_pbTy _ _ _ _ hpbc]
  generalize (I.dom g).ioCap (B + w + 66) = D at *
  generalize (I.cod g).ioCap (B + w + 66) = Dc at *
  generalize ha : 2 * w + 429 = a at *
  have k1 : κq - a ≤ (κq - a) * D := Nat.le_mul_of_pos_right _ hD
  have k2 : (κq - a) * D + a * D = κq * D := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hq1]
  have k3 : κq ≤ κq * Dc := Nat.le_mul_of_pos_right _ hDc
  have k4 : κq * (D + Dc) = κq * D + κq * Dc := Nat.mul_add _ _ _
  rw [k4]
  omega

/-! ## 4. Split-weight fuel bound for `pqECT` -/

/-- Tight split PQ site weights at query slope `κq`. -/
@[expose] def pqSwLinT (I : Iface pqAtomicSig T) (κq B_A w : Nat) : SiteW pqAtomicOps I :=
  SiteW.splitV kappaLin kappaLin kappaLin κq
    (B_A + w + 66) w 0

/-- **`pq_xV_lin` for `pqECT`** at `pqSwLinT κq` (`2w + 429 ≤ κq`, `2w + 1065 ≤ 2κq`). -/
theorem pq_xV_linT (hS : PqShape I) (hI : I.smp = atomicBaseSamplers 0 Empty)
    (tc : TagCode I.Tag) (w : Nat) (hw : 64 ≤ w) (B_A κq : Nat)
    (hq1 : 2 * w + 429 ≤ κq) (hq2 : 2 * w + 1065 ≤ 2 * κq)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (cm : Comp pqAtomicOps I Γ t) :
    ∃ X', CompXB (fsWordA w B_A I) (pqE w hw) (pqECT I hI tc w B_A) cm X' ∧
      ∀ ρ, SitesOK (fsWordA w B_A I) (fun e ρ => PqR B_A w e ρ) cm ρ →
        X' ρ ≤ compSum (pqSwLinT I κq B_A w) cm := by
  have hW : max 2 (max 84 (w + 1)) ≤ B_A + w + 66 := wop_le_Kb (by omega) hw le_rfl
  refine ⟨_, compXB_exactX _ _ _
      (Computational.Proofs.WordRAM.Compile.GsuppFiniteA.gsuppFiniteAll_fsWordA
        pqLawful w B_A I (fun g => wfin_of_wfit _
          (Computational.Proofs.WordRAM.Compile.PqSingleStage.wfit_of_pbTy _ (hS.cod g)))) cm,
    fun ρ hR => ?_⟩
  refine exactX_le_split_sites_calls _ _ _ (pqE_opTableOKHonestOn_lin w hw) le_rfl le_rfl
    (B_A + w + 66) w 0 (fun e ρ => PqR B_A w e ρ)
    (fun e ρ h => Computational.Proofs.ReductionDsl.CostAlg.IoWork.ExprCalls.imp
      (fun o x hx => ⟨opLinB_of_opBlobB 2 o hx.1.1, hx.2⟩) e ρ
      (exprCalls_and e ρ h.1 (pqR_callFits hw e ρ h))) ?_ ?_ cm ρ hR
  · intro s Γ' e ρ' _
    have hX : (pqECT I hI tc w B_A).sampX s (e.eval ρ') = 6 := by
      show (atomicSampCode w pqSampId hI).XS s _ + 6 = 6
      rw [Computational.Proofs.WordRAM.Compile.UnifSamp.atomicSampCode_XS]
    have key : ∀ (X : _root_.ReductionDsl.Samplers pqAtomicSig), X = atomicBaseSamplers 0 Empty →
        ∀ s : X.Samp, 1 ≤ X.sCost s := by
      rintro X rfl s
      rcases s with _ | _ | b
      · exact le_rfl
      · exact Nat.le_add_left _ _
      · cases b <;> decide
    have hc := key _ hI s
    rw [hX, SiteW.splitV_s, kappaLin]
    omega
  · intro g Γ' e ρ' h
    have hb := Expr.baseFits_eval_q (pq_opsBaseBoundedQ 2 w) hW e ρ' h.1 h.2.2
    rw [pqECT_queryX]
    exact pqQueryXQT_le_splitQ pqAtomicOps I hw B_A tc.enc g (hS.dom g) (hS.cod g) (hS.has g)
      (tyFlat_of_pbTy _ (hS.dom g)) (noNatTbl_of_pbTy _ (hS.dom g)) (hS.nd g) (hS.nc g)
      kappaLin kappaLin kappaLin κq hq1 hq2 _
      (fits_of_baseFits_pbTy _ _ (hS.dom g) _ hb)

end Computational.Proofs.WordRAM.Compile.PqQueryTight
