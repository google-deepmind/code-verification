/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.PqMFTable  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqSampR  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompCompileOpsOn  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileSim2On  -- proof-setup: allow-public-import

/-!
# Macro-free PQXDH compiler package (`PqMFSampR`: `pqEMF` + `pqECTgR` on `RAMMacros.none`)

Untrusted, proof-side only. Combines the macro-free PQXDH pure-op table `PqMFTable.pqEMF`
(`pqMFOpB` covers 100% of PQXDH pure ops) with the macro-free re-sampled control-hole code
`PqSampR.pqECTgR` (`UnifSampRandAtomic.atomicSampCodeR` on `pqSampR w hw`), eliminating `.macro`
from both pure operations and uniform sampling so simulation holds on **`RAMMacros.none`** (and
indeed on every `M : RAMMacros`):

* **Generic op + tag-relativized simulation**:
  `asmCompileComp_ok_ops_on`, `gen_of_asmOpsOn` (`RedGenOK1`), and two-stage `RedOps2` /
  `redOps2B` / `gen2_of_asmOpsOn` (`CompileSim2.RedGenOK`).
* **Static `ExprOps` / `CompOps` → `ExprCalls` / `SitesOK` bridge**:
  `exprCalls_of_exprOps`, `sitesOK_of_compOps` — discharges run-local `SitesOK` unconditionally
  whenever `CompOps` holds statically.
* **Macro-free PQXDH `(pqEMF w, pqECTgR …)` theorems**:
  - `pqMF_xVDgR` / `pqMF_xVDgR_b`: run-local `CompXB` fuel bound `≤ dynX (fsWordAg w I Bg) (pqSDg I w Bg)`
    for **every** `ρ` directly from static `CompOps (fun o => pqMFOpB o = true) cm` (no `SitesOK` needed!),
    plus `pqMF_xVDgR_sites` for arbitrary site guards;
  - **`pq_genTMFR`** (`RedGenOK1 35 w RAMMacros.none …` under `RedOps (fun o => pqMFOpB o = true) R`,
    plus `pq_genTMFR_M` for arbitrary `M : RAMMacros` and `pq_genTMFR_b` for `redOpsB pqMFOpB R = true`);
  - **`pq_genT2MFR`** / `pq_genT2MFR_M` / `pq_genT2MFR_b`: two-stage `CompileSim2.RedGenOK 35`
    counterparts;
  - `pqMFGR_compReq_le_size` (`≤ 14 * cm.size`), `pqMFGR_lay1`, `pqMFGR_lens1` / `pqMFGR_lens1_M`;
  - `pqECTgR_extWC`, `pqECTgR_extLC` (`725 ≤ C`; pairs with `PqMFTable.pqEMF_extL` at `98 ≤ C`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqMFSampR

open OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros Fits)
open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface GameCodec CostedReduction
  TwoStageCostedReduction pqAtomicSig pqAtomicOps wordSigmaCodec wordAnsCodec)
open Computational.Proofs.ReductionDsl.CostAlg.IoWork (foldrAll ExprCalls)
open Computational.Proofs.WordRAM.DslBitCodecProofs (tyNodes)
open Computational.Proofs.WordRAM.Compile.Interface (wireSpec AnsPred)
open Computational.Proofs.WordRAM.Compile.SpecG (CompOKG_ret)
open Computational.Proofs.WordRAM.Compile.Phase (LayoutOK)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.ExprCompileOn (ExtOKOn compileExpr_okOn)
open Computational.Proofs.WordRAM.Compile.CompCompile (GenOKC ExtCodeC CompXB compileComp compLen
  compReq genC_bind)
open Computational.Proofs.WordRAM.Compile.CompGen (genC_ite genC_caseOpt genC_caseSum genC_sample)
open Computational.Proofs.WordRAM.Compile.CompIter (genC_iter)
open Computational.Proofs.WordRAM.Compile.CompLoops (genC_findM genC_anyM)
open Computational.Proofs.WordRAM.Compile.CompFoldM (genC_foldM)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn QueryCodeOKOn genC_queryAt)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (compOpsB redOpsB compOps_of_compOpsB
  redOps_of_redOpsB)
open Computational.Proofs.WordRAM.Compile.CompileSim (RedGenOK1)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (RedGenOK)
open Computational.Proofs.WordRAM.Compile.CompileSim2On (RedQueriesIn2)
open Computational.Proofs.WordRAM.Compile.CompXBExact (SitesOK compXB_exactX)
open Computational.Proofs.WordRAM.Compile.DynSites (dynX exactX_le_dynX_size)
open Computational.Proofs.WordRAM.Compile.CodeSizeComp (ExtWC ExtLC)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (compReq_le_compSize bits_le_of_lt_two_pow)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps CompOps RedOps
  compSize_le_two_dslCompSize)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (SampCode SampCodeOK QueryCode CompMapCfmCode
  CompMapCfmOK asmExtCodeC concreteExtCodeC concreteCompMapCfmCode concreteCompMapCfmCode_ok
  concreteExtCodeC_extWC concreteExtCodeC_extLC)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (wfin_of_wfit GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.UnifSamp (wordCap)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR atomicSampCodeR_ok35'
  atomicSampCodeR_W)
open Computational.Proofs.WordRAM.Compile.QueryTight (queryL_ofTagCode_tight
  valFlatQueryTagLen_le_tight)
open Computational.Proofs.WordRAM.Compile.PqQueryTight (pqQueryTagCodeT
  queryCodeOKOn_ofTagCode_tight)
open Computational.Proofs.WordRAM.Compile.PqQueryInst (TagCode PqShape tyFlat_of_pbTy
  noNatTbl_of_pbTy)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (TagSmall capTag capTag_le pqLenGuardBlk
  sp_pqLenGuardBlk)
open Computational.Proofs.WordRAM.Compile.PqSingleStage (pqLawful wfit_of_pbTy)
open Computational.Proofs.WordRAM.Compile.PqHeadlineT1Wire (dslCompSize_le_size layout_of_req
  pqFB pqHB pqDst)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqMFTbl pqEMF pqMFOpB pqMFOpB_covers
  pqEMF_extOKOn_opB pqEMF_opTableOKSize pqEMF_extR)
open Computational.Proofs.WordRAM.Compile.PqSampR (pqSampR atomicSampCodeR_L64 pqECTgR)
open Computational.Proofs.WordRAM.Form1.PqTagCap (fsWordAg gsuppFiniteAll_fsWordAg pqSDg
  pqQueryTagOKTight_wireG)

/-! ## 1. Op + tag-relativized computation compiler and `RedGenOK` -/

section Generic

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

/-- **`CompOps P` for all six programs of a two-stage reduction.** -/
structure RedOps2 {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S} (P : O.Op → Prop)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) : Prop where
  init : CompOps P R.init
  handlePre : CompOps P R.handlePre
  chDone : CompOps P R.chDone
  resume : CompOps P R.resume
  handlePost : CompOps P R.handlePost
  finish : CompOps P R.finish

/-- Boolean `RedOps2` checker. -/
@[expose] def redOps2B {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S} (p : O.Op → Bool)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) : Bool :=
  compOpsB p R.init &&
    (compOpsB p R.handlePre &&
      (compOpsB p R.chDone &&
        (compOpsB p R.resume && (compOpsB p R.handlePost && compOpsB p R.finish))))

theorem redOps2_of_redOps2B {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S} (p : O.Op → Bool)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (h : redOps2B p R = true) : RedOps2 (fun o => p o = true) R := by
  simp only [redOps2B, Bool.and_eq_true] at h
  exact
    { init := compOps_of_compOpsB p _ h.1
      handlePre := compOps_of_compOpsB p _ h.2.1
      chDone := compOps_of_compOpsB p _ h.2.2.1
      resume := compOps_of_compOpsB p _ h.2.2.2.1
      handlePost := compOps_of_compOpsB p _ h.2.2.2.2.1
      finish := compOps_of_compOpsB p _ h.2.2.2.2.2 }

section Sim

variable [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-- **Op- and tag-relativized `asmCompileComp_ok`**: requires `ExtOKOn P` only on ops in `P` and
`QueryCodeOKOn U` only on tags in `U`, for any computation with `QueriesIn U cm` and `CompOps P cm`. -/
theorem asmCompileComp_ok_ops_on {w B : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {P : O.Op → Prop}
    (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I) (mc : CompMapCfmCode)
    (U : I.Tag → Prop) (hE : ExtOKOn P w M enc B E)
    (hsc : SampCodeOK (O := O) w M enc A B sc) (hqc : QueryCodeOKOn (O := O) w M enc A B U qc)
    (hmc : CompMapCfmOK (O := O) w M enc A B mc) (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {X : Env Γ → Nat}
    (hX : CompXB A E (asmExtCodeC sc qc mc) cm X) (hU : QueriesIn U cm) (hO : CompOps P cm) :
    GenOKC w M enc A B (compileComp w E (asmExtCodeC sc qc mc) cm)
      (compLen E (asmExtCodeC sc qc mc) cm) (compReq E (asmExtCodeC sc qc mc) cm) X cm := by
  have hExpr := fun {Γ' : List (Ty S)} {t' : Ty S} (e : Expr O Γ' t') (he : ExprOps P e) =>
    compileExpr_okOn (M := M) (enc := enc) E hE hB hw e he
  revert hU hO
  induction hX with
  | ret e X h =>
    intro _ hO
    obtain ⟨hl, time, hb, ok⟩ := hExpr e hO
    refine ⟨hl, time, fun ρ => ?_, fun p offs dst room o hr hblk =>
      CompOKG_ret e (ok p offs dst room o hr hblk)⟩
    have := hb ρ; have := h ρ
    simp only [Comp.cost, Nat.mul_add, Nat.mul_one]
    omega
  | bind c k Xc Xk X _ _ h ihc ihk =>
    intro hU hO
    exact genC_bind c k (ihc hU.1 hO.1) (ihk hU.2 hO.2) h (by omega)
  | ite b c d Xc Xd X _ _ h ihc ihd =>
    intro hU hO
    exact (genC_ite b c d (hExpr b hO.1) (ihc hU.1 hO.2.1) (ihd hU.2 hO.2.2) (by omega)).mono_X h
  | caseOpt e n s Xn Xs X _ _ h ihn ihs =>
    intro hU hO
    exact (genC_caseOpt e n s (hExpr e hO.1) (ihn hU.1 hO.2.1) (ihs hU.2 hO.2.2) (by omega)).mono_X h
  | caseSum e l r Xl Xr X _ _ h ihl ihr =>
    intro hU hO
    exact (genC_caseSum e l r (hExpr e hO.1) (ihl hU.1 hO.2.1) (ihr hU.2 hO.2.2) (by omega)).mono_X h
  | sample s e X h =>
    intro _ hO
    exact (genC_sample s e hsc (hExpr e hO)).mono_X h
  | query g e X h =>
    intro hU hO
    exact (genC_queryAt g e (hqc g hU) (hExpr e hO)).mono_X h
  | iter n e body Xb Y X _ hY h ihb =>
    intro hU hO
    exact (genC_iter n e body Y (hExpr e hO.1) (ihb hU hO.2) hY (by omega)).mono_X h
  | findM K l p Xp X _ h ihp =>
    intro hU hO
    exact (genC_findM K l p (hExpr l hO.1) (ihp hU hO.2) (by omega)).mono_X h
  | anyM K l p Xp X _ h ihp =>
    intro hU hO
    exact (genC_anyM K l p (hExpr l hO.1) (ihp hU hO.2) (by omega)).mono_X h
  | mapM K l f Xf X _ h ihf =>
    intro hU hO
    exact (hmc.mapM_ok K l f _ _ _ _ _ _ _ _ (hExpr l hO.1) (ihf hU hO.2)).mono_X h
  | consumeFirstM K l p mk Xp X _ h ihp =>
    intro hU hO
    exact (hmc.consumeFirstM_ok K l p mk _ _ _ _ _ _ _ _ _ _ _ _ (hExpr l hO.1)
      (ihp hU hO.2.1) (hExpr mk hO.2.2)).mono_X h
  | foldM K l z f Xf Y X _ hY h ihf =>
    intro hU hO
    exact (genC_foldM K l z f Y (hExpr l hO.1) (hExpr z hO.2.1) (ihf hU hO.2.2) hY
      (by omega)).mono_X h

/-- **Single-stage `RedGenOK1` from `ExtOKOn P`, `QueryCodeOKOn U`, `RedQueriesIn U`, and
`RedOps P`.** -/
theorem gen_of_asmOpsOn {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut out : Ty S} {B w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {P : O.Op → Prop}
    (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I) (mc : CompMapCfmCode)
    (U : I.Tag → Prop) (R : CostedReduction O I G Cd rIn aIn aOut out)
    (hE : ExtOKOn P w M enc B E) (hsc : SampCodeOK (O := O) w M enc A B sc)
    (hqc : QueryCodeOKOn (O := O) w M enc A B U qc) (hmc : CompMapCfmOK (O := O) w M enc A B mc)
    (hU : RedQueriesIn U R) (hO : RedOps P R) (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B) :
    RedGenOK1 B w M enc A E (asmExtCodeC sc qc mc) R where
  init hX := asmCompileComp_ok_ops_on E sc qc mc U hE hsc hqc hmc hB hw hX hU.init hO.1
  handle hX := asmCompileComp_ok_ops_on E sc qc mc U hE hsc hqc hmc hB hw hX hU.handle hO.2.1
  finish hX := asmCompileComp_ok_ops_on E sc qc mc U hE hsc hqc hmc hB hw hX hU.finish hO.2.2

/-- **Two-stage `RedGenOK` from `ExtOKOn P`, `QueryCodeOKOn U`, `RedQueriesIn2 U`, and
`RedOps2 P`.** -/
theorem gen2_of_asmOpsOn {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S} {B w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {P : O.Op → Prop}
    (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I) (mc : CompMapCfmCode)
    (U : I.Tag → Prop) (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (hE : ExtOKOn P w M enc B E) (hsc : SampCodeOK (O := O) w M enc A B sc)
    (hqc : QueryCodeOKOn (O := O) w M enc A B U qc) (hmc : CompMapCfmOK (O := O) w M enc A B mc)
    (hU : RedQueriesIn2 U R) (hO : RedOps2 P R) (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B) :
    RedGenOK B w M enc A E (asmExtCodeC sc qc mc) R where
  init hX := asmCompileComp_ok_ops_on E sc qc mc U hE hsc hqc hmc hB hw hX hU.init hO.init
  handlePre hX :=
    asmCompileComp_ok_ops_on E sc qc mc U hE hsc hqc hmc hB hw hX hU.handlePre hO.handlePre
  chDone hX := asmCompileComp_ok_ops_on E sc qc mc U hE hsc hqc hmc hB hw hX hU.chDone hO.chDone
  resume hX := asmCompileComp_ok_ops_on E sc qc mc U hE hsc hqc hmc hB hw hX hU.resume hO.resume
  handlePost hX :=
    asmCompileComp_ok_ops_on E sc qc mc U hE hsc hqc hmc hB hw hX hU.handlePost hO.handlePost
  finish hX := asmCompileComp_ok_ops_on E sc qc mc U hE hsc hqc hmc hB hw hX hU.finish hO.finish

end Sim

/-! ## 2. Static `ExprOps` / `CompOps` → `ExprCalls` / `SitesOK` -/

theorem foldrAll_of_forall {α β : Type} (f : α → β → β) {Q : α → β → Prop}
    (hQ : ∀ x acc, Q x acc) : ∀ (xs : List α) (z : β), foldrAll f Q xs z
  | [], _ => trivial
  | _ :: xs, z => ⟨hQ _ _, foldrAll_of_forall f hQ xs z⟩

/-- Static `ExprOps P e` implies `ExprCalls (fun o _ => P o) e ρ` for every environment `ρ`. -/
theorem exprCalls_of_exprOps {P : O.Op → Prop} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), ExprOps P e →
      ∀ ρ : Env Γ, ExprCalls (fun o _ => P o) e ρ
  | _, _, .var _, _, _ | _, _, .unit, _, _ | _, _, .bool _, _, _ | _, _, .nat _, _, _
  | _, _, .none, _, _ | _, _, .nil, _, _ => trivial
  | _, _, .op _ a, h, ρ => ⟨exprCalls_of_exprOps a h.2 ρ, h.1⟩
  | _, _, .mulK _ a, h, ρ | _, _, .divK _ a, h, ρ | _, _, .modK _ a, h, ρ
  | _, _, .not a, h, ρ | _, _, .fst a, h, ρ | _, _, .snd a, h, ρ | _, _, .inl a, h, ρ
  | _, _, .inr a, h, ρ | _, _, .some a, h, ρ | _, _, .len a, h, ρ
  | _, _, .tconst a, h, ρ => exprCalls_of_exprOps a h ρ
  | _, _, .add a b, h, ρ | _, _, .sub a b, h, ρ | _, _, .lt a b, h, ρ | _, _, .eqN a b, h, ρ
  | _, _, .and a b, h, ρ | _, _, .pair a b, h, ρ | _, _, .cons a b, h, ρ
  | _, _, .take a b, h, ρ | _, _, .appendL _ a b, h, ρ | _, _, .tget a b, h, ρ =>
      ⟨exprCalls_of_exprOps a h.1 ρ, exprCalls_of_exprOps b h.2 ρ⟩
  | _, _, .letE a b, h, ρ =>
      ⟨exprCalls_of_exprOps a h.1 ρ, exprCalls_of_exprOps b h.2 (.cons (a.eval ρ) ρ)⟩
  | _, _, .ite c a b, h, ρ | _, _, .tset c a b, h, ρ =>
      ⟨exprCalls_of_exprOps c h.1 ρ, exprCalls_of_exprOps a h.2.1 ρ,
        exprCalls_of_exprOps b h.2.2 ρ⟩
  | _, _, .caseOpt e n s, h, ρ => by
      refine ⟨exprCalls_of_exprOps e h.1 ρ, ?_⟩
      cases e.eval ρ with
      | none => exact exprCalls_of_exprOps n h.2.1 ρ
      | some v => exact exprCalls_of_exprOps s h.2.2 (.cons v ρ)
  | _, _, .caseSum e l r, h, ρ => by
      refine ⟨exprCalls_of_exprOps e h.1 ρ, ?_⟩
      cases e.eval ρ with
      | inl a => exact exprCalls_of_exprOps l h.2.1 (.cons a ρ)
      | inr b => exact exprCalls_of_exprOps r h.2.2 (.cons b ρ)
  | _, _, .findB _ l q, h, ρ | _, _, .anyB _ l q, h, ρ | _, _, .mapB _ l q, h, ρ =>
      ⟨exprCalls_of_exprOps l h.1 ρ, fun x _ => exprCalls_of_exprOps q h.2 (.cons x ρ)⟩
  | _, _, .foldrB _ l z f, h, ρ =>
      ⟨exprCalls_of_exprOps l h.1 ρ, exprCalls_of_exprOps z h.2.1 ρ,
        foldrAll_of_forall _ (fun x acc => exprCalls_of_exprOps f h.2.2 (.cons x (.cons acc ρ)))
          _ _⟩

/-- Static `CompOps P cm` implies `SitesOK A (fun e _ => ExprOps P e) cm ρ` for every `ρ`. -/
theorem sitesOK_of_compOps (A : AnsPred I) {P : O.Op → Prop} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t), CompOps P cm →
      ∀ ρ : Env Γ, SitesOK A (fun e _ => ExprOps P e) cm ρ
  | _, _, .ret _, h, _ | _, _, .sample _ _, h, _ | _, _, .query _ _, h, _ => h
  | _, _, .bind c k, h, ρ => ⟨sitesOK_of_compOps A c h.1 ρ, fun x _ => sitesOK_of_compOps A k h.2 _⟩
  | _, _, .ite _ c d, h, ρ =>
      ⟨h.1, fun _ => sitesOK_of_compOps A c h.2.1 ρ, fun _ => sitesOK_of_compOps A d h.2.2 ρ⟩
  | _, _, .caseOpt e n s, h, ρ => by
      refine ⟨h.1, ?_⟩
      cases e.eval ρ with
      | none => exact sitesOK_of_compOps A n h.2.1 ρ
      | some v => exact sitesOK_of_compOps A s h.2.2 (.cons v ρ)
  | _, _, .caseSum e l r, h, ρ => by
      refine ⟨h.1, ?_⟩
      cases e.eval ρ with
      | inl a => exact sitesOK_of_compOps A l h.2.1 (.cons a ρ)
      | inr b => exact sitesOK_of_compOps A r h.2.2 (.cons b ρ)
  | _, _, .iter _ _ body, h, _ => ⟨h.1, fun _ _ a _ => sitesOK_of_compOps A body h.2 _⟩
  | _, _, .findM _ _ p, h, _ | _, _, .anyM _ _ p, h, _ | _, _, .mapM _ _ p, h, _ =>
      ⟨h.1, fun x _ => sitesOK_of_compOps A p h.2 _⟩
  | _, _, .consumeFirstM _ _ p _, h, _ =>
      ⟨h.1, fun x _ => ⟨sitesOK_of_compOps A p h.2.1 _, h.2.2⟩⟩
  | _, _, .foldM _ _ _ f, h, _ =>
      ⟨h.1, h.2.1, fun _ _ _ _ _ _ => sitesOK_of_compOps A f h.2.2 _⟩

end Generic

/-! ## 3. `ExtLC` bound for `pqECTgR` -/

section PqMF

variable {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}

/-- **`ExtLC C` for `pqECTgR`** (`64 ≤ w`, `725 ≤ C`; pairs with `pqEMF_extL` at `98 ≤ C`). -/
theorem pqECTgR_extLC (hS : PqShape I) {C w : Nat} (hw : 64 ≤ w) (hC : 725 ≤ C)
    (hI : I.smp = pqSampR w (by omega)) (tc : TagCode I.Tag) (Bg : I.Tag → Nat) :
    ExtLC C (pqECTgR I w (by omega) hI tc Bg) := by
  unfold pqECTgR
  refine concreteExtCodeC_extLC _ _ (by omega) (atomicSampCodeR_L64 hw (by omega) hI)
    (queryL_ofTagCode_tight _ fun g => ?_)
  have h := valFlatQueryTagLen_le_tight I w (capTag w tc.enc) g (pqLenGuardBlk (Bg g)) 5
    (fun _ => 4) (Bg g)
  have h1 : tyNodes (I.dom g) * (2 * tyNodes (I.dom g) + 20) ≤ 9 * (2 * 9 + 20) :=
    Nat.mul_le_mul (hS.nd g) (by have := hS.nd g; omega)
  have h2 : tyNodes (I.cod g) * (2 * tyNodes (I.cod g) + 20) ≤ 9 * (2 * 9 + 20) :=
    Nat.mul_le_mul (hS.nc g) (by have := hS.nc g; omega)
  change (pqQueryTagCodeT I w (Bg g) tc.enc g).lS + (pqQueryTagCodeT I w (Bg g) tc.enc g).lG +
    (pqQueryTagCodeT I w (Bg g) tc.enc g).lD + 18 ≤ C
  unfold pqQueryTagCodeT
  omega

end PqMF

end Computational.Proofs.WordRAM.Compile.PqMFSampR
