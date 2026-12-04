/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Touched.ExprComp -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.NativePhase -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.Inline.EncodeSessionRecord -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.Inline.SpqrStateSplitOKT -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps97 -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.OuterDFSimRedOps -- proof-setup: allow-public-import

/-!
# Complete `97 / 97` Macro-Free Pure-Op & Session SPQR `ExtOKOnT` Closers (`WireFormats97`)

Untrusted, strictly additive sidecar (`Compile/Touched/WireFormats97.lean`) closing:
1. **`compFullEMF97_extOKOnT_cap` & `compFullEMF97_extOKOnT`**: unconditional `ExtOKOnT` across all
   `97 / 97` constructors of `AtomicPureOp` (`opSize ≤ compOpSizeCap = 2 ^ 25`, in particular
   `opSize ≤ reductionSizeBudget = 2 ^ 24`) on `PureifyOps97.compFullEMF97` at `64 ≤ w`, `28 ≤ B`,
   combining `ExprComp.compFullEMF_extOKOnT_cap_closed` with
   `Inline.EncodeSessionRecord.atomicEncodeSessionRecordTbl_OKT` and
   `Inline.SpqrStateSplitOKT.atomicSpqrStateSplitTbl_OKT` (`spqrStateSplitOp_OKT`).
2. **`sessSpqrPureEMF97_extOKOnT`, `sessSpqrExtCode_extOKOnT`, & `compileComp_of_exprGenHT`**:
   unconditional `ExtOKOnT` on `inlineE ((compMFTbl ℓ Pt w).orElse extraTbl)` (and specialized to
   `atomicSpqrStateSplitTbl ℓ Pt w`), `ExtOKOnT (fun _ => False)` on `sessPureExtCode` and
   `sessSpqrExtCode`, 4-layer `ExtCode.sumInl` `GenOKT` transport (`compileExpr_sumInl_genOKT`,
   `compileExpr_sessLiftExtCode_genOKT`, `compileExpr_sessPureExtCode_okT`,
   `compileExpr_sessSpqrExtCode_okT`, `sessSpqrExtCode_extOKOnT`), and `GenOKCHT` computation
   compilation (`compileComp_of_exprGenHT`, `compileComp_sessPureExtCode_okHT`,
   `compileComp_sessSpqrExtCode_okHT`) at `64 ≤ w`.
3. **Machine-checked Regime A (`w = 64, n = 2 ^ 20`) and Regime B (`w = 192, n = 2 ^ 130`)
   satisfiability witnesses** (`wireFormats97_witness_regimeA_w64`,
   `wireFormats97_witness_regimeB_w192_n130`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Touched.WireFormats97

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMWidthOK)
open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface AtomicPureOp atomicSig atomicPureOps
  atomicSessionOps reductionSizeBudget)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred exprFitsW wireSpec)
open Computational.Proofs.WordRAM.Compile.Phase (Hmax LayoutOK)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps CompOps)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode compileExpr exprLen exprReq
  exprExtra)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC CompXB compileComp compLen compReq)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineBlobEq (inlineE)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compMFTbl compEMF compMFOpB
  compMFOpB_covers)
open Computational.Proofs.WordRAM.Compile.InlineEncodeSessionRecord (encodeSessionRecordOp
  atomicEncodeSessionRecordTbl)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit (spqrStateSplitOp
  atomicSpqrStateSplitTbl atomicSpqrStateSplitTbl_covers_spqrStateSplit)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (NatWidthOK)
open Computational.Proofs.WordRAM.Native.SessQuerySer (sEnc_eq_aEnc)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsInlOp exprUnInl exprUnInl_eval
  exprUnInl_cost exprOps_exprUnInl compOpSizeCap)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps97 (compExtraPureTbl97
  compExtraPureTbl97_covers_uncovered compFullTbl97 compFullEMF97)
open Computational.Proofs.WordRAM.Session.FsExtCode (ExtCode.sumInl compileExpr_sumInl_eq
  exprLen_sumInl_eq exprReq_sumInl_eq exprExtra_sumInl_eq exprFitsW_exprUnInl
  exprOps_isInlOp_of_sumElim)
open Computational.Proofs.WordRAM.Session.SpkExtCode (sessLiftExtCode sessPureExtCode
  sessLiftOpPred)
open Computational.Proofs.WordRAM.Session.OuterDFSimRedOps (pureOkOpB sessSpqrExtCode)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (GenOKT InlineOp.OKT InlineTbl.OKT
  InlineTbl.orElse_OKT ExtOKOnT)
open Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt (CompOKGHT_ret GenOKCHT ExtOKCHaltOn)
open Computational.Proofs.WordRAM.Compile.Touched.CompLoops (genCHT_bind)
open Computational.Proofs.WordRAM.Compile.Touched.Inline.MFTables (extOKOnT_mono_pred
  compMFTbl_OKT compFullTbl_OKT)
open Computational.Proofs.WordRAM.Compile.Touched.Inline.EncodeSessionRecord (
  encodeSessionRecordOp_OKT atomicEncodeSessionRecordTbl_OKT)
open Computational.Proofs.WordRAM.Compile.Touched.Inline.SpqrStateSplitOKT (
  spqrStateSplitOp_OKT atomicSpqrStateSplitTbl_OKT)
open Computational.Proofs.WordRAM.Compile.Touched.ExprComp (loopBase_extOKOnT inlineE_extOKOnT
  compileExpr_okOnT compEMF_extOKOnT_opB_closed compFullEMF_extOKOnT_cap_closed
  compFullEMF_extOKOnT_closed)

/-! ## 1. Unconditional `97 / 97` `InlineTbl.OKT` and `ExtOKOnT` for `compFullEMF97` -/

section All97PureOps

variable (ℓ : Nat) (Pt : Type) [BitCodec Pt]

/-- Re-export witness combining `spqrStateSplitOp_OKT` and `encodeSessionRecordOp_OKT` at `64 ≤ w`. -/
theorem extraOps97_OKT (w B : Nat) (hw : 64 ≤ w) :
    InlineOp.OKT w (@sEnc (atomicSig ℓ Pt) _) B (spqrStateSplitOp ℓ Pt w) ∧
    InlineOp.OKT w (@sEnc (atomicSig ℓ Pt) _) B (encodeSessionRecordOp ℓ Pt w) :=
  ⟨spqrStateSplitOp_OKT ℓ Pt w B hw, encodeSessionRecordOp_OKT ℓ Pt w B hw⟩

/-- Unconditional `InlineTbl.OKT` for `compExtraPureTbl97` (`.spqrStateSplit` +
`.encodeSessionRecord`) at `64 ≤ w`. -/
theorem compExtraPureTbl97_OKT (w B : Nat) (hw : 64 ≤ w) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B (compExtraPureTbl97 ℓ Pt w) :=
  InlineTbl.orElse_OKT (atomicSpqrStateSplitTbl_OKT ℓ Pt w B hw)
    (atomicEncodeSessionRecordTbl_OKT ℓ Pt w B hw)

/-- Unconditional `InlineTbl.OKT` for `compFullTbl97` across all `97 / 97` pure ops at `64 ≤ w`. -/
theorem compFullTbl97_OKT (w B : Nat) (hw : 64 ≤ w) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B (compFullTbl97 ℓ Pt w) :=
  compFullTbl_OKT ℓ Pt w B hw (compExtraPureTbl97 ℓ Pt w) (compExtraPureTbl97_OKT ℓ Pt w B hw)

/-- **Unconditional `97 / 97` macro-free `ExtOKOnT`** across all `AtomicPureOp`s with
`opSize ≤ compOpSizeCap` (`2 ^ 25`), at any `M : RAMMacros` (in particular `RAMMacros.none`). -/
theorem compFullEMF97_extOKOnT_cap (w B : Nat) (hw : 64 ≤ w) (hB : 28 ≤ B) (M : RAMMacros) :
    ExtOKOnT (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap)
      w M (@sEnc (atomicSig ℓ Pt) _) B (compFullEMF97 ℓ Pt w) :=
  compFullEMF_extOKOnT_cap_closed ℓ Pt w B hw hB M (compExtraPureTbl97 ℓ Pt w)
    (compExtraPureTbl97_OKT ℓ Pt w B hw) (compExtraPureTbl97_covers_uncovered ℓ Pt w)

/-- **Unconditional `97 / 97` macro-free `ExtOKOnT`** across all `AtomicPureOp`s with
`opSize ≤ reductionSizeBudget` (`2 ^ 24`), at any `M : RAMMacros` (in particular
`RAMMacros.none`). -/
theorem compFullEMF97_extOKOnT (w B : Nat) (hw : 64 ≤ w) (hB : 28 ≤ B) (M : RAMMacros) :
    ExtOKOnT (fun o => (atomicPureOps ℓ Pt).opSize o ≤ reductionSizeBudget)
      w M (@sEnc (atomicSig ℓ Pt) _) B (compFullEMF97 ℓ Pt w) :=
  compFullEMF_extOKOnT_closed ℓ Pt w B hw hB M (compExtraPureTbl97 ℓ Pt w)
    (compExtraPureTbl97_OKT ℓ Pt w B hw) (compExtraPureTbl97_covers_uncovered ℓ Pt w)

/-- `compFullEMF97_extOKOnT_cap` transported to `aEnc ℓ Pt` via `sEnc_eq_aEnc`. -/
theorem compFullEMF97_extOKOnT_cap_aEnc (w B : Nat) (hw : 64 ≤ w) (hB : 28 ≤ B) (M : RAMMacros) :
    ExtOKOnT (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap)
      w M (aEnc ℓ Pt) B (compFullEMF97 ℓ Pt w) := by
  rw [← sEnc_eq_aEnc ℓ Pt]
  exact compFullEMF97_extOKOnT_cap ℓ Pt w B hw hB M

/-- `compFullEMF97_extOKOnT` transported to `aEnc ℓ Pt` via `sEnc_eq_aEnc`. -/
theorem compFullEMF97_extOKOnT_aEnc (w B : Nat) (hw : 64 ≤ w) (hB : 28 ≤ B) (M : RAMMacros) :
    ExtOKOnT (fun o => (atomicPureOps ℓ Pt).opSize o ≤ reductionSizeBudget)
      w M (aEnc ℓ Pt) B (compFullEMF97 ℓ Pt w) := by
  rw [← sEnc_eq_aEnc ℓ Pt]
  exact compFullEMF97_extOKOnT ℓ Pt w B hw hB M

end All97PureOps

/-! ## 2. `ExtCode.sumInl` Transport & Session `sessSpqrExtCode` / `sessPureExtCode` `ExtOKOnT` -/

section SessionSpqrTouched

/-- Chainable `GenOKT` transport across `ExtCode.sumInl O₂ E₁` from any `GenOKT` family on `E₁`. -/
theorem compileExpr_sumInl_genOKT {S : Sig} {O₁ O₂ : Ops S} {P₁ : O₁.Op → Prop}
    {w B : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    (E₁ : ExtCode O₁)
    (hExpr₁ : ∀ {Γ' : List (Ty S)} {t' : Ty S} (e₁ : Expr O₁ Γ' t'), ExprOps P₁ e₁ →
      GenOKT w M enc B (compileExpr w E₁ e₁) (exprLen E₁ e₁) (exprReq E₁ e₁) (exprExtra E₁ e₁) e₁)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr (Ops.sum O₁ O₂) Γ t)
    (he : ExprOps (Sum.elim P₁ (fun _ => False)) e) :
    GenOKT w M enc B (compileExpr w (ExtCode.sumInl O₂ E₁) e)
      (exprLen (ExtCode.sumInl O₂ E₁) e) (exprReq (ExtCode.sumInl O₂ E₁) e)
      (exprExtra (ExtCode.sumInl O₂ E₁) e) e := by
  have hinl : ExprOps IsInlOp e := exprOps_isInlOp_of_sumElim e he
  have he₁ : ExprOps P₁ (exprUnInl e hinl) := exprOps_exprUnInl e hinl he
  obtain ⟨hl, time, hb, hok⟩ := hExpr₁ _ he₁
  rw [compileExpr_sumInl_eq w E₁ e hinl, exprLen_sumInl_eq E₁ e hinl,
    exprReq_sumInl_eq E₁ e hinl]
  refine ⟨hl, time, fun ρ => ?_, fun p offs dst room o hr hblk => ?_⟩
  · rw [exprExtra_sumInl_eq E₁ e hinl ρ, ← exprUnInl_cost e hinl]
    exact hb ρ
  · obtain ⟨hok₁, htch₁⟩ := hok p offs dst room o hr hblk
    refine ⟨fun ρ hb' ι spec _ _ => ?_, fun ρ hb' ι spec _ _ => ?_⟩
    · obtain ⟨g, hg⟩ := hok₁ ρ hb' (spec := spec)
      refine ⟨g, hg.mono
        (fun c ⟨hpc, hfp, hfw⟩ => ⟨hpc, hfp, (exprFitsW_exprUnInl e hinl ρ).2 hfw⟩)
        (fun _ _ _ hp => ?_) le_rfl⟩
      rwa [exprUnInl_eval e hinl ρ] at hp
    · exact (htch₁ ρ hb' (spec := spec)).mono
        (fun _ _ ⟨hfp, hfw⟩ => ⟨hfp, (exprFitsW_exprUnInl e hinl ρ).2 hfw⟩)
        (fun _ _ _ => le_rfl)

/-- 4-layer `GenOKT` transport from `E₀` on `atomicPureOps` to `sessLiftExtCode … E₀`. -/
theorem compileExpr_sessLiftExtCode_genOKT {ℓ : Nat} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {P₀ : AtomicPureOp → Prop} {w B : Nat} {M : RAMMacros}
    {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
    (E₀ : ExtCode (atomicPureOps ℓ Pt))
    (hExpr₀ : ∀ {Γ' : List (Ty (atomicSig ℓ Pt))} {t' : Ty (atomicSig ℓ Pt)}
      (e₀ : Expr (atomicPureOps ℓ Pt) Γ' t'), ExprOps P₀ e₀ →
        GenOKT w M enc B (compileExpr w E₀ e₀) (exprLen E₀ e₀) (exprReq E₀ e₀)
          (exprExtra E₀ e₀) e₀)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t)
    (he : ExprOps (sessLiftOpPred P₀) e) :
    GenOKT w M enc B
      (compileExpr w (sessLiftExtCode ℓ Pt C K Dh encPt encT decT lam E₀) e)
      (exprLen (sessLiftExtCode ℓ Pt C K Dh encPt encT decT lam E₀) e)
      (exprReq (sessLiftExtCode ℓ Pt C K Dh encPt encT decT lam E₀) e)
      (exprExtra (sessLiftExtCode ℓ Pt C K Dh encPt encT decT lam E₀) e) e :=
  compileExpr_sumInl_genOKT _
    (fun _ h3 => compileExpr_sumInl_genOKT _
      (fun _ h2 => compileExpr_sumInl_genOKT _
        (fun _ h1 => compileExpr_sumInl_genOKT E₀ hExpr₀ _ h1) _ h2) _ h3)
    e he

/-- `ExtOKOnT (fun _ => False)` for any `sessLiftExtCode` built on `inlineE tbl` (`28 ≤ B`). -/
theorem sessInlineExtCode_extOKOnT_false {ℓ : Nat} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {w B : Nat} {M : RAMMacros}
    {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
    (tbl : InlineTbl (atomicPureOps ℓ Pt)) (hB : 28 ≤ B) :
    ExtOKOnT (fun _ => False) w M enc B
      (sessLiftExtCode ℓ Pt C K Dh encPt encT decT lam (inlineE tbl)) := by
  have h0 := loopBase_extOKOnT (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (w := w) (M := M) (enc := enc) hB
  exact
    { findB_ok := h0.findB_ok
      anyB_ok := h0.anyB_ok
      mapB_ok := h0.mapB_ok
      foldrB_ok := h0.foldrB_ok
      op_ok := fun _ _ _ _ _ _ h _ => h.elim }

/-- `ExtOKOnT (fun _ => False)` for `sessPureExtCode` (`28 ≤ B`). -/
theorem sessPureExtCode_extOKOnT_false {ℓ : Nat} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {w B : Nat} {M : RAMMacros}
    {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
    (hB : 28 ≤ B) :
    ExtOKOnT (fun _ => False) w M enc B
      (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w) :=
  sessInlineExtCode_extOKOnT_false (compMFTbl ℓ Pt w) hB

/-- `ExtOKOnT (fun _ => False)` for `sessSpqrExtCode` (`28 ≤ B`). -/
theorem sessSpqrExtCode_extOKOnT_false {ℓ : Nat} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {w B : Nat} {M : RAMMacros}
    {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt)) (hB : 28 ≤ B) :
    ExtOKOnT (fun _ => False) w M enc B
      (sessSpqrExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w extraTbl) :=
  sessInlineExtCode_extOKOnT_false ((compMFTbl ℓ Pt w).orElse extraTbl) hB

/-- `InlineTbl.OKT` for `(compMFTbl ℓ Pt w).orElse extraTbl` (`64 ≤ w`). -/
theorem sessSpqrPureTbl_OKT (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w B : Nat) (hw : 64 ≤ w)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt))
    (hextra : InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B extraTbl) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B ((compMFTbl ℓ Pt w).orElse extraTbl) :=
  InlineTbl.orElse_OKT (compMFTbl_OKT ℓ Pt w B hw) hextra

/-- Unconditional `InlineTbl.OKT` for `(compMFTbl ℓ Pt w).orElse (atomicSpqrStateSplitTbl ℓ Pt w)`
at `64 ≤ w`. -/
theorem sessSpqrPureTbl97_OKT (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w B : Nat) (hw : 64 ≤ w) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B
      ((compMFTbl ℓ Pt w).orElse (atomicSpqrStateSplitTbl ℓ Pt w)) :=
  sessSpqrPureTbl_OKT ℓ Pt w B hw (atomicSpqrStateSplitTbl ℓ Pt w)
    (atomicSpqrStateSplitTbl_OKT ℓ Pt w B hw)

/-- `ExtOKOnT` across all `pureOkOpB` ops (`compMFOpB` + `.spqrStateSplit`) on the pure-op
`ExtCode` `inlineE ((compMFTbl ℓ Pt w).orElse extraTbl)` underlying `sessSpqrExtCode`. -/
theorem sessSpqrPureEMF_extOKOnT (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w B : Nat)
    (hw64 : 64 ≤ w) (hB : 28 ≤ B) (M : RAMMacros)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt))
    (hOKT : InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B extraTbl)
    (hCov : extraTbl.Covers .spqrStateSplit) :
    ExtOKOnT (fun o => pureOkOpB o = true) w M (@sEnc (atomicSig ℓ Pt) _) B
      (inlineE ((compMFTbl ℓ Pt w).orElse extraTbl)) := by
  have hCovers : ∀ o : AtomicPureOp, pureOkOpB o = true →
      ((compMFTbl ℓ Pt w).orElse extraTbl).Covers o := by
    intro o hp
    by_cases hs : o = .spqrStateSplit
    · subst hs
      exact InlineTbl.orElse_covers (Or.inr hCov)
    · have hMF : compMFOpB o = true := by
        cases o <;> first | exact absurd rfl hs | exact hp
      exact InlineTbl.orElse_covers (Or.inl (compMFOpB_covers ℓ Pt w hw64 o hMF))
  exact extOKOnT_mono_pred
    (inlineE_extOKOnT ((compMFTbl ℓ Pt w).orElse extraTbl)
      (sessSpqrPureTbl_OKT ℓ Pt w B hw64 extraTbl hOKT) hB)
    hCovers

/-- Unconditional `ExtOKOnT` across all `pureOkOpB` ops (`compMFOpB` + `.spqrStateSplit`) on
`inlineE ((compMFTbl ℓ Pt w).orElse (atomicSpqrStateSplitTbl ℓ Pt w))` at `64 ≤ w`, `28 ≤ B`. -/
theorem sessSpqrPureEMF97_extOKOnT (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w B : Nat)
    (hw64 : 64 ≤ w) (hB : 28 ≤ B) (M : RAMMacros) :
    ExtOKOnT (fun o => pureOkOpB o = true) w M (@sEnc (atomicSig ℓ Pt) _) B
      (inlineE ((compMFTbl ℓ Pt w).orElse (atomicSpqrStateSplitTbl ℓ Pt w))) :=
  sessSpqrPureEMF_extOKOnT ℓ Pt w B hw64 hB M (atomicSpqrStateSplitTbl ℓ Pt w)
    (atomicSpqrStateSplitTbl_OKT ℓ Pt w B hw64)
    (atomicSpqrStateSplitTbl_covers_spqrStateSplit ℓ Pt w)

/-- Closed `GenOKT` for `sessPureExtCode` on all `compMFOpB` pure ops at `aEnc ℓ Pt` (`64 ≤ w`). -/
theorem compileExpr_sessPureExtCode_okT {ℓ : Nat} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {w B : Nat} {M : RAMMacros} (hw64 : 64 ≤ w) (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t)
    (he : ExprOps (sessLiftOpPred (fun o => compMFOpB o = true)) e) :
    GenOKT w M (aEnc ℓ Pt) B
      (compileExpr w (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w) e)
      (exprLen (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w) e)
      (exprReq (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w) e)
      (exprExtra (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w) e) e := by
  rw [← sEnc_eq_aEnc ℓ Pt]
  exact compileExpr_sessLiftExtCode_genOKT (compEMF ℓ Pt w)
    (fun e₀ he₀ =>
      compileExpr_okOnT (compEMF ℓ Pt w) (compEMF_extOKOnT_opB_closed ℓ Pt w B hw64 hB M)
        hB hw e₀ he₀)
    e he

/-- `GenOKT` for `sessSpqrExtCode` on all `pureOkOpB` ops (`compMFOpB` + `.spqrStateSplit`),
parameterized over any `extraTbl` satisfying `InlineTbl.OKT` and `extraTbl.Covers .spqrStateSplit`. -/
theorem compileExpr_sessSpqrExtCode_okT {ℓ : Nat} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {w B : Nat} {M : RAMMacros} (hw64 : 64 ≤ w) (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt))
    (hOKT : InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B extraTbl)
    (hCov : extraTbl.Covers .spqrStateSplit)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t)
    (he : ExprOps (sessLiftOpPred (fun o => pureOkOpB o = true)) e) :
    GenOKT w M (aEnc ℓ Pt) B
      (compileExpr w (sessSpqrExtCode C K Dh encPt encT decT lam w extraTbl) e)
      (exprLen (sessSpqrExtCode C K Dh encPt encT decT lam w extraTbl) e)
      (exprReq (sessSpqrExtCode C K Dh encPt encT decT lam w extraTbl) e)
      (exprExtra (sessSpqrExtCode C K Dh encPt encT decT lam w extraTbl) e) e := by
  rw [← sEnc_eq_aEnc ℓ Pt]
  exact compileExpr_sessLiftExtCode_genOKT (inlineE ((compMFTbl ℓ Pt w).orElse extraTbl))
    (fun e₀ he₀ =>
      compileExpr_okOnT _ (sessSpqrPureEMF_extOKOnT ℓ Pt w B hw64 hB M extraTbl hOKT hCov)
        hB hw e₀ he₀)
    e he

/-- **Unconditional `GenOKT` closer for Session's `sessSpqrExtCode`** instantiated with
`atomicSpqrStateSplitTbl ℓ Pt w` (`64 ≤ w`, `28 ≤ B`, `23 * w + 30 ≤ 128 * B`), combining
`compMFTbl_OKT` + `atomicSpqrStateSplitTbl_OKT` across all `pureOkOpB` ops. -/
theorem sessSpqrExtCode_extOKOnT {ℓ : Nat} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {w B : Nat} {M : RAMMacros} (hw64 : 64 ≤ w) (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t)
    (he : ExprOps (sessLiftOpPred (fun o => pureOkOpB o = true)) e) :
    GenOKT w M (aEnc ℓ Pt) B
      (compileExpr w
        (sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)) e)
      (exprLen
        (sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)) e)
      (exprReq
        (sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)) e)
      (exprExtra
        (sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)) e) e :=
  compileExpr_sessSpqrExtCode_okT hw64 hB hw (atomicSpqrStateSplitTbl ℓ Pt w)
    (atomicSpqrStateSplitTbl_OKT ℓ Pt w B hw64)
    (atomicSpqrStateSplitTbl_covers_spqrStateSplit ℓ Pt w) e he

/-- **Halt-aware computation compiler (`GenOKCHT P`) from a direct per-expression `GenOKT` family**
(counterpart of `SpkExtCode.asmCompileComp_of_exprGen`, avoiding an unrelativized `ExtOKOnT` on
`ExtCode.sumInl`). -/
theorem compileComp_of_exprGenHT {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w B : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {Uo : O.Op → Prop} {Uq : I.Tag → Prop}
    (E : ExtCode O) (EC : ExtCodeC O I)
    (hExpr : ∀ {Γ' : List (Ty S)} {t' : Ty S} (e : Expr O Γ' t'), ExprOps Uo e →
      GenOKT w M enc B (compileExpr w E e) (exprLen E e) (exprReq E e) (exprExtra E e) e)
    (hEC : ExtOKCHaltOn P Uq w M enc A B E EC)
    (hB : 28 ≤ B)
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {X : Env Γ → Nat}
    (hX : CompXB A E EC cm X) (hO : CompOps Uo cm) (hQ : QueriesIn Uq cm) :
    GenOKCHT P w M enc A B (compileComp w E EC cm) (compLen E EC cm) (compReq E EC cm) X cm := by
  revert hO hQ
  induction hX with
  | ret e X h =>
    intro hO _
    obtain ⟨hl, time, hb, ok⟩ := hExpr e hO
    refine ⟨hl, time, fun ρ => ?_, fun p offs dst room o hr hblk =>
      CompOKGHT_ret P e (ok p offs dst room o hr hblk)⟩
    have := hb ρ; have := h ρ
    simp only [Comp.cost, Nat.mul_add, Nat.mul_one]; omega
  | bind c k Xc Xk X _ _ h ihc ihk =>
    intro hO hQ
    exact genCHT_bind P c k (ihc hO.1 hQ.1) (ihk hO.2 hQ.2) h (by omega)
  | ite b c d Xc Xd X _ _ h ihc ihd =>
    intro hO hQ
    exact (hEC.ite_ok b c d _ _ _ _ _ _ _ _ _ _ _ _ (hExpr b hO.1) (ihc hO.2.1 hQ.1)
      (ihd hO.2.2 hQ.2)).mono_X h
  | caseOpt e n s Xn Xs X _ _ h ihn ihs =>
    intro hO hQ
    exact (hEC.caseOpt_ok e n s _ _ _ _ _ _ _ _ _ _ _ _ (hExpr e hO.1) (ihn hO.2.1 hQ.1)
      (ihs hO.2.2 hQ.2)).mono_X h
  | caseSum e l r Xl Xr X _ _ h ihl ihr =>
    intro hO hQ
    exact (hEC.caseSum_ok e l r _ _ _ _ _ _ _ _ _ _ _ _ (hExpr e hO.1) (ihl hO.2.1 hQ.1)
      (ihr hO.2.2 hQ.2)).mono_X h
  | sample s e X h =>
    intro hO _
    exact (hEC.sample_ok s e _ _ _ _ (hExpr e hO)).mono_X h
  | query g e X h =>
    intro hO hQ
    exact (hEC.query_ok g e _ _ _ _ hQ (hExpr e hO)).mono_X h
  | iter n e body Xb Y X _ hY h ihb =>
    intro hO hQ
    exact (hEC.iter_ok n e body _ _ _ _ _ _ _ _ Y (hExpr e hO.1) (ihb hO.2 hQ) hY).mono_X h
  | findM K l p Xp X _ h ihp =>
    intro hO hQ
    exact (hEC.findM_ok K l p _ _ _ _ _ _ _ _ (hExpr l hO.1) (ihp hO.2 hQ)).mono_X h
  | anyM K l p Xp X _ h ihp =>
    intro hO hQ
    exact (hEC.anyM_ok K l p _ _ _ _ _ _ _ _ (hExpr l hO.1) (ihp hO.2 hQ)).mono_X h
  | mapM K l f Xf X _ h ihf =>
    intro hO hQ
    exact (hEC.mapM_ok K l f _ _ _ _ _ _ _ _ (hExpr l hO.1) (ihf hO.2 hQ)).mono_X h
  | consumeFirstM K l p mk Xp X _ h ihp =>
    intro hO hQ
    exact (hEC.consumeFirstM_ok K l p mk _ _ _ _ _ _ _ _ _ _ _ _ (hExpr l hO.1)
      (ihp hO.2.1 hQ) (hExpr mk hO.2.2)).mono_X h
  | foldM K l z f Xf Y X _ hY h ihf =>
    intro hO hQ
    exact (hEC.foldM_ok K l z f _ _ _ _ _ _ _ _ _ _ _ _ Y (hExpr l hO.1) (hExpr z hO.2.1)
      (ihf hO.2.2 hQ) hY).mono_X h

/-- Closed `GenOKCHT P` computation compiler for `sessPureExtCode` (`64 ≤ w`). -/
theorem compileComp_sessPureExtCode_okHT {ℓ : Nat} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w B : Nat} {M : RAMMacros} {A : AnsPred I} {Uq : I.Tag → Prop}
    (EC : ExtCodeC (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) I)
    (hEC : ExtOKCHaltOn P Uq w M (aEnc ℓ Pt) A B
      (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w) EC)
    (hw64 : 64 ≤ w) (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) I Γ t} {X : Env Γ → Nat}
    (hX : CompXB A (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w) EC cm X)
    (hO : CompOps (sessLiftOpPred (fun o => compMFOpB o = true)) cm)
    (hQ : QueriesIn Uq cm) :
    GenOKCHT P w M (aEnc ℓ Pt) A B
      (compileComp w (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w) EC cm)
      (compLen (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w) EC cm)
      (compReq (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w) EC cm) X cm :=
  compileComp_of_exprGenHT P (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w) EC
    (fun e he => compileExpr_sessPureExtCode_okT hw64 hB hw e he) hEC hB hX hO hQ

/-- Closed `GenOKCHT P` computation compiler for `sessSpqrExtCode` (`64 ≤ w`). -/
theorem compileComp_sessSpqrExtCode_okHT {ℓ : Nat} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w B : Nat} {M : RAMMacros} {A : AnsPred I} {Uq : I.Tag → Prop}
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt))
    (hOKT : InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B extraTbl)
    (hCov : extraTbl.Covers .spqrStateSplit)
    (EC : ExtCodeC (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) I)
    (hEC : ExtOKCHaltOn P Uq w M (aEnc ℓ Pt) A B
      (sessSpqrExtCode C K Dh encPt encT decT lam w extraTbl) EC)
    (hw64 : 64 ≤ w) (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) I Γ t} {X : Env Γ → Nat}
    (hX : CompXB A (sessSpqrExtCode C K Dh encPt encT decT lam w extraTbl) EC cm X)
    (hO : CompOps (sessLiftOpPred (fun o => pureOkOpB o = true)) cm)
    (hQ : QueriesIn Uq cm) :
    GenOKCHT P w M (aEnc ℓ Pt) A B
      (compileComp w (sessSpqrExtCode C K Dh encPt encT decT lam w extraTbl) EC cm)
      (compLen (sessSpqrExtCode C K Dh encPt encT decT lam w extraTbl) EC cm)
      (compReq (sessSpqrExtCode C K Dh encPt encT decT lam w extraTbl) EC cm) X cm :=
  compileComp_of_exprGenHT P (sessSpqrExtCode C K Dh encPt encT decT lam w extraTbl) EC
    (fun e he => compileExpr_sessSpqrExtCode_okT hw64 hB hw extraTbl hOKT hCov e he)
    hEC hB hX hO hQ

end SessionSpqrTouched

/-! ## 3. Machine-Checked Regime A (`w = 64, n = 2 ^ 20`) & Regime B (`w = 192, n = 2 ^ 130`) Witnesses -/

section SatisfiabilityWitnesses

/-- **Regime A (`w = 64, n = 2 ^ 20`) non-vacuous satisfiability witness** for `WireFormats97`:
simultaneously discharges `64 ≤ w`, `28 ≤ 35`, `23 * w + 30 ≤ 128 * 35`, `RAMWidthOK 64 T n`,
`NatWidthOK 64 HB Δ n tS`, `LayoutOK`, `Hmax + tS ≤ bankSize ≤ 2 ^ 64`, `97 / 97` pure-op
`ExtOKOnT` on `compFullEMF97` (`RAMMacros.none`), and `pureOkOpB` `ExtOKOnT` on Session's SPQR
inline table (`RAMMacros.none`). -/
theorem wireFormats97_witness_regimeA_w64 :
    ∃ (w n T FB HB dst room Δ tS bankSize : Nat),
      w = 64 ∧
      n = 2 ^ 20 ∧
      64 ≤ w ∧
      28 ≤ 35 ∧
      23 * w + 30 ≤ 128 * 35 ∧
      RAMWidthOK w T n ∧
      NatWidthOK w HB Δ n tS ∧
      LayoutOK FB HB dst room ∧
      Hmax HB Δ n + tS ≤ bankSize ∧
      bankSize ≤ 2 ^ w ∧
      ExtOKOnT (fun o => (atomicPureOps 0 (BitVec 256)).opSize o ≤ compOpSizeCap)
        w RAMMacros.none (@sEnc (atomicSig 0 (BitVec 256)) _) 35
        (compFullEMF97 0 (BitVec 256) w) ∧
      ExtOKOnT (fun o => pureOkOpB o = true)
        w RAMMacros.none (@sEnc (atomicSig 0 (BitVec 256)) _) 35
        (inlineE ((compMFTbl 0 (BitVec 256) w).orElse
          (atomicSpqrStateSplitTbl 0 (BitVec 256) w))) :=
  ⟨64, 2 ^ 20, 2 ^ 40, 2 ^ 18, 2 ^ 20, 4, 256, 2 ^ 20, 2 ^ 20, 2 ^ 50,
    rfl, rfl, le_rfl, by decide, by decide,
    by unfold RAMWidthOK; exact Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow (by decide) (by decide)),
    ⟨by decide, by simp [_root_.MainSecurity.Fits, Hmax]⟩,
    ⟨by decide, by decide, by decide⟩,
    by simp [Hmax],
    by decide,
    compFullEMF97_extOKOnT_cap 0 (BitVec 256) 64 35 le_rfl (by decide) RAMMacros.none,
    sessSpqrPureEMF97_extOKOnT 0 (BitVec 256) 64 35 le_rfl (by decide) RAMMacros.none⟩

/-- **Regime B (`w = 192, n = 2 ^ 130`) non-vacuous satisfiability witness** for `WireFormats97`:
simultaneously discharges `64 ≤ w`, `28 ≤ 35`, `23 * w + 30 ≤ 128 * 35` (`4446 ≤ 4480`),
`RAMWidthOK 192 T n`, `NatWidthOK 192 HB Δ n tS`, `LayoutOK`, `Hmax + tS ≤ bankSize ≤ 2 ^ 192`,
`97 / 97` pure-op `ExtOKOnT` on `compFullEMF97` (`RAMMacros.none`), and `pureOkOpB` `ExtOKOnT` on
Session's SPQR inline table (`RAMMacros.none`). -/
theorem wireFormats97_witness_regimeB_w192_n130 :
    ∃ (w n T FB HB dst room Δ tS bankSize : Nat),
      w = 192 ∧
      n = 2 ^ 130 ∧
      64 ≤ w ∧
      28 ≤ 35 ∧
      23 * w + 30 ≤ 128 * 35 ∧
      RAMWidthOK w T n ∧
      NatWidthOK w HB Δ n tS ∧
      LayoutOK FB HB dst room ∧
      Hmax HB Δ n + tS ≤ bankSize ∧
      bankSize ≤ 2 ^ w ∧
      ExtOKOnT (fun o => (atomicPureOps 0 (BitVec 256)).opSize o ≤ compOpSizeCap)
        w RAMMacros.none (@sEnc (atomicSig 0 (BitVec 256)) _) 35
        (compFullEMF97 0 (BitVec 256) w) ∧
      ExtOKOnT (fun o => pureOkOpB o = true)
        w RAMMacros.none (@sEnc (atomicSig 0 (BitVec 256)) _) 35
        (inlineE ((compMFTbl 0 (BitVec 256) w).orElse
          (atomicSpqrStateSplitTbl 0 (BitVec 256) w))) :=
  ⟨192, 2 ^ 130, 2 ^ 170, 2 ^ 132, 2 ^ 136, 4, 256, 2 ^ 24, 2 ^ 24, 2 ^ 180,
    rfl, rfl, by decide, by decide, by decide,
    by unfold RAMWidthOK; exact Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow (by decide) (by decide)),
    ⟨by decide, by simp [_root_.MainSecurity.Fits, Hmax]⟩,
    ⟨by decide, by decide, by decide⟩,
    by simp [Hmax],
    by decide,
    compFullEMF97_extOKOnT_cap 0 (BitVec 256) 192 35 (by decide) (by decide) RAMMacros.none,
    sessSpqrPureEMF97_extOKOnT 0 (BitVec 256) 192 35 (by decide) (by decide) RAMMacros.none⟩

end SatisfiabilityWitnesses

end Computational.Proofs.WordRAM.Compile.Touched.WireFormats97
