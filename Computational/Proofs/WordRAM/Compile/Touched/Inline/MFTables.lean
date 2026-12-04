/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CompMFTable -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqMFTable -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqAuthMFTable -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.Templates.WordPrimitives -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.Templates.BytesAndConv -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.Templates.LoopAndListLoops -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.Inline.BlobEq -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.Inline.ScalarAndWord -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.Inline.LiteralsAndKeys -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.Inline.StandaloneWire -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.Inline.SpqrPreamble -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.Inline.GhostStateSplit -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.Inline.VarintAndWrap -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.Inline.PreKeyWire -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.Inline.SignalMsgParse -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.Inline.SpqrStateJoin -- proof-setup: allow-public-import

/-!
# Touched-address sidecar for assembled macro-free op tables (`MFTables`)

Untrusted, strictly additive sidecar proving unconditional `InlineTbl.OKT` and `ExtOKOnT`
assemblies for all macro-free operator tables across the repository:
* Generic `inlineE` bridges: `ExtOKOnT.mono_pred`, `inlineE_extOKOnT_of_loopBase`,
  `inlineE_extOKOnT_of_search`;
* `CompMFTable`: `compBlobEqTbl_OKT`, `compMFTbl0_OKT`, `compLitAllTbl_OKT`, `compPreKeyTbl_OKT`,
  `compMFTblX_OKT`, `compMFTbl_OKT`, `compEMF_extOKOnT`, `compEMF_extOKOnT_opB`,
  `compEMF_extOKOnT_of_search`, `compEMF_extOKOnT_opB_of_search`;
* `Form1.Composition.PureifyOps`: `compBaseMFTbl_OKT`, `compFullTbl_OKT` (`compFullMFTbl_OKT`),
  `compFullTbl_empty_OKT`, `compFullEMF_extOKOnT_cap`, `compFullEMF_extOKOnT`,
  `compFullEMF_extOKOnT_cap_of_search`, `compFullEMF_extOKOnT_of_search`;
* `PqMFTable`: `pqMFTbl0_OKT`, `pqLitAllTbl_OKT`, `pqMFTblX_OKT`, `pqMFTbl_OKT`,
  `pqEMF_extOKOnT`, `pqEMF_extOKOnT_opB`, `pqEMF_extOKOnT_of_search`,
  `pqEMF_extOKOnT_opB_of_search`;
* `PqAuthMFTable`: `pqAuthExtraTbl_OKT`, `pqAuthMFTbl_OKT`, `pqAuthEMF_extOKOnT`,
  `pqAuthEMF_extOKOnT_opB`, `pqAuthEMF_extOKOnT_of_search`, `pqAuthEMF_extOKOnT_opB_of_search`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Touched.Inline.MFTables

open _root_.MainSecurity (BitCodec RAMMacros)
open _root_.ReductionDsl (Sig Ty Env Ops Expr AtomicPureOp atomicSig atomicPureOps pqAtomicSig
  pqAtomicOps reductionSizeBudget)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen ExtCode loopX)
open Computational.Proofs.WordRAM.Compile.LoopBaseExt (loopBase)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineBlobEq (inlineE)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compLitK compBlobEqTbl compMFTbl0
  compLitAllTbl compPreKeyTbl compMFTblX compMFTbl compEMF compMFOpB compMFOpB_covers)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqLitK pqMFTbl0 pqLitAllTbl pqMFTblX pqMFTbl
  pqEMF pqMFOpB pqMFOpB_covers)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthExtraTbl pqAuthMFTbl pqAuthEMF
  pqAuthMFOpB pqAuthMFOpB_covers)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (compOpSizeCap compUncoveredOp
  compBaseMFTbl compFullTbl compFullEMF compFullTbl_covers_of_opSize_le_cap)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (GenOKT InlineTbl.OKT InlineTbl.empty_OKT
  InlineTbl.orElse_OKT ExtOKOnT extOKOnT_withInlineE_covers)
open Computational.Proofs.WordRAM.Compile.Touched.Templates.WordPrimitives (atomicFinValTbl_OKT)
open Computational.Proofs.WordRAM.Compile.Touched.Templates.BytesAndConv (atomicBytesTbl_OKT
  atomicBytesAppendTbl_OKT atomicBytesLtTbl_OKT atomicConvTbl_OKT atomicDeconvTbl_OKT)
open Computational.Proofs.WordRAM.Compile.Touched.Templates.LoopAndListLoops (
  loopBase_extOKOnT_of_search)
open Computational.Proofs.WordRAM.Compile.Touched.Inline.BlobEq (blobEqTbl_OKT)
open Computational.Proofs.WordRAM.Compile.Touched.Inline.ScalarAndWord (atomicL1bTbl_OKT
  atomicScalarWordTbl_OKT atomicBvXorTbl_OKT atomicCheckShortCtTbl_OKT)
open Computational.Proofs.WordRAM.Compile.Touched.Inline.LiteralsAndKeys (atomicLitTbl_OKT
  atomicFixedLitTbl_OKT atomicBv512LitTbl_OKT atomicBeConvTbl_OKT atomicWordConvExtraTbl_OKT
  atomicKeySerTbl_OKT atomicKeyDeserTbl_OKT)
open Computational.Proofs.WordRAM.Compile.Touched.Inline.StandaloneWire (atomicSplitWhisperTbl_OKT
  atomicPlainTbl_OKT)
open Computational.Proofs.WordRAM.Compile.Touched.Inline.SpqrPreamble (atomicSpqrPreambleTbl_OKT)
open Computational.Proofs.WordRAM.Compile.Touched.Inline.GhostStateSplit (
  atomicGhostStateFullTbl_OKT)
open Computational.Proofs.WordRAM.Compile.Touched.Inline.VarintAndWrap (atomicVarintTbl_OKT
  atomicWrapWhisperTbl_OKT atomicSpqrAssembleTbl_OKT atomicWrapPreKeyTbl_OKT)
open Computational.Proofs.WordRAM.Compile.Touched.Inline.PreKeyWire (atomicWireInnerTbl_OKT
  atomicParsePreKeyTbl_OKT atomicPartneredInnerTbl_OKT)
open Computational.Proofs.WordRAM.Compile.Touched.Inline.SignalMsgParse (
  atomicSignalMsgParseTbl_OKT)
open Computational.Proofs.WordRAM.Compile.Touched.Inline.SpqrStateJoin (
  atomicSpqrStateJoinTbl_OKT)

/-! ## 1. Generic `ExtOKOnT` and `inlineE` combinators -/

section GenericInlineE

theorem extOKOnT_mono_pred {S : Sig} {O : Ops S} {P Q : O.Op → Prop} {w B : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {E : ExtCode O}
    (h : ExtOKOnT P w M enc B E) (hQP : ∀ o, Q o → P o) :
    ExtOKOnT Q w M enc B E where
  findB_ok := h.findB_ok
  anyB_ok := h.anyB_ok
  mapB_ok := h.mapB_ok
  foldrB_ok := h.foldrB_ok
  op_ok o a ga la ra Xa hQ ha := h.op_ok o a ga la ra Xa (hQP o hQ) ha

/-- Upgrade an `InlineTbl.OKT` proof to `ExtOKOnT t.Covers ... (inlineE t)` given an
`ExtOKOnT (fun _ => False)` witness on `loopBase O`. -/
theorem inlineE_extOKOnT_of_loopBase {S : Sig} {O : Ops S} {w B : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} (t : InlineTbl O)
    (hLoop : ExtOKOnT (fun _ => False) w M enc B (loopBase O))
    (ht : InlineTbl.OKT w enc B t) :
    ExtOKOnT t.Covers w M enc B (inlineE t) :=
  extOKOnT_withInlineE_covers (loopBase O) t hLoop ht

/-- Upgrade an `InlineTbl.OKT` proof to `ExtOKOnT t.Covers ... (inlineE t)` at `28 ≤ B`, given
`findB` and `anyB` touched generators on `loopBase O` (discharging `mapB_ok` and `foldrB_ok` via
`LoopAndListLoops.loopBase_extOKOnT_of_search`). -/
theorem inlineE_extOKOnT_of_search {S : Sig} {O : Ops S} {w B : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} (t : InlineTbl O) (hB : 28 ≤ B)
    (hFindB : ∀ {Γ : List (Ty S)} {t' : Ty S} (K : Nat) (l : Expr O Γ (.list t'))
      (q : Expr O (t' :: Γ) .bool) (gl : Gen) (ll rl : Nat) (Xl : Env Γ → Nat) (gq : Gen)
      (lq rq : Nat) (Xq : Env (t' :: Γ) → Nat),
      GenOKT w M enc B gl ll rl Xl l → GenOKT w M enc B gq lq rq Xq q →
      GenOKT w M enc B ((loopBase O).findB K gl ll gq lq) ((loopBase O).findBLen K ll lq)
        ((loopBase O).findBReq K rl rq)
        (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xq (.cons x ρ))) (Expr.findB K l q))
    (hAnyB : ∀ {Γ : List (Ty S)} {t' : Ty S} (K : Nat) (l : Expr O Γ (.list t'))
      (q : Expr O (t' :: Γ) .bool) (gl : Gen) (ll rl : Nat) (Xl : Env Γ → Nat) (gq : Gen)
      (lq rq : Nat) (Xq : Env (t' :: Γ) → Nat),
      GenOKT w M enc B gl ll rl Xl l → GenOKT w M enc B gq lq rq Xq q →
      GenOKT w M enc B ((loopBase O).anyB K gl ll gq lq) ((loopBase O).anyBLen K ll lq)
        ((loopBase O).anyBReq K rl rq)
        (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xq (.cons x ρ))) (Expr.anyB K l q))
    (ht : InlineTbl.OKT w enc B t) :
    ExtOKOnT t.Covers w M enc B (inlineE t) :=
  inlineE_extOKOnT_of_loopBase t (loopBase_extOKOnT_of_search hB hFindB hAnyB) ht

end GenericInlineE

/-! ## 2. `CompMFTable` (`compMFTbl_OKT`, `compEMF_extOKOnT`, `compEMF_extOKOnT_opB`) -/

section CompMF

variable (ℓ : Nat) (Pt : Type) [BitCodec Pt]

theorem compBlobEqTbl_OKT (w B : Nat) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B (compBlobEqTbl ℓ Pt w) :=
  blobEqTbl_OKT w B _

theorem compMFTbl0_OKT (w B : Nat) (hw : 64 ≤ w) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B (compMFTbl0 ℓ Pt w) :=
  InlineTbl.orElse_OKT
    (InlineTbl.orElse_OKT (compBlobEqTbl_OKT ℓ Pt w B) (atomicL1bTbl_OKT ℓ Pt w B hw))
    (InlineTbl.orElse_OKT (atomicScalarWordTbl_OKT ℓ Pt w B hw)
      (InlineTbl.orElse_OKT (atomicCheckShortCtTbl_OKT ℓ Pt w B hw)
        (atomicBvXorTbl_OKT ℓ Pt w B hw)))

theorem compLitAllTbl_OKT (w B : Nat) (hw : 64 ≤ w) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B (compLitAllTbl ℓ Pt w) :=
  InlineTbl.orElse_OKT (atomicLitTbl_OKT ℓ Pt w compLitK B (by omega))
    (InlineTbl.orElse_OKT (atomicFixedLitTbl_OKT ℓ Pt w B (by omega))
      (atomicBv512LitTbl_OKT ℓ Pt w B hw))

theorem compPreKeyTbl_OKT (w B : Nat) (hw : 64 ≤ w) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B (compPreKeyTbl ℓ Pt w) :=
  InlineTbl.orElse_OKT (atomicWireInnerTbl_OKT ℓ Pt w B hw)
    (InlineTbl.orElse_OKT (atomicParsePreKeyTbl_OKT ℓ Pt w B hw)
      (InlineTbl.orElse_OKT (atomicPartneredInnerTbl_OKT ℓ Pt w B hw)
        (InlineTbl.orElse_OKT (atomicSpqrStateJoinTbl_OKT ℓ Pt w B hw)
          (atomicSignalMsgParseTbl_OKT ℓ Pt w B hw))))

theorem compMFTblX_OKT (w B : Nat) (hw : 64 ≤ w) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B (compMFTblX ℓ Pt w) :=
  InlineTbl.orElse_OKT
    (InlineTbl.orElse_OKT (atomicFinValTbl_OKT ℓ Pt w B (by omega))
      (InlineTbl.orElse_OKT (atomicConvTbl_OKT ℓ Pt w B (by omega))
        (InlineTbl.orElse_OKT (atomicBeConvTbl_OKT ℓ Pt w B hw)
          (InlineTbl.orElse_OKT (atomicKeySerTbl_OKT ℓ Pt w B (by omega))
            (InlineTbl.orElse_OKT (atomicKeyDeserTbl_OKT ℓ Pt w B (by omega))
              (InlineTbl.orElse_OKT (atomicSplitWhisperTbl_OKT ℓ Pt w B (by omega))
                (InlineTbl.orElse_OKT (atomicPlainTbl_OKT ℓ Pt w B (by omega))
                  (InlineTbl.orElse_OKT (atomicWrapWhisperTbl_OKT ℓ Pt w B (by omega))
                    (InlineTbl.orElse_OKT (atomicSpqrAssembleTbl_OKT ℓ Pt w B hw)
                      (InlineTbl.orElse_OKT (atomicSpqrPreambleTbl_OKT ℓ Pt w B hw)
                        (InlineTbl.orElse_OKT (atomicWrapPreKeyTbl_OKT ℓ Pt w B hw)
                          (InlineTbl.orElse_OKT (atomicGhostStateFullTbl_OKT ℓ Pt w B hw)
                            (compPreKeyTbl_OKT ℓ Pt w B hw)))))))))))))
    (InlineTbl.orElse_OKT (atomicBytesTbl_OKT ℓ Pt w B (by omega))
      (InlineTbl.orElse_OKT (atomicBytesLtTbl_OKT ℓ Pt w B (by omega))
        (InlineTbl.orElse_OKT (atomicDeconvTbl_OKT ℓ Pt w B (by omega))
          (InlineTbl.orElse_OKT (atomicVarintTbl_OKT ℓ Pt w B (by omega))
            (InlineTbl.orElse_OKT (atomicWordConvExtraTbl_OKT ℓ Pt w B (by omega))
              (atomicBytesAppendTbl_OKT ℓ Pt w B (by omega)))))))

/-- **Unconditional `InlineTbl.OKT` for `compMFTbl ℓ Pt w`** at every `64 ≤ w`. -/
theorem compMFTbl_OKT (w B : Nat) (hw : 64 ≤ w) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B (compMFTbl ℓ Pt w) :=
  InlineTbl.orElse_OKT
    (InlineTbl.orElse_OKT (compMFTbl0_OKT ℓ Pt w B hw) (compLitAllTbl_OKT ℓ Pt w B hw))
    (compMFTblX_OKT ℓ Pt w B hw)

theorem compEMF_extOKOnT (w B : Nat) (hw : 64 ≤ w) (M : RAMMacros)
    (hLoop : ExtOKOnT (fun _ => False) w M (@sEnc (atomicSig ℓ Pt) _) B
      (loopBase (atomicPureOps ℓ Pt))) :
    ExtOKOnT (compMFTbl ℓ Pt w).Covers w M (@sEnc (atomicSig ℓ Pt) _) B (compEMF ℓ Pt w) :=
  inlineE_extOKOnT_of_loopBase (compMFTbl ℓ Pt w) hLoop (compMFTbl_OKT ℓ Pt w B hw)

theorem compEMF_extOKOnT_opB (w B : Nat) (hw : 64 ≤ w) (M : RAMMacros)
    (hLoop : ExtOKOnT (fun _ => False) w M (@sEnc (atomicSig ℓ Pt) _) B
      (loopBase (atomicPureOps ℓ Pt))) :
    ExtOKOnT (fun o => compMFOpB o = true) w M (@sEnc (atomicSig ℓ Pt) _) B (compEMF ℓ Pt w) :=
  extOKOnT_mono_pred (compEMF_extOKOnT ℓ Pt w B hw M hLoop) (compMFOpB_covers ℓ Pt w hw)

theorem compEMF_extOKOnT_of_search (w B : Nat) (hw : 64 ≤ w) (hB : 28 ≤ B) (M : RAMMacros)
    (hFindB : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (K : Nat)
      (l : Expr (atomicPureOps ℓ Pt) Γ (.list t)) (q : Expr (atomicPureOps ℓ Pt) (t :: Γ) .bool)
      (gl : Gen) (ll rl : Nat) (Xl : Env Γ → Nat) (gq : Gen) (lq rq : Nat)
      (Xq : Env (t :: Γ) → Nat),
      GenOKT w M (@sEnc (atomicSig ℓ Pt) _) B gl ll rl Xl l →
      GenOKT w M (@sEnc (atomicSig ℓ Pt) _) B gq lq rq Xq q →
      GenOKT w M (@sEnc (atomicSig ℓ Pt) _) B ((loopBase (atomicPureOps ℓ Pt)).findB K gl ll gq lq)
        ((loopBase (atomicPureOps ℓ Pt)).findBLen K ll lq)
        ((loopBase (atomicPureOps ℓ Pt)).findBReq K rl rq)
        (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xq (.cons x ρ))) (Expr.findB K l q))
    (hAnyB : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (K : Nat)
      (l : Expr (atomicPureOps ℓ Pt) Γ (.list t)) (q : Expr (atomicPureOps ℓ Pt) (t :: Γ) .bool)
      (gl : Gen) (ll rl : Nat) (Xl : Env Γ → Nat) (gq : Gen) (lq rq : Nat)
      (Xq : Env (t :: Γ) → Nat),
      GenOKT w M (@sEnc (atomicSig ℓ Pt) _) B gl ll rl Xl l →
      GenOKT w M (@sEnc (atomicSig ℓ Pt) _) B gq lq rq Xq q →
      GenOKT w M (@sEnc (atomicSig ℓ Pt) _) B ((loopBase (atomicPureOps ℓ Pt)).anyB K gl ll gq lq)
        ((loopBase (atomicPureOps ℓ Pt)).anyBLen K ll lq)
        ((loopBase (atomicPureOps ℓ Pt)).anyBReq K rl rq)
        (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xq (.cons x ρ))) (Expr.anyB K l q)) :
    ExtOKOnT (compMFTbl ℓ Pt w).Covers w M (@sEnc (atomicSig ℓ Pt) _) B (compEMF ℓ Pt w) :=
  compEMF_extOKOnT ℓ Pt w B hw M (loopBase_extOKOnT_of_search hB hFindB hAnyB)

theorem compEMF_extOKOnT_opB_of_search (w B : Nat) (hw : 64 ≤ w) (hB : 28 ≤ B) (M : RAMMacros)
    (hFindB : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (K : Nat)
      (l : Expr (atomicPureOps ℓ Pt) Γ (.list t)) (q : Expr (atomicPureOps ℓ Pt) (t :: Γ) .bool)
      (gl : Gen) (ll rl : Nat) (Xl : Env Γ → Nat) (gq : Gen) (lq rq : Nat)
      (Xq : Env (t :: Γ) → Nat),
      GenOKT w M (@sEnc (atomicSig ℓ Pt) _) B gl ll rl Xl l →
      GenOKT w M (@sEnc (atomicSig ℓ Pt) _) B gq lq rq Xq q →
      GenOKT w M (@sEnc (atomicSig ℓ Pt) _) B ((loopBase (atomicPureOps ℓ Pt)).findB K gl ll gq lq)
        ((loopBase (atomicPureOps ℓ Pt)).findBLen K ll lq)
        ((loopBase (atomicPureOps ℓ Pt)).findBReq K rl rq)
        (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xq (.cons x ρ))) (Expr.findB K l q))
    (hAnyB : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (K : Nat)
      (l : Expr (atomicPureOps ℓ Pt) Γ (.list t)) (q : Expr (atomicPureOps ℓ Pt) (t :: Γ) .bool)
      (gl : Gen) (ll rl : Nat) (Xl : Env Γ → Nat) (gq : Gen) (lq rq : Nat)
      (Xq : Env (t :: Γ) → Nat),
      GenOKT w M (@sEnc (atomicSig ℓ Pt) _) B gl ll rl Xl l →
      GenOKT w M (@sEnc (atomicSig ℓ Pt) _) B gq lq rq Xq q →
      GenOKT w M (@sEnc (atomicSig ℓ Pt) _) B ((loopBase (atomicPureOps ℓ Pt)).anyB K gl ll gq lq)
        ((loopBase (atomicPureOps ℓ Pt)).anyBLen K ll lq)
        ((loopBase (atomicPureOps ℓ Pt)).anyBReq K rl rq)
        (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xq (.cons x ρ))) (Expr.anyB K l q)) :
    ExtOKOnT (fun o => compMFOpB o = true) w M (@sEnc (atomicSig ℓ Pt) _) B (compEMF ℓ Pt w) :=
  compEMF_extOKOnT_opB ℓ Pt w B hw M (loopBase_extOKOnT_of_search hB hFindB hAnyB)

/-! ## 3. `Form1.Composition.PureifyOps` (`compBaseMFTbl_OKT`, `compFullTbl_OKT`, `compFullEMF_extOKOnT`) -/

/-- **Unconditional `InlineTbl.OKT` for `compBaseMFTbl`** (`compMFTbl` + `2 ^ 25` literals). -/
theorem compBaseMFTbl_OKT (w B : Nat) (hw : 64 ≤ w) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B (compBaseMFTbl ℓ Pt w) :=
  InlineTbl.orElse_OKT (compMFTbl_OKT ℓ Pt w B hw)
    (atomicLitTbl_OKT ℓ Pt w compOpSizeCap B (by omega))

/-- **`InlineTbl.OKT` for `compFullTbl`** given `InlineTbl.OKT` for `extraTbl`. -/
theorem compFullTbl_OKT (w B : Nat) (hw : 64 ≤ w)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt))
    (hextra : InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B extraTbl) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B (compFullTbl ℓ Pt w extraTbl) :=
  InlineTbl.orElse_OKT (compBaseMFTbl_OKT ℓ Pt w B hw) hextra

/-- Alias matching `compFullMFTbl_OKT` naming. -/
theorem compFullMFTbl_OKT (w B : Nat) (hw : 64 ≤ w)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt))
    (hextra : InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B extraTbl) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B (compFullTbl ℓ Pt w extraTbl) :=
  compFullTbl_OKT ℓ Pt w B hw extraTbl hextra

/-- `compFullTbl_OKT` specialized to the empty extra table (`fun _ => none`). -/
theorem compFullTbl_empty_OKT (w B : Nat) (hw : 64 ≤ w) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B
      (compFullTbl ℓ Pt w (fun _ => none : InlineTbl (atomicPureOps ℓ Pt))) :=
  compFullTbl_OKT ℓ Pt w B hw _ (InlineTbl.empty_OKT (atomicPureOps ℓ Pt) w _ B)

theorem compFullEMF_extOKOnT_cap (w B : Nat) (hw : 64 ≤ w) (M : RAMMacros)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt))
    (hLoop : ExtOKOnT (fun _ => False) w M (@sEnc (atomicSig ℓ Pt) _) B
      (loopBase (atomicPureOps ℓ Pt)))
    (hextra : InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B extraTbl)
    (hCov : ∀ o, compUncoveredOp o = true → extraTbl.Covers o) :
    ExtOKOnT (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap)
      w M (@sEnc (atomicSig ℓ Pt) _) B (compFullEMF ℓ Pt w extraTbl) :=
  extOKOnT_mono_pred (inlineE_extOKOnT_of_loopBase (compFullTbl ℓ Pt w extraTbl) hLoop
    (compFullTbl_OKT ℓ Pt w B hw extraTbl hextra))
    (compFullTbl_covers_of_opSize_le_cap ℓ Pt w hw extraTbl hCov)

theorem compFullEMF_extOKOnT (w B : Nat) (hw : 64 ≤ w) (M : RAMMacros)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt))
    (hLoop : ExtOKOnT (fun _ => False) w M (@sEnc (atomicSig ℓ Pt) _) B
      (loopBase (atomicPureOps ℓ Pt)))
    (hextra : InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B extraTbl)
    (hCov : ∀ o, compUncoveredOp o = true → extraTbl.Covers o) :
    ExtOKOnT (fun o => (atomicPureOps ℓ Pt).opSize o ≤ reductionSizeBudget)
      w M (@sEnc (atomicSig ℓ Pt) _) B (compFullEMF ℓ Pt w extraTbl) :=
  extOKOnT_mono_pred (compFullEMF_extOKOnT_cap ℓ Pt w B hw M extraTbl hLoop hextra hCov)
    fun _ hsz => le_trans hsz (by unfold compOpSizeCap; omega)

theorem compFullEMF_extOKOnT_cap_of_search (w B : Nat) (hw : 64 ≤ w) (hB : 28 ≤ B) (M : RAMMacros)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt))
    (hFindB : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (K : Nat)
      (l : Expr (atomicPureOps ℓ Pt) Γ (.list t)) (q : Expr (atomicPureOps ℓ Pt) (t :: Γ) .bool)
      (gl : Gen) (ll rl : Nat) (Xl : Env Γ → Nat) (gq : Gen) (lq rq : Nat)
      (Xq : Env (t :: Γ) → Nat),
      GenOKT w M (@sEnc (atomicSig ℓ Pt) _) B gl ll rl Xl l →
      GenOKT w M (@sEnc (atomicSig ℓ Pt) _) B gq lq rq Xq q →
      GenOKT w M (@sEnc (atomicSig ℓ Pt) _) B ((loopBase (atomicPureOps ℓ Pt)).findB K gl ll gq lq)
        ((loopBase (atomicPureOps ℓ Pt)).findBLen K ll lq)
        ((loopBase (atomicPureOps ℓ Pt)).findBReq K rl rq)
        (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xq (.cons x ρ))) (Expr.findB K l q))
    (hAnyB : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (K : Nat)
      (l : Expr (atomicPureOps ℓ Pt) Γ (.list t)) (q : Expr (atomicPureOps ℓ Pt) (t :: Γ) .bool)
      (gl : Gen) (ll rl : Nat) (Xl : Env Γ → Nat) (gq : Gen) (lq rq : Nat)
      (Xq : Env (t :: Γ) → Nat),
      GenOKT w M (@sEnc (atomicSig ℓ Pt) _) B gl ll rl Xl l →
      GenOKT w M (@sEnc (atomicSig ℓ Pt) _) B gq lq rq Xq q →
      GenOKT w M (@sEnc (atomicSig ℓ Pt) _) B ((loopBase (atomicPureOps ℓ Pt)).anyB K gl ll gq lq)
        ((loopBase (atomicPureOps ℓ Pt)).anyBLen K ll lq)
        ((loopBase (atomicPureOps ℓ Pt)).anyBReq K rl rq)
        (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xq (.cons x ρ))) (Expr.anyB K l q))
    (hextra : InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B extraTbl)
    (hCov : ∀ o, compUncoveredOp o = true → extraTbl.Covers o) :
    ExtOKOnT (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap)
      w M (@sEnc (atomicSig ℓ Pt) _) B (compFullEMF ℓ Pt w extraTbl) :=
  compFullEMF_extOKOnT_cap ℓ Pt w B hw M extraTbl (loopBase_extOKOnT_of_search hB hFindB hAnyB)
    hextra hCov

theorem compFullEMF_extOKOnT_of_search (w B : Nat) (hw : 64 ≤ w) (hB : 28 ≤ B) (M : RAMMacros)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt))
    (hFindB : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (K : Nat)
      (l : Expr (atomicPureOps ℓ Pt) Γ (.list t)) (q : Expr (atomicPureOps ℓ Pt) (t :: Γ) .bool)
      (gl : Gen) (ll rl : Nat) (Xl : Env Γ → Nat) (gq : Gen) (lq rq : Nat)
      (Xq : Env (t :: Γ) → Nat),
      GenOKT w M (@sEnc (atomicSig ℓ Pt) _) B gl ll rl Xl l →
      GenOKT w M (@sEnc (atomicSig ℓ Pt) _) B gq lq rq Xq q →
      GenOKT w M (@sEnc (atomicSig ℓ Pt) _) B ((loopBase (atomicPureOps ℓ Pt)).findB K gl ll gq lq)
        ((loopBase (atomicPureOps ℓ Pt)).findBLen K ll lq)
        ((loopBase (atomicPureOps ℓ Pt)).findBReq K rl rq)
        (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xq (.cons x ρ))) (Expr.findB K l q))
    (hAnyB : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (K : Nat)
      (l : Expr (atomicPureOps ℓ Pt) Γ (.list t)) (q : Expr (atomicPureOps ℓ Pt) (t :: Γ) .bool)
      (gl : Gen) (ll rl : Nat) (Xl : Env Γ → Nat) (gq : Gen) (lq rq : Nat)
      (Xq : Env (t :: Γ) → Nat),
      GenOKT w M (@sEnc (atomicSig ℓ Pt) _) B gl ll rl Xl l →
      GenOKT w M (@sEnc (atomicSig ℓ Pt) _) B gq lq rq Xq q →
      GenOKT w M (@sEnc (atomicSig ℓ Pt) _) B ((loopBase (atomicPureOps ℓ Pt)).anyB K gl ll gq lq)
        ((loopBase (atomicPureOps ℓ Pt)).anyBLen K ll lq)
        ((loopBase (atomicPureOps ℓ Pt)).anyBReq K rl rq)
        (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xq (.cons x ρ))) (Expr.anyB K l q))
    (hextra : InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B extraTbl)
    (hCov : ∀ o, compUncoveredOp o = true → extraTbl.Covers o) :
    ExtOKOnT (fun o => (atomicPureOps ℓ Pt).opSize o ≤ reductionSizeBudget)
      w M (@sEnc (atomicSig ℓ Pt) _) B (compFullEMF ℓ Pt w extraTbl) :=
  compFullEMF_extOKOnT ℓ Pt w B hw M extraTbl (loopBase_extOKOnT_of_search hB hFindB hAnyB)
    hextra hCov

end CompMF

/-! ## 4. `PqMFTable` and `PqAuthMFTable` (`pqMFTbl_OKT`, `pqEMF_extOKOnT`, `pqAuthMFTbl_OKT`, `pqAuthEMF_extOKOnT`) -/

section PqAndPqAuthMF

theorem pqMFTbl0_OKT (w B : Nat) (hw : 64 ≤ w) :
    InlineTbl.OKT w (@sEnc pqAtomicSig _) B (pqMFTbl0 w) :=
  compMFTbl0_OKT 0 Empty w B hw

theorem pqLitAllTbl_OKT (w B : Nat) (hw : 64 ≤ w) :
    InlineTbl.OKT w (@sEnc pqAtomicSig _) B (pqLitAllTbl w) :=
  InlineTbl.orElse_OKT (atomicLitTbl_OKT 0 Empty w pqLitK B (by omega))
    (InlineTbl.orElse_OKT (atomicFixedLitTbl_OKT 0 Empty w B (by omega))
      (atomicBv512LitTbl_OKT 0 Empty w B hw))

theorem pqMFTblX_OKT (w B : Nat) (hw : 64 ≤ w) :
    InlineTbl.OKT w (@sEnc pqAtomicSig _) B (pqMFTblX w) :=
  InlineTbl.orElse_OKT
    (InlineTbl.orElse_OKT (atomicFinValTbl_OKT 0 Empty w B (by omega))
      (InlineTbl.orElse_OKT (atomicConvTbl_OKT 0 Empty w B (by omega))
        (InlineTbl.orElse_OKT (atomicBeConvTbl_OKT 0 Empty w B hw)
          (InlineTbl.orElse_OKT (atomicKeySerTbl_OKT 0 Empty w B (by omega))
            (InlineTbl.orElse_OKT (atomicKeyDeserTbl_OKT 0 Empty w B (by omega))
              (InlineTbl.orElse_OKT (atomicSplitWhisperTbl_OKT 0 Empty w B (by omega))
                (InlineTbl.orElse_OKT (atomicPlainTbl_OKT 0 Empty w B (by omega))
                  (atomicWrapWhisperTbl_OKT 0 Empty w B (by omega)))))))))
    (InlineTbl.orElse_OKT (atomicBytesTbl_OKT 0 Empty w B (by omega))
      (InlineTbl.orElse_OKT (atomicBytesLtTbl_OKT 0 Empty w B (by omega))
        (InlineTbl.orElse_OKT (atomicDeconvTbl_OKT 0 Empty w B (by omega))
          (InlineTbl.orElse_OKT (atomicVarintTbl_OKT 0 Empty w B (by omega))
            (InlineTbl.orElse_OKT (atomicWordConvExtraTbl_OKT 0 Empty w B (by omega))
              (atomicBytesAppendTbl_OKT 0 Empty w B (by omega)))))))

/-- **Unconditional `InlineTbl.OKT` for `pqMFTbl w`** at every `64 ≤ w`. -/
theorem pqMFTbl_OKT (w B : Nat) (hw : 64 ≤ w) :
    InlineTbl.OKT w (@sEnc pqAtomicSig _) B (pqMFTbl w) :=
  InlineTbl.orElse_OKT
    (InlineTbl.orElse_OKT (pqMFTbl0_OKT w B hw) (pqLitAllTbl_OKT w B hw))
    (pqMFTblX_OKT w B hw)

theorem pqEMF_extOKOnT (w B : Nat) (hw : 64 ≤ w) (M : RAMMacros)
    (hLoop : ExtOKOnT (fun _ => False) w M (@sEnc pqAtomicSig _) B (loopBase pqAtomicOps)) :
    ExtOKOnT (pqMFTbl w).Covers w M (@sEnc pqAtomicSig _) B (pqEMF w) :=
  inlineE_extOKOnT_of_loopBase (pqMFTbl w) hLoop (pqMFTbl_OKT w B hw)

theorem pqEMF_extOKOnT_opB (w B : Nat) (hw : 64 ≤ w) (M : RAMMacros)
    (hLoop : ExtOKOnT (fun _ => False) w M (@sEnc pqAtomicSig _) B (loopBase pqAtomicOps)) :
    ExtOKOnT (fun o => pqMFOpB o = true) w M (@sEnc pqAtomicSig _) B (pqEMF w) :=
  extOKOnT_mono_pred (pqEMF_extOKOnT w B hw M hLoop) (pqMFOpB_covers w hw)

theorem pqEMF_extOKOnT_of_search (w B : Nat) (hw : 64 ≤ w) (hB : 28 ≤ B) (M : RAMMacros)
    (hFindB : ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (K : Nat)
      (l : Expr pqAtomicOps Γ (.list t)) (q : Expr pqAtomicOps (t :: Γ) .bool)
      (gl : Gen) (ll rl : Nat) (Xl : Env Γ → Nat) (gq : Gen) (lq rq : Nat)
      (Xq : Env (t :: Γ) → Nat),
      GenOKT w M (@sEnc pqAtomicSig _) B gl ll rl Xl l →
      GenOKT w M (@sEnc pqAtomicSig _) B gq lq rq Xq q →
      GenOKT w M (@sEnc pqAtomicSig _) B ((loopBase pqAtomicOps).findB K gl ll gq lq)
        ((loopBase pqAtomicOps).findBLen K ll lq) ((loopBase pqAtomicOps).findBReq K rl rq)
        (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xq (.cons x ρ))) (Expr.findB K l q))
    (hAnyB : ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (K : Nat)
      (l : Expr pqAtomicOps Γ (.list t)) (q : Expr pqAtomicOps (t :: Γ) .bool)
      (gl : Gen) (ll rl : Nat) (Xl : Env Γ → Nat) (gq : Gen) (lq rq : Nat)
      (Xq : Env (t :: Γ) → Nat),
      GenOKT w M (@sEnc pqAtomicSig _) B gl ll rl Xl l →
      GenOKT w M (@sEnc pqAtomicSig _) B gq lq rq Xq q →
      GenOKT w M (@sEnc pqAtomicSig _) B ((loopBase pqAtomicOps).anyB K gl ll gq lq)
        ((loopBase pqAtomicOps).anyBLen K ll lq) ((loopBase pqAtomicOps).anyBReq K rl rq)
        (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xq (.cons x ρ))) (Expr.anyB K l q)) :
    ExtOKOnT (pqMFTbl w).Covers w M (@sEnc pqAtomicSig _) B (pqEMF w) :=
  pqEMF_extOKOnT w B hw M (loopBase_extOKOnT_of_search hB hFindB hAnyB)

theorem pqEMF_extOKOnT_opB_of_search (w B : Nat) (hw : 64 ≤ w) (hB : 28 ≤ B) (M : RAMMacros)
    (hFindB : ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (K : Nat)
      (l : Expr pqAtomicOps Γ (.list t)) (q : Expr pqAtomicOps (t :: Γ) .bool)
      (gl : Gen) (ll rl : Nat) (Xl : Env Γ → Nat) (gq : Gen) (lq rq : Nat)
      (Xq : Env (t :: Γ) → Nat),
      GenOKT w M (@sEnc pqAtomicSig _) B gl ll rl Xl l →
      GenOKT w M (@sEnc pqAtomicSig _) B gq lq rq Xq q →
      GenOKT w M (@sEnc pqAtomicSig _) B ((loopBase pqAtomicOps).findB K gl ll gq lq)
        ((loopBase pqAtomicOps).findBLen K ll lq) ((loopBase pqAtomicOps).findBReq K rl rq)
        (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xq (.cons x ρ))) (Expr.findB K l q))
    (hAnyB : ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (K : Nat)
      (l : Expr pqAtomicOps Γ (.list t)) (q : Expr pqAtomicOps (t :: Γ) .bool)
      (gl : Gen) (ll rl : Nat) (Xl : Env Γ → Nat) (gq : Gen) (lq rq : Nat)
      (Xq : Env (t :: Γ) → Nat),
      GenOKT w M (@sEnc pqAtomicSig _) B gl ll rl Xl l →
      GenOKT w M (@sEnc pqAtomicSig _) B gq lq rq Xq q →
      GenOKT w M (@sEnc pqAtomicSig _) B ((loopBase pqAtomicOps).anyB K gl ll gq lq)
        ((loopBase pqAtomicOps).anyBLen K ll lq) ((loopBase pqAtomicOps).anyBReq K rl rq)
        (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xq (.cons x ρ))) (Expr.anyB K l q)) :
    ExtOKOnT (fun o => pqMFOpB o = true) w M (@sEnc pqAtomicSig _) B (pqEMF w) :=
  pqEMF_extOKOnT_opB w B hw M (loopBase_extOKOnT_of_search hB hFindB hAnyB)

/-- **Unconditional `InlineTbl.OKT` for `pqAuthExtraTbl w`** at every `64 ≤ w`. -/
theorem pqAuthExtraTbl_OKT (w B : Nat) (hw : 64 ≤ w) :
    InlineTbl.OKT w (@sEnc pqAtomicSig _) B (pqAuthExtraTbl w) :=
  InlineTbl.orElse_OKT (atomicSpqrAssembleTbl_OKT 0 Empty w B hw)
    (InlineTbl.orElse_OKT (atomicSpqrPreambleTbl_OKT 0 Empty w B hw)
      (InlineTbl.orElse_OKT (atomicWrapPreKeyTbl_OKT 0 Empty w B hw)
        (InlineTbl.orElse_OKT (atomicWireInnerTbl_OKT 0 Empty w B hw)
          (atomicParsePreKeyTbl_OKT 0 Empty w B hw))))

/-- **Unconditional `InlineTbl.OKT` for `pqAuthMFTbl w`** at every `64 ≤ w`. -/
theorem pqAuthMFTbl_OKT (w B : Nat) (hw : 64 ≤ w) :
    InlineTbl.OKT w (@sEnc pqAtomicSig _) B (pqAuthMFTbl w) :=
  InlineTbl.orElse_OKT (pqMFTbl_OKT w B hw) (pqAuthExtraTbl_OKT w B hw)

theorem pqAuthEMF_extOKOnT (w B : Nat) (hw : 64 ≤ w) (M : RAMMacros)
    (hLoop : ExtOKOnT (fun _ => False) w M (@sEnc pqAtomicSig _) B (loopBase pqAtomicOps)) :
    ExtOKOnT (pqAuthMFTbl w).Covers w M (@sEnc pqAtomicSig _) B (pqAuthEMF w) :=
  inlineE_extOKOnT_of_loopBase (pqAuthMFTbl w) hLoop (pqAuthMFTbl_OKT w B hw)

theorem pqAuthEMF_extOKOnT_opB (w B : Nat) (hw : 64 ≤ w) (M : RAMMacros)
    (hLoop : ExtOKOnT (fun _ => False) w M (@sEnc pqAtomicSig _) B (loopBase pqAtomicOps)) :
    ExtOKOnT (fun o => pqAuthMFOpB o = true) w M (@sEnc pqAtomicSig _) B (pqAuthEMF w) :=
  extOKOnT_mono_pred (pqAuthEMF_extOKOnT w B hw M hLoop) (pqAuthMFOpB_covers w hw)

theorem pqAuthEMF_extOKOnT_of_search (w B : Nat) (hw : 64 ≤ w) (hB : 28 ≤ B) (M : RAMMacros)
    (hFindB : ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (K : Nat)
      (l : Expr pqAtomicOps Γ (.list t)) (q : Expr pqAtomicOps (t :: Γ) .bool)
      (gl : Gen) (ll rl : Nat) (Xl : Env Γ → Nat) (gq : Gen) (lq rq : Nat)
      (Xq : Env (t :: Γ) → Nat),
      GenOKT w M (@sEnc pqAtomicSig _) B gl ll rl Xl l →
      GenOKT w M (@sEnc pqAtomicSig _) B gq lq rq Xq q →
      GenOKT w M (@sEnc pqAtomicSig _) B ((loopBase pqAtomicOps).findB K gl ll gq lq)
        ((loopBase pqAtomicOps).findBLen K ll lq) ((loopBase pqAtomicOps).findBReq K rl rq)
        (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xq (.cons x ρ))) (Expr.findB K l q))
    (hAnyB : ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (K : Nat)
      (l : Expr pqAtomicOps Γ (.list t)) (q : Expr pqAtomicOps (t :: Γ) .bool)
      (gl : Gen) (ll rl : Nat) (Xl : Env Γ → Nat) (gq : Gen) (lq rq : Nat)
      (Xq : Env (t :: Γ) → Nat),
      GenOKT w M (@sEnc pqAtomicSig _) B gl ll rl Xl l →
      GenOKT w M (@sEnc pqAtomicSig _) B gq lq rq Xq q →
      GenOKT w M (@sEnc pqAtomicSig _) B ((loopBase pqAtomicOps).anyB K gl ll gq lq)
        ((loopBase pqAtomicOps).anyBLen K ll lq) ((loopBase pqAtomicOps).anyBReq K rl rq)
        (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xq (.cons x ρ))) (Expr.anyB K l q)) :
    ExtOKOnT (pqAuthMFTbl w).Covers w M (@sEnc pqAtomicSig _) B (pqAuthEMF w) :=
  pqAuthEMF_extOKOnT w B hw M (loopBase_extOKOnT_of_search hB hFindB hAnyB)

theorem pqAuthEMF_extOKOnT_opB_of_search (w B : Nat) (hw : 64 ≤ w) (hB : 28 ≤ B) (M : RAMMacros)
    (hFindB : ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (K : Nat)
      (l : Expr pqAtomicOps Γ (.list t)) (q : Expr pqAtomicOps (t :: Γ) .bool)
      (gl : Gen) (ll rl : Nat) (Xl : Env Γ → Nat) (gq : Gen) (lq rq : Nat)
      (Xq : Env (t :: Γ) → Nat),
      GenOKT w M (@sEnc pqAtomicSig _) B gl ll rl Xl l →
      GenOKT w M (@sEnc pqAtomicSig _) B gq lq rq Xq q →
      GenOKT w M (@sEnc pqAtomicSig _) B ((loopBase pqAtomicOps).findB K gl ll gq lq)
        ((loopBase pqAtomicOps).findBLen K ll lq) ((loopBase pqAtomicOps).findBReq K rl rq)
        (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xq (.cons x ρ))) (Expr.findB K l q))
    (hAnyB : ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (K : Nat)
      (l : Expr pqAtomicOps Γ (.list t)) (q : Expr pqAtomicOps (t :: Γ) .bool)
      (gl : Gen) (ll rl : Nat) (Xl : Env Γ → Nat) (gq : Gen) (lq rq : Nat)
      (Xq : Env (t :: Γ) → Nat),
      GenOKT w M (@sEnc pqAtomicSig _) B gl ll rl Xl l →
      GenOKT w M (@sEnc pqAtomicSig _) B gq lq rq Xq q →
      GenOKT w M (@sEnc pqAtomicSig _) B ((loopBase pqAtomicOps).anyB K gl ll gq lq)
        ((loopBase pqAtomicOps).anyBLen K ll lq) ((loopBase pqAtomicOps).anyBReq K rl rq)
        (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xq (.cons x ρ))) (Expr.anyB K l q)) :
    ExtOKOnT (fun o => pqAuthMFOpB o = true) w M (@sEnc pqAtomicSig _) B (pqAuthEMF w) :=
  pqAuthEMF_extOKOnT_opB w B hw M (loopBase_extOKOnT_of_search hB hFindB hAnyB)

end PqAndPqAuthMF

end Computational.Proofs.WordRAM.Compile.Touched.Inline.MFTables
