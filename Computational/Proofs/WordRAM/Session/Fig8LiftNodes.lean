/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.Fig8Compile  -- proof-setup: allow-public-import liftSessBaseRed, fig8ToSessOps, sessReSampFn appear in exported signatures
public import Computational.Proofs.WordRAM.Compile.CodeSize  -- proof-setup: allow-public-import compNodes appears in exported signatures
import Computational.Proofs.WordRAM.Session.SpkSessQuery

/-!
# Node-count transfer for lifted re-sampled Fig8 phases (`Session/Fig8LiftNodes`)

**Not trusted.** For any `R₀` over `atomicFig8Ops`, each phase of the lifted re-sampled reduction
`reSampR (sessReSampFn …) (liftSessBaseRed … (fig8ToSessOps K decT R₀))` has at most `32×` the
`CodeSize.compNodes` of the corresponding source phase (`fig8_lifted_compNodes_le`):

* `reSampC` (word-by-word `unifSampR` sampler re-implementation) preserves `compNodes` exactly:
  the sampler code lives in the extension code, not in the AST (`compNodes_reSampC_eq`);
* `inlOpsC` preserves `compNodes` exactly (`compNodes_inlOpsC_eq`);
* `dropSamplePtC` preserves `compNodes` exactly (`compNodes_dropSamplePtC_eq'`);
* `liftC` along `sessTblL` is `≤ 32×` (`SpkSessQuery.compNodes_liftC_le`).

`CodeSize.compNodes` counts every literal as one node, so the bound is independent of `q`, `qep`,
and the word width `w`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open ReductionDsl (Comp CostedReduction Expr GameCodec Iface Ops Sig Ty atomicFig8Ops
  atomicSessionOps atomicSig atomicSpqrKemOps atomicPtDecOps atomicCurveCheckOps)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.Fig8LiftNodes

open Computational.Proofs.ReductionDsl.OpQuery (OpQ OpQTbl TEmbed liftC liftRed)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTbl sessTblL)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes exprNodes)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Session.Fig8Compile (dropSamplePtC fig8ToSessOps inlOpsC inlOpsE
  inlOpsRed isSamplePt liftSessBaseRed noSamp noSamplePt_liftC ptStbl sessBaseIface sessReSampFn
  withAtomicSmp)
open Computational.Proofs.WordRAM.Session.SpkSessQuery (compNodes_liftC_le exprNodes_inlOps
  exprNodes_inrOps)

/-! ## §1. Exact structural transfers -/

theorem compNodes_reSampC_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (f : SampFn I) {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    compNodes (reSampC f c) = compNodes c := by
  induction c <;> simp [reSampC, compNodes, *] <;> rfl

theorem exprNodes_inlOpsE_eq {S : Sig} {O₁ O₂ : Ops S} {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O₁ Γ t) : exprNodes (inlOpsE (O₂ := O₂) e) = exprNodes e := by
  induction e with
  | op o a ih =>
    simp only [inlOpsE, exprNodes]
    exact congrArg (1 + ·) ih
  | _ => simp only [inlOpsE, exprNodes, *]

theorem compNodes_inlOpsC_eq {S : Sig} {O₁ O₂ : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ : List (Ty S)} {t : Ty S} (c : Comp O₁ I Γ t) :
    compNodes (inlOpsC (O₂ := O₂) c) = compNodes c := by
  induction c <;> simp [inlOpsC, compNodes, exprNodes_inlOpsE_eq, *]

/-- `compNodes` is preserved by `Fig8Compile.dropSamplePtC`. -/
theorem compNodes_dropSamplePtC_eq' {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp O (withAtomicSmp J) Γ t) (h : noSamp isSamplePt c = true),
      compNodes (dropSamplePtC c h) = compNodes c
  | _, _, .ret _, _ | _, _, .query _ _, _ => rfl
  | _, _, .sample s _, h => by
      rcases s with _ | _ | (_ | _ | _ | _)
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact nomatch h
  | _, _, .bind c k, h => by
      simp only [noSamp, Bool.and_eq_true] at h
      simp only [dropSamplePtC, compNodes, compNodes_dropSamplePtC_eq' c h.1,
        compNodes_dropSamplePtC_eq' k h.2]
  | _, _, .ite _ c d, h | _, _, .caseOpt _ c d, h | _, _, .caseSum _ c d, h => by
      simp only [noSamp, Bool.and_eq_true] at h
      simp only [dropSamplePtC, compNodes, compNodes_dropSamplePtC_eq' c h.1,
        compNodes_dropSamplePtC_eq' d h.2]
  | _, _, .iter _ _ b, h | _, _, .findM _ _ b, h | _, _, .anyM _ _ b, h | _, _, .mapM _ _ b, h => by
      simp only [dropSamplePtC, compNodes, compNodes_dropSamplePtC_eq' b h]
  | _, _, .consumeFirstM _ _ p _, h => by
      simp only [dropSamplePtC, compNodes, compNodes_dropSamplePtC_eq' p h]
  | _, _, .foldM _ _ _ fn, h => by
      simp only [dropSamplePtC, compNodes, compNodes_dropSamplePtC_eq' fn h]

/-! ## §2. `sessTbl` post-processing expressions have `≤ 4` nodes (local copy of the private
`SpkSessQuery` fact) -/

private theorem opQ_map_inl_nodes' {S : Sig} {O₁ O₂ : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    {o : O₁.Op} :
    ∀ (opt : Option (OpQ O₁ T' o)) (h : opt.isSome = true)
      (hm : (opt.map fun io =>
        OpQ.mk (O := O₁.sum O₂) (o := .inl o) io.q io.raw io.dec
          (io.post.inlOps (O₂ := O₂))).isSome = true),
      exprNodes (((opt.map fun io =>
        OpQ.mk (O := O₁.sum O₂) (o := .inl o) io.q io.raw io.dec
          (io.post.inlOps (O₂ := O₂))).get hm).post) =
        exprNodes ((opt.get h).post)
  | some _, _, _ => exprNodes_inlOps _

private theorem opQ_map_inr_nodes' {S : Sig} {O₁ O₂ : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    {o : O₂.Op} :
    ∀ (opt : Option (OpQ O₂ T' o)) (h : opt.isSome = true)
      (hm : (opt.map fun io =>
        OpQ.mk (O := O₁.sum O₂) (o := .inr o) io.q io.raw io.dec
          (io.post.inrOps (O₁ := O₁))).isSome = true),
      exprNodes (((opt.map fun io =>
        OpQ.mk (O := O₁.sum O₂) (o := .inr o) io.q io.raw io.dec
          (io.post.inrOps (O₁ := O₁))).get hm).post) =
        exprNodes ((opt.get h).post)
  | some _, _, _ => exprNodes_inrOps _

private theorem opQTbl_sum_post_exprNodes' {S : Sig} {O₁ O₂ : Ops S} {ι' : Type}
    {T' : OracleSpec ι'} (t₁ : OpQTbl O₁ T') (t₂ : OpQTbl O₂ T')
    (h₁ : ∀ o (h : (t₁ o).isSome = true), exprNodes (((t₁ o).get h).post) ≤ 4)
    (h₂ : ∀ o (h : (t₂ o).isSome = true), exprNodes (((t₂ o).get h).post) ≤ 4) :
    ∀ (o : (Ops.sum O₁ O₂).Op)
      (h : (Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum t₁ t₂ o).isSome = true),
      exprNodes (((Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum t₁ t₂ o).get h).post) ≤ 4
  | .inl o, h => by
      have ho : (t₁ o).isSome = true := by
        simpa [Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum] using h
      exact (opQ_map_inl_nodes' (t₁ o) ho h).le.trans (h₁ o ho)
  | .inr o, h => by
      have ho : (t₂ o).isSome = true := by
        simpa [Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum] using h
      exact (opQ_map_inr_nodes' (t₂ o) ho h).le.trans (h₂ o ho)

private theorem sessTbl_post_exprNodes' {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {ι' : Type} {T' : OracleSpec ι'} (emb : TEmbed (sessPrimSpec ℓ Pt) T')
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    ∀ (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op)
      (h : (sessTbl ℓ Pt emb C K Dh encPt encT decT lam o).isSome = true),
      exprNodes (((sessTbl ℓ Pt emb C K Dh encPt encT decT lam o).get h).post) ≤ 4 :=
  opQTbl_sum_post_exprNodes' _ _
    (opQTbl_sum_post_exprNodes' _ _
      (opQTbl_sum_post_exprNodes' _ _
        (opQTbl_sum_post_exprNodes' _ _
          (fun _ h => nomatch h)
          (opQTbl_sum_post_exprNodes' _ _
            (fun o _ => by
              cases o
              dsimp only [Computational.Proofs.ReductionDsl.OpQuerySess.ptEncTbl, Option.get,
                exprNodes]
              omega)
            (fun _ _ => by
              dsimp only [Computational.Proofs.ReductionDsl.OpQuerySess.symTbl, Option.get,
                exprNodes]
              omega)))
        (fun _ _ => by
          dsimp only [Computational.Proofs.ReductionDsl.OpQuerySess.grpTbl, Option.get, exprNodes]
          omega))
      (opQTbl_sum_post_exprNodes' _ _
        (fun o _ => by
          cases o
          dsimp only [Computational.Proofs.ReductionDsl.OpQuerySess.ptDecTbl, Option.get,
            exprNodes]
          omega)
        (fun o _ => by
          cases o <;>
            (dsimp only [Computational.Proofs.ReductionDsl.OpQuerySess.curveTbl, Option.get,
              exprNodes]; omega))))
    (fun _ _ => by
      dsimp only [Computational.Proofs.ReductionDsl.OpQuerySess.spqrTbl, Option.get, exprNodes]
      omega)

/-! ## §3. The `32×` transfer -/

/-- **Lifted re-sampled node bound**: each phase of
`reSampR (sessReSampFn …) (liftSessBaseRed … (fig8ToSessOps K decT R₀))` has at most `32×` the
`compNodes` of the corresponding phase of `R₀`, for every word width `w`. -/
theorem fig8_lifted_compNodes_le {ℓ w : ℕ} {Pt : Type} [MainSecurity.BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) G Cd
      rIn aIn aOut out) :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT R₀))
    compNodes R_re.init ≤ 32 * compNodes R₀.init ∧
      compNodes R_re.handle ≤ 32 * compNodes R₀.handle ∧
      compNodes R_re.finish ≤ 32 * compNodes R₀.finish := by
  intro f R_re
  have key : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t)
      (h : noSamp isSamplePt
        (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
          (inlOpsC (O₂ := atomicSpqrKemOps ℓ Pt C K)
            (inlOpsC (O₂ := Ops.sum (atomicPtDecOps ℓ decT) (atomicCurveCheckOps ℓ decT encT))
              c))) = true),
      compNodes (reSampC f (dropSamplePtC
        (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
          (inlOpsC (inlOpsC c))) h)) ≤ 32 * compNodes c := by
    intro Γ t c h
    rw [compNodes_reSampC_eq]
    refine (compNodes_dropSamplePtC_eq'
      (J := Fig8Compile.sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) _ h).le.trans ?_
    refine (compNodes_liftC_le (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
      (sessTbl_post_exprNodes' _ C K Dh encPt encT decT lam) _).trans ?_
    rw [compNodes_inlOpsC_eq, compNodes_inlOpsC_eq]
  exact ⟨key _ _, key _ _, key _ _⟩

end Computational.Proofs.WordRAM.Session.Fig8LiftNodes
