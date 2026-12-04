/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.NatRangeKeyInd  -- proof-setup: allow-public-import
-- proof-setup: allow-public-import (`natr_go3l` expands to `natr_unfold_local` at the use site)
public import Computational.Proofs.WordRAM.Compile.NatRangeUnfoldLocal
public import Computational.Proofs.WordRAM.Compile.NatRangeUnifTac  -- proof-setup: allow-public-import

/-!
# Shared blocks for `NatRange` walks of the kind-split KeyInd handlers

Untrusted. Shape-projection `rfl` lemmas for `Shp.unif`, the bounded walker obligation `AOK`
(walker obligation plus an output-shape bound), its weakening and `caseSum` rules, the 14-way
`dispatchKeyIndQ` rule (each arm sees the matching projection of the query shape), and the
`natr_go3` unfolding macro used by the per-arm proofs.
-/

public section

set_option autoImplicit false

open Computational.Proofs.SignalPqxdh.AtomicLift (aiSigDdh compRename embedVar mapKeyIndPrimTag tlSigDdhKeyInd)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv IfHooks OpHooks Shp aComp aExpr)
open Computational.Proofs.WordRAM.Compile.NatRangeHooks (genIfHooks_ansShp genIfHooks_smpShp)
open Computational.Proofs.WordRAM.Compile.NatRangeKeyInd (mapSampCast_sigDdh)
open Computational.Proofs.WordRAM.Compile.NatRangePq (isLenOp lenShp pqOpHooks_opIo pqOpHooks_opShp)
open Computational.Proofs.WordRAM.Compile.NatRangeRename (aComp_compRename aComp_rename aExpr_exprRename)
open ReductionDsl (Comp Expr Ty pqAtomicOps pqAtomicSig pqKeyIndCodec)
open SignalPqxdh (Setup)

namespace Computational.Proofs.WordRAM.Compile.NatRangeDispatch

open _root_.SignalPqxdh (Setup QueryBudget)
open _root_.SignalPqxdh.Costed (pqAtomicOps pqKeyIndCodec pqSigAndDdhIface PB)
open _root_.ReductionDsl (Ty Comp Expr Var pqAtomicSig)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (dispatchKeyIndQ wkRen1)

theorem tlSig_mapQuery_inl {Γ : List (_root_.ReductionDsl.Ty _root_.ReductionDsl.pqAtomicSig)} (t : SignalPqxdh.LegacyCosted.PTag) (e) :
    tlSigDdhKeyInd.mapQuery (Γ := Γ) (Sum.inl t) e =
      mapKeyIndPrimTag (fun t' e' => _root_.ReductionDsl.Comp.query (I := aiSigDdh.toIface) (Sum.inl t') e') t e := rfl

theorem tlSig_mapQuery_inr_inl {Γ : List (_root_.ReductionDsl.Ty _root_.ReductionDsl.pqAtomicSig)} (m : ℕ+) (e) :
    tlSigDdhKeyInd.mapQuery (Γ := Γ)
      (@Sum.inr SignalPqxdh.LegacyCosted.PTag SignalPqxdh.LegacyCosted.sigAndDdhOracle.Tag (@Sum.inl ℕ+ Unit m)) e =
      _root_.ReductionDsl.Comp.query (I := aiSigDdh.toIface) (Sum.inr (Sum.inl m)) e := rfl

theorem tlSig_mapQuery_inr_inr {Γ : List (_root_.ReductionDsl.Ty _root_.ReductionDsl.pqAtomicSig)} (u) (e) :
    tlSigDdhKeyInd.mapQuery (Γ := Γ)
      (@Sum.inr SignalPqxdh.LegacyCosted.PTag SignalPqxdh.LegacyCosted.sigAndDdhOracle.Tag (@Sum.inr ℕ+ Unit u)) e =
      _root_.ReductionDsl.Comp.query (I := aiSigDdh.toIface) (Sum.inr (Sum.inr ())) e := rfl

section
variable {S : _root_.ReductionDsl.Sig} (cap : S.Base → Nat → Nat) (B n : Nat) (t u : _root_.ReductionDsl.Ty S)
theorem unif_prod_fst : (show Shp t × Shp u from Computational.Proofs.WordRAM.Compile.NatRangeUnif.Shp.unif cap B n (.prod t u)).1 = Computational.Proofs.WordRAM.Compile.NatRangeUnif.Shp.unif cap B n t := rfl
theorem unif_prod_snd : (show Shp t × Shp u from Computational.Proofs.WordRAM.Compile.NatRangeUnif.Shp.unif cap B n (.prod t u)).2 = Computational.Proofs.WordRAM.Compile.NatRangeUnif.Shp.unif cap B n u := rfl
theorem unif_sum_fst : (show Shp t × Shp u from Computational.Proofs.WordRAM.Compile.NatRangeUnif.Shp.unif cap B n (.sum t u)).1 = Computational.Proofs.WordRAM.Compile.NatRangeUnif.Shp.unif cap B n t := rfl
theorem unif_sum_snd : (show Shp t × Shp u from Computational.Proofs.WordRAM.Compile.NatRangeUnif.Shp.unif cap B n (.sum t u)).2 = Computational.Proofs.WordRAM.Compile.NatRangeUnif.Shp.unif cap B n u := rfl
theorem unif_list_fst : (show Nat × Shp t from Computational.Proofs.WordRAM.Compile.NatRangeUnif.Shp.unif cap B n (.list t)).1 = n := rfl
theorem unif_list_snd : (show Nat × Shp t from Computational.Proofs.WordRAM.Compile.NatRangeUnif.Shp.unif cap B n (.list t)).2 = Computational.Proofs.WordRAM.Compile.NatRangeUnif.Shp.unif cap B n t := rfl
theorem unif_opt : Computational.Proofs.WordRAM.Compile.NatRangeUnif.Shp.unif cap B n (.opt t) = Computational.Proofs.WordRAM.Compile.NatRangeUnif.Shp.unif cap B n t := rfl
theorem unif_base (b : S.Base) : Computational.Proofs.WordRAM.Compile.NatRangeUnif.Shp.unif cap B n (.base b) = (B, cap b B) := rfl
theorem unif_nat : Computational.Proofs.WordRAM.Compile.NatRangeUnif.Shp.unif cap B n .nat = n := rfl
end

section
variable {ι : Type} {T : OracleSpec ι} {I : _root_.ReductionDsl.Iface pqAtomicSig T}
  (w : Nat) (H : OpHooks pqAtomicOps) (G : IfHooks I)

/-- Walker obligation together with an output-shape bound. -/
@[expose] def AOK {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (ε : AEnv Γ) (c : Comp pqAtomicOps I Γ t)
    (U : Shp t) : Prop :=
  (aComp w H G ε c).2 ∧ Computational.Proofs.WordRAM.Compile.NatRange.Shp.Le t (aComp w H G ε c).1 U

theorem aok_wk1 {Γ : List (Ty pqAtomicSig)} {A B t : Ty pqAtomicSig} {p : Shp A} {x : Shp B}
    {ε : AEnv Γ} {c : Comp pqAtomicOps I (A :: Γ) t} {U : Shp t} (h : AOK w H G (.cons p ε) c U) :
    AOK w H G (.cons p (.cons x ε)) (compRename wkRen1 c) U := by
  have e : aComp w H G (.cons p (.cons x ε)) (compRename wkRen1 c) = aComp w H G (.cons p ε) c :=
    aComp_rename w H G c wkRen1 _ _ (fun v => by cases v <;> rfl)
  unfold AOK; rw [e]; exact h

theorem aok_caseSum {Γ : List (Ty pqAtomicSig)} {a b t : Ty pqAtomicSig}
    {ε : AEnv Γ} {e : Expr pqAtomicOps Γ (.sum a b)} {l : Comp pqAtomicOps I (a :: Γ) t}
    {r : Comp pqAtomicOps I (b :: Γ) t} {U : Shp t} (he : (aExpr w H ε e).2)
    (hl : AOK w H G (.cons (aExpr w H ε e).1.1 ε) l U) (hr : AOK w H G (.cons (aExpr w H ε e).1.2 ε) r U) :
    AOK w H G ε (.caseSum e l r) U :=
  ⟨⟨he, hl.1, hr.1⟩, Computational.Proofs.WordRAM.Compile.NatRangeUnif.max_le t _ _ U hl.2 hr.2⟩

theorem aok_dispatchKeyIndQ (S : Setup) {Γ : List (Ty pqAtomicSig)} {R : Ty pqAtomicSig}
    (ε : AEnv Γ) (qE : Expr pqAtomicOps Γ ((pqKeyIndCodec S).Q)) (U : Shp R)
    (c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14)
    (hq : (aExpr w H ε qE).2)
    (h1 : AOK w H G (.cons (aExpr w H ε qE).1.1 ε) c1 U)
    (h2 : AOK w H G (.cons (aExpr w H ε qE).1.2.1 ε) c2 U)
    (h3 : AOK w H G (.cons (aExpr w H ε qE).1.2.2.1 ε) c3 U)
    (h4 : AOK w H G (.cons (aExpr w H ε qE).1.2.2.2.1 ε) c4 U)
    (h5 : AOK w H G (.cons (aExpr w H ε qE).1.2.2.2.2.1 ε) c5 U)
    (h6 : AOK w H G (.cons (aExpr w H ε qE).1.2.2.2.2.2.1 ε) c6 U)
    (h7 : AOK w H G (.cons (aExpr w H ε qE).1.2.2.2.2.2.2.1 ε) c7 U)
    (h8 : AOK w H G (.cons (aExpr w H ε qE).1.2.2.2.2.2.2.2.1 ε) c8 U)
    (h9 : AOK w H G (.cons (aExpr w H ε qE).1.2.2.2.2.2.2.2.2.1 ε) c9 U)
    (h10 : AOK w H G (.cons (aExpr w H ε qE).1.2.2.2.2.2.2.2.2.2.1 ε) c10 U)
    (h11 : AOK w H G (.cons (aExpr w H ε qE).1.2.2.2.2.2.2.2.2.2.2.1 ε) c11 U)
    (h12 : AOK w H G (.cons (aExpr w H ε qE).1.2.2.2.2.2.2.2.2.2.2.2.1 ε) c12 U)
    (h13 : AOK w H G (.cons (aExpr w H ε qE).1.2.2.2.2.2.2.2.2.2.2.2.2.1 ε) c13 U)
    (h14 : AOK w H G (.cons (aExpr w H ε qE).1.2.2.2.2.2.2.2.2.2.2.2.2.2 ε) c14 U) :
    AOK w H G ε (dispatchKeyIndQ S qE c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14) U := by
  unfold dispatchKeyIndQ
  exact aok_caseSum w H G hq h1
    (aok_caseSum w H G trivial (aok_wk1 w H G h2)
    (aok_caseSum w H G trivial (aok_wk1 w H G (aok_wk1 w H G h3))
    (aok_caseSum w H G trivial (aok_wk1 w H G (aok_wk1 w H G (aok_wk1 w H G h4)))
    (aok_caseSum w H G trivial (aok_wk1 w H G (aok_wk1 w H G (aok_wk1 w H G (aok_wk1 w H G h5))))
    (aok_caseSum w H G trivial (aok_wk1 w H G (aok_wk1 w H G (aok_wk1 w H G (aok_wk1 w H G (aok_wk1 w H G h6)))))
    (aok_caseSum w H G trivial (aok_wk1 w H G (aok_wk1 w H G (aok_wk1 w H G (aok_wk1 w H G (aok_wk1 w H G (aok_wk1 w H G h7))))))
    (aok_caseSum w H G trivial (aok_wk1 w H G (aok_wk1 w H G (aok_wk1 w H G (aok_wk1 w H G (aok_wk1 w H G (aok_wk1 w H G (aok_wk1 w H G h8)))))))
    (aok_caseSum w H G trivial (aok_wk1 w H G (aok_wk1 w H G (aok_wk1 w H G (aok_wk1 w H G (aok_wk1 w H G (aok_wk1 w H G (aok_wk1 w H G (aok_wk1 w H G h9))))))))
    (aok_caseSum w H G trivial (aok_wk1 w H G (aok_wk1 w H G (aok_wk1 w H G (aok_wk1 w H G (aok_wk1 w H G (aok_wk1 w H G (aok_wk1 w H G (aok_wk1 w H G (aok_wk1 w H G h10)))))))))
    (aok_caseSum w H G trivial (aok_wk1 w H G (aok_wk1 w H G (aok_wk1 w H G (aok_wk1 w H G (aok_wk1 w H G (aok_wk1 w H G (aok_wk1 w H G (aok_wk1 w H G (aok_wk1 w H G (aok_wk1 w H G h11))))))))))
    (aok_caseSum w H G trivial (aok_wk1 w H G (aok_wk1 w H G (aok_wk1 w H G (aok_wk1 w H G (aok_wk1 w H G (aok_wk1 w H G (aok_wk1 w H G (aok_wk1 w H G (aok_wk1 w H G (aok_wk1 w H G (aok_wk1 w H G h12)))))))))))
    (aok_caseSum w H G trivial (aok_wk1 w H G (aok_wk1 w H G (aok_wk1 w H G (aok_wk1 w H G (aok_wk1 w H G (aok_wk1 w H G (aok_wk1 w H G (aok_wk1 w H G (aok_wk1 w H G (aok_wk1 w H G (aok_wk1 w H G (aok_wk1 w H G h13)))))))))))) (aok_wk1 w H G (aok_wk1 w H G (aok_wk1 w H G (aok_wk1 w H G (aok_wk1 w H G (aok_wk1 w H G (aok_wk1 w H G (aok_wk1 w H G (aok_wk1 w H G (aok_wk1 w H G (aok_wk1 w H G (aok_wk1 w H G h14))))))))))))))))))))))))
end

/-- Bulk unfolding for the kind-split KeyInd arms (`natr_unfold` with the walker, hook and
renaming simp set). -/
macro "natr_go3" : tactic => `(tactic| natr_unfold [aComp, aExpr, Computational.Proofs.WordRAM.Compile.NatRange.AEnv.get, Computational.Proofs.WordRAM.Compile.NatRange.AEnv.get_zero, Computational.Proofs.WordRAM.Compile.NatRange.AEnv.get_succ, Computational.Proofs.WordRAM.Compile.NatRangeRename.AEnv.ofFn, aComp_compRename, aExpr_exprRename,
    embedVar, mapSampCast_sigDdh, tlSig_mapQuery_inl, tlSig_mapQuery_inr_inl, tlSig_mapQuery_inr_inr, pqOpHooks_opShp, pqOpHooks_opIo, genIfHooks_smpShp, genIfHooks_ansShp,
    isLenOp, lenShp, Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.ren1, Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.ren2, Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.wkRen1,
    eq_self_iff_true, ite_true, ite_false, Bool.false_eq_true, true_and, and_true, and_self,
    _root_.ReductionDsl.AtomicPureOp.cod, _root_.ReductionDsl.AtomicPureOp.dom, _root_.ReductionDsl.AtomicPureOp.cost,
    SignalPqxdh.Security.ReductionDsl.KeyInd.Ext.wk, SignalPqxdh.Security.ReductionDsl.KeyInd.Ext.step,
    SignalPqxdh.Security.ReductionDsl.KeyInd.Ext.refl])

/-- `natr_go3` with goal-local DSL unfolding (`natr_unfold_local`) instead of the environment
scan: for leaves whose program is already mostly unfolded (e.g. the leaves of `sok_walk`). -/
macro "natr_go3l" : tactic => `(tactic| natr_unfold_local [aComp, aExpr, Computational.Proofs.WordRAM.Compile.NatRange.AEnv.get, Computational.Proofs.WordRAM.Compile.NatRange.AEnv.get_zero, Computational.Proofs.WordRAM.Compile.NatRange.AEnv.get_succ, Computational.Proofs.WordRAM.Compile.NatRangeRename.AEnv.ofFn, aComp_compRename, aExpr_exprRename,
    embedVar, mapSampCast_sigDdh, tlSig_mapQuery_inl, tlSig_mapQuery_inr_inl, tlSig_mapQuery_inr_inr, pqOpHooks_opShp, pqOpHooks_opIo, genIfHooks_smpShp, genIfHooks_ansShp,
    isLenOp, lenShp, Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.ren1, Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.ren2, Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.wkRen1,
    eq_self_iff_true, ite_true, ite_false, Bool.false_eq_true, true_and, and_true, and_self,
    _root_.ReductionDsl.AtomicPureOp.cod, _root_.ReductionDsl.AtomicPureOp.dom, _root_.ReductionDsl.AtomicPureOp.cost,
    SignalPqxdh.Security.ReductionDsl.KeyInd.Ext.wk, SignalPqxdh.Security.ReductionDsl.KeyInd.Ext.step,
    SignalPqxdh.Security.ReductionDsl.KeyInd.Ext.refl])

end Computational.Proofs.WordRAM.Compile.NatRangeDispatch
