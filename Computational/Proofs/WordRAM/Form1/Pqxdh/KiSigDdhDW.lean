/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.LeafAllWalk  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompOpsBLemmas  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.NatRangeCut  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.GsuppFits

/-!
# Declared-width leaves (`DW`) for the hoisted `KeyInd` sig / gdh programs

Untrusted, proof-side only.

`DW` says that a width-`n` byte-string leaf (`PB n` or `B n`) has at most `n` bytes; every other base
leaf is unconstrained. `opLeaf_of_opDWB` shows that every operator admitted by
`KiSigDdhDWOps.opDWB` preserves `LeafAll DW`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.KiSigDdhDW

open _root_.ReductionDsl (AtomicPureOp AtomicSort Comp Expr Ty Var pqAtomicOps pqAtomicSig)
open Computational.Proofs.WordRAM.Form1.BlobLenReach (LeafAll)
open Computational.Proofs.WordRAM.Form1.LeafAllWalk (OpLeaf)
open Computational.Proofs.SignalPqxdh.AtomicLift (embedTy mapExpr mapOpExpr)
open Computational.Proofs.WordRAM.Compile.SitesBudgetV (exprOpsB)

/-- **Width-sharp operators.** A literal must fit its declared width; `pbVarint`, the 8/16-byte
appends, the wire wrappers / parsers and the state codecs are excluded. -/
@[expose] def opDWB : AtomicPureOp → Bool
  | .pbytesLit w v => decide (v.length ≤ (w : ℕ))
  | .bytesLit w v => decide (v.length ≤ (w : ℕ))
  | .pbVarint | .bytesAppend8 | .bytesAppend16 => false
  | .parsePreKeyWire | .partneredInnerBytes | .wireInnerBytes | .splitWhisperWire
  | .isValidSignalWire | .signalMsgParse | .wrapWhisperWire | .wrapPreKeyWire
  | .spqrParsePreamble | .spqrAssembleMsg | .spqrStateSplit | .spqrStateJoin
  | .ghostStateSplit | .ghostStateJoin | .encodeSessionRecord => false
  | _ => true

/-- The legacy-op image of `opDWB` under `mapOpExpr`. -/
@[expose] def legacyDWB : _root_.SignalPqxdh.LegacyCosted.pqxdhOps.Op → Bool
  | .inl (.lit w v) => decide (v.length ≤ (w : ℕ))
  | .inl .varint => false
  | _ => true

theorem exprOpsB_mapOpExpr_dw (o : _root_.SignalPqxdh.LegacyCosted.pqxdhOps.Op)
    {Γ : List (Ty pqAtomicSig)}
    (a : Expr pqAtomicOps Γ (embedTy (_root_.SignalPqxdh.LegacyCosted.pqxdhOps.dom o))) :
    exprOpsB opDWB (mapOpExpr o a) = (legacyDWB o && exprOpsB opDWB a) := by
  rcases o with o | o <;> cases o <;> rfl

theorem exprOpsB_mapExpr_dw {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ t) :
    exprOpsB opDWB (mapExpr e) = exprOpsB legacyDWB e := by
  induction e <;> simp [mapExpr, exprOpsB, exprOpsB_mapOpExpr_dw, *]

/-! ## 3. Entry clamps: renamed bodies

An entry clamp `.bind (.ret clampE) (compRename ξ body)` puts a clamped copy of the incoming query in
front of the environment and runs a body written over a context that does not mention the raw
query. `compQFit` transfers along the renaming, so the leaf walk only needs `EnvLeaf` of the body's
environment (clamped query and state), never of the raw query. -/

section Rename

open OracleComp OracleSpec
open _root_.ReductionDsl (Sig Ops Iface Env)
open Computational.Proofs.WordRAM.Compile.Interface (wireEval AnsPred gsupp)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_pure)
open Computational.Proofs.SignalPqxdh.AtomicLift (liftRen compRename exprRename_eval)
open Computational.Proofs.WordRAM.Compile.NatRangeCut (lift_get wireEval_rename)
open Computational.Proofs.WordRAM.Form1.LeafAllWalk (EnvLeaf SmpLeaf AnsLeaf compQFit_of_leaf)

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

/-- `compQFit` is invariant under a renaming that agrees on the environments. -/
theorem compQFit_rename (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    ∀ {Δ : List (Ty S)} (ξ : ∀ {a}, Var Γ a → Var Δ a) (ρ : Env Γ) (ρ' : Env Δ),
      (∀ {a} (v : Var Γ a), ρ'.get (ξ v) = ρ.get v) →
      compQFit A Q (compRename ξ c) ρ' = compQFit A Q c ρ := by
  induction c with
  | ret e => intro Δ ξ ρ ρ' hρ; simp only [compRename, compQFit]
  | bind c k ihc ihk =>
    intro Δ ξ ρ ρ' hρ
    have hk := fun x => ihk (liftRen ξ) (.cons x ρ) (.cons x ρ') (lift_get ξ hρ x)
    simp only [compRename, compQFit, ihc ξ ρ ρ' hρ, wireEval_rename c ξ ρ ρ' hρ, hk]
  | ite b c d ihc ihd =>
    intro Δ ξ ρ ρ' hρ
    simp only [compRename, compQFit, exprRename_eval b ξ ρ ρ' hρ, ihc ξ ρ ρ' hρ, ihd ξ ρ ρ' hρ]
  | caseOpt e n s ihn ihs =>
    intro Δ ξ ρ ρ' hρ
    simp only [compRename, compQFit, exprRename_eval e ξ ρ ρ' hρ]
    cases e.eval ρ with
    | none => simp only [ihn ξ ρ ρ' hρ]
    | some x => simp only [ihs (liftRen ξ) (.cons x ρ) (.cons x ρ') (lift_get ξ hρ x)]
  | caseSum e l r ihl ihr =>
    intro Δ ξ ρ ρ' hρ
    simp only [compRename, compQFit, exprRename_eval e ξ ρ ρ' hρ]
    cases e.eval ρ with
    | inl x => simp only [ihl (liftRen ξ) (.cons x ρ) (.cons x ρ') (lift_get ξ hρ x)]
    | inr y => simp only [ihr (liftRen ξ) (.cons y ρ) (.cons y ρ') (lift_get ξ hρ y)]
  | sample s e => intro Δ ξ ρ ρ' hρ; simp only [compRename, compQFit]
  | query g e => intro Δ ξ ρ ρ' hρ; simp only [compRename, compQFit, exprRename_eval e ξ ρ ρ' hρ]
  | iter n e body ihb =>
    intro Δ ξ ρ ρ' hρ
    have hb := fun x => ihb (liftRen ξ) (.cons x ρ) (.cons x ρ') (lift_get ξ hρ x)
    have hw := fun x => wireEval_rename (I := I) body (liftRen ξ) (.cons x ρ) (.cons x ρ')
      (lift_get ξ hρ x)
    simp only [compRename, compQFit, exprRename_eval e ξ ρ ρ' hρ, hb, hw]
  | findM K l p ihp | anyM K l p ihp | mapM K l p ihp =>
    intro Δ ξ ρ ρ' hρ
    have hp := fun x => ihp (liftRen ξ) (.cons x ρ) (.cons x ρ') (lift_get ξ hρ x)
    simp only [compRename, compQFit, exprRename_eval l ξ ρ ρ' hρ, hp]
  | consumeFirstM K l p mk ihp =>
    intro Δ ξ ρ ρ' hρ
    have hp := fun x => ihp (liftRen ξ) (.cons x ρ) (.cons x ρ') (lift_get ξ hρ x)
    simp only [compRename, compQFit, exprRename_eval l ξ ρ ρ' hρ, hp]
  | foldM K l z f ihf =>
    intro Δ ξ ρ ρ' hρ
    have hf := fun y acc => ihf (liftRen (liftRen ξ)) (.cons y (.cons acc ρ))
      (.cons y (.cons acc ρ')) (lift_get _ (lift_get ξ hρ acc) y)
    have hw := fun y acc => wireEval_rename (I := I) f (liftRen (liftRen ξ))
      (.cons y (.cons acc ρ)) (.cons y (.cons acc ρ')) (lift_get _ (lift_get ξ hρ acc) y)
    simp only [compRename, compQFit, exprRename_eval l ξ ρ ρ' hρ, exprRename_eval z ξ ρ ρ' hρ,
      hf, hw]

end Rename

end Computational.Proofs.WordRAM.Form1.Pqxdh.KiSigDdhDW
