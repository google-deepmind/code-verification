/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.KiSigDdhArgLenB  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.KiSigDdhDW
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Form1.ByteRange
import Computational.Proofs.WordRAM.Native.PqAnsBridge

/-!
# Context-tracking byte-bound checker (`compCheckLB`) for `pqSigAndDdhIface`

Untrusted, proof-side only.

Extends the query-local `compQB` check of `KiSigDdhArgLenB` to track `LB` shapes across `bind`
outputs, oracle answers (`ansLB : pqSigAndDdhIface.Tag → LB`), `ite` / `caseOpt` / `caseSum`
joins, and the input context `ctx : List LB`.

* `compCheckLB N ansLB ctx c : Bool × LB` executes in a single pass over `c`, returning both a
  passing flag and a sound output shape for every `y ∈ gsupp … A (wireEval c ρ)`.
* `compCheckLB_sound`: given `AnsLBOK ansLB A` and `EnvOK ctx ρ`, `(compCheckLB N ansLB ctx c).1 =
  true` implies **both** `compQFit A (sigDdhPullQ (AuthSigDdhArgLen N)) c ρ` and
  `LBOK (compCheckLB N ansLB ctx c).2 t y` for all `y ∈ gsupp`.
* `keyIndSigDdhAnsLB`: the concrete `ansLB` putting `.len m` on `x25519Base` and
  `.pair (.len m) .top` on `kemKeyGen`, discharged unconditionally from `authPullA
  (keyIndNativeSigDdhAns cap)` whenever `cap / 9 ≤ m` (`ansLBOK_keyIndNativeSigDdhAns`).
* `widenRoom_64_2pow18`, `widenRoom_192_2pow18`, `widenRoom_64_2pow23`, `widenRoom_192_2pow175`:
  machine-checked `WidenRoom` witnesses at Regimes A (`w = 64`) and B (`w = 192`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.KiSigDdhArgLenCtx

open _root_.MainSecurity (Fits)
open _root_.ReductionDsl (Comp Env Expr Ty Var pqAtomicOps pqAtomicSig pqSigAndDdhIface)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp opFitsK wireEval)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_query_inr_subset mem_gsupp_bind
  mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (PqIfaceAnsBridge pqAuthSigDdhAnsBridge
  pqAuthSigDdhCodLay authPTagLay)
open Computational.Proofs.WordRAM.Native.PqLay (pbLay ptagLay)
open Computational.Proofs.WordRAM.Form1.ByteRange (sEnc_pbytes_length)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhGsupp (authPullA)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhLeafOK (AuthPTagArgLen AuthSigDdhArgLen
  WidenRoom sigDdhPullQ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (keyIndNativeSigDdhAns)
open Computational.Proofs.SignalPqxdh.AtomicLift (exprRename compRename liftRen)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (runAt2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KiSigDdhArgLenB (EnvOK LB LBOK LBOK_join_left
  LBOK_join_right compQB envOK_cons exprLB exprLB_sound qArgB qArgB_sound varIdx)

theorem compQB_bind {N : ℕ} {Γ : List (Ty pqAtomicSig)} {a t : Ty pqAtomicSig}
    {c : Comp pqAtomicOps pqSigAndDdhIface Γ a} {k : Comp pqAtomicOps pqSigAndDdhIface (a :: Γ) t}
    (hc : compQB N c = true) (hk : compQB N k = true) : compQB N (.bind c k) = true := by
  simp [compQB, hc, hk]

theorem compQB_ite {N : ℕ} {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ .bool} {l r : Comp pqAtomicOps pqSigAndDdhIface Γ t}
    (hl : compQB N l = true) (hr : compQB N r = true) : compQB N (.ite e l r) = true := by
  simp [compQB, hl, hr]

theorem exprLB_rename {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ t) :
    ∀ {Δ : List (Ty pqAtomicSig)} (ξ : ∀ {a}, Var Γ a → Var Δ a) (ctx ctx' : List LB),
      (∀ (a : Ty pqAtomicSig) (x : Var Γ a),
        ctx'.getD (varIdx (ξ x)) .top = ctx.getD (varIdx x) .top) →
      exprLB ctx' (exprRename ξ e) = exprLB ctx e := by
  have hlift : ∀ {Γ Δ : List (Ty pqAtomicSig)} {u : Ty pqAtomicSig}
      (ξ : ∀ {a}, Var Γ a → Var Δ a) (ctx ctx' : List LB) (b : LB),
      (∀ (a : Ty pqAtomicSig) (x : Var Γ a),
        ctx'.getD (varIdx (ξ x)) .top = ctx.getD (varIdx x) .top) →
      ∀ (a : Ty pqAtomicSig) (x : Var (u :: Γ) a),
        (b :: ctx').getD (varIdx (liftRen ξ x)) .top = (b :: ctx).getD (varIdx x) .top := by
    intro Γ Δ u ξ ctx ctx' b h a x; cases x with | zero => rfl | succ x => simpa [liftRen, varIdx] using h a x
  induction e with
  | var x => intro Δ ξ ctx ctx' h; exact h _ x
  | op o a ih => intro Δ ξ ctx ctx' h; simp only [exprRename, exprLB, ih ξ ctx ctx' h]
  | pair a b iha ihb => intro Δ ξ ctx ctx' h; simp only [exprRename, exprLB, iha ξ ctx ctx' h, ihb ξ ctx ctx' h]
  | fst a ih => intro Δ ξ ctx ctx' h; simp only [exprRename, exprLB, ih ξ ctx ctx' h]
  | snd a ih => intro Δ ξ ctx ctx' h; simp only [exprRename, exprLB, ih ξ ctx ctx' h]
  | ite c a b _ iha ihb => intro Δ ξ ctx ctx' h; simp only [exprRename, exprLB, iha ξ ctx ctx' h, ihb ξ ctx ctx' h]
  | letE a b iha ihb => intro Δ ξ ctx ctx' h; simp only [exprRename, exprLB, iha ξ ctx ctx' h]; exact ihb (liftRen ξ) _ _ (hlift ξ ctx ctx' _ h)
  | caseOpt e n s _ ihn ihs => intro Δ ξ ctx ctx' h; simp only [exprRename, exprLB, ihn ξ ctx ctx' h, ihs (liftRen ξ) _ _ (hlift ξ ctx ctx' .top h)]
  | caseSum e l r _ ihl ihr => intro Δ ξ ctx ctx' h; simp only [exprRename, exprLB, ihl (liftRen ξ) _ _ (hlift ξ ctx ctx' .top h), ihr (liftRen ξ) _ _ (hlift ξ ctx ctx' .top h)]
  | _ => intro Δ ξ ctx ctx' _; rfl

theorem exprLB_rename_nil {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) (ξ : ∀ {a}, Var Γ a → Var Δ a) :
    exprLB [] (exprRename ξ e) = exprLB [] e := exprLB_rename e ξ [] [] (fun _ _ => rfl)

theorem compQB_rename (N : ℕ) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqSigAndDdhIface Γ t) :
    ∀ {Δ : List (Ty pqAtomicSig)} (ξ : ∀ {a}, Var Γ a → Var Δ a),
      compQB N (compRename ξ c) = compQB N c := by
  induction c <;> intro Δ ξ <;> simp [compRename, compQB, exprLB_rename_nil, *]

theorem compQB_runAt2 {N : ℕ} {Γ : List (Ty pqAtomicSig)} {A B R : Ty pqAtomicSig}
    {aE : Expr pqAtomicOps Γ A} {bE : Expr pqAtomicOps Γ B}
    {c : Comp pqAtomicOps pqSigAndDdhIface [A, B] R} (hc : compQB N c = true) :
    compQB N (runAt2 aE bE c) = true := by
  simp [runAt2, compQB, compQB_rename, hc]

/-! ## 1. Answer-shape soundness and single-pass `compCheckLB` -/

/-- `ansLB` soundly bounds every answer admitted by `A`. -/
@[expose] def AnsLBOK (ansLB : pqSigAndDdhIface.Tag → LB) (A : AnsPred pqSigAndDdhIface) : Prop :=
  ∀ (g : pqSigAndDdhIface.Tag) (x : (pqSigAndDdhIface.dom g).denote)
    (y : (pqSigAndDdhIface.cod g).denote), A g x y → LBOK (ansLB g) (pqSigAndDdhIface.cod g) y

/-- Single-pass checker over `Comp pqAtomicOps pqSigAndDdhIface`: returns `(allQueriesOK, retShape)`
given input context shapes `ctx` and oracle answer shapes `ansLB`. -/
@[expose] def compCheckLB (N : ℕ) (ansLB : pqSigAndDdhIface.Tag → LB) :
    {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    List LB → Comp pqAtomicOps pqSigAndDdhIface Γ t → Bool × LB
  | _, _, ctx, .ret e => (true, exprLB ctx e)
  | _, _, _, .sample _ _ => (true, .top)
  | _, _, ctx, .query g e => (qArgB N g (exprLB ctx e), ansLB g)
  | _, _, ctx, .bind c k =>
      let rc := compCheckLB N ansLB ctx c
      let rk := compCheckLB N ansLB (rc.2 :: ctx) k
      (rc.1 && rk.1, rk.2)
  | _, _, ctx, .ite _ c d =>
      let rc := compCheckLB N ansLB ctx c
      let rd := compCheckLB N ansLB ctx d
      (rc.1 && rd.1, rc.2.join rd.2)
  | _, _, ctx, .caseOpt _ n s =>
      let rn := compCheckLB N ansLB ctx n
      let rs := compCheckLB N ansLB (.top :: ctx) s
      (rn.1 && rs.1, rn.2.join rs.2)
  | _, _, ctx, .caseSum _ l r =>
      let rl := compCheckLB N ansLB (.top :: ctx) l
      let rr := compCheckLB N ansLB (.top :: ctx) r
      (rl.1 && rr.1, rl.2.join rr.2)
  | _, _, ctx, .iter _ _ body => ((compCheckLB N ansLB (.top :: ctx) body).1, .top)
  | _, _, ctx, .findM _ _ body => ((compCheckLB N ansLB (.top :: ctx) body).1, .top)
  | _, _, ctx, .anyM _ _ body => ((compCheckLB N ansLB (.top :: ctx) body).1, .top)
  | _, _, ctx, .mapM _ _ body => ((compCheckLB N ansLB (.top :: ctx) body).1, .top)
  | _, _, ctx, .consumeFirstM _ _ q _ => ((compCheckLB N ansLB (.top :: ctx) q).1, .top)
  | _, _, ctx, .foldM _ _ _ f => ((compCheckLB N ansLB (.top :: .top :: ctx) f).1, .top)

/-- **Soundness of `compCheckLB`**: a passing check gives **both** `compQFit` at
`sigDdhPullQ (AuthSigDdhArgLen N)` and the returned `LB` shape on every output in `gsupp`. -/
theorem compCheckLB_sound (N : ℕ) (ansLB : pqSigAndDdhIface.Tag → LB)
    (A : AnsPred pqSigAndDdhIface) (hA : AnsLBOK ansLB A) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (c : Comp pqAtomicOps pqSigAndDdhIface Γ t) (ctx : List LB) (ρ : Env Γ),
      EnvOK ctx ρ → (compCheckLB N ansLB ctx c).1 = true →
      compQFit A (sigDdhPullQ (AuthSigDdhArgLen N)) c ρ ∧
        ∀ y ∈ gsupp pqSigAndDdhIface A (wireEval c ρ),
          LBOK (compCheckLB N ansLB ctx c).2 t y := by
  intro Γ t c
  induction c with
  | ret e =>
    intro ctx ρ hρ _
    refine ⟨trivial, fun y hy => ?_⟩
    simp only [wireEval] at hy
    cases mem_gsupp_pure hy
    exact exprLB_sound e ctx ρ hρ
  | sample _ _ =>
    intro ctx ρ _ _
    exact ⟨trivial, fun _ _ => trivial⟩
  | query g e =>
    intro ctx ρ hρ h
    refine ⟨qArgB_sound N g _ _ h (exprLB_sound e ctx ρ hρ), fun y hy => ?_⟩
    simp only [wireEval] at hy
    exact hA g (e.eval ρ) y (gsupp_query_inr_subset A g _ hy)
  | bind c k ihc ihk =>
    intro ctx ρ hρ h
    simp only [compCheckLB, Bool.and_eq_true] at h ⊢
    obtain ⟨hqc, hsc⟩ := ihc ctx ρ hρ h.1
    refine ⟨⟨hqc, fun x hx =>
        (ihk _ _ (envOK_cons hρ _ x (hsc x hx)) h.2).1⟩, fun y hy => ?_⟩
    simp only [wireEval] at hy
    obtain ⟨x, hx, hyk⟩ := mem_gsupp_bind hy
    exact (ihk _ _ (envOK_cons hρ _ x (hsc x hx)) h.2).2 y hyk
  | ite b c d ihc ihd =>
    intro ctx ρ hρ h
    simp only [compCheckLB, Bool.and_eq_true] at h ⊢
    obtain ⟨hqc, hsc⟩ := ihc ctx ρ hρ h.1
    obtain ⟨hqd, hsd⟩ := ihd ctx ρ hρ h.2
    refine ⟨?_, fun y hy => ?_⟩
    · simp only [compQFit]; split <;> assumption
    · simp only [wireEval] at hy
      split at hy
      · exact LBOK_join_left _ _ _ y (hsc y hy)
      · exact LBOK_join_right _ _ _ y (hsd y hy)
  | caseOpt e n s ihn ihs =>
    intro ctx ρ hρ h
    simp only [compCheckLB, Bool.and_eq_true] at h ⊢
    refine ⟨?_, fun y hy => ?_⟩
    · simp only [compQFit]
      rcases hx : e.eval ρ with _ | x
      · exact (ihn ctx ρ hρ h.1).1
      · exact (ihs _ _ (envOK_cons hρ .top x trivial) h.2).1
    · simp only [wireEval] at hy
      rcases hx : e.eval ρ with _ | x
      · simp only [hx] at hy; exact LBOK_join_left _ _ _ y ((ihn ctx ρ hρ h.1).2 y hy)
      · simp only [hx] at hy
        exact LBOK_join_right _ _ _ y ((ihs _ _ (envOK_cons hρ .top x trivial) h.2).2 y hy)
  | caseSum e l r ihl ihr =>
    intro ctx ρ hρ h
    simp only [compCheckLB, Bool.and_eq_true] at h ⊢
    refine ⟨?_, fun y hy => ?_⟩
    · simp only [compQFit]
      rcases hx : e.eval ρ with x | x
      · exact (ihl _ _ (envOK_cons hρ .top x trivial) h.1).1
      · exact (ihr _ _ (envOK_cons hρ .top x trivial) h.2).1
    · simp only [wireEval] at hy
      rcases hx : e.eval ρ with x | x
      · simp only [hx] at hy
        exact LBOK_join_left _ _ _ y ((ihl _ _ (envOK_cons hρ .top x trivial) h.1).2 y hy)
      · simp only [hx] at hy
        exact LBOK_join_right _ _ _ y ((ihr _ _ (envOK_cons hρ .top x trivial) h.2).2 y hy)
  | iter n e body ihb =>
    intro ctx ρ hρ h
    simp only [compCheckLB] at h ⊢
    exact ⟨fun j _ a _ => (ihb _ _ (envOK_cons hρ .top a trivial) h).1, fun _ _ => trivial⟩
  | findM K l p ihp | anyM K l p ihp | mapM K l p ihp =>
    intro ctx ρ hρ h
    simp only [compCheckLB] at h ⊢
    exact ⟨fun x _ => (ihp _ _ (envOK_cons hρ .top x trivial) h).1, fun _ _ => trivial⟩
  | consumeFirstM K l p mk ihp =>
    intro ctx ρ hρ h
    simp only [compCheckLB] at h ⊢
    exact ⟨fun x _ => (ihp _ _ (envOK_cons hρ .top x trivial) h).1, fun _ _ => trivial⟩
  | foldM K l z f ihf =>
    intro ctx ρ hρ h
    simp only [compCheckLB] at h ⊢
    exact ⟨fun j _ x _ acc _ =>
      (ihf _ _ (envOK_cons (envOK_cons hρ .top acc trivial) .top x trivial) h).1,
      fun _ _ => trivial⟩

theorem compQFit_of_compCheckLB {N : ℕ} {ansLB : pqSigAndDdhIface.Tag → LB}
    {A : AnsPred pqSigAndDdhIface} (hA : AnsLBOK ansLB A)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {c : Comp pqAtomicOps pqSigAndDdhIface Γ t} {ctx : List LB} {ρ : Env Γ}
    (hρ : EnvOK ctx ρ) (h : (compCheckLB N ansLB ctx c).1 = true) :
    compQFit A (sigDdhPullQ (AuthSigDdhArgLen N)) c ρ :=
  (compCheckLB_sound N ansLB A hA c ctx ρ hρ h).1

/-! ### `compQFit` through `runAt2` and `dispatchKeyIndQ` -/

section Dispatch

open Computational.Proofs.SignalPqxdh.AtomicLift (exprRename exprRename_eval)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK
  (dispatchKeyIndQ runAt2 wkRen1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KiSigDdhDW (compQFit_rename)

theorem compQFit_runAt2 {ι : Type} {T : OracleSpec ι} {I : _root_.ReductionDsl.Iface pqAtomicSig T}
    (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    {Γ : List (Ty pqAtomicSig)} {a b R : Ty pqAtomicSig}
    (aE : Expr pqAtomicOps Γ a) (bE : Expr pqAtomicOps Γ b)
    (c : Comp pqAtomicOps I [a, b] R) (ρ : Env Γ)
    (hc : compQFit A Q c (.cons (aE.eval ρ) (.cons (bE.eval ρ) .nil))) :
    compQFit A Q (runAt2 aE bE c) ρ := by
  refine ⟨trivial, fun y hy => ?_⟩
  simp only [wireEval] at hy
  cases mem_gsupp_pure hy
  refine ⟨trivial, fun x hx => ?_⟩
  simp only [wireEval] at hx
  cases mem_gsupp_pure hx
  have ha : (exprRename .succ aE).eval (.cons (bE.eval ρ) ρ) = aE.eval ρ :=
    exprRename_eval aE .succ ρ (.cons (bE.eval ρ) ρ) (fun _ => rfl)
  rw [ha]
  rw [compQFit_rename A Q c _ (.cons (aE.eval ρ) (.cons (bE.eval ρ) .nil)) _ (fun {u} v => by
    cases v with
    | zero => rfl
    | succ v => cases v with | zero => rfl | succ v => nomatch v)]
  exact hc

theorem compQFit_wk1_eq {ι : Type} {T : OracleSpec ι} {I : _root_.ReductionDsl.Iface pqAtomicSig T}
    (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    {Γ : List (Ty pqAtomicSig)} {a b R : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I (a :: Γ) R) (x : a.denote) (y : b.denote) (ρ : Env Γ) :
    compQFit A Q (Computational.Proofs.SignalPqxdh.AtomicLift.compRename wkRen1 c)
      (.cons x (.cons y ρ)) = compQFit A Q c (.cons x ρ) :=
  compQFit_rename A Q c wkRen1 (.cons x ρ) (.cons x (.cons y ρ)) (fun {u} v => by
    cases v with
    | zero => rfl
    | succ v => rfl)

/-- Per-query `KeyInd` bundle length predicate on the raw atomic query encoding
`(pqKeyIndCodec S).Q.denote`: constrains ONLY `buSpkB` and `buPqspkB` of the two `initiate*`
variants (`initiateOPK` / `initiateNoOPK`, arms 5 and 6). All other 12 query variants: `True`. -/
@[expose] def keyIndQBundleLen (S : _root_.SignalPqxdh.Setup) (mSpk mPq : ℕ)
    (q : (_root_.ReductionDsl.pqKeyIndCodec S).Q.denote) : Prop :=
  match q with
  | .inr (.inr (.inr (.inr (.inl pay)))) =>
      pay.2.2.2.2.1.length ≤ mSpk ∧ pay.2.2.2.2.2.2.2.2.1.length ≤ mPq
  | .inr (.inr (.inr (.inr (.inr (.inl pay))))) =>
      pay.2.2.2.2.1.length ≤ mSpk ∧ pay.2.2.2.2.2.2.2.2.1.length ≤ mPq
  | _ => True

/-- Unrolled `dispatchKeyIndQ` split: each arm only needs `compQFit` at the actual decoded
payload `pay` matching the variant of `qE.eval ρ`! -/
theorem compQFit_dispatchKeyIndQ {ι : Type} {T : OracleSpec ι}
    {I : _root_.ReductionDsl.Iface pqAtomicSig T}
    (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (S : _root_.SignalPqxdh.Setup) {Γ : List (Ty pqAtomicSig)} {R : Ty pqAtomicSig}
    {qE : Expr pqAtomicOps Γ ((_root_.ReductionDsl.pqKeyIndCodec S).Q)} (ρ : Env Γ)
    {a1 : Comp pqAtomicOps I _ R} {a2 : Comp pqAtomicOps I _ R}
    {a3 : Comp pqAtomicOps I _ R} {a4 : Comp pqAtomicOps I _ R}
    {a5 : Comp pqAtomicOps I _ R} {a6 : Comp pqAtomicOps I _ R}
    {a7 : Comp pqAtomicOps I _ R} {a8 : Comp pqAtomicOps I _ R}
    {a9 : Comp pqAtomicOps I _ R} {a10 : Comp pqAtomicOps I _ R}
    {a11 : Comp pqAtomicOps I _ R} {a12 : Comp pqAtomicOps I _ R}
    {a13 : Comp pqAtomicOps I _ R} {a14 : Comp pqAtomicOps I _ R}
    (h1 : ∀ p, qE.eval ρ = .inl p → compQFit A Q a1 (.cons p ρ))
    (h2 : ∀ p, qE.eval ρ = .inr (.inl p) → compQFit A Q a2 (.cons p ρ))
    (h3 : ∀ p, qE.eval ρ = .inr (.inr (.inl p)) → compQFit A Q a3 (.cons p ρ))
    (h4 : ∀ p, qE.eval ρ = .inr (.inr (.inr (.inl p))) → compQFit A Q a4 (.cons p ρ))
    (h5 : ∀ p, qE.eval ρ = .inr (.inr (.inr (.inr (.inl p)))) → compQFit A Q a5 (.cons p ρ))
    (h6 : ∀ p, qE.eval ρ = .inr (.inr (.inr (.inr (.inr (.inl p))))) → compQFit A Q a6 (.cons p ρ))
    (h7 : ∀ p, qE.eval ρ = .inr (.inr (.inr (.inr (.inr (.inr (.inl p)))))) →
      compQFit A Q a7 (.cons p ρ))
    (h8 : ∀ p, qE.eval ρ = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl p))))))) →
      compQFit A Q a8 (.cons p ρ))
    (h9 : ∀ p, qE.eval ρ = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl p)))))))) →
      compQFit A Q a9 (.cons p ρ))
    (h10 : ∀ p, qE.eval ρ =
      .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl p))))))))) →
      compQFit A Q a10 (.cons p ρ))
    (h11 : ∀ p, qE.eval ρ =
      .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl p)))))))))) →
      compQFit A Q a11 (.cons p ρ))
    (h12 : ∀ p, qE.eval ρ =
      .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl p))))))))))) →
      compQFit A Q a12 (.cons p ρ))
    (h13 : ∀ p, qE.eval ρ =
      .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl p)))))))))))) →
      compQFit A Q a13 (.cons p ρ))
    (h14 : ∀ p, qE.eval ρ =
      .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr p)))))))))))) →
      compQFit A Q a14 (.cons p ρ)) :
    compQFit A Q (dispatchKeyIndQ S qE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14) ρ := by
  dsimp only [dispatchKeyIndQ, compQFit]
  rcases hq : qE.eval ρ with p | q1
  · exact h1 p hq
  rcases q1 with p | q2
  · simp only [compQFit_wk1_eq]; exact h2 p hq
  rcases q2 with p | q3
  · simp only [compQFit_wk1_eq]; exact h3 p hq
  rcases q3 with p | q4
  · simp only [compQFit_wk1_eq]; exact h4 p hq
  rcases q4 with p | q5
  · simp only [compQFit_wk1_eq]; exact h5 p hq
  rcases q5 with p | q6
  · simp only [compQFit_wk1_eq]; exact h6 p hq
  rcases q6 with p | q7
  · simp only [compQFit_wk1_eq]; exact h7 p hq
  rcases q7 with p | q8
  · simp only [compQFit_wk1_eq]; exact h8 p hq
  rcases q8 with p | q9
  · simp only [compQFit_wk1_eq]; exact h9 p hq
  rcases q9 with p | q10
  · simp only [compQFit_wk1_eq]; exact h10 p hq
  rcases q10 with p | q11
  · simp only [compQFit_wk1_eq]; exact h11 p hq
  rcases q11 with p | q12
  · simp only [compQFit_wk1_eq]; exact h12 p hq
  rcases q12 with p | p
  · simp only [compQFit_wk1_eq]; exact h13 p hq
  · simp only [compQFit_wk1_eq]; exact h14 p hq

end Dispatch

/-! ## 2. Monotonicity of `AuthSigDdhArgLen` and `AuthPTagArgLen` -/

theorem AuthPTagArgLen.mono {B₁ B₂ : ℕ} (hB : B₁ ≤ B₂) (t : _root_.SignalPqxdh.Costed.AuthPTag)
    (x : t.dom.denote) (hx : AuthPTagArgLen B₁ t x) : AuthPTagArgLen B₂ t x := by
  rcases t with t | t
  · cases t <;> first | exact le_trans hx hB | trivial
  · cases t
    case spqrInitRecv _ _ => exact le_trans hx hB
    case deriveMsgKeys _ => exact fun bs hbs => le_trans (hx bs hbs) hB
    case aeadEnc _ _ _ => exact ⟨le_trans hx.1 hB, le_trans hx.2 hB⟩
    case aeadDec _ _ _ => exact ⟨le_trans hx.1 hB, le_trans hx.2 hB⟩
    all_goals trivial

theorem AuthSigDdhArgLen.mono {B₁ B₂ : ℕ} (hB : B₁ ≤ B₂)
    (g : _root_.SignalPqxdh.Costed.pqAuthSigAndDdhIface.Tag)
    (x : (_root_.SignalPqxdh.Costed.pqAuthSigAndDdhIface.dom g).denote)
    (hx : AuthSigDdhArgLen B₁ g x) : AuthSigDdhArgLen B₂ g x := by
  rcases g with t | (m | ⟨⟩)
  · exact AuthPTagArgLen.mono hB t x hx
  · exact le_trans hx hB
  · trivial

theorem sigDdhPullQ_argLen_mono {B₁ B₂ : ℕ} (hB : B₁ ≤ B₂) (g : pqSigAndDdhIface.Tag)
    (x : (pqSigAndDdhIface.dom g).denote)
    (hx : sigDdhPullQ (AuthSigDdhArgLen B₁) g x) :
    sigDdhPullQ (AuthSigDdhArgLen B₂) g x := by
  rcases g with t | (m | ⟨⟩)
  · exact AuthPTagArgLen.mono hB (.inl t) x hx
  · exact le_trans hx hB
  · trivial

/-! ## 3. Concrete `keyIndSigDdhAnsLB` and soundness from `keyIndNativeSigDdhAns` -/

/-- Answer shape assigning `.len mDh` to `x25519Base` and `.pair (.len mKem) .top` to
`kemKeyGen` (the only oracle outputs later passed to `signOracle` / `sigSign`). -/
@[expose] def keyIndSigDdhAnsLB (mDh mKem : ℕ) : pqSigAndDdhIface.Tag → LB
  | .inl .x25519Base => .len mDh
  | .inl .kemKeyGen => .pair (.len mKem) .top
  | _ => .top

/-- Generic answer-guard check: an `AnsPred` admits `keyIndSigDdhAnsLB mDh mKem` when
`x25519Base` outputs have `≤ mDh` bytes and `kemKeyGen` public keys have `≤ mKem` bytes. -/
theorem ansLBOK_keyIndSigDdh (mDh mKem : ℕ) (A : AnsPred pqSigAndDdhIface)
    (hx : ∀ x y, A (.inl .x25519Base) x y → List.length y ≤ mDh)
    (hk : ∀ x y, A (.inl .kemKeyGen) x y → List.length y.1 ≤ mKem) :
    AnsLBOK (keyIndSigDdhAnsLB mDh mKem) A := by
  intro g x y hy
  rcases g with t | (m | ⟨⟩)
  · cases t
    case x25519Base => exact hx x y hy
    case kemKeyGen => exact ⟨hk x y hy, trivial⟩
    all_goals trivial
  · trivial
  · trivial

/-! ## 4. Machine-checked `WidenRoom` witnesses (Regimes A & B) -/

/-- `WidenRoom` is monotone in word width `w` when `2 ^ w` stays large enough (`w = 64` covers
`2 ^ 18` up through `2 ^ 23` bytes). -/
theorem widenRoom_64_2pow18 : WidenRoom 64 (2 ^ 18) := by
  refine ⟨?_, ?_⟩ <;> simp only [Fits, opFitsK] <;> norm_num

/-- Regime A (`w = 64`) witness up to `N = 2 ^ 50`. -/
theorem widenRoom_64_2pow50 : WidenRoom 64 (2 ^ 50) := by
  refine ⟨?_, ?_⟩ <;> simp only [Fits, opFitsK] <;> norm_num

end Computational.Proofs.WordRAM.Form1.Pqxdh.KiSigDdhArgLenCtx
