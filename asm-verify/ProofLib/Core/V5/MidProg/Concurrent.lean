/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V5.MidProg.Semantics
public import ProofLib.Core.V4.WP.Concurrent

/-!
# ISA-Agnostic Concurrent `MidProg` Weakest Precondition (`ProofLib.Core.V5.MidProg.Concurrent`)

ISA-agnostic (`prooflib-core`, zero target-ISA imports) concurrent whole-program WP over
`V4ConcLogic` and `wpFnConc`: `wpProgCallConcStep`, guarded coinductive `wpProgCallConc` (GFP under
`C.later`), Löb induction, sequential `wpProgCall` embedding, and external concurrent spec tables.
-/

set_option autoImplicit false
public section
namespace ProofLib.Core.V5
open AtomSep AtomSep.IPM ProofLib.V4

/-! ## 1. `wpFnConc` Call-Handler Monotonicity & Framing -/

private theorem sepCallSpec_mono_conc {Prop_ : Type} (L : IpmLogic Prop_)
    {P₁ P₂ : V4CallSpec Prop_ → Prop} (hP : ∀ s, P₁ s → P₂ s) (args : List Val)
    {k₁ k₂ : List Val → Prop_} (hk : ∀ r, L.Entails (k₁ r) (k₂ r)) :
    L.Entails (L.sepExistsT fun s : V4CallSpec Prop_ => L.sepConj (L.pure (P₁ s))
        (L.sepConj (s.pre args) (L.sepForallT fun r => L.sepImp (s.post args r) (k₁ r))))
      (L.sepExistsT fun s : V4CallSpec Prop_ => L.sepConj (L.pure (P₂ s))
        (L.sepConj (s.pre args) (L.sepForallT fun r => L.sepImp (s.post args r) (k₂ r)))) := by
  letI : IpmLogic Prop_ := L
  refine L.sepExistsT_elim fun s => L.entails_trans ?_ (L.sepExistsT_intro _ s)
  exact L.pure_sepConj_elim_left fun hs => L.pure_sepConj_intro_left (hP s hs)
    (IpmLogic.sepConj_mono_right _ (L.sepForallT_intro fun r => L.entails_trans
      (L.sepForallT_elim _ r) (L.sepImp_intro (L.entails_trans (IpmLogic.sepImp_mp _ _) (hk r)))))
private theorem sepCallSpec_frame_l {Prop_ : Type} (L : IpmLogic Prop_)
    (P : V4CallSpec Prop_ → Prop) (args : List Val) (k : List Val → Prop_) (R : Prop_) :
    L.Entails (L.sepConj R (L.sepExistsT fun s : V4CallSpec Prop_ => L.sepConj (L.pure (P s))
        (L.sepConj (s.pre args) (L.sepForallT fun r => L.sepImp (s.post args r) (k r)))))
      (L.sepExistsT fun s : V4CallSpec Prop_ => L.sepConj (L.pure (P s))
        (L.sepConj (s.pre args) (L.sepForallT fun r => L.sepImp (s.post args r) (L.sepConj R (k r))))) := by
  letI : IpmLogic Prop_ := L; rw [L.sepConj_comm, L.sepExistsT_sepConj_left]
  refine L.sepExistsT_elim fun s => L.entails_trans ?_ (L.sepExistsT_intro _ s)
  rw [L.sepConj_assoc]; refine L.pure_sepConj_elim_left fun hs => L.pure_sepConj_intro_left hs ?_
  rw [L.sepConj_assoc]; refine IpmLogic.sepConj_mono_right _ (L.sepForallT_intro fun r =>
    L.entails_trans (IpmLogic.sepConj_mono_left _ (L.sepForallT_elim _ r)) (L.sepImp_intro ?_))
  rw [L.sepConj_assoc, L.sepConj_comm R _, ← L.sepConj_assoc]
  exact L.entails_trans (IpmLogic.sepConj_mono_left _ (IpmLogic.sepImp_mp _ _)) (by rw [L.sepConj_comm]; exact L.entails_refl _)
private abbrev withCall {Prop_ : Type} (A : V4Arch Prop_)
    (hc : A.EnvCtx → SymId → CallConvId → V4CallSpec Prop_ → Prop) : V4Arch Prop_ := { A with hasCall := hc }

section
variable {Prop_ : Type} (A : V4Arch Prop_) (C : V4ConcLogic Prop_ A.logic) (lm : LeakModel)
  (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
  (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
private theorem wpFnConc_withCall_mono (hc₁ hc₂ : A.EnvCtx → SymId → CallConvId → V4CallSpec Prop_ → Prop)
    (env₁ env₂ : A.EnvCtx) {post₁ post₂ tailPost₁ tailPost₂ : List Val → Prop_}
    (hSym : A.symAddr env₁ = A.symAddr env₂) (hCall : ∀ s c spec, hc₁ env₁ s c spec → hc₂ env₂ s c spec)
    (hCallInd : ∀ tgt c spec, A.hasCallInd env₁ tgt c spec → A.hasCallInd env₂ tgt c spec)
    (hPost : ∀ vs, A.logic.Entails (post₁ vs) (post₂ vs))
    (hTail : ∀ vs, A.logic.Entails (tailPost₁ vs) (tailPost₂ vs)) (args : List Val) :
    A.logic.Entails (wpFnConc (withCall A hc₁) C lm env₁ cfg fn ab post₁ tailPost₁ onExit args)
      (wpFnConc (withCall A hc₂) C lm env₂ cfg fn ab post₂ tailPost₂ onExit args) := by
  let L := A.logic; letI : IpmLogic Prop_ := L; let A₁ := withCall A hc₁; let A₂ := withCall A hc₂
  have hOp : ∀ (op : Op) env {k₁ k₂ : List Val → Prop_}, (∀ e, L.Entails (k₁ e) (k₂ e)) →
      L.Entails (wpOp A₁ lm env₁ cfg ab onExit op env k₁) (wpOp A₂ lm env₂ cfg ab onExit op env k₂) := fun op env k₁ k₂ hk => by
    have hEq : ∀ o, wpOp A₁ lm env₁ cfg ab onExit o env k₁ = wpOp A₂ lm env₂ cfg ab onExit o env k₁ →
        L.Entails (wpOp A₁ lm env₁ cfg ab onExit o env k₁) (wpOp A₂ lm env₂ cfg ab onExit o env k₂) :=
      fun o h => by rw [h]; exact wpOp_mono A₂ lm env₂ cfg ab (fun _ _ h => h) o env hk
    cases op with
    | pure _ _ => exact hEq _ (by dsimp only [wpOp, A₁, A₂, withCall]; rw [hSym])
    | call s c _ => exact sepCallSpec_mono_conc L (hCall s c) _ fun _ => hk _
    | callInd _ c _ => exact A.stepLeak_mono lm _ (L.bupd_mono (sepCallSpec_mono_conc L (hCallInd _ c) _ fun _ => hk _))
    | _ => exact hEq _ rfl
  have hOps : ∀ (ops : List Op) env {k₁ k₂ : List Val → Prop_}, (∀ e, L.Entails (k₁ e) (k₂ e)) →
      L.Entails (wpOpsConc A₁ C lm env₁ cfg ab onExit ops env k₁) (wpOpsConc A₂ C lm env₂ cfg ab onExit ops env k₂) := by
    intro ops; induction ops with
    | nil => intro _ _ _ hk; exact hk _
    | cons op _ ih =>
        intro env _ _ hk; unfold wpOpsConc wpOpConc; split
        · refine C.fupd_mono (L.sepExistsT_elim fun E => L.entails_trans ?_ (L.sepExistsT_intro _ E))
          exact C.fupd_mono (hOp op env fun e => C.fupd_mono (ih e hk))
        · exact C.fupd_mono (hOp op env fun e => C.fupd_mono (ih e hk))
  let jmp := fun b' vs' => C.later (wpBlockConc A₁ C lm env₁ cfg fn ab post₁ tailPost₁ onExit b' vs')
  refine wpBlockConc_coind A₂ C lm env₂ cfg fn ab post₂ tailPost₂ onExit
    (wpBlockConc A₁ C lm env₁ cfg fn ab post₁ tailPost₁ onExit) (fun b vs => ?_) fn.entry args
  refine L.entails_trans (wpBlockConc_unfold A₁ C lm env₁ cfg fn ab post₁ tailPost₁ onExit b vs) ?_
  unfold wpBlockConcStep; refine C.fupd_mono ?_
  cases fn.blocks[b]? with
  | none => exact L.entails_refl _
  | some blk =>
      refine A.stepLeak_mono lm _ (hOps blk.ops vs.reverse fun env' => C.fupd_mono ?_)
      have hTEq : ∀ t', wpTerm A₁ lm env₁ b jmp post₁ tailPost₁ t' env' = wpTerm A₂ lm env₂ b jmp post₁ tailPost₁ t' env' →
          L.Entails (wpTerm A₁ lm env₁ b jmp post₁ tailPost₁ t' env') (wpTerm A₂ lm env₂ b jmp post₂ tailPost₂ t' env') :=
        fun t' h => by rw [h]; exact wpTerm_mono A₂ lm env₂ b (fun _ _ => L.entails_refl _) hPost hTail t' env'
      cases blk.term with
      | tailCall s c _ => exact sepCallSpec_mono_conc L (hCall s c) _ hTail
      | tailCallInd _ c _ => exact A.stepLeak_mono lm _ (L.bupd_mono (sepCallSpec_mono_conc L (hCallInd _ c) _ hTail))
      | _ => exact hTEq _ rfl
/-- Monotonicity of `wpFnConc (midArch A callRec)` in `callRec`, `post`, and `tailPost`. -/
theorem wpFnConc_of_call_imp {c₁ c₂ : CallHandler Prop_} (hImp : CallHandlerLe A.logic c₁ c₂) (ext : A.EnvCtx)
    {post₁ post₂ tailPost₁ tailPost₂ : List Val → Prop_} (hPost : ∀ vs, A.logic.Entails (post₁ vs) (post₂ vs))
    (hTail : ∀ vs, A.logic.Entails (tailPost₁ vs) (tailPost₂ vs)) (args : List Val) :
    A.logic.Entails (wpFnConc (midArch A c₁) C lm ext cfg fn ab post₁ tailPost₁ onExit args)
      (wpFnConc (midArch A c₂) C lm ext cfg fn ab post₂ tailPost₂ onExit args) :=
  wpFnConc_withCall_mono A C lm cfg fn ab onExit (midArch A c₁).hasCall (midArch A c₂).hasCall ext ext rfl
    (fun s c _ hSpec vs => A.logic.entails_trans (hSpec vs) (hImp s c vs _)) (fun _ _ _ h => h) hPost hTail args
/-- Architecture-bridge lemma: lift `wpFnConc (midArch A callRec)` into `wpFnConc A ... envCtx`. -/
theorem wpFnConc_midArch_to_env (callRec : CallHandler Prop_) (ext envCtx : A.EnvCtx) (post tailPost : List Val → Prop_)
    (hSym : A.symAddr ext = A.symAddr envCtx)
    (hCall : ∀ s c spec, (∀ vs, A.logic.Entails (spec.pre vs) (callRec s c vs (spec.post vs))) → A.hasCall envCtx s c spec)
    (hCallInd : ∀ tgt c spec, A.hasCallInd ext tgt c spec → A.hasCallInd envCtx tgt c spec) (args : List Val) :
    A.logic.Entails (wpFnConc (midArch A callRec) C lm ext cfg fn ab post tailPost onExit args)
      (wpFnConc A C lm envCtx cfg fn ab post tailPost onExit args) :=
  wpFnConc_withCall_mono A C lm cfg fn ab onExit (midArch A callRec).hasCall A.hasCall ext envCtx
    hSym hCall hCallInd (fun _ => A.logic.entails_refl _) (fun _ => A.logic.entails_refl _) args
/-- Left framing for `wpFnConc` across all atomic and non-atomic operations. -/
theorem wpFnConc_frame_l (envCtx : A.EnvCtx) (post tailPost : List Val → Prop_)
    (hSysFrame : SyscallFrameHyp A lm cfg onExit) (R : Prop_) (args : List Val) :
    A.logic.Entails (A.logic.sepConj R (wpFnConc A C lm envCtx cfg fn ab post tailPost onExit args))
      (wpFnConc A C lm envCtx cfg fn ab (fun vs => A.logic.sepConj R (post vs))
        (fun vs => A.logic.sepConj R (tailPost vs)) onExit args) := by
  let L := A.logic; letI : IpmLogic Prop_ := L
  have hOpF : ∀ (op : Op) env (k : List Val → Prop_),
      L.Entails (L.sepConj R (wpOpConc A C lm envCtx cfg ab onExit op env k))
        (wpOpConc A C lm envCtx cfg ab onExit op env fun e => L.sepConj R (k e)) := fun op env k => by
    have hIn : ∀ (f : Prop_ → Prop_), (∀ X, L.Entails (L.sepConj R (f X)) (f (L.sepConj R X))) →
        L.Entails (L.sepConj R (wpOp A lm envCtx cfg ab onExit op env fun e => f (k e)))
          (wpOp A lm envCtx cfg ab onExit op env fun e => f (L.sepConj R (k e))) := fun _ hf =>
      L.entails_trans (wpOp_frame_l A lm envCtx cfg ab onExit hSysFrame R op env _) (wpOp_mono A lm envCtx cfg ab (fun _ _ h => h) op env fun _ => hf _)
    unfold wpOpConc; split
    · refine L.entails_trans C.fupd_frame_l (C.fupd_mono ?_); rw [L.sepConj_comm, L.sepExistsT_sepConj_left]
      refine L.sepExistsT_elim fun E => L.entails_trans ?_ (L.sepExistsT_intro _ E)
      rw [L.sepConj_comm]; exact L.entails_trans C.fupd_frame_l (C.fupd_mono (hIn _ fun _ => C.fupd_frame_l))
    · exact L.entails_trans C.fupd_frame_l (C.fupd_mono (hIn _ fun _ => C.fupd_frame_l))
  have hOpsF : ∀ (ops : List Op) env (k : List Val → Prop_),
      L.Entails (L.sepConj R (wpOpsConc A C lm envCtx cfg ab onExit ops env k))
        (wpOpsConc A C lm envCtx cfg ab onExit ops env fun e => L.sepConj R (k e)) := by
    intro ops; induction ops with
    | nil => intro _ _; exact L.entails_refl _
    | cons op _ ih => intro env k; exact L.entails_trans (hOpF op env _) (wpOpConc_mono A C lm envCtx cfg ab (fun _ _ h => h) op env fun e => ih e k)
  refine wpBlockConc_coind A C lm envCtx cfg fn ab _ _ onExit
    (fun b vs => L.sepConj R (wpBlockConc A C lm envCtx cfg fn ab post tailPost onExit b vs)) (fun b vs => ?_) fn.entry args
  refine L.entails_trans (IpmLogic.sepConj_mono_right R (wpBlockConc_unfold A C lm envCtx cfg fn ab post tailPost onExit b vs)) ?_
  unfold wpBlockConcStep; refine L.entails_trans C.fupd_frame_l (C.fupd_mono ?_)
  cases fn.blocks[b]? with
  | none => rw [L.sepConj_comm]; exact L.pure_sepConj_elim_left False.elim
  | some blk =>
      refine L.entails_trans (A.stepLeak_frame lm _ R _) (A.stepLeak_mono lm _ ?_)
      exact L.entails_trans (hOpsF blk.ops vs.reverse _)
        (wpOpsConc_mono A C lm envCtx cfg ab (fun _ _ h => h) blk.ops vs.reverse fun env' =>
          L.entails_trans C.fupd_frame_l (C.fupd_mono (L.entails_trans (wpTerm_frame_l A lm envCtx b _ post tailPost R blk.term env')
            (wpTerm_mono A lm envCtx b (fun _ _ => L.entails_trans (IpmLogic.sepConj_mono_left _ C.later_intro) C.later_sep)
              (fun _ => L.entails_refl _) (fun _ => L.entails_refl _) blk.term env'))))
end

/-! ## 2. Concurrent Whole-Program Call WP (`wpProgCallConcStep`, `wpProgCallConc`) -/
@[expose] def laterCallHandler {Prop_ : Type} {L : IpmLogic Prop_} (C : V4ConcLogic Prop_ L)
    (h : CallHandler Prop_) : CallHandler Prop_ := fun sym cc args k => C.later (h sym cc args k)
section
variable {Prop_ : Type} (A : V4Arch Prop_) (C : V4ConcLogic Prop_ A.logic) (lm : LeakModel)
  (P : MidProg) (ext : A.EnvCtx) (cfg : A.CallCfg)
  (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
/-- One concurrent call step over `P : MidProg` (handling `midAllocaRes` + `mf.abPred` as in `wpProgCallStep`). -/
@[expose] def wpProgCallConcStep (callRec : CallHandler Prop_) : CallHandler Prop_ := fun sym cc args k =>
  let L := A.logic
  C.fupd C.maskTop C.maskTop <| uninitBupd L <| match P.fns sym with
    | some mf => L.sepConj (L.pure (mf.cc = cc)) (L.sepForallT fun ab : AllocaId → BitVec 64 =>
        L.sepImp (L.pure (mf.abPred ab)) (L.sepImp (midAllocaRes L mf.fn.allocas ab)
          (uninitBupd L (wpFnConc (midArch A callRec) C lm ext cfg mf.fn ab
            (fun r => C.fupd C.maskTop C.maskTop (L.sepConj (midAllocaRes L mf.fn.allocas ab) (k r)))
            (fun r => C.fupd C.maskTop C.maskTop (L.sepConj (midAllocaRes L mf.fn.allocas ab) (k r))) onExit args))))
    | none => L.sepExistsT fun s : V4CallSpec Prop_ => L.sepConj (L.pure (A.hasCall ext sym cc s))
        (L.sepConj (s.pre args) (L.sepForallT fun r => L.sepImp (s.post args r) (k r)))
theorem wpProgCallConcStep_mono {c₁ c₂ : CallHandler Prop_} (hImp : CallHandlerLe A.logic c₁ c₂)
    {k₁ k₂ : List Val → Prop_} (hk : ∀ r, A.logic.Entails (k₁ r) (k₂ r)) (sym : SymId) (cc : CallConvId) (args : List Val) :
    A.logic.Entails (wpProgCallConcStep A C lm P ext cfg onExit c₁ sym cc args k₁) (wpProgCallConcStep A C lm P ext cfg onExit c₂ sym cc args k₂) := by
  let L := A.logic; letI : IpmLogic Prop_ := L; unfold wpProgCallConcStep; refine C.fupd_mono (uninitBupd_mono L ?_)
  cases P.fns sym with
  | some mf => exact IpmLogic.sepConj_mono_right _ (L.sepForallT_intro fun ab => L.entails_trans (L.sepForallT_elim _ ab)
      (L.sepImp_intro (L.entails_trans (IpmLogic.sepImp_mp _ _) (L.sepImp_intro (L.entails_trans (IpmLogic.sepImp_mp _ _)
        (uninitBupd_mono L (wpFnConc_of_call_imp A C lm cfg mf.fn ab onExit hImp ext (fun r => C.fupd_mono (IpmLogic.sepConj_mono_right _ (hk r)))
          (fun r => C.fupd_mono (IpmLogic.sepConj_mono_right _ (hk r))) args)))))))
  | none => exact sepCallSpec_mono_conc L (fun _ h => h) args hk
/-- Guarded coinductive concurrent whole-program call WP over `P : MidProg` (GFP under `C.later`). -/
@[expose] def wpProgCallConc : CallHandler Prop_ := fun sym cc args k =>
  A.logic.sepExistsT fun (Φ : CallHandler Prop_) => A.logic.sepConj (A.logic.pure (CallHandlerLe A.logic Φ
    (wpProgCallConcStep A C lm P ext cfg onExit (laterCallHandler C Φ)))) (Φ sym cc args k)
@[expose] def progArchConc : V4Arch Prop_ := midArch A (wpProgCallConc A C lm P ext cfg onExit)
@[expose] def progArchConcLater : V4Arch Prop_ := midArch A (laterCallHandler C (wpProgCallConc A C lm P ext cfg onExit))

theorem wpProgCallConc_coind (Φ : CallHandler Prop_)
    (hStep : CallHandlerLe A.logic Φ (wpProgCallConcStep A C lm P ext cfg onExit (laterCallHandler C Φ))) :
    CallHandlerLe A.logic Φ (wpProgCallConc A C lm P ext cfg onExit) := fun sym cc args k =>
  A.logic.entails_trans (A.logic.pure_sepConj_intro_left hStep (A.logic.entails_refl _))
    (A.logic.sepExistsT_intro (fun Ψ : CallHandler Prop_ => A.logic.sepConj (A.logic.pure
      (CallHandlerLe A.logic Ψ (wpProgCallConcStep A C lm P ext cfg onExit (laterCallHandler C Ψ)))) (Ψ sym cc args k)) Φ)
theorem wpProgCallConc_unfold : CallHandlerLe A.logic (wpProgCallConc A C lm P ext cfg onExit)
    (wpProgCallConcStep A C lm P ext cfg onExit (laterCallHandler C (wpProgCallConc A C lm P ext cfg onExit))) :=
  fun sym cc args k => A.logic.sepExistsT_elim fun Φ => A.logic.pure_sepConj_elim_left fun hStep =>
    A.logic.entails_trans (hStep sym cc args k) (wpProgCallConcStep_mono A C lm P ext cfg onExit
      (fun s c vs k' => C.later_mono (wpProgCallConc_coind A C lm P ext cfg onExit Φ hStep s c vs k')) (fun _ => A.logic.entails_refl _) sym cc args)
theorem wpProgCallConc_fold : CallHandlerLe A.logic
    (wpProgCallConcStep A C lm P ext cfg onExit (laterCallHandler C (wpProgCallConc A C lm P ext cfg onExit)))
    (wpProgCallConc A C lm P ext cfg onExit) :=
  wpProgCallConc_coind A C lm P ext cfg onExit _ (fun s c vs _ => wpProgCallConcStep_mono A C lm P ext cfg onExit
    (fun s' c' vs' k' => C.later_mono (wpProgCallConc_unfold A C lm P ext cfg onExit s' c' vs' k')) (fun _ => A.logic.entails_refl _) s c vs)
theorem wpProgCallConc_eq_step (sym : SymId) (cc : CallConvId) (args : List Val) (k : List Val → Prop_) :
    wpProgCallConc A C lm P ext cfg onExit sym cc args k =
      wpProgCallConcStep A C lm P ext cfg onExit (laterCallHandler C (wpProgCallConc A C lm P ext cfg onExit)) sym cc args k :=
  A.logic.entails_antisymm (wpProgCallConc_unfold A C lm P ext cfg onExit sym cc args k) (wpProgCallConc_fold A C lm P ext cfg onExit sym cc args k)
theorem wpProgCallConc_mono {sym : SymId} {cc : CallConvId} {args : List Val}
    {k₁ k₂ : List Val → Prop_} (hk : ∀ r, A.logic.Entails (k₁ r) (k₂ r)) :
    A.logic.Entails (wpProgCallConc A C lm P ext cfg onExit sym cc args k₁) (wpProgCallConc A C lm P ext cfg onExit sym cc args k₂) := by
  let L := A.logic; let W := wpProgCallConc A C lm P ext cfg onExit
  let Φ : CallHandler Prop_ := fun s c vs k => L.sepExistsT fun k₀ : List Val → Prop_ => L.sepConj (L.pure (∀ r, L.Entails (k₀ r) (k r))) (W s c vs k₀)
  have hIn : ∀ s c vs k₀ k, (∀ r, L.Entails (k₀ r) (k r)) → L.Entails (W s c vs k₀) (Φ s c vs k) := fun s c vs k₀ k hk' =>
    L.entails_trans (L.pure_sepConj_intro_left hk' (L.entails_refl _))
      (L.sepExistsT_intro (fun k₀' : List Val → Prop_ => L.sepConj (L.pure (∀ r, L.Entails (k₀' r) (k r))) (W s c vs k₀')) k₀)
  exact L.entails_trans (hIn sym cc args k₁ k₂ hk) (wpProgCallConc_coind A C lm P ext cfg onExit Φ
    (fun s c vs _ => L.sepExistsT_elim fun k₀ => L.pure_sepConj_elim_left fun hk₀ =>
      L.entails_trans (wpProgCallConc_unfold A C lm P ext cfg onExit s c vs k₀) (wpProgCallConcStep_mono A C lm P ext cfg onExit
        (fun s' c' vs' k' => C.later_mono (hIn s' c' vs' k' k' fun _ => L.entails_refl _)) hk₀ s c vs)) sym cc args k₂)

theorem wpProgCallConc_frame_l (hSysFrame : SyscallFrameHyp A lm cfg onExit)
    (sym : SymId) (cc : CallConvId) (args : List Val) (k : List Val → Prop_) (R : Prop_) :
    A.logic.Entails (A.logic.sepConj R (wpProgCallConc A C lm P ext cfg onExit sym cc args k))
      (wpProgCallConc A C lm P ext cfg onExit sym cc args fun r => A.logic.sepConj R (k r)) := by
  let L := A.logic; letI : IpmLogic Prop_ := L; let W := wpProgCallConc A C lm P ext cfg onExit
  have hStepF : ∀ callRec s c vs (k₀ : List Val → Prop_),
      L.Entails (L.sepConj R (wpProgCallConcStep A C lm P ext cfg onExit callRec s c vs k₀))
        (wpProgCallConcStep A C lm P ext cfg onExit callRec s c vs fun r => L.sepConj R (k₀ r)) := fun callRec s c vs k₀ => by
    unfold wpProgCallConcStep; refine L.entails_trans C.fupd_frame_l (C.fupd_mono (L.entails_trans (uninitBupd_frame_l L R _) (uninitBupd_mono L ?_)))
    cases P.fns s with
    | some mf =>
        rw [L.sepConj_comm, L.sepConj_assoc]; refine L.pure_sepConj_elim_left fun hCc => L.pure_sepConj_intro_left hCc ?_
        rw [L.sepConj_comm]; refine L.sepForallT_intro fun ab => L.entails_trans (IpmLogic.sepConj_mono_right R (L.sepForallT_elim _ ab))
          (L.sepImp_intro (by
            rw [L.sepConj_assoc]; refine L.entails_trans (IpmLogic.sepConj_mono_right R (IpmLogic.sepImp_mp _ _)) (L.sepImp_intro (by
              rw [L.sepConj_assoc]
              have hRet : ∀ r, L.Entails (L.sepConj R (C.fupd C.maskTop C.maskTop (L.sepConj (midAllocaRes L mf.fn.allocas ab) (k₀ r))))
                  (C.fupd C.maskTop C.maskTop (L.sepConj (midAllocaRes L mf.fn.allocas ab) (L.sepConj R (k₀ r)))) :=
                fun _ => L.entails_trans C.fupd_frame_l (C.fupd_mono (by rw [← L.sepConj_assoc, L.sepConj_comm R _, L.sepConj_assoc]; exact L.entails_refl _))
              exact L.entails_trans (IpmLogic.sepConj_mono_right R (IpmLogic.sepImp_mp _ _))
                (L.entails_trans (uninitBupd_frame_l L R _) (uninitBupd_mono L
                  (L.entails_trans (wpFnConc_frame_l (midArch A callRec) C lm cfg mf.fn ab onExit ext _ _ hSysFrame R vs)
                    (wpFnConc_mono (midArch A callRec) C lm ext cfg mf.fn ab hRet hRet (fun _ _ h => h) vs))))))))
    | none => exact sepCallSpec_frame_l L (A.hasCall ext s c) vs k₀ R
  let Φ : CallHandler Prop_ := fun s c vs k' => L.sepOr (W s c vs k') (L.sepExistsT fun k₀ : List Val → Prop_ =>
    L.sepConj (L.pure (∀ r, L.Entails (L.sepConj R (k₀ r)) (k' r))) (L.sepConj R (W s c vs k₀)))
  refine L.entails_trans (L.entails_trans (L.pure_sepConj_intro_left (fun _ => L.entails_refl _) (L.entails_refl _))
      (L.entails_trans (L.sepExistsT_intro (fun k₀ : List Val → Prop_ => L.sepConj
        (L.pure (∀ r, L.Entails (L.sepConj R (k₀ r)) (L.sepConj R (k r)))) (L.sepConj R (W sym cc args k₀))) k) (L.sepOr_intro_right _ _)))
    (wpProgCallConc_coind A C lm P ext cfg onExit Φ (fun s c vs _ => L.sepOr_elim
      (L.entails_trans (wpProgCallConc_unfold A C lm P ext cfg onExit s c vs _) (wpProgCallConcStep_mono A C lm P ext cfg onExit
        (fun _ _ _ _ => C.later_mono (L.sepOr_intro_left _ _)) (fun _ => L.entails_refl _) s c vs))
      (L.sepExistsT_elim fun k₀ => L.pure_sepConj_elim_left fun hp => L.entails_trans
        (IpmLogic.sepConj_mono_right R (wpProgCallConc_unfold A C lm P ext cfg onExit s c vs k₀)) (L.entails_trans (hStepF _ s c vs k₀)
          (wpProgCallConcStep_mono A C lm P ext cfg onExit (fun _ _ _ _ => C.later_mono (L.sepOr_intro_left _ _)) hp s c vs)))) sym cc args _)

theorem wpProgCallConc_fupd_left (sym : SymId) (cc : CallConvId) (args : List Val) (k : List Val → Prop_) :
    A.logic.Entails (C.fupd C.maskTop C.maskTop (wpProgCallConc A C lm P ext cfg onExit sym cc args k)) (wpProgCallConc A C lm P ext cfg onExit sym cc args k) :=
  A.logic.entails_trans (C.fupd_mono (wpProgCallConc_unfold A C lm P ext cfg onExit sym cc args k))
    (A.logic.entails_trans C.fupd_trans (wpProgCallConc_fold A C lm P ext cfg onExit sym cc args k))
theorem wpProgCallConc_bupd_elim (sym : SymId) (cc : CallConvId) (args : List Val) (k : List Val → Prop_) :
    A.logic.Entails (A.logic.bupd (wpProgCallConc A C lm P ext cfg onExit sym cc args k)) (wpProgCallConc A C lm P ext cfg onExit sym cc args k) :=
  A.logic.entails_trans C.bupd_fupd (wpProgCallConc_fupd_left A C lm P ext cfg onExit sym cc args k)
instance instElimBupdWpProgCallConc (sym : SymId) (cc : CallConvId) (args : List Val) (k : List Val → Prop_) :
    @ElimBupd Prop_ A.logic (wpProgCallConc A C lm P ext cfg onExit sym cc args k) :=
  @ElimBupd.mk Prop_ A.logic _ (wpProgCallConc_bupd_elim A C lm P ext cfg onExit sym cc args k)

/-! ## 3. Löb Induction, Sequential Embedding, Single-Function Lift, & External Spec Tables -/

/-- Full Iris Löb induction for `wpProgCallConc` (mutually recursive / looping functions). -/
theorem wpProgCallConc_loeb (Pre : CallHandler Prop_)
    (hStep : ∀ s c vs k, A.logic.Entails (A.logic.sepConj (C.later (A.logic.sepForallT fun s' =>
      A.logic.sepForallT fun c' => A.logic.sepForallT fun vs' => A.logic.sepForallT fun k' =>
        A.logic.sepImp (Pre s' c' vs' k') (wpProgCallConc A C lm P ext cfg onExit s' c' vs' k'))) (Pre s c vs k))
      (wpProgCallConc A C lm P ext cfg onExit s c vs k)) (sym : SymId) (cc : CallConvId) (args : List Val) (k : List Val → Prop_) :
    A.logic.Entails (Pre sym cc args k) (wpProgCallConc A C lm P ext cfg onExit sym cc args k) := by
  have hG := C.loeb (A.logic.sepForallT_intro fun s => A.logic.sepForallT_intro fun c =>
    A.logic.sepForallT_intro fun vs => A.logic.sepForallT_intro fun k' => A.logic.sepImp_intro (hStep s c vs k'))
  have hE := A.logic.sepImp_elim (A.logic.entails_trans hG (A.logic.entails_trans (A.logic.sepForallT_elim _ sym)
    (A.logic.entails_trans (A.logic.sepForallT_elim _ cc) (A.logic.entails_trans (A.logic.sepForallT_elim _ args) (A.logic.sepForallT_elim _ k)))))
  rwa [A.logic.emp_sepConj] at hE
/-- Coinductive Löb step rule: each `Pre` body may call back into `▷ (Pre ∨ wpProgCallConc)`. -/
theorem wpProgCallConc_loeb_step (Pre : CallHandler Prop_)
    (hStep : CallHandlerLe A.logic Pre (wpProgCallConcStep A C lm P ext cfg onExit
      (laterCallHandler C fun s c vs k => A.logic.sepOr (Pre s c vs k) (wpProgCallConc A C lm P ext cfg onExit s c vs k)))) :
    CallHandlerLe A.logic Pre (wpProgCallConc A C lm P ext cfg onExit) := fun sym cc args k =>
  A.logic.entails_trans (A.logic.sepOr_intro_left (Pre sym cc args k) _) (wpProgCallConc_coind A C lm P ext cfg onExit
    (fun s c vs k' => A.logic.sepOr (Pre s c vs k') (wpProgCallConc A C lm P ext cfg onExit s c vs k'))
    (fun s c vs k' => A.logic.sepOr_elim (hStep s c vs k') (A.logic.entails_trans (wpProgCallConc_unfold A C lm P ext cfg onExit s c vs k')
      (wpProgCallConcStep_mono A C lm P ext cfg onExit (fun _ _ _ _ => C.later_mono (A.logic.sepOr_intro_right _ _)) (fun _ => A.logic.entails_refl _) s c vs)))
    sym cc args k)
/-- Sound embedding of sequential terminating `wpProgCall` into concurrent `wpProgCallConc`. -/
theorem wpProgCall_to_wpProgCallConc :
    CallHandlerLe A.logic (wpProgCall A lm P ext cfg onExit) (wpProgCallConc A C lm P ext cfg onExit) := by
  let L := A.logic; letI : IpmLogic Prop_ := L
  refine wpProgCall_ind A lm P ext cfg onExit (wpProgCallConc A C lm P ext cfg onExit) fun sym cc args k => ?_
  refine L.entails_trans ?_ (wpProgCallConc_fold A C lm P ext cfg onExit sym cc args k)
  refine L.entails_trans ?_ (wpProgCallConcStep_mono A C lm P ext cfg onExit (fun _ _ _ _ => C.later_intro) (fun _ => L.entails_refl _) sym cc args)
  unfold wpProgCallStep wpProgCallConcStep; refine L.entails_trans ?_ C.fupd_intro; refine uninitBupd_mono L ?_
  cases P.fns sym with
  | some mf => exact IpmLogic.sepConj_mono_right _ (L.sepForallT_intro fun ab => L.entails_trans (L.sepForallT_elim _ ab)
      (L.sepImp_intro (L.entails_trans (IpmLogic.sepImp_mp _ _) (L.sepImp_intro (L.entails_trans (IpmLogic.sepImp_mp _ _)
        (uninitBupd_mono L (L.entails_trans (wpFnTerm_to_wpFnConc (progArchConc A C lm P ext cfg onExit) C lm ext cfg mf.fn ab _ _ onExit args)
          (wpFnConc_mono (progArchConc A C lm P ext cfg onExit) C lm ext cfg mf.fn ab (fun _ => C.bupd_fupd) (fun _ => C.bupd_fupd) (fun _ _ h => h) args))))))))
  | none => exact L.entails_refl _
/-- External concurrent call specification table (e.g., `spinlock`, `futex_wait`, `futex_wake`). -/
abbrev ConcSpecTable (Prop_ : Type) := SymId → CallConvId → V4CallSpec Prop_ → Prop
@[expose] def archWithConcSpecs (calleeConcSpec : ConcSpecTable Prop_) : V4Arch Prop_ :=
  { A with hasCall := fun ext sym cc spec => A.hasCall ext sym cc spec ∨ calleeConcSpec sym cc spec }
private theorem wpProgCallConc_withCall_mono (hc₁ hc₂ : A.EnvCtx → SymId → CallConvId → V4CallSpec Prop_ → Prop)
    (hCall : ∀ s c spec, hc₁ ext s c spec → hc₂ ext s c spec) :
    CallHandlerLe A.logic (wpProgCallConc (withCall A hc₁) C lm P ext cfg onExit) (wpProgCallConc (withCall A hc₂) C lm P ext cfg onExit) :=
  wpProgCallConc_coind (withCall A hc₂) C lm P ext cfg onExit _ fun sym cc args k => by
    refine A.logic.entails_trans (wpProgCallConc_unfold (withCall A hc₁) C lm P ext cfg onExit sym cc args k) ?_
    unfold wpProgCallConcStep; refine C.fupd_mono (uninitBupd_mono A.logic ?_)
    cases P.fns sym with
    | some _ => exact A.logic.entails_refl _
    | none => exact sepCallSpec_mono_conc A.logic (hCall sym cc) args fun _ => A.logic.entails_refl _
theorem wpProgCallConc_to_archWithConcSpecs (calleeConcSpec : ConcSpecTable Prop_) :
    CallHandlerLe A.logic (wpProgCallConc A C lm P ext cfg onExit) (wpProgCallConc (archWithConcSpecs A calleeConcSpec) C lm P ext cfg onExit) :=
  wpProgCallConc_withCall_mono A C lm P ext cfg onExit A.hasCall (archWithConcSpecs A calleeConcSpec).hasCall fun _ _ _ h => Or.inl h
theorem wpProgCallConc_discharge_table (calleeConcSpec : ConcSpecTable Prop_)
    (hValid : ∀ s c spec, calleeConcSpec s c spec → A.hasCall ext s c spec) :
    CallHandlerLe A.logic (wpProgCallConc (archWithConcSpecs A calleeConcSpec) C lm P ext cfg onExit) (wpProgCallConc A C lm P ext cfg onExit) :=
  wpProgCallConc_withCall_mono A C lm P ext cfg onExit (archWithConcSpecs A calleeConcSpec).hasCall A.hasCall fun s c spec h => h.elim id (hValid s c spec)
end

section
variable {Prop_ : Type} {A : V4Arch Prop_} {C : V4ConcLogic Prop_ A.logic} {lm : LeakModel}
  {P : MidProg} {ext : A.EnvCtx} {cfg : A.CallCfg}
  {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
/-- Single-function lift into `wpProgCallConc` with recursive calls guarded under `C.later`. -/
theorem wpProgCallConc_of_wpFnConc_later {sym : SymId} {cc : CallConvId} {mf : MidFn}
    {args : List Val} {Pre : Prop_} {k : List Val → Prop_} (hLookup : P.fns sym = some mf) (hCc : mf.cc = cc)
    (hBody : ∀ ab : AllocaId → BitVec 64, mf.abPred ab →
      A.logic.Entails (A.logic.sepConj Pre (midAllocaRes A.logic mf.fn.allocas ab))
        (wpFnConc (progArchConcLater A C lm P ext cfg onExit) C lm ext cfg mf.fn ab
          (fun r => C.fupd C.maskTop C.maskTop (A.logic.sepConj (midAllocaRes A.logic mf.fn.allocas ab) (k r)))
          (fun r => C.fupd C.maskTop C.maskTop (A.logic.sepConj (midAllocaRes A.logic mf.fn.allocas ab) (k r))) onExit args)) :
    A.logic.Entails Pre (wpProgCallConc A C lm P ext cfg onExit sym cc args k) := by
  refine A.logic.entails_trans ?_ (wpProgCallConc_fold A C lm P ext cfg onExit sym cc args k)
  unfold wpProgCallConcStep; refine A.logic.entails_trans ?_ C.fupd_intro
  refine A.logic.entails_trans ?_ (uninitBupd_intro A.logic _); rw [hLookup]
  refine A.logic.pure_sepConj_intro_left hCc (A.logic.sepForallT_intro fun ab => A.logic.sepImp_intro ?_)
  rw [A.logic.sepConj_comm]; exact A.logic.pure_sepConj_elim_left fun hab => A.logic.sepImp_intro (A.logic.entails_trans (hBody ab hab) (uninitBupd_intro A.logic _))
/-- Single-function lift into `wpProgCallConc` when the body calls callees via `wpProgCallConc`. -/
theorem wpProgCallConc_of_wpFnConc {sym : SymId} {cc : CallConvId} {mf : MidFn}
    {args : List Val} {Pre : Prop_} {k : List Val → Prop_} (hLookup : P.fns sym = some mf) (hCc : mf.cc = cc)
    (hBody : ∀ ab : AllocaId → BitVec 64, mf.abPred ab →
      A.logic.Entails (A.logic.sepConj Pre (midAllocaRes A.logic mf.fn.allocas ab))
        (wpFnConc (progArchConc A C lm P ext cfg onExit) C lm ext cfg mf.fn ab
          (fun r => C.fupd C.maskTop C.maskTop (A.logic.sepConj (midAllocaRes A.logic mf.fn.allocas ab) (k r)))
          (fun r => C.fupd C.maskTop C.maskTop (A.logic.sepConj (midAllocaRes A.logic mf.fn.allocas ab) (k r))) onExit args)) :
    A.logic.Entails Pre (wpProgCallConc A C lm P ext cfg onExit sym cc args k) :=
  wpProgCallConc_of_wpFnConc_later hLookup hCc fun ab hab => A.logic.entails_trans (hBody ab hab)
    (wpFnConc_of_call_imp A C lm cfg mf.fn ab onExit (fun _ _ _ _ => C.later_intro) ext (fun _ => A.logic.entails_refl _) (fun _ => A.logic.entails_refl _) args)
theorem wpProgCallConc_ext {sym : SymId} {cc : CallConvId} {args : List Val}
    {k : List Val → Prop_} {spec : V4CallSpec Prop_} (hNone : P.fns sym = none) (hExt : A.hasCall ext sym cc spec) :
    A.logic.Entails (A.logic.sepConj (spec.pre args) (A.logic.sepForallT fun r => A.logic.sepImp (spec.post args r) (k r)))
      (wpProgCallConc A C lm P ext cfg onExit sym cc args k) := by
  refine A.logic.entails_trans ?_ (wpProgCallConc_fold A C lm P ext cfg onExit sym cc args k)
  unfold wpProgCallConcStep; refine A.logic.entails_trans ?_ C.fupd_intro
  refine A.logic.entails_trans ?_ (uninitBupd_intro A.logic _); rw [hNone]
  exact A.logic.entails_trans (A.logic.pure_sepConj_intro_left hExt (A.logic.entails_refl _))
    (A.logic.sepExistsT_intro (fun s : V4CallSpec Prop_ => A.logic.sepConj (A.logic.pure (A.hasCall ext sym cc s))
      (A.logic.sepConj (s.pre args) (A.logic.sepForallT fun r => A.logic.sepImp (s.post args r) (k r)))) spec)
theorem wpProgCallConc_ext_table (calleeConcSpec : ConcSpecTable Prop_) {sym : SymId} {cc : CallConvId}
    {args : List Val} {k : List Val → Prop_} {spec : V4CallSpec Prop_} (hNone : P.fns sym = none) (hSpec : calleeConcSpec sym cc spec) :
    A.logic.Entails (A.logic.sepConj (spec.pre args) (A.logic.sepForallT fun r => A.logic.sepImp (spec.post args r) (k r)))
      (wpProgCallConc (archWithConcSpecs A calleeConcSpec) C lm P ext cfg onExit sym cc args k) :=
  wpProgCallConc_ext (A := archWithConcSpecs A calleeConcSpec) hNone (Or.inr hSpec)
/-- Universal call dispatch inside `wpOpsConc` for `midArch A callRec`. -/
theorem wpOpsConc_midCall {callRec : CallHandler Prop_} {ab : AllocaId → BitVec 64}
    {sym : SymId} {cc : CallConvId} {argVars : List VarId} {rest : List Op} {env : List Val} {k : List Val → Prop_} {Pre : Prop_}
    (hCall : A.logic.Entails Pre (callRec sym cc (envGetList env argVars) fun r =>
      wpOpsConc (midArch A callRec) C lm ext cfg ab onExit rest (r.reverse ++ env) k)) :
    A.logic.Entails Pre (wpOpsConc (midArch A callRec) C lm ext cfg ab onExit (.call sym cc argVars :: rest) env k) := by
  let L := A.logic; letI : IpmLogic Prop_ := L
  simp only [wpOpsConc, wpOpConc, Op.isAtomic, Bool.false_eq_true, ↓reduceIte, wpOp, midArch]
  refine L.entails_trans ?_ C.fupd_intro
  let spec : V4CallSpec Prop_ := V4CallSpec.mk cc
    (fun vs => callRec sym cc vs fun r => wpOpsConc (midArch A callRec) C lm ext cfg ab onExit rest (r.reverse ++ env) k)
    (fun _ r => wpOpsConc (midArch A callRec) C lm ext cfg ab onExit rest (r.reverse ++ env) k)
  refine L.entails_trans ?_ (L.sepExistsT_intro _ spec)
  exact L.pure_sepConj_intro_left (fun _ => L.entails_refl _) (L.entails_trans (by rw [L.sepConj_emp]; exact L.entails_refl _)
    (L.sepConj_mono hCall (L.sepForallT_intro fun _ => L.sepImp_intro (by rw [L.emp_sepConj]; exact C.fupd_intro))))
end

end ProofLib.Core.V5
