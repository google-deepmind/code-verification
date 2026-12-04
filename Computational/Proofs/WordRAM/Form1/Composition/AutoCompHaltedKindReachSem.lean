/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`mkKindSubprogramsHaltedClamped` in exported statements)
public import Computational.Proofs.E2E.Dsl.KindRedHaltedInst
-- proof-setup: allow-public-import (`onlineClampedBudget` in exported signatures)
public import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind
-- proof-setup: allow-public-import (`KSupp`, `KSuppNF` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp
-- proof-setup: allow-public-import (`compKindAnsPred`, `KSuppNF.query_keyInd` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppAns
-- proof-setup: allow-public-import (`KindReachSem`, `kindReachShp` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachSplit
-- proof-setup: allow-public-import (exported signature dependency)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr  -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.MacroLift
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindCore
import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindMirror
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppMono
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase

/-!
# Consolidated ReachSem Frame, Glue, & ArmSemMisc Certificates (`AutoCompHaltedKindReachSem`)

Untrusted, proofs only (`std3`). Consolidated internal support module.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindReachSem

open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch (atomicSmQT atomicSmRT)
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (drvBitE drvTy
  finishStartSpkHaltedClampedE liftE2EExpr liftLet1E mirrorClampedBodyE mirrorClampedE sessHTy)
open Computational.Proofs.E2E.Dsl.KindRedHalted (kindHandleHalted)
open Computational.Proofs.E2E.Dsl.KindRedHaltedInst (HaltedLocalSmKindStepInst
  mkKindSubprogramsHaltedClamped)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (eq_of_mem_gsupp_retW)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (exprOps_renameM)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindCore (exprOps_mono)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindMirror (mirBody_eval_rest
  mirBody_noOps)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp (KESuppNF KSupp KSuppNF
  KSuppNF.and KSuppNF.bind KSuppNF.caseSum_pure KSuppNF.conseq KSuppNF.ret_pure)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppAns (KSuppNF.query_keyInd)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppMono (KSuppNF.caseOpt_gen
  KSuppNF.ite_gen KSuppNF.sample_pure)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachSplit (KindAnsSemSm
  KindReachSem kindReachShp kindReach_iff)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (lowerKindC lowerKindC_ret
  lowerKindE_pure pureifyExpr_eval)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KindReach ghostSnapWFW_mono)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsPureE2EOp)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envHd_cons envTl envTl_cons)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.MainSecurity (BitCodec RAMWordWindow)
open _root_.ReductionDsl (Comp Env Expr Ty atomicE2EOps atomicSig e2eKeyIndTargetIface keyIndRdec)
open _root_.SignalPqxdh (QueryBudget Setup)

section S_ReachSemFrame

/-! ## §1. `KindReach` at `b_on = onlineClampedBudget b` versus `b` -/

/-- `KindReach` depends on the budget only through `min b.q_on b.q_total`. -/
theorem kindReach_budget_congr {S : Setup} {ℓ nIO : ℕ} {b b' : QueryBudget} {qStart qTot : ℕ}
    {Pt : Type} [BitCodec Pt] (m : ℕ)
    (s : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote)
    (h : min b.q_on b.q_total = min b'.q_on b'.q_total) :
    KindReach S ℓ nIO b qStart qTot m s ↔ KindReach S ℓ nIO b' qStart qTot m s := by
  unfold KindReach
  rw [h]

/-- `min b_on.q_on b_on.q_total = min b.q_on b.q_total` at `b_on := onlineClampedBudget b`. -/
theorem onlineClampedBudget_min (b : QueryBudget) :
    min (onlineClampedBudget b).q_on (onlineClampedBudget b).q_total = min b.q_on b.q_total := by
  show min b.q_on (min b.q_on b.q_total) = min b.q_on b.q_total
  rw [← Nat.min_assoc, Nat.min_self]

/-- **`KindReach` at `b_on` is `KindReach` at `b`.** -/
theorem kindReach_bOn_iff {S : Setup} {ℓ nIO : ℕ} {b : QueryBudget} {qStart qTot : ℕ}
    {Pt : Type} [BitCodec Pt] (m : ℕ)
    (s : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote) :
    KindReach S ℓ nIO (onlineClampedBudget b) qStart qTot m s ↔
      KindReach S ℓ nIO b qStart qTot m s :=
  kindReach_budget_congr m s (onlineClampedBudget_min b)

/-! ## §2. Guarded support of a lowered pure `ret` -/

section Supp

variable {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt} {hw : 0 < w}
  {A : AnsPred (compKindIface S ℓ Pt MP w hw)}

/-- The guarded wire support of `lowerKindC (.ret e)` for pure `e` is `{e.eval ρ}`. -/
theorem mem_gsupp_lowerKindC_ret_pure {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t)
    (hpure : ExprOps IsPureE2EOp e) {ρ : Env Γ} {y : t.denote}
    (hy : y ∈ gsupp (compKindIface S ℓ Pt MP w hw) A
      (wireEval (lowerKindC S ℓ MP w hw (.ret e)) ρ)) :
    y = e.eval ρ := by
  rw [lowerKindC_ret, lowerKindE_pure S ℓ MP w hw e hpure] at hy
  rw [eq_of_mem_gsupp_retW A hy, pureifyExpr_eval]

/-- **`KSupp` for a pure `ret`.** If `P ρ` implies `R ρ (e.eval ρ)`, then every guarded support
point of `lowerKindC (.ret e)` satisfies `R`. -/
theorem ksupp_ret_pure {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t)
    (hpure : ExprOps IsPureE2EOp e) {P : Env Γ → Prop} {R : Env Γ → t.denote → Prop}
    (h : ∀ ρ, P ρ → R ρ (e.eval ρ)) :
    ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      ∀ y ∈ gsupp (compKindIface S ℓ Pt MP w hw) A
        (wireEval (lowerKindC S ℓ MP w hw (.ret e)) ρ), R ρ y := by
  intro ρ hP _ y hy
  rw [mem_gsupp_lowerKindC_ret_pure e hpure hy]
  exact h ρ hP

end Supp

/-! ## §3. No-op arms (`m + 1 ↦ m` frame) -/

section Noop

variable {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt} {hw : 0 < w}
  {A : AnsPred (compKindIface S ℓ Pt MP w hw)}

/-- Context of the `caseOpt` on `prepStartSpkE` in `kindStartStepHaltedC`:
`((σ, sess), sid) :: Γ'`. -/
abbrev prepCtx (S : Setup) (ℓ : ℕ) (Pt : Type) (Γ' : List (Ty (atomicSig ℓ Pt))) :
    List (Ty (atomicSig ℓ Pt)) :=
  .prod (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)))
    (_root_.ReductionDsl.sidT (ℓ := ℓ) (Pt := Pt) S) :: Γ'

/-- **`kiQueryOk = false` no-op** (generic `Inv`): the arm
`.ret (.pair (.inl (.inl (.inl .unit))) .v2)` of `kindHandleHalted`, in context
`a :: b :: (σ, sess) :: Γ'`, keeps the state `ρ.get (.succ (.succ .zero))` unchanged. -/
theorem kiQueryOkFalse_noop {a c : Ty (atomicSig ℓ Pt)} {Γ' : List (Ty (atomicSig ℓ Pt))}
    {r : Ty (atomicSig ℓ Pt)} (ret0 : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (a :: c :: .prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)) :: Γ') r)
    (hret0 : ExprOps IsPureE2EOp ret0)
    (Inv : ℕ → (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote → Prop)
    (hmono : ∀ m s, Inv (m + 1) s → Inv m s) (m : ℕ)
    {P : Env (a :: c :: .prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)) :: Γ') → Prop}
    (hP : ∀ ρ, P ρ → Inv (m + 1) (ρ.get (.succ (.succ .zero)))) :
    ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      ∀ y ∈ gsupp (compKindIface S ℓ Pt MP w hw) A
        (wireEval (lowerKindC S ℓ MP w hw
          (.ret (.pair ret0 .v2) :
            _root_.ReductionDsl.Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
              (_root_.ReductionDsl.e2eKeyIndTargetIface S ℓ Pt)
              (a :: c :: .prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)) :: Γ')
              (.prod r (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)))))) ρ),
        Inv m y.2 :=
  ksupp_ret_pure (.pair ret0 .v2) (by simpa [ExprOps, Expr.v2] using hret0) fun ρ hp => hmono m _ (hP ρ hp)

end Noop

end S_ReachSemFrame

section S_ReachSemGlue

/-! ## §1. Monotone frame for `KindReachSem` -/

section Frame

variable {S : Setup} {ℓ : ℕ} {b : QueryBudget} {qStart qTot : ℕ} {Pt : Type}

/-- `KindReachSem` is antitone in the remaining count. -/
theorem kindReachSem_mono {m₁ m₂ : ℕ}
    {s : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote}
    (h : KindReachSem S ℓ b qStart qTot m₁ s) (hm : m₂ ≤ m₁) :
    KindReachSem S ℓ b qStart qTot m₂ s := by
  obtain ⟨hm1, hgs, hlen, htr⟩ := h
  have hk : qTot - m₁ ≤ qTot - m₂ := Nat.sub_le_sub_left hm qTot
  exact ⟨hm.trans hm1,
    fun d hd gs hgs0 => ⟨ghostSnapWFW_mono hk (hgs d hd gs hgs0).1,
      ghostSnapWFW_mono hk (hgs d hd gs hgs0).2⟩, hlen, htr⟩

/-- **Non-DR-arm frame** `m + 1 ↦ m`: `k` grows by one; the lists and clause 5 are unchanged. -/
theorem kindReachSem_succ {m : ℕ} {s : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote}
    (h : KindReachSem S ℓ b qStart qTot (m + 1) s) : KindReachSem S ℓ b qStart qTot m s :=
  kindReachSem_mono h (Nat.le_succ m)

end Frame

/-! ## §2. NF no-op frames -/

section Noop

variable {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt} {hw : 0 < w}
  {A : AnsPred (compKindIface S ℓ Pt MP w hw)}

/-- **`prepNone_noop_nf`** (generic antitone `Inv`): NF form of
`prepNone_noop`. -/
theorem prepNone_noop_nf {Γ' : List (Ty (atomicSig ℓ Pt))}
    (Inv : ℕ → (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote → Prop)
    (hmono : ∀ m s, Inv (m + 1) s → Inv m s) (m : ℕ)
    {P : Env (prepCtx S ℓ Pt Γ') → Prop}
    (hP : ∀ ρ, P ρ → Inv (m + 1) (ρ.get .zero).1) :
    KSuppNF S ℓ MP w hw A P
      (Comp.ret (I := e2eKeyIndTargetIface S ℓ Pt)
        (.pair .none (.fst .v0) : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
          (prepCtx S ℓ Pt Γ') (.prod (.opt .nat) (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))))))
      (fun _ y => Inv m y.2) :=
  KSuppNF.ret_pure _ (by simp [ExprOps, Expr.v0]) fun ρ hp => hmono m _ (hP ρ hp)

/-- `prepNone_noop_nf` at `Inv := KindReachSem`. -/
theorem prepNone_noop_kindReachSem {Γ' : List (Ty (atomicSig ℓ Pt))} {b : QueryBudget}
    {qStart qTot : ℕ} (m : ℕ) {P : Env (prepCtx S ℓ Pt Γ') → Prop}
    (hP : ∀ ρ, P ρ → KindReachSem S ℓ b qStart qTot (m + 1) (ρ.get .zero).1) :
    KSuppNF S ℓ MP w hw A P
      (Comp.ret (I := e2eKeyIndTargetIface S ℓ Pt)
        (.pair .none (.fst .v0) : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
          (prepCtx S ℓ Pt Γ') (.prod (.opt .nat) (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))))))
      (fun _ y => KindReachSem S ℓ b qStart qTot m y.2) :=
  prepNone_noop_nf (KindReachSem S ℓ b qStart qTot) (fun _ _ h => kindReachSem_succ h) m hP

/-- **`kiQueryOkFalse_noop_nf`** (generic antitone `Inv`): NF form of
`kiQueryOkFalse_noop`. -/
theorem kiQueryOkFalse_noop_nf {a c : Ty (atomicSig ℓ Pt)} {Γ' : List (Ty (atomicSig ℓ Pt))}
    {r : Ty (atomicSig ℓ Pt)}
    (ret0 : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (a :: c :: .prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)) :: Γ') r)
    (hret0 : ExprOps IsPureE2EOp ret0)
    (Inv : ℕ → (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote → Prop)
    (hmono : ∀ m s, Inv (m + 1) s → Inv m s) (m : ℕ)
    {P : Env (a :: c :: .prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)) :: Γ') → Prop}
    (hP : ∀ ρ, P ρ → Inv (m + 1) (ρ.get (.succ (.succ .zero)))) :
    KSuppNF S ℓ MP w hw A P
      (Comp.ret (I := e2eKeyIndTargetIface S ℓ Pt) (.pair ret0 .v2))
      (fun _ y => Inv m y.2) :=
  KSuppNF.ret_pure (.pair ret0 .v2) (by simpa [ExprOps, Expr.v2] using hret0)
    fun ρ hp => hmono m _ (hP ρ hp)

end Noop

end S_ReachSemGlue

section S_ArmSemMisc

/-- Handle answer semantics: `KindAnsSemSm` on the `sm` arm, `True` on the `ki` / `fs` arms. -/
@[expose] def KindAnsSemH (S : Setup) (ℓ : ℕ) {Pt : Type} (qTot m : ℕ) :
    ((CryptoVerification.E2E.e2eTargetGameCodec S ℓ Pt).R).denote → Prop
  | .inl _ => True
  | .inr a => KindAnsSemSm ℓ qTot m a

/-- Context of the `finishStartSpkHaltedC` call inside `kindStartStepHaltedC`:
`ac :: kr2 :: kr1 :: (idx, rcv) :: ((σ, sess), sid) :: Γ'` (= P3's `finishStartCtx`). -/
abbrev fsCtx (S : Setup) (ℓ : ℕ) (Pt : Type) (Γ' : List (Ty (atomicSig ℓ Pt))) :
    List (Ty (atomicSig ℓ Pt)) :=
  _root_.ReductionDsl.BV256 (ℓ := ℓ) (Pt := Pt) ::
    _root_.ReductionDsl.keyIndRT (ℓ := ℓ) (Pt := Pt) ::
    _root_.ReductionDsl.keyIndRT (ℓ := ℓ) (Pt := Pt) ::
    .prod (_root_.ReductionDsl.FinT (ℓ := ℓ) (Pt := Pt) S.N_id)
      (_root_.ReductionDsl.FinT (ℓ := ℓ) (Pt := Pt) S.N_recv) ::
    .prod (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)))
      (_root_.ReductionDsl.sidT (ℓ := ℓ) (Pt := Pt) S) :: Γ'

/-- Context of the DR-step call inside `kindHandleHalted`: `(idx, sq) :: (σ, sess) :: Γ'`
(= P3's `haltedStepCtx`). -/
abbrev stCtx (S : Setup) (ℓ : ℕ) (Pt : Type) (Γ' : List (Ty (atomicSig ℓ Pt))) :
    List (Ty (atomicSig ℓ Pt)) :=
  .prod .nat (atomicSmQT ℓ Pt) :: .prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)) :: Γ'

variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
  {MP : ModelPrimArgs ℓ Pt} {hw : 0 < w}

omit [BitCodec Pt] [Inhabited Pt] [Zero Pt] in
/-- `mirrorClampedE` over pure arguments is pure (its body is op-free). -/
theorem mirrorClampedE_pure (b : QueryBudget) {Γ : List (Ty (atomicSig ℓ Pt))}
    (σE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (drvTy S ℓ Pt))
    (kqE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (_root_.ReductionDsl.keyIndQT (ℓ := ℓ) (Pt := Pt) S))
    (krE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (_root_.ReductionDsl.keyIndRT (ℓ := ℓ) (Pt := Pt)))
    (hσ : ExprOps IsPureE2EOp σE) (hkq : ExprOps IsPureE2EOp kqE)
    (hkr : ExprOps IsPureE2EOp krE) :
    ExprOps IsPureE2EOp (mirrorClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C)
      (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) b σE kqE krE) := by
  have h0 := mirBody_noOps (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
    (decT := MP.sp.decT) (encT := MP.sp.encT) S b
  simp only [mirrorClampedE, liftLet1E, _root_.ReductionDsl.Expr.wkTop1, ExprOps, exprOps_renameM]
  exact ⟨⟨hσ, hkq, hkr⟩, exprOps_mono (fun _ hf => hf.elim) _ h0⟩

omit [BitCodec Pt] [Inhabited Pt] [Zero Pt] in
/-- `mirrorClampedE` leaves the driver-state tail `.2.2.2` untouched. -/
theorem mirrorClampedE_rest (b : QueryBudget) {Γ : List (Ty (atomicSig ℓ Pt))}
    (σE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (drvTy S ℓ Pt))
    (kqE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (_root_.ReductionDsl.keyIndQT (ℓ := ℓ) (Pt := Pt) S))
    (krE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (_root_.ReductionDsl.keyIndRT (ℓ := ℓ) (Pt := Pt))) (ρ : Env Γ) :
    ((mirrorClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C)
      (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) b σE kqE krE).eval ρ).2.2.2 =
      (σE.eval ρ).2.2.2 := by
  have hev : (mirrorClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C)
      (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) b σE kqE krE).eval ρ =
      (liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
        (encT := MP.sp.encT) (mirrorClampedBodyE (ℓ := ℓ) S b)).eval
        (Env.cons (σE.eval ρ, (kqE.eval ρ, krE.eval ρ)) Env.nil) := by
    simp only [mirrorClampedE, liftLet1E, Expr.eval]
    exact _root_.ReductionDsl.Expr.wkTop1_eval _ _ _
  rw [hev]
  exact mirBody_eval_rest (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
    (decT := MP.sp.decT) (encT := MP.sp.encT) S b _

omit [BitCodec Pt] [Inhabited Pt] [Zero Pt] in
/-- `KindReachSem` reads only the driver tail `.1.2.2.2` and the session list `.2`. -/
theorem kindReachSem_of_rest {b : QueryBudget} {qStart qTot m : ℕ}
    {s s' : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote}
    (h : KindReachSem S ℓ b qStart qTot (m + 1) s) (h1 : s'.1.2.2.2 = s.1.2.2.2)
    (h2 : s'.2 = s.2) : KindReachSem S ℓ b qStart qTot m s' := by
  have h' := kindReachSem_succ h
  unfold KindReachSem at h' ⊢
  rw [h1, h2]
  exact h'

omit [Inhabited Pt] [Zero Pt] in
/-- **`kindHandleSemNF`**: NF semantic triple of the whole halted handle. -/
theorem kindHandleSemNF
    {TrackInv : ℕ → Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge.KemFailSessionTrack MP.sp.C.F
      _root_.CryptoVerification.E2E.Bytes → Prop}
    (smStep : HaltedLocalSmKindStepInst S ℓ Pt MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
      TrackInv)
    (b bOn bH : QueryBudget) (qStart qDR qep qTot m : ℕ)
    (Qh : ((CryptoVerification.E2E.e2eTargetGameCodec S ℓ Pt).Q).denote → Prop)
    (hbOn : bOn.q_total ≤ min b.q_on b.q_total)
    (hFin : bOn.q_total ≤ min b.q_on b.q_total → ∀ Γ' : List (Ty (atomicSig ℓ Pt)),
      KESuppNF S ℓ MP w hw (compKindAnsPred S ℓ Pt MP w hw cap) (Γ := fsCtx S ℓ Pt Γ')
        (fun ρ => m < qTot ∧
          KindReachSem S ℓ b qStart qTot (m + 1) (ρ.get (.succ (.succ (.succ (.succ .zero))))).1 ∧
          (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) (ρ.get (.succ .zero)))).length ≤ cap ∧
          (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt)
            (ρ.get (.succ (.succ .zero))))).length ≤ cap)
        (finishStartSpkHaltedClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C)
          (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) bOn qStart
          (.some (drvBitE (.fst (.fst .v4)))) (.fst .v4) (.snd .v4) .v2 .v1 .v0)
        (fun _ y => KindReachSem S ℓ b qStart qTot m y.2))
    (hStep : ∀ Γ' : List (Ty (atomicSig ℓ Pt)),
      KSuppNF S ℓ MP w hw (compKindAnsPred S ℓ Pt MP w hw cap) (Γ := stCtx S ℓ Pt Γ')
        (fun ρ => m < qTot ∧ KindReachSem S ℓ b qStart qTot (m + 1) (ρ.get (.succ .zero)) ∧
          Qh (.inr (ρ.get .zero)))
        (smStep.stepC bH qStart qDR qep .v1 (.fst .v0) (.snd .v0))
        (fun _ y => KindReachSem S ℓ b qStart qTot m y.2))
    (hStepAns : ∀ Γ' : List (Ty (atomicSig ℓ Pt)),
      KSuppNF S ℓ MP w hw (compKindAnsPred S ℓ Pt MP w hw cap) (Γ := stCtx S ℓ Pt Γ')
        (fun ρ => m < qTot ∧ KindReachSem S ℓ b qStart qTot (m + 1) (ρ.get (.succ .zero)) ∧
          Qh (.inr (ρ.get .zero)))
        (smStep.stepC bH qStart qDR qep .v1 (.fst .v0) (.snd .v0))
        (fun _ y => KindAnsSemSm ℓ qTot m y.1)) :
    KSuppNF S ℓ MP w hw (compKindAnsPred S ℓ Pt MP w hw cap)
      (fun ρ => m < qTot ∧ KindReachSem S ℓ b qStart qTot (m + 1) (ρ.get .zero) ∧
        Qh (ρ.get (.succ .zero)))
      (kindHandleHalted (mkKindSubprogramsHaltedClamped smStep bOn) bH qStart qDR qep)
      (fun _ y => KindAnsSemH S ℓ qTot m y.1 ∧ KindReachSem S ℓ b qStart qTot m y.2) := by
  dsimp only [kindHandleHalted, Computational.Proofs.E2E.Dsl.KindRedHalted.kindStartStepHaltedC,
    mkKindSubprogramsHaltedClamped]
  refine KSuppNF.caseSum_pure _ (by simp [ExprOps, Expr.v1]) ?_ ?_
  · refine KSuppNF.caseSum_pure _ (by simp [ExprOps, Expr.v0]) ?_ ?_
    · -- `ki` arm
      refine KSuppNF.ite_gen _ ?_ ?_
      · refine KSuppNF.bind (KSuppNF.query_keyInd (R := fun _ _ => True) _
          (by simp [ExprOps, Expr.v0]) fun _ _ _ _ => trivial) ?_
        refine KSuppNF.ret_pure _ ?_ ?_
        · simp only [ExprOps, Expr.v0, Expr.v1, Expr.v3, true_and, and_true]
          exact mirrorClampedE_pure _ _ _ _ (by simp [ExprOps]) (by simp [ExprOps]) (by simp [ExprOps])
        · intro ρ hp
          rcases ρ with _ | ⟨kr, _ | ⟨kq, _ | ⟨qL, _ | ⟨σH, _ | ⟨q, _⟩⟩⟩⟩⟩
          simp only [envTl_cons, envHd_cons] at hp
          refine ⟨trivial, kindReachSem_of_rest hp.1.1.1.2.1 ?_ rfl⟩
          exact mirrorClampedE_rest _ _ _ _ _
      · refine KSuppNF.ret_pure _ (by simp [ExprOps, Expr.v2]) ?_
        intro ρ hp
        rcases ρ with _ | ⟨kq, _ | ⟨qL, _ | ⟨σH, _ | ⟨q, _⟩⟩⟩⟩
        simp only [envTl_cons, envHd_cons] at hp
        exact ⟨trivial, kindReachSem_succ hp.1.1.2.1⟩
    · -- `fs` arm
      refine KSuppNF.bind (Ra := fun _ (y : (Ty.prod (.opt .nat) (Ty.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)))).denote) =>
          KindReachSem S ℓ b qStart qTot m y.2) ?_
        (KSuppNF.ret_pure _ (by simp [ExprOps, Expr.v0]) fun ρ hp => by
          rcases ρ with _ | ⟨y, ρ⟩
          exact ⟨trivial, hp.2⟩)
      refine KSuppNF.bind (Ra := fun _ (y : (Ty.prod (Ty.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)))
          (_root_.ReductionDsl.sidT (ℓ := ℓ) (Pt := Pt) S)).denote) =>
          m < qTot ∧ KindReachSem S ℓ b qStart qTot (m + 1) y.1)
        (KSuppNF.ret_pure _ (by simp [ExprOps, Expr.v0, Expr.v2]) ?_) ?_
      · intro ρ hp
        rcases ρ with _ | ⟨sid, _ | ⟨qL, _ | ⟨σH, _ | ⟨q, _⟩⟩⟩⟩
        simp only [envTl_cons, envHd_cons] at hp
        exact ⟨hp.1.1.1, hp.1.1.2.1⟩
      refine KSuppNF.caseOpt_gen _ ?_ ?_
      · exact prepNone_noop_kindReachSem m fun ρ hp => by
          rcases ρ with _ | ⟨pr, ρ⟩
          simp only [envTl_cons, envHd_cons] at hp
          exact hp.2.2
      · refine KSuppNF.bind (KSuppNF.query_keyInd
          (R := fun _ y => (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) y)).length ≤ cap) _
          (by simp [Computational.Proofs.E2E.Dsl.KindRedHalted.mkAtomicTestSessionE, ExprOps,
            Expr.v1]) fun _ _ _ hy => hy) ?_
        refine KSuppNF.ite_gen _ ?_ ?_
        · refine KSuppNF.bind (KSuppNF.query_keyInd
            (R := fun _ y => (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) y)).length ≤ cap) _
            (by simp [Computational.Proofs.E2E.Dsl.KindRedHalted.mkAtomicRevealSpkSkE, ExprOps,
              Expr.v1]) fun _ _ _ hy => hy) ?_
          refine KSuppNF.bind (KSuppNF.sample_pure (R := fun _ _ => True) _ _
            (by simp [ExprOps]) fun _ _ _ _ => trivial) ?_
          refine (hFin hbOn _).conseq ?_ fun _ _ _ h => h
          intro ρ hp
          rcases ρ with _ | ⟨ac, _ | ⟨kr2, _ | ⟨kr1, _ | ⟨idx, _ | ⟨pr, ρ⟩⟩⟩⟩⟩
          exact ⟨hp.1.1.1.2.1, hp.1.1.1.2.2, hp.1.2, hp.1.1.2⟩
        · refine KSuppNF.ret_pure _ (by simp [ExprOps, Expr.v2]) ?_
          intro ρ hp
          rcases ρ with _ | ⟨kr1, _ | ⟨idx, _ | ⟨pr, ρ⟩⟩⟩
          exact kindReachSem_succ hp.1.2.2
  · -- DR arm
    refine KSuppNF.bind
      (Ra := fun _ (y : (Ty.prod (atomicSmRT ℓ Pt) (Ty.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)))).denote) =>
        KindReachSem S ℓ b qStart qTot m y.2 ∧ KindAnsSemSm ℓ qTot m y.1)
      (((hStep _).and (hStepAns _)).conseq ?_ fun _ _ _ h => h)
      (KSuppNF.ret_pure _ (by simp [ExprOps, Expr.v0]) fun ρ hp => by
        rcases ρ with _ | ⟨y, ρ⟩
        exact ⟨hp.2.2, hp.2.1⟩)
    intro ρ hp
    rcases ρ with _ | ⟨qR, _ | ⟨σH, _ | ⟨q, _⟩⟩⟩
    simp only [envTl_cons, envHd_cons] at hp
    obtain ⟨⟨hm, hR, hQ⟩, hq⟩ := hp
    refine ⟨hm, hR, ?_⟩
    have hq' : q = Sum.inr qR := hq
    have hQ' : Qh q := hQ
    rw [hq'] at hQ'
    exact hQ'

end S_ArmSemMisc

end Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindReachSem
