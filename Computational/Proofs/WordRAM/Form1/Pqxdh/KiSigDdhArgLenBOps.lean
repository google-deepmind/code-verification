/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.KiSigDdhArgLenCtx  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst
import Computational.Proofs.WordRAM.Form1.Pqxdh.Link
import Computational.Proofs.WordRAM.Form1.LeafAllWalk

/-!
# Static & context-aware argument-length checks (`compArgsIn`) for the hoisted `KeyInd` `sig` / `gdh` programs

Untrusted, proof-side only.

Establishes `compQFit A (sigDdhPullQ (AuthSigDdhArgLen (2 ^ 18)))` (`compArgsIn`) for every phase
of `sigKeyInd1KeyKindAtomicProgH` and `fgKeyInd1KeyGapDhKindAtomicProgH` (at the constant
`N = 2 ^ 18 = 262,144` bytes; real max query message is `1,569` bytes, `167×` headroom):

* **Unconditional `compQB (2 ^ 18) = true` (query-local, no hypotheses at all):**
  `sig.init`, `sig.finish`, `gdh.init`, `gdh.finish`, and **11 / 14** handle arms of both `sig`
  and `gdh` (every arm except `genSPK`, `initiateOPK`, and `initiateNoOPK`).
* **Arm 3 (`genSPK`, both `sig` and `gdh`):** checked via `compCheckLB (2 ^ 18)` against
  `keyIndSigDdhAnsLB (2 ^ 18 - 1) (2 ^ 18 - 1)` (discharged **unconditionally** from the native
  answer guard `keyIndNativeSigDdhAns cap` whenever `cap / 9 ≤ 2 ^ 18 - 1`, e.g. `keyIndAnsCap =
  4 * 2 ^ 15 = 131,072` giving `≤ 14,563 ≤ 262,143` — `18×` slack!) and the single state key-length
  bound (`sigTargetPk s ≤ 2 ^ 18 - 1` / `gdhTargetV s ≤ 2 ^ 18 - 1`).
* **Arms 5–6 (`initiateOPK` / `initiateNoOPK`, both `sig` and `gdh`):** checked via
  `compCheckLB (2 ^ 18)` parameterized ONLY on `keyIndQBundleLen S (2 ^ 18 - 1) (2 ^ 18 - 1) q`
  (the two bundle key fields `buSpkB` and `buPqspkB`, pre-B5 `pbytesTakeK 32/1568` clamps).

Also exports lifted `pqSigDdhToAuthC` variants (`*_toAuth_compArgsIn`) and `N`-monotone variants
for any `N ≥ 2 ^ 18`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.KiSigDdhArgLenBOps

open _root_.ReductionDsl (Comp Env Expr Ty Var pqAtomicOps pqAtomicSig pqSigAndDdhIface
  pqKeyIndCodec)
open _root_.SignalPqxdh (QueryBudget Setup)
open _root_.SignalPqxdh.Costed (PB pqAuthSigAndDdhIface)
open Computational.Proofs.SignalPqxdh.AtomicLift (embedTy mapComp tlSigDdhKeyInd)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs
  (initParams1KeyKindC liftSigDdhNoFgArm liftSigDdhSessArm sig1KeyKindBaseInit sig1KeyKindInitC)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH
  (fgKeyInd1KeyGapDhKindAtomicProgH gdh1KeyKindFinishCH gdh1KeyKindHandleCH sig1KeyKindHandleCH
   sigKeyInd1KeyKindAtomicProgH sigKindGenSpkLegH gdhKindGenSpkLegH
   sigKindInitiateSessLegH gdhKindInitiateSessLegH)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Form1.LeafAllWalk (compQFit_mono)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhGsupp (authPullA)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhLeafOK (AuthSigDdhArgLen
  compQFit_pqSigDdhToAuthC sigDdhPullQ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (keyIndNativeSigDdhAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (pqSigDdhToAuthC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KiSigDdhArgLenB (EnvOK LB compQB compQB_sound)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KiSigDdhArgLenCtx (AnsLBOK compCheckLB compQB_bind compQB_ite compQB_runAt2 compQFit_dispatchKeyIndQ compQFit_of_compCheckLB compQFit_runAt2 keyIndQBundleLen keyIndSigDdhAnsLB sigDdhPullQ_argLen_mono)

/-! ## 0. Shared static length shapes (`LB`) and accessors -/

/-- Frozen pre-`encEC` / pre-`encKEM` byte bound (`2 ^ 18 - 1 = 262,143` bytes, `+1` tag byte =
`2 ^ 18`). Real max lengths: `32` (`encEC`) and `1568` (`encKEM`). -/
abbrev kiArgLenPre : ℕ := 2 ^ 18 - 1

/-- Static shape tracking `s1Pk` inside `sig1KeyActiveStTy = (.opt .nat × sig1KeyStTy)`. -/
@[expose] def sigActiveStLB (m : ℕ) : LB :=
  .pair .top (.pair .top (.pair .top (.pair (.len m) .top)))

/-- Static shape tracking `paV` inside `gdh1KeyActiveStateTy`. -/
@[expose] def gdhActiveStLB (m : ℕ) : LB :=
  .pair (.pair (.pair (.pair .top (.pair (.len m) .top)) .top) .top) .top

/-- Static shape tracking `buSpkB` (`mSpk`) and `buPqspkB` (`mPq`) inside `bundleT`. -/
@[expose] def bundleLB (mSpk mPq : ℕ) : LB :=
  .pair .top (.pair .top (.pair (.len mSpk)
    (.pair .top (.pair .top (.pair .top (.pair (.len mPq) .top))))))

/-- Static shape tracking `buSpkB` and `buPqspkB` inside `initQTy = .nat × (.nat × bundleT)`. -/
@[expose] def initPayLB (mSpk mPq : ℕ) : LB :=
  .pair .top (.pair .top (bundleLB mSpk mPq))

/-- Target signing public key `s1Pk` extracted from `sigKeyInd1KeyKindAtomicProgH.σ`. -/
@[expose] def sigTargetPk {S : Setup} {b : QueryBudget}
    (s : (sigKeyInd1KeyKindAtomicProgH S b).σ.denote) : List UInt8 :=
  s.1.2.2.2.1

/-- Challenge DDH public key `paV` extracted from `fgKeyInd1KeyGapDhKindAtomicProgH.σ`. -/
@[expose] def gdhTargetV {S : Setup} {b : QueryBudget}
    (s : (fgKeyInd1KeyGapDhKindAtomicProgH S b).σ.denote) : List UInt8 :=
  s.1.1.1.1.2.1

private theorem envOK_pair2 {A B : Ty pqAtomicSig} {lA lB : LB} {x : A.denote} {y : B.denote}
    (hx : KiSigDdhArgLenB.LBOK lA A x) (hy : KiSigDdhArgLenB.LBOK lB B y) :
    EnvOK [lA, lB] (.cons x (.cons y .nil)) := by
  intro t v
  cases v with
  | zero => exact hx
  | succ v =>
    cases v with
    | zero => exact hy
    | succ v => nomatch v

/-! ## 1. `sigKeyInd1KeyKindAtomicProgH` (`init`, `finish`, and all 14 `handle` arms) -/

theorem sigKH_init_qb (S : Setup) (b : QueryBudget) :
    compQB (2 ^ 18) (sigKeyInd1KeyKindAtomicProgH S b).init = true := by
  show compQB (2 ^ 18) (sig1KeyKindInitC S b) = true
  simp only [sig1KeyKindInitC, sig1KeyKindBaseInit,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV]
  split <;> as_aux_lemma => kernel_rfl

theorem sigKH_finish_qb (S : Setup) (b : QueryBudget) :
    compQB (2 ^ 18) (sigKeyInd1KeyKindAtomicProgH S b).finish = true := by
  as_aux_lemma => kernel_rfl

/-- Arm 3 (`sigKindGenSpkLeg`): passes `compCheckLB (2 ^ 18)` under `keyIndSigDdhAnsLB` and
`sigActiveStLB (2 ^ 18 - 1)`. -/
theorem sigKH_genSpk_checkLB (K_on : Nat) :
    (compCheckLB (2 ^ 18) (keyIndSigDdhAnsLB kiArgLenPre kiArgLenPre)
      [sigActiveStLB kiArgLenPre, .top]
      (mapComp tlSigDdhKeyInd (sigKindGenSpkLegH K_on))).1 = true := by
  as_aux_lemma => kernel_rfl

/-- Arm 5 (`sigKindInitiateSessLegH true`): passes `compCheckLB (2 ^ 18)` given
`initPayLB (2 ^ 18 - 1) (2 ^ 18 - 1)` on the bundle payload. -/
theorem sigKH_initOpk_checkLB (S : Setup) (b : QueryBudget) :
    (compCheckLB (2 ^ 18) (keyIndSigDdhAnsLB kiArgLenPre kiArgLenPre)
      [.top, initPayLB kiArgLenPre kiArgLenPre]
      (mapComp tlSigDdhKeyInd (sigKindInitiateSessLegH S
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.keyIndKFuelsOfBudget S b)
        true))).1 = true := by
  as_aux_lemma => kernel_rfl

/-- Arm 6 (`sigKindInitiateSessLegH false`): passes `compCheckLB (2 ^ 18)` given
`initPayLB (2 ^ 18 - 1) (2 ^ 18 - 1)` on the bundle payload. -/
theorem sigKH_initNoOpk_checkLB (S : Setup) (b : QueryBudget) :
    (compCheckLB (2 ^ 18) (keyIndSigDdhAnsLB kiArgLenPre kiArgLenPre)
      [.top, initPayLB kiArgLenPre kiArgLenPre]
      (mapComp tlSigDdhKeyInd (sigKindInitiateSessLegH S
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.keyIndKFuelsOfBudget S b)
        false))).1 = true := by
  as_aux_lemma => kernel_rfl

/-- **`sig.init` unconditional `compArgsIn` (`compQFit`)**, any guard `A`, any `N ≥ 2 ^ 18`. -/
theorem sigKH_init_compArgsIn (S : Setup) (b : QueryBudget) (A : AnsPred pqSigAndDdhIface)
    {N : ℕ} (hN : 2 ^ 18 ≤ N) (ρ : Env [PB 32]) :
    compQFit A (sigDdhPullQ (AuthSigDdhArgLen N))
      (sigKeyInd1KeyKindAtomicProgH S b).init ρ :=
  compQFit_mono A (sigDdhPullQ_argLen_mono hN) _ ρ
    (compQB_sound (2 ^ 18) A _ ρ (sigKH_init_qb S b))

/-- **`sig.finish` unconditional `compArgsIn` (`compQFit`)**, any guard `A`, any `N ≥ 2 ^ 18`. -/
theorem sigKH_finish_compArgsIn (S : Setup) (b : QueryBudget) (A : AnsPred pqSigAndDdhIface)
    {N : ℕ} (hN : 2 ^ 18 ≤ N)
    (ρ : Env [(sigKeyInd1KeyKindAtomicProgH S b).σ, .bool]) :
    compQFit A (sigDdhPullQ (AuthSigDdhArgLen N))
      (sigKeyInd1KeyKindAtomicProgH S b).finish ρ :=
  compQFit_mono A (sigDdhPullQ_argLen_mono hN) _ ρ
    (compQB_sound (2 ^ 18) A _ ρ (sigKH_finish_qb S b))

/-- **`sig.handle` parametric `compArgsIn` (`compQFit`)**:
unconditional on 11 / 14 arms; arm 3 (`genSPK`) uses `hAns` + `hPk`; arms 5–6 (`initiate*`) use
`hQ : keyIndQBundleLen S (2 ^ 18 - 1) (2 ^ 18 - 1) q`. -/
theorem sigKH_handle_compArgsIn (S : Setup) (b : QueryBudget) (A : AnsPred pqSigAndDdhIface)
    (hAns : AnsLBOK (keyIndSigDdhAnsLB kiArgLenPre kiArgLenPre) A)
    {N : ℕ} (hN : 2 ^ 18 ≤ N)
    (s : (sigKeyInd1KeyKindAtomicProgH S b).σ.denote)
    (q : (pqKeyIndCodec S).Q.denote)
    (hPk : (sigTargetPk s).length ≤ kiArgLenPre)
    (hQ : keyIndQBundleLen S kiArgLenPre kiArgLenPre q) :
    compQFit A (sigDdhPullQ (AuthSigDdhArgLen N))
      (sigKeyInd1KeyKindAtomicProgH S b).handle (.cons s (.cons q .nil)) := by
  refine compQFit_mono A (sigDdhPullQ_argLen_mono hN) _ _ ?_
  show compQFit A (sigDdhPullQ (AuthSigDdhArgLen (2 ^ 18))) (sig1KeyKindHandleCH S b)
    (.cons s (.cons q .nil))
  unfold sig1KeyKindHandleCH
  refine compQFit_dispatchKeyIndQ A (sigDdhPullQ (AuthSigDdhArgLen (2 ^ 18))) S
    (.cons s (.cons q .nil))
    (fun p _ => compQB_sound (2 ^ 18) A _ _ (by as_aux_lemma => kernel_rfl))
    (fun p _ => compQB_sound (2 ^ 18) A _ _ (by as_aux_lemma => kernel_rfl))
    (fun p _ => ?_)
    (fun p _ => compQB_sound (2 ^ 18) A _ _ (by as_aux_lemma => kernel_rfl))
    (fun p hq => ?_)
    (fun p hq => ?_)
    (fun p _ => compQB_sound (2 ^ 18) A _ _ (by as_aux_lemma => kernel_rfl))
    (fun p _ => compQB_sound (2 ^ 18) A _ _ (by as_aux_lemma => kernel_rfl))
    (fun p _ => compQB_sound (2 ^ 18) A _ _ (by as_aux_lemma => kernel_rfl))
    (fun p _ => compQB_sound (2 ^ 18) A _ _ (by as_aux_lemma => kernel_rfl))
    (fun p _ => compQB_sound (2 ^ 18) A _ _ (by as_aux_lemma => kernel_rfl))
    (fun p _ => compQB_sound (2 ^ 18) A _ _ (by as_aux_lemma => kernel_rfl))
    (fun p _ => compQB_sound (2 ^ 18) A _ _ (by as_aux_lemma => kernel_rfl))
    (fun p _ => compQB_sound (2 ^ 18) A _ _ (by as_aux_lemma => kernel_rfl))
  · refine ⟨compQFit_runAt2 A _ _ _ _ _ ?_, fun _ _ => trivial⟩
    exact compQFit_of_compCheckLB hAns
      (envOK_pair2 (lA := sigActiveStLB kiArgLenPre) (lB := .top)
        ⟨trivial, ⟨trivial, ⟨trivial, ⟨hPk, trivial⟩⟩⟩⟩ trivial)
      (sigKH_genSpk_checkLB _)
  · have hq' : q = .inr (.inr (.inr (.inr (.inl p)))) := hq
    rw [hq'] at hQ
    refine ⟨compQFit_runAt2 A _ _ _ _ _ ?_, fun _ _ => trivial⟩
    exact compQFit_of_compCheckLB hAns
      (envOK_pair2 (lA := .top) (lB := initPayLB kiArgLenPre kiArgLenPre) trivial
        ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨hQ.1, ⟨trivial, ⟨trivial, ⟨trivial, ⟨hQ.2, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩)
      (sigKH_initOpk_checkLB S b)
  · have hq' : q = .inr (.inr (.inr (.inr (.inr (.inl p))))) := hq
    rw [hq'] at hQ
    refine ⟨compQFit_runAt2 A _ _ _ _ _ ?_, fun _ _ => trivial⟩
    exact compQFit_of_compCheckLB hAns
      (envOK_pair2 (lA := .top) (lB := initPayLB kiArgLenPre kiArgLenPre) trivial
        ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨hQ.1, ⟨trivial, ⟨trivial, ⟨trivial, ⟨hQ.2, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩)
      (sigKH_initNoOpk_checkLB S b)

/-! ## 2. `fgKeyInd1KeyGapDhKindAtomicProgH` (`init`, `finish`, and all 14 `handle` arms) -/

open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (Ext PT bernoulliRatioGdhC chooseArm2C) in
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (liftGdhComp) in
open _root_.SignalPqxdh.LegacyCosted (pqGapDhIface pqxdhOps) in
theorem gdhKH_init_qb (S : Setup) (b : QueryBudget) :
    compQB (2 ^ 18) (fgKeyInd1KeyGapDhKindAtomicProgH S b).init = true := by
  have hBern : ∀ {Δ : List PT} (A B : Nat),
      compQB (2 ^ 18) (mapComp tlSigDdhKeyInd (liftGdhComp (bernoulliRatioGdhC (Δ := Δ) A B))) =
        true := by
    intro Δ A B
    unfold bernoulliRatioGdhC
    split
    · as_aux_lemma => kernel_rfl
    split
    · as_aux_lemma => kernel_rfl
    split <;> as_aux_lemma => kernel_rfl
  have hChoose : ∀ {Γ₁ Δ : List PT} {α : PT} [Ext Γ₁ Δ] (w1 w2 : Nat)
      (c1 c2 : ∀ {Δ' : List PT} [Ext Γ₁ Δ'], Comp pqxdhOps pqGapDhIface Δ' α),
      (∀ {Δ' : List PT} [Ext Γ₁ Δ'],
        compQB (2 ^ 18) (mapComp tlSigDdhKeyInd (liftGdhComp (c1 (Δ' := Δ')))) = true) →
      (∀ {Δ' : List PT} [Ext Γ₁ Δ'],
        compQB (2 ^ 18) (mapComp tlSigDdhKeyInd (liftGdhComp (c2 (Δ' := Δ')))) = true) →
      compQB (2 ^ 18) (mapComp tlSigDdhKeyInd
        (liftGdhComp (chooseArm2C (Γ₁ := Γ₁) (Δ := Δ) w1 w2 c1 c2))) = true := by
    intro Γ₁ Δ α _ w1 w2 c1 c2 h1 h2
    unfold chooseArm2C
    split
    · exact h2
    split
    · exact h1
    exact compQB_bind (hBern w1 w2) (compQB_ite h1 h2)
  have hParams : ∀ {Γ₁ Δ : List PT} [Ext Γ₁ Δ]
      (uv : Var Γ₁ (.prod (_root_.SignalPqxdh.LegacyCosted.B 32)
        (_root_.SignalPqxdh.LegacyCosted.B 32))),
      compQB (2 ^ 18) (mapComp tlSigDdhKeyInd
        (liftGdhComp (initParams1KeyKindC S b (Δ := Δ) uv))) = true := by
    intro Γ₁ Δ _ uv
    unfold initParams1KeyKindC
    split
    · as_aux_lemma => kernel_rfl
    refine hChoose _ _ _ _ ?_ ?_ <;> intros <;> refine hChoose _ _ _ _ ?_ ?_ <;>
      intros <;> (split <;> as_aux_lemma => kernel_rfl)
  show compQB (2 ^ 18)
    (Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs.gdh1KeyKindInitC S b) = true
  unfold Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs.gdh1KeyKindInitC
    Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs.gdh1KeyKindBaseInit
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.letV
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV
  simp only [mapComp]
  refine compQB_bind
    (compQB_bind rfl (compQB_bind (hParams _) (by as_aux_lemma => kernel_rfl)))
    (by as_aux_lemma => kernel_rfl)

theorem gdhKH_finish_qb (S : Setup) (b : QueryBudget) :
    compQB (2 ^ 18) (fgKeyInd1KeyGapDhKindAtomicProgH S b).finish = true := by
  show compQB (2 ^ 18) (gdh1KeyKindFinishCH S b) = true
  unfold gdh1KeyKindFinishCH
  dsimp only
  refine compQB_runAt2 ?_
  as_aux_lemma => kernel_rfl

/-- Arm 3 (`gdhKindGenSpkLeg`): passes `compCheckLB (2 ^ 18)` under `keyIndSigDdhAnsLB` and
`gdhActiveStLB (2 ^ 18 - 1)`. -/
theorem gdhKH_genSpk_checkLB (K_on : Nat) :
    (compCheckLB (2 ^ 18) (keyIndSigDdhAnsLB kiArgLenPre kiArgLenPre)
      [gdhActiveStLB kiArgLenPre, .top]
      (mapComp tlSigDdhKeyInd (gdhKindGenSpkLegH K_on))).1 = true := by
  as_aux_lemma => kernel_rfl

/-- Arm 5 (`gdhKindInitiateSessLegH true`): passes `compCheckLB (2 ^ 18)` given
`initPayLB (2 ^ 18 - 1) (2 ^ 18 - 1)` on the bundle payload. -/
theorem gdhKH_initOpk_checkLB (S : Setup) (b : QueryBudget) :
    (compCheckLB (2 ^ 18) (keyIndSigDdhAnsLB kiArgLenPre kiArgLenPre)
      [.top, initPayLB kiArgLenPre kiArgLenPre]
      (mapComp tlSigDdhKeyInd (gdhKindInitiateSessLegH S
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.keyIndKFuelsOfBudget S b)
        true))).1 = true := by
  as_aux_lemma => kernel_rfl

/-- Arm 6 (`gdhKindInitiateSessLegH false`): passes `compCheckLB (2 ^ 18)` given
`initPayLB (2 ^ 18 - 1) (2 ^ 18 - 1)` on the bundle payload. -/
theorem gdhKH_initNoOpk_checkLB (S : Setup) (b : QueryBudget) :
    (compCheckLB (2 ^ 18) (keyIndSigDdhAnsLB kiArgLenPre kiArgLenPre)
      [.top, initPayLB kiArgLenPre kiArgLenPre]
      (mapComp tlSigDdhKeyInd (gdhKindInitiateSessLegH S
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.keyIndKFuelsOfBudget S b)
        false))).1 = true := by
  as_aux_lemma => kernel_rfl

/-- **`gdh.init` unconditional `compArgsIn` (`compQFit`)**, any guard `A`, any `N ≥ 2 ^ 18`. -/
theorem gdhKH_init_compArgsIn (S : Setup) (b : QueryBudget) (A : AnsPred pqSigAndDdhIface)
    {N : ℕ} (hN : 2 ^ 18 ≤ N) (ρ : Env [.prod (PB 32) (PB 32)]) :
    compQFit A (sigDdhPullQ (AuthSigDdhArgLen N))
      (fgKeyInd1KeyGapDhKindAtomicProgH S b).init ρ :=
  compQFit_mono A (sigDdhPullQ_argLen_mono hN) _ ρ
    (compQB_sound (2 ^ 18) A _ ρ (gdhKH_init_qb S b))

/-- **`gdh.finish` unconditional `compArgsIn` (`compQFit`)**, any guard `A`, any `N ≥ 2 ^ 18`. -/
theorem gdhKH_finish_compArgsIn (S : Setup) (b : QueryBudget) (A : AnsPred pqSigAndDdhIface)
    {N : ℕ} (hN : 2 ^ 18 ≤ N)
    (ρ : Env [(fgKeyInd1KeyGapDhKindAtomicProgH S b).σ, .bool]) :
    compQFit A (sigDdhPullQ (AuthSigDdhArgLen N))
      (fgKeyInd1KeyGapDhKindAtomicProgH S b).finish ρ :=
  compQFit_mono A (sigDdhPullQ_argLen_mono hN) _ ρ
    (compQB_sound (2 ^ 18) A _ ρ (gdhKH_finish_qb S b))

/-- **`gdh.handle` parametric `compArgsIn` (`compQFit`)**:
unconditional on 11 / 14 arms; arm 3 (`genSPK`) uses `hAns` + `hV`; arms 5–6 (`initiate*`) use
`hQ : keyIndQBundleLen S (2 ^ 18 - 1) (2 ^ 18 - 1) q`. -/
theorem gdhKH_handle_compArgsIn (S : Setup) (b : QueryBudget) (A : AnsPred pqSigAndDdhIface)
    (hAns : AnsLBOK (keyIndSigDdhAnsLB kiArgLenPre kiArgLenPre) A)
    {N : ℕ} (hN : 2 ^ 18 ≤ N)
    (s : (fgKeyInd1KeyGapDhKindAtomicProgH S b).σ.denote)
    (q : (pqKeyIndCodec S).Q.denote)
    (hV : (gdhTargetV s).length ≤ kiArgLenPre)
    (hQ : keyIndQBundleLen S kiArgLenPre kiArgLenPre q) :
    compQFit A (sigDdhPullQ (AuthSigDdhArgLen N))
      (fgKeyInd1KeyGapDhKindAtomicProgH S b).handle (.cons s (.cons q .nil)) := by
  refine compQFit_mono A (sigDdhPullQ_argLen_mono hN) _ _ ?_
  show compQFit A (sigDdhPullQ (AuthSigDdhArgLen (2 ^ 18))) (gdh1KeyKindHandleCH S b)
    (.cons s (.cons q .nil))
  unfold gdh1KeyKindHandleCH
  dsimp only
  refine compQFit_dispatchKeyIndQ A (sigDdhPullQ (AuthSigDdhArgLen (2 ^ 18))) S
    (.cons s (.cons q .nil))
    (fun p _ => compQB_sound (2 ^ 18) A _ _
      (compQB_bind (compQB_runAt2 (by as_aux_lemma => kernel_rfl)) (by as_aux_lemma => kernel_rfl)))
    (fun p _ => compQB_sound (2 ^ 18) A _ _
      (compQB_bind (compQB_runAt2 (by as_aux_lemma => kernel_rfl)) (by as_aux_lemma => kernel_rfl)))
    (fun p _ => ?_)
    (fun p _ => compQB_sound (2 ^ 18) A _ _
      (compQB_bind (compQB_runAt2 (by as_aux_lemma => kernel_rfl)) (by as_aux_lemma => kernel_rfl)))
    (fun p hq => ?_)
    (fun p hq => ?_)
    (fun p _ => compQB_sound (2 ^ 18) A _ _
      (compQB_bind (compQB_runAt2 (by as_aux_lemma => kernel_rfl)) (by as_aux_lemma => kernel_rfl)))
    (fun p _ => compQB_sound (2 ^ 18) A _ _
      (compQB_bind (compQB_runAt2 (by as_aux_lemma => kernel_rfl)) (by as_aux_lemma => kernel_rfl)))
    (fun p _ => compQB_sound (2 ^ 18) A _ _
      (compQB_bind (compQB_runAt2 (by as_aux_lemma => kernel_rfl)) (by as_aux_lemma => kernel_rfl)))
    (fun p _ => compQB_sound (2 ^ 18) A _ _ (by as_aux_lemma => kernel_rfl))
    (fun p _ => compQB_sound (2 ^ 18) A _ _ (by as_aux_lemma => kernel_rfl))
    (fun p _ => compQB_sound (2 ^ 18) A _ _
      (compQB_bind (compQB_runAt2 (by as_aux_lemma => kernel_rfl)) (by as_aux_lemma => kernel_rfl)))
    (fun p _ => compQB_sound (2 ^ 18) A _ _
      (compQB_bind (compQB_runAt2 (by as_aux_lemma => kernel_rfl)) (by as_aux_lemma => kernel_rfl)))
    (fun p _ => compQB_sound (2 ^ 18) A _ _
      (compQB_bind (compQB_runAt2 (by as_aux_lemma => kernel_rfl)) (by as_aux_lemma => kernel_rfl)))
  · refine ⟨compQFit_runAt2 A _ _ _ _ _ ?_, fun _ _ => trivial⟩
    exact compQFit_of_compCheckLB hAns
      (envOK_pair2 (lA := gdhActiveStLB kiArgLenPre) (lB := .top)
        ⟨⟨⟨⟨trivial, ⟨hV, trivial⟩⟩, trivial⟩, trivial⟩, trivial⟩ trivial)
      (gdhKH_genSpk_checkLB _)
  · have hq' : q = .inr (.inr (.inr (.inr (.inl p)))) := hq
    rw [hq'] at hQ
    refine ⟨compQFit_runAt2 A _ _ _ _ _ ?_, fun _ _ => trivial⟩
    exact compQFit_of_compCheckLB hAns
      (envOK_pair2 (lA := .top) (lB := initPayLB kiArgLenPre kiArgLenPre) trivial
        ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨hQ.1, ⟨trivial, ⟨trivial, ⟨trivial, ⟨hQ.2, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩)
      (gdhKH_initOpk_checkLB S b)
  · have hq' : q = .inr (.inr (.inr (.inr (.inr (.inl p))))) := hq
    rw [hq'] at hQ
    refine ⟨compQFit_runAt2 A _ _ _ _ _ ?_, fun _ _ => trivial⟩
    exact compQFit_of_compCheckLB hAns
      (envOK_pair2 (lA := .top) (lB := initPayLB kiArgLenPre kiArgLenPre) trivial
        ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨hQ.1, ⟨trivial, ⟨trivial, ⟨trivial, ⟨hQ.2, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩)
      (gdhKH_initNoOpk_checkLB S b)

/-! ## 3. Lifted `pqAuthSigAndDdhIface` corollaries (`pqSigDdhToAuthC`) -/

end Computational.Proofs.WordRAM.Form1.Pqxdh.KiSigDdhArgLenBOps

