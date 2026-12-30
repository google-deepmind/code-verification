/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5.Arm64Bridge
public import ProofLib.Arm64.V4.Arm64Concurrent

import ProofLib.Arm64.Sep.Tactics

/-!
# ProofLib V5 Concurrent AArch64 Lowering & Mutual-Recursion Linking (`ProofLib.Arm64.V5.Arm64ConcLower`)

- **Layer / Role**: Untrusted AArch64 ProofLib V5 concurrent lowering & linking (`prooflib-arm64`,
  `Role::Proof`, `0` TCB edits).
- **Exports**:
  1. `LaterConcFnSpecAt`, `machCallWpConc`, `mtWp_materialize_uninit`, `mtWp_uninitBupd_elim`.
  2. `Arm64AbiLowerSoundConcAt`, `Arm64AbiLowerSoundConc[With]`, `Arm64ConcLowerSound`, `Arm64AbiLowerSoundConcTpidr[With]`.
  3. `Arm64ProgLinkedConc[Tpidr]` & `prog_link_sound_conc[_tpidr]` (Löb-guarded mutual-recursion linking).
  4. `concFnSpecAt_of_wpProgCallConc[_ctx|_tpidr|_tpidr_ctx|_withTpidr]` & `concAbiCallOk_of_wpProgCallConc[_ctx]`.
  5. Commuting square: `wpProgCall_to_wpProgCallConc_arm64` & `machCallWp_to_machCallWpConc`.
  6. Tier-1 `Mem2Reg` + `BufReaches` / `BufWitness` concurrent lifters into `wpFnConc`, `wpProgCallConc`, `ConcFnSpecAt`.
-/

set_option autoImplicit false

namespace ProofLib.Arm64.V5

open _root_.Arm64 _root_.Arm64.Process AsmCore.Process
open AtomSep AtomSep.ObjLink AtomSep.ABI.V2 AtomSep.IPM
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5

public section

/-! ## 1. `LaterConcFnSpecAt`, `machCallWpConc`, & `MtWp` Uninit Materialization -/

/-- Step-guarded persistent concurrent AAPCS64 contract at `entry` yielding `▷ MtWp onExit Mask.top entry`. -/
@[expose] def LaterConcFnSpecAt (onExit : ProcessOutcome → Prop) (entry : BitVec 64) (spec : CallSpec) : SepProp :=
  □ (∀ₛ (rb : MachineRegs) (cap : Nat) (R : SepProp),
    ⌜rb.sp.toNat % 16 = 0 ∧ spec.sig.stackNeed ≤ cap⌝ -∗ concMode -∗ regsOwn rb -∗
    StackBelow rb.sp cap -∗ spec.pre (spec.sig.readArgs rb) -∗ R -∗
    ((∃ₛ rb', ⌜CalleeSavedPreservedFor spec.sig.flavor rb rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb.sp cap ∗ spec.post (spec.sig.readArgs rb) (spec.sig.readRets rb') ∗ R) -∗
      MtWp onExit Mask.top rb.x30) -∗ ▷ MtWp onExit Mask.top entry)

instance instSepPersistentLaterConcFnSpecAt (onExit : ProcessOutcome → Prop) (entry : BitVec 64)
    (spec : CallSpec) : SepPersistent (LaterConcFnSpecAt onExit entry spec) := by
  unfold LaterConcFnSpecAt; infer_instance

private theorem pure_elim_r {φ : Prop} {P Q : SepProp} (h : φ → P ⊢ Q) : (P ∗ ⌜φ⌝) ⊢ Q := by
  rw [sepConj_comm]; exact pure_sepConj_elim_left h

private theorem sepImp_elim_pure {φ : Prop} {Q : SepProp} (h : φ) : (⌜φ⌝ -∗ Q) ⊢ Q := by
  rw [← sepConj_emp (⌜φ⌝ -∗ Q)]
  exact (sepConj_mono_right _ (pure_intro h)).trans (sepImp_elim (Entails.refl _))

private theorem later_sep_r (P Q : SepProp) : (▷ P ∗ Q) ⊢ ▷ (P ∗ Q) :=
  (sepConj_mono_right (▷ P) (later_intro Q)).trans (Entails.of_eq (later_sep P Q).symm)

private theorem wand6_elim {A₁ A₂ A₃ A₄ A₅ A₆ B : SepProp} :
    (((((((A₁ -∗ A₂ -∗ A₃ -∗ A₄ -∗ A₅ -∗ A₆ -∗ B) ∗ A₁) ∗ A₂) ∗ A₃) ∗ A₄) ∗ A₅) ∗ A₆) ⊢ B :=
  (sepConj_mono_left A₆ (sepConj_mono_left A₅ (sepConj_mono_left A₄ (sepConj_mono_left A₃
    (sepConj_mono_left A₂ (sepImp_elim (Entails.refl _))))))).trans <|
  (sepConj_mono_left A₆ (sepConj_mono_left A₅ (sepConj_mono_left A₄
    (sepConj_mono_left A₃ (sepImp_elim (Entails.refl _)))))).trans <|
  (sepConj_mono_left A₆ (sepConj_mono_left A₅ (sepConj_mono_left A₄ (sepImp_elim (Entails.refl _))))).trans <|
  (sepConj_mono_left A₆ (sepConj_mono_left A₅ (sepImp_elim (Entails.refl _)))).trans <|
  (sepConj_mono_left A₆ (sepImp_elim (Entails.refl _))).trans (sepImp_elim (Entails.refl _))

private theorem wand7_elim {A₁ A₂ A₃ A₄ A₅ A₆ A₇ B : SepProp} :
    ((((((((A₁ -∗ A₂ -∗ A₃ -∗ A₄ -∗ A₅ -∗ A₆ -∗ A₇ -∗ B) ∗ A₁) ∗ A₂) ∗ A₃) ∗ A₄) ∗ A₅) ∗ A₆) ∗ A₇) ⊢ B :=
  (sepConj_mono_left A₇ (sepConj_mono_left A₆ (sepConj_mono_left A₅ (sepConj_mono_left A₄
    (sepConj_mono_left A₃ (sepConj_mono_left A₂ (sepImp_elim (Entails.refl _)))))))).trans wand6_elim

/-- Any unguarded `ConcFnSpecAt` weakens to `LaterConcFnSpecAt` via `later_intro`. -/
theorem concFnSpecAt_to_laterConcFnSpecAt {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {spec : CallSpec} :
    ConcFnSpecAt onExit entry spec ⊢ LaterConcFnSpecAt onExit entry spec := by
  unfold ConcFnSpecAt LaterConcFnSpecAt
  refine pers_mono (sepForall_intro fun rb => sepForall_intro fun cap => sepForall_intro fun R => ?_)
  refine (sepForall_elim _ rb).trans ((sepForall_elim _ cap).trans ((sepForall_elim _ R).trans ?_))
  refine sepImp_intro (sepImp_intro (sepImp_intro (sepImp_intro (sepImp_intro (sepImp_intro (sepImp_intro ?_))))))
  exact wand7_elim.trans (later_intro _)

/-- Push a single `▷` outside `ConcFnSpecAt` down onto its `MtWp` conclusion. -/
theorem later_concFnSpecAt_to_laterConcFnSpecAt {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {spec : CallSpec} :
    (▷ ConcFnSpecAt onExit entry spec) ⊢ LaterConcFnSpecAt onExit entry spec := by
  unfold ConcFnSpecAt LaterConcFnSpecAt; rw [later_pers]
  refine pers_mono (sepForall_intro fun rb => sepForall_intro fun cap => sepForall_intro fun R => ?_)
  refine sepImp_intro (sepImp_intro (sepImp_intro (sepImp_intro (sepImp_intro (sepImp_intro (sepImp_intro ?_))))))
  have hS := later_mono ((sepForall_elim (fun rb' : MachineRegs => ∀ₛ (cap' : Nat) (R' : SepProp),
    ⌜rb'.sp.toNat % 16 = 0 ∧ spec.sig.stackNeed ≤ cap'⌝ -∗ concMode -∗ regsOwn rb' -∗
    StackBelow rb'.sp cap' -∗ spec.pre (spec.sig.readArgs rb') -∗ R' -∗
    ((∃ₛ rb'', ⌜CalleeSavedPreservedFor spec.sig.flavor rb' rb''⌝ ∗ regsOwn rb'' ∗
        StackBelow rb'.sp cap' ∗ spec.post (spec.sig.readArgs rb') (spec.sig.readRets rb'') ∗ R') -∗
      MtWp onExit Mask.top rb'.x30) -∗ MtWp onExit Mask.top entry) rb).trans
    ((sepForall_elim _ cap).trans (sepForall_elim _ R)))
  exact (sepConj_mono_left _ (sepConj_mono_left _ (sepConj_mono_left _ (sepConj_mono_left _
    (sepConj_mono_left _ (sepConj_mono_left _ (sepConj_mono_left _ hS))))))).trans <|
    (sepConj_mono_left _ (sepConj_mono_left _ (sepConj_mono_left _ (sepConj_mono_left _
      (sepConj_mono_left _ (sepConj_mono_left _ (later_sep_r _ _))))))).trans <|
    (sepConj_mono_left _ (sepConj_mono_left _ (sepConj_mono_left _ (sepConj_mono_left _
      (sepConj_mono_left _ (later_sep_r _ _)))))).trans <|
    (sepConj_mono_left _ (sepConj_mono_left _ (sepConj_mono_left _ (sepConj_mono_left _ (later_sep_r _ _))))).trans <|
    (sepConj_mono_left _ (sepConj_mono_left _ (sepConj_mono_left _ (later_sep_r _ _)))).trans <|
    (sepConj_mono_left _ (sepConj_mono_left _ (later_sep_r _ _))).trans <|
    (sepConj_mono_left _ (later_sep_r _ _)).trans ((later_sep_r _ _).trans (later_mono wand7_elim))

/-- Materialize `ptsToUninit addr len` into arbitrary concrete bytes under `concMode` and `MtWp`. -/
theorem mtWp_materialize_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {R : SepProp} (addr : BitVec 64) (len : Nat)
    (h : ∀ bs : List (BitVec 8), bs.length = len → (concMode ∗ ptsTo addr .full bs ∗ R) ⊢ MtWp onExit Mask.top pc) :
    (concMode ∗ ptsToUninit addr len ∗ R) ⊢ MtWp onExit Mask.top pc := by
  have hReach : Reaches onExit pc (ptsToUninit addr len ∗ emp)
      (fun pc' => ⌜pc' = pc⌝ ∗ ∃ₛ bs : List (BitVec 8), ⌜bs.length = len⌝ ∗ ptsTo addr .full bs) :=
    Reaches.materialize_uninit addr len fun bs hbs =>
      (Reaches.refl onExit pc (ptsTo addr .full bs ∗ emp)).mono_post fun pc' =>
        sepConj_mono_right _ <| Entails.trans (by rw [sepConj_emp]; exact pure_sepConj_intro_left hbs (Entails.refl _)) (sepExists_intro _ bs)
  have hCont : emp ⊢ ∀ₛ pc', ((⌜pc' = pc⌝ ∗ ∃ₛ bs : List (BitVec 8), ⌜bs.length = len⌝ ∗ ptsTo addr .full bs) ∗
        (concMode ∗ R)) -∗ MtWp onExit Mask.top pc' :=
    sepForall_intro fun pc' => sepImp_intro <| by
      rw [emp_sepConj, sepConj_assoc]; refine pure_sepConj_elim_left fun hpc => ?_; subst hpc
      rw [sepExists_sepConj_left]
      exact sepExists_elim fun bs => by rw [sepConj_assoc]; exact pure_sepConj_elim_left fun hbs => Entails.trans (by sep_perm) (h bs hbs)
  have hPrep : (concMode ∗ ptsToUninit addr len ∗ R) ⊢ (concMode ∗ (ptsToUninit addr len ∗ emp) ∗ (concMode ∗ R) ∗
        (∀ₛ pc', ((⌜pc' = pc⌝ ∗ ∃ₛ bs : List (BitVec 8), ⌜bs.length = len⌝ ∗ ptsTo addr .full bs) ∗
          (concMode ∗ R)) -∗ MtWp onExit Mask.top pc')) := by
    conv => lhs; rw [pers_dup concMode]
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hCont))); sep_perm
  exact hPrep.trans (reaches_to_mtWp_frame (concMode ∗ R) hReach)

/-- Eliminate `uninitBupd arm64V4Arch.logic` directly into `MtWp` under `concMode`. -/
theorem mtWp_uninitBupd_elim {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp}
    (h : (concMode ∗ P ∗ R) ⊢ MtWp onExit Mask.top pc) :
    (concMode ∗ uninitBupd arm64V4Arch.logic P ∗ R) ⊢ MtWp onExit Mask.top pc := by
  have hElim : uninitBupd arm64V4Arch.logic P ⊢ ((concMode ∗ R) -∗ MtWp onExit Mask.top pc) :=
    uninitBupd_elim arm64V4Arch.logic
      (sepImp_intro (Entails.trans (by sep_perm) h))
      (sepImp_intro (((bupd_frame_r _ _).trans (bupd_mono (sepImp_elim (Entails.refl _)))).trans MtWp.bupd_left))
      fun addr len Q hMat => sepImp_intro <| by
        change (ptsToUninit addr len ∗ Q) ∗ (concMode ∗ R) ⊢ _
        refine Entails.trans (by sep_perm) <| mtWp_materialize_uninit (R := Q ∗ R) addr len fun bs hbs => ?_
        have hM : (ptsTo addr .full bs ∗ Q) ⊢ ((concMode ∗ R) -∗ MtWp onExit Mask.top pc) := hMat bs hbs
        exact Entails.trans (by sep_perm) ((sepConj_mono_left (concMode ∗ R) hM).trans (sepImp_elim (Entails.refl _)))
  exact (Entails.trans (by sep_perm) (sepConj_mono_left (concMode ∗ R) hElim)).trans (sepImp_elim (Entails.refl _))

/-- First-class concurrent AArch64 machine-call WP over `MtWp`. -/
@[expose] def machCallWpConc (onExit : ProcessOutcome → Prop) (ctx : SepProp) (ext : Arm64EnvCtx)
    (stackOf : SymId → Nat) (flavor : AbiFlavor) : CallHandler SepProp :=
  fun sym ccId args k =>
    ∀ₛ (cc : CallConv Arm64Loc) (sig : CallSig) (rb : MachineRegs) (cap : Nat) (R : SepProp),
      ⌜ext.callConvs.lookup ccId = some cc ∧ callConvToCallSig? cc (stackOf sym) flavor = some sig ∧
       rb.sp.toNat % 16 = 0 ∧ stackOf sym ≤ cap ∧ readCallConvArgs cc rb = args⌝ -∗
      concMode -∗ ctx -∗ regsOwn rb -∗ StackBelow rb.sp cap -∗ R -∗
      ((∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp cap ∗ k (readCallConvRets cc rb') ∗ R) -∗
        MtWp onExit Mask.top rb.x30) -∗ MtWp onExit Mask.top (ext.symAddr sym)

private theorem callConvToCallSig?_props {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor} {sig : CallSig}
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig) : sig.stackNeed = stackNeed ∧ sig.flavor = flavor := by
  unfold callConvToCallSig? at hSig
  cases hA : cc.argLocs.mapM arm64LocToRegLoc? <;> rw [hA] at hSig
  · cases hSig
  · cases hR : cc.retLocs.mapM arm64LocToRegLoc? <;> rw [hR] at hSig
    · cases hSig
    · dsimp only [callConvToCallSigAux] at hSig; injection hSig with hEq; subst hEq; exact ⟨rfl, rfl⟩

private theorem toCallSpec_pre_eq {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor} {sig : CallSig}
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig) (spec : V4CallSpec SepProp) (rb : MachineRegs) :
    (V4CallSpec.toCallSpec sig spec).pre ((V4CallSpec.toCallSpec sig spec).sig.readArgs rb) = spec.pre (readCallConvArgs cc rb) :=
  congrFun (congrArg AbiSpec.pre (V4CallSpec.toCallSpec_toAbiSpec_eq hSig spec)) rb

private theorem toCallSpec_post_eq {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor} {sig : CallSig}
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig) (spec : V4CallSpec SepProp) (rb rb' : MachineRegs) :
    (V4CallSpec.toCallSpec sig spec).post ((V4CallSpec.toCallSpec sig spec).sig.readArgs rb)
        ((V4CallSpec.toCallSpec sig spec).sig.readRets rb') = spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb') :=
  congrFun (congrFun (congrArg AbiSpec.post (V4CallSpec.toCallSpec_toAbiSpec_eq hSig spec)) rb) rb'

private theorem concFnSpecAt_of_concAbiCallOk {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor} {sig : CallSig} {spec : V4CallSpec SepProp}
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hOk : ConcAbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed spec) flavor) :
    ctx ⊢ ConcFnSpecAt onExit entry (V4CallSpec.toCallSpec sig spec) := by
  have ⟨hNeed, hFlav⟩ := callConvToCallSig?_props hSig
  unfold ConcFnSpecAt; refine (SepPersistent.persistent (P := ctx)).trans (pers_mono ?_)
  refine sepForall_intro fun rb => sepForall_intro fun cap => sepForall_intro fun R =>
    sepImp_intro (pure_elim_r fun ⟨hsp, hcap⟩ =>
      sepImp_intro (sepImp_intro (sepImp_intro (sepImp_intro (sepImp_intro (sepImp_intro ?_))))))
  have hPost : ∀ rb', (V4CallSpec.toCallSpec sig spec).post ((V4CallSpec.toCallSpec sig spec).sig.readArgs rb)
      ((V4CallSpec.toCallSpec sig spec).sig.readRets rb') = spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb') :=
    fun rb' => toCallSpec_post_eq hSig spec rb rb'
  have hFlav' : (V4CallSpec.toCallSpec sig spec).sig.flavor = flavor := hFlav
  rw [toCallSpec_pre_eq hSig spec rb]; simp only [hPost, hFlav']
  have hCall := hOk rb cap R hsp (hNeed ▸ hcap); dsimp only [V4CallSpec.toAbiSpec] at hCall
  refine Entails.trans ?_ hCall; sep_perm

section MachCallWpConcLemmas
variable {onExit : ProcessOutcome → Prop} {ctx : SepProp} {ext : Arm64EnvCtx} {stackOf : SymId → Nat} {flavor : AbiFlavor}

private theorem machCallWpConc_intro {sym : SymId} {ccId : CallConvId} {args : List Val} {k : List Val → SepProp} {P : SepProp}
    (h : ∀ (cc : CallConv Arm64Loc) (sig : CallSig) (rb : MachineRegs) (cap : Nat) (R : SepProp),
      ext.callConvs.lookup ccId = some cc → callConvToCallSig? cc (stackOf sym) flavor = some sig →
      rb.sp.toNat % 16 = 0 → stackOf sym ≤ cap → readCallConvArgs cc rb = args →
      (concMode ∗ ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ P ∗ R ∗
        ((∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗
            k (readCallConvRets cc rb') ∗ R) -∗ MtWp onExit Mask.top rb.x30)) ⊢ MtWp onExit Mask.top (ext.symAddr sym)) :
    P ⊢ machCallWpConc onExit ctx ext stackOf flavor sym ccId args k := by
  unfold machCallWpConc
  refine sepForall_intro fun cc => sepForall_intro fun sig => sepForall_intro fun rb =>
    sepForall_intro fun cap => sepForall_intro fun R =>
    sepImp_intro (pure_elim_r fun ⟨hL, hS, hsp, hcap, hArgs⟩ =>
      sepImp_intro (sepImp_intro (sepImp_intro (sepImp_intro (sepImp_intro (sepImp_intro ?_))))))
  refine Entails.trans ?_ (h cc sig rb cap R hL hS hsp hcap hArgs); sep_perm

private theorem machCallWpConc_elim (ctx : SepProp) {sym : SymId} {ccId : CallConvId} {args : List Val} (k : List Val → SepProp)
    {cc : CallConv Arm64Loc} {sig : CallSig} {rb : MachineRegs} {cap : Nat} (R : SepProp)
    (hL : ext.callConvs.lookup ccId = some cc) (hS : callConvToCallSig? cc (stackOf sym) flavor = some sig)
    (hsp : rb.sp.toNat % 16 = 0) (hcap : stackOf sym ≤ cap) (hArgs : readCallConvArgs cc rb = args) :
    (concMode ∗ ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
      machCallWpConc onExit ctx ext stackOf flavor sym ccId args k ∗ R ∗
      ((∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗
          k (readCallConvRets cc rb') ∗ R) -∗ MtWp onExit Mask.top rb.x30)) ⊢ MtWp onExit Mask.top (ext.symAddr sym) := by
  have hSpec : machCallWpConc onExit ctx ext stackOf flavor sym ccId args k ⊢
      (concMode -∗ ctx -∗ regsOwn rb -∗ StackBelow rb.sp cap -∗ R -∗
       ((∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗
           k (readCallConvRets cc rb') ∗ R) -∗ MtWp onExit Mask.top rb.x30) -∗ MtWp onExit Mask.top (ext.symAddr sym)) := by
    unfold machCallWpConc
    exact ((sepForall_elim _ cc).trans ((sepForall_elim _ sig).trans ((sepForall_elim _ rb).trans
      ((sepForall_elim _ cap).trans (sepForall_elim _ R))))).trans (sepImp_elim_pure ⟨hL, hS, hsp, hcap, hArgs⟩)
  refine Entails.trans ?_ ((sepConj_mono_left _ (sepConj_mono_left _ (sepConj_mono_left _
    (sepConj_mono_left _ (sepConj_mono_left _ (sepConj_mono_left _ hSpec)))))).trans wand6_elim); sep_perm

theorem machCallWpConc_fupd_left (sym : SymId) (ccId : CallConvId) (args : List Val) (k : List Val → SepProp) :
    (|={Mask.top,Mask.top}=> machCallWpConc onExit ctx ext stackOf flavor sym ccId args k) ⊢
      machCallWpConc onExit ctx ext stackOf flavor sym ccId args k :=
  machCallWpConc_intro fun cc sig rb cap R hL hS hsp hcap hArgs => by
    have hF := fupd_frame_r Mask.top Mask.top (machCallWpConc onExit ctx ext stackOf flavor sym ccId args k)
      (concMode ∗ ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ R ∗
        ((∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗
          k (readCallConvRets cc rb') ∗ R) -∗ MtWp onExit Mask.top rb.x30))
    refine Entails.trans ?_ (hF.trans ((fupd_mono ?_).trans MtWp.fupd_left))
    · sep_perm
    · refine Entails.trans ?_ (machCallWpConc_elim ctx k R hL hS hsp hcap hArgs); sep_perm

private theorem machCallWpConc_elim_uninit (sym : SymId) (ccId : CallConvId) (args : List Val)
    (k : List Val → SepProp) (addr : BitVec 64) (len : Nat) (R' : SepProp)
    (h : ∀ bs : List (BitVec 8), bs.length = len →
      (ptsTo addr .full bs ∗ R') ⊢ machCallWpConc onExit ctx ext stackOf flavor sym ccId args k) :
    (ptsToUninit addr len ∗ R') ⊢ machCallWpConc onExit ctx ext stackOf flavor sym ccId args k :=
  machCallWpConc_intro fun cc sig rb cap R hL hS hsp hcap hArgs => by
    let F : SepProp := concMode ∗ ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ R ∗
      ((∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗
        k (readCallConvRets cc rb') ∗ R) -∗ MtWp onExit Mask.top rb.x30)
    have hMat := mtWp_materialize_uninit (onExit := onExit) (pc := ext.symAddr sym)
      (R := ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ R' ∗ R ∗
        ((∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗
          k (readCallConvRets cc rb') ∗ R) -∗ MtWp onExit Mask.top rb.x30)) addr len fun bs hbs => by
        refine Entails.trans ?_ ((sepConj_mono_left F (h bs hbs)).trans (Entails.trans ?_
          (machCallWpConc_elim ctx k R hL hS hsp hcap hArgs)))
        · dsimp only [F]; sep_perm
        · dsimp only [F]; sep_perm
    refine Entails.trans ?_ hMat; sep_perm

private theorem ext_step_to_machCallWpConc [SepPersistent ctx] {sym : SymId} {ccId : CallConvId}
    {args : List Val} {k : List Val → SepProp} {spec : V4CallSpec SepProp}
    (hFn : ∀ (cc : CallConv Arm64Loc) (sig : CallSig),
      ext.callConvs.lookup ccId = some cc → callConvToCallSig? cc (stackOf sym) flavor = some sig →
      ctx ⊢ ConcFnSpecAt onExit (ext.symAddr sym) (V4CallSpec.toCallSpec sig spec)) :
    (spec.pre args ∗ ∀ₛ rets, spec.post args rets -∗ k rets) ⊢
      machCallWpConc onExit ctx ext stackOf flavor sym ccId args k :=
  machCallWpConc_intro fun cc sig rb cap R hLookup hSig hsp hcap hArgs => by
    have ⟨hNeed, hFlav⟩ := callConvToCallSig?_props hSig; subst hArgs
    have hPreEq := toCallSpec_pre_eq hSig spec rb
    have hPostEq : ∀ rb', (V4CallSpec.toCallSpec sig spec).post ((V4CallSpec.toCallSpec sig spec).sig.readArgs rb)
        ((V4CallSpec.toCallSpec sig spec).sig.readRets rb') = spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb') :=
      fun rb' => toCallSpec_post_eq hSig spec rb rb'
    let R' : SepProp := R ∗ (∀ₛ rets, spec.post (readCallConvArgs cc rb) rets -∗ k rets)
    have hInst : ConcFnSpecAt onExit (ext.symAddr sym) (V4CallSpec.toCallSpec sig spec) ⊢
        (concMode -∗ regsOwn rb -∗ StackBelow rb.sp cap -∗ spec.pre (readCallConvArgs cc rb) -∗ R' -∗
          ((∃ₛ rb'', ⌜CalleeSavedPreservedFor flavor rb rb''⌝ ∗ regsOwn rb'' ∗ StackBelow rb.sp cap ∗
              spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb'') ∗ R') -∗
            MtWp onExit Mask.top rb.x30) -∗ MtWp onExit Mask.top (ext.symAddr sym)) := by
      unfold ConcFnSpecAt
      have hNeed' : (V4CallSpec.toCallSpec sig spec).sig.stackNeed = stackOf sym := hNeed
      have hFlav' : (V4CallSpec.toCallSpec sig spec).sig.flavor = flavor := hFlav
      have h0 := (pers_elim _).trans ((sepForall_elim (fun rb' : MachineRegs => ∀ₛ (cap' : Nat) (R'' : SepProp),
        ⌜rb'.sp.toNat % 16 = 0 ∧ (V4CallSpec.toCallSpec sig spec).sig.stackNeed ≤ cap'⌝ -∗
        concMode -∗ regsOwn rb' -∗ StackBelow rb'.sp cap' -∗
        (V4CallSpec.toCallSpec sig spec).pre ((V4CallSpec.toCallSpec sig spec).sig.readArgs rb') -∗ R'' -∗
        ((∃ₛ rb'', ⌜CalleeSavedPreservedFor (V4CallSpec.toCallSpec sig spec).sig.flavor rb' rb''⌝ ∗
            regsOwn rb'' ∗ StackBelow rb'.sp cap' ∗
            (V4CallSpec.toCallSpec sig spec).post ((V4CallSpec.toCallSpec sig spec).sig.readArgs rb')
              ((V4CallSpec.toCallSpec sig spec).sig.readRets rb'') ∗ R'') -∗
          MtWp onExit Mask.top rb'.x30) -∗ MtWp onExit Mask.top (ext.symAddr sym)) rb).trans
        ((sepForall_elim _ cap).trans (sepForall_elim _ R')))
      have h1 : ConcFnSpecAt onExit (ext.symAddr sym) (V4CallSpec.toCallSpec sig spec) ⊢
          (⌜rb.sp.toNat % 16 = 0 ∧ stackOf sym ≤ cap⌝ -∗ concMode -∗ regsOwn rb -∗ StackBelow rb.sp cap -∗
            spec.pre (readCallConvArgs cc rb) -∗ R' -∗
            ((∃ₛ rb'', ⌜CalleeSavedPreservedFor flavor rb rb''⌝ ∗ regsOwn rb'' ∗ StackBelow rb.sp cap ∗
                spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb'') ∗ R') -∗
              MtWp onExit Mask.top rb.x30) -∗ MtWp onExit Mask.top (ext.symAddr sym)) := by
        unfold ConcFnSpecAt; simpa only [hNeed', hFlav', hPreEq, hPostEq] using h0
      exact h1.trans (sepImp_elim_pure ⟨hsp, hcap⟩)
    have hLiftCont :
        ((∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗
            k (readCallConvRets cc rb') ∗ R) -∗ MtWp onExit Mask.top rb.x30) ⊢
        ((∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗
            spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb') ∗ R') -∗ MtWp onExit Mask.top rb.x30) :=
      sepImp_intro ((sepConj_mono_right _ (sepExists_elim fun rb' => by
        have hApp : (spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb') ∗
            (∀ₛ rets, spec.post (readCallConvArgs cc rb) rets -∗ k rets)) ⊢ k (readCallConvRets cc rb') :=
          (sepConj_mono_right _ (sepForall_elim _ (readCallConvRets cc rb'))).trans (by rw [sepConj_comm]; exact sepImp_elim (Entails.refl _))
        refine Entails.trans ?_ (sepExists_intro _ rb')
        refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left R hApp))))
        dsimp only [R']; sep_perm)).trans (sepImp_elim (Entails.refl _)))
    have hAll := sepConj_mono (sepConj_mono_left R' (sepConj_mono_left (spec.pre (readCallConvArgs cc rb))
      (sepConj_mono_left (StackBelow rb.sp cap) (sepConj_mono_left (regsOwn rb)
        (sepConj_mono_left concMode ((hFn cc sig hLookup hSig).trans hInst)))))) hLiftCont
    refine Entails.trans ?_ (hAll.trans wand6_elim); dsimp only [R']; sep_perm

end MachCallWpConcLemmas

/-! ## 2. Concurrent ABI Lowering Soundness (`Arm64AbiLowerSoundConc[With]` & `Tpidr`) -/

/-- Core concurrent ABI lowering soundness certificate (`wpFnConc` → `MtWp`) at a fixed `tp`. -/
@[expose] def Arm64AbiLowerSoundConcAt (onExit : ProcessOutcome → Prop)
    (entry : BitVec 64) (ctx : SepProp) (envCtx : Arm64EnvCtx) (cc : CallConv Arm64Loc)
    (stackNeed : Nat) (flavor : AbiFlavor) (abPred : (AllocaId → BitVec 64) → Prop)
    (tp : BitVec 64) (fn : V4Fn) : Prop :=
  ∀ (rb : MachineRegs) (cap : Nat) (post tailPost : List Val → SepProp),
    rb.sp.toNat % 16 = 0 → stackNeed ≤ cap →
    ∃ ab : AllocaId → BitVec 64, abPred ab ∧
      (concMode ∗ ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (allocaRes fn.allocas ab -∗
          uninitBupd arm64V4Arch.logic
            (wpFnConc arm64V4Arch arm64V4ConcLogic .erased envCtx { tlsBase := tp } fn ab
              (fun rets => |={Mask.top,Mask.top}=> (allocaRes fn.allocas ab ∗ post rets))
              (fun rets => |={Mask.top,Mask.top}=> (allocaRes fn.allocas ab ∗ tailPost rets))
              (fun out _ => onExit out) (readCallConvArgs cc rb))) ∗
        ((∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗
            (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb'))) -∗
          MtWp onExit Mask.top rb.x30)) ⊢ MtWp onExit Mask.top entry

/-- Concurrent ABI lowering soundness (`wpFnConc` → `MtWp`) parameterized by `abPred`. -/
@[expose] def Arm64AbiLowerSoundConcWith (onExit : ProcessOutcome → Prop)
    (entry : BitVec 64) (ctx : SepProp) (envCtx : Arm64EnvCtx) (cc : CallConv Arm64Loc)
    (stackNeed : Nat) (flavor : AbiFlavor) (abPred : (AllocaId → BitVec 64) → Prop) (fn : V4Fn) : Prop :=
  ∀ tp : BitVec 64, Arm64AbiLowerSoundConcAt onExit entry ctx envCtx cc stackNeed flavor abPred tp fn

/-- Concurrent ABI lowering soundness (`wpFnConc` → `MtWp`, no `abPred`). -/
@[expose] def Arm64AbiLowerSoundConc (onExit : ProcessOutcome → Prop)
    (entry : BitVec 64) (ctx : SepProp) (envCtx : Arm64EnvCtx) (cc : CallConv Arm64Loc)
    (stackNeed : Nat) (flavor : AbiFlavor) (fn : V4Fn) : Prop :=
  Arm64AbiLowerSoundConcWith onExit entry ctx envCtx cc stackNeed flavor (fun _ => True) fn

/-- Alias matching the unified concurrency plan terminology. -/
abbrev Arm64ConcLowerSound := Arm64AbiLowerSoundConc

/-- Concurrent ABI lowering soundness threading `tpidrOwn .discarded tp`, with `abPred`. -/
@[expose] def Arm64AbiLowerSoundConcTpidrWith (onExit : ProcessOutcome → Prop)
    (entry : BitVec 64) (ctx : SepProp) (envCtx : Arm64EnvCtx) (cc : CallConv Arm64Loc)
    (stackNeed : Nat) (flavor : AbiFlavor) (abPred : (AllocaId → BitVec 64) → Prop) (fn : V4Fn) : Prop :=
  ∀ tp : BitVec 64, Arm64AbiLowerSoundConcAt onExit entry (ctx ∗ tpidrOwn .discarded tp) envCtx cc stackNeed flavor abPred tp fn

/-- Concurrent ABI lowering soundness threading `tpidrOwn .discarded tp`. -/
@[expose] def Arm64AbiLowerSoundConcTpidr (onExit : ProcessOutcome → Prop)
    (entry : BitVec 64) (ctx : SepProp) (envCtx : Arm64EnvCtx) (cc : CallConv Arm64Loc)
    (stackNeed : Nat) (flavor : AbiFlavor) (fn : V4Fn) : Prop :=
  Arm64AbiLowerSoundConcTpidrWith onExit entry ctx envCtx cc stackNeed flavor (fun _ => True) fn

private theorem wpFnConc_frame_alloca_fupd {onExit : ProcessOutcome → Prop} {envCtx : Arm64EnvCtx}
    {tp : BitVec 64} {fn : V4Fn} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp} {args : List Val} (R : SepProp) :
    (R ∗ (allocaRes fn.allocas ab -∗
        uninitBupd arm64V4Arch.logic
          (wpFnConc arm64V4Arch arm64V4ConcLogic .erased envCtx { tlsBase := tp } fn ab
            (fun rets => |={Mask.top,Mask.top}=> (allocaRes fn.allocas ab ∗ post rets))
            (fun rets => |={Mask.top,Mask.top}=> (allocaRes fn.allocas ab ∗ tailPost rets))
            (fun out _ => onExit out) args))) ⊢
    (allocaRes fn.allocas ab -∗
      uninitBupd arm64V4Arch.logic
        (wpFnConc arm64V4Arch arm64V4ConcLogic .erased envCtx { tlsBase := tp } fn ab
          (fun rets => |={Mask.top,Mask.top}=> (allocaRes fn.allocas ab ∗ (post rets ∗ R)))
          (fun rets => |={Mask.top,Mask.top}=> (allocaRes fn.allocas ab ∗ (tailPost rets ∗ R)))
          (fun out _ => onExit out) args)) := by
  refine sepImp_intro ?_; rw [sepConj_assoc]
  exact ((sepConj_mono_right R (sepImp_elim (Entails.refl _))).trans
    (uninitBupd_frame_l arm64V4Arch.logic R _)).trans
    (uninitBupd_mono arm64V4Arch.logic <|
      (wpFnConc_frame_l arm64V4Arch arm64V4ConcLogic .erased { tlsBase := tp } fn ab
        (fun out _ => onExit out) envCtx _ _ (arm64WpSyscall_frame_l .erased _ _) R _).trans
      (wpFnConc_mono arm64V4Arch arm64V4ConcLogic .erased envCtx { tlsBase := tp } fn ab
        (fun _ => (fupd_frame_l Mask.top Mask.top R _).trans (fupd_mono (by sep_perm)))
        (fun _ => (fupd_frame_l Mask.top Mask.top R _).trans (fupd_mono (by sep_perm))) (fun _ _ ho => ho) _))

private theorem concCont_dist_or_frame {onExit : ProcessOutcome → Prop} {flavor : AbiFlavor}
    {cc : CallConv Arm64Loc} {rb : MachineRegs} {cap : Nat} {R : SepProp} {post tailPost : List Val → SepProp} :
    ((∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗
        (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb')) ∗ R) -∗ MtWp onExit Mask.top rb.x30) ⊢
    ((∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗
        ((post (readCallConvRets cc rb') ∗ R) ∨ₛ (tailPost (readCallConvRets cc rb') ∗ R))) -∗ MtWp onExit Mask.top rb.x30) := by
  refine sepImp_intro ((sepConj_mono_right _ (sepExists_elim fun rb' => ?_)).trans (sepImp_elim (Entails.refl _)))
  refine Entails.trans ?_ (sepExists_intro _ rb')
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (Entails.of_eq (sepOr_sepConj_left (post (readCallConvRets cc rb')) (tailPost (readCallConvRets cc rb')) R).symm)))

private theorem concCont_merge_or {onExit : ProcessOutcome → Prop} {flavor : AbiFlavor}
    {cc : CallConv Arm64Loc} {rb : MachineRegs} {cap : Nat} {R : SepProp} {k : List Val → SepProp} :
    ((∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗
        k (readCallConvRets cc rb') ∗ R) -∗ MtWp onExit Mask.top rb.x30) ⊢
    ((∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗
        (k (readCallConvRets cc rb') ∨ₛ k (readCallConvRets cc rb')) ∗ R) -∗ MtWp onExit Mask.top rb.x30) := by
  refine sepImp_intro ((sepConj_mono_right _ (sepExists_elim fun rb' => ?_)).trans (sepImp_elim (Entails.refl _)))
  refine Entails.trans ?_ (sepExists_intro _ rb')
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_left R (sepOr_elim (Entails.refl (k (readCallConvRets cc rb'))) (Entails.refl _)))))

section ConcLowerAdapters
variable {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} {envCtx : Arm64EnvCtx}
  {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor} {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}

/-- Frame an arbitrary `R : SepProp` through `Arm64AbiLowerSoundConcAt`. -/
theorem arm64ConcAt_frame {tp : BitVec 64}
    (h : Arm64AbiLowerSoundConcAt onExit entry ctx envCtx cc stackNeed flavor abPred tp fn)
    (rb : MachineRegs) (cap : Nat) (R : SepProp) (post tailPost : List Val → SepProp)
    (hsp : rb.sp.toNat % 16 = 0) (hcap : stackNeed ≤ cap) :
    ∃ ab : AllocaId → BitVec 64, abPred ab ∧
      (concMode ∗ ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (allocaRes fn.allocas ab -∗
          uninitBupd arm64V4Arch.logic
            (wpFnConc arm64V4Arch arm64V4ConcLogic .erased envCtx { tlsBase := tp } fn ab
              (fun rets => |={Mask.top,Mask.top}=> (allocaRes fn.allocas ab ∗ post rets))
              (fun rets => |={Mask.top,Mask.top}=> (allocaRes fn.allocas ab ∗ tailPost rets))
              (fun out _ => onExit out) (readCallConvArgs cc rb))) ∗ R ∗
        ((∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗
            (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb')) ∗ R) -∗
          MtWp onExit Mask.top rb.x30)) ⊢ MtWp onExit Mask.top entry := by
  obtain ⟨ab, hab, hMt⟩ := h rb cap (fun r => post r ∗ R) (fun r => tailPost r ∗ R) hsp hcap
  refine ⟨ab, hab, ?_⟩
  have hStep := sepConj_mono (wpFnConc_frame_alloca_fupd (onExit := onExit) (envCtx := envCtx) (tp := tp)
    (fn := fn) (ab := ab) (post := post) (tailPost := tailPost) (args := readCallConvArgs cc rb) R)
    (concCont_dist_or_frame (onExit := onExit) (flavor := flavor) (cc := cc) (rb := rb) (cap := cap) (R := R) (post := post) (tailPost := tailPost))
  refine Entails.trans ?_ ((sepConj_mono_right (concMode ∗ ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap) hStep).trans (Entails.trans ?_ hMt))
  · sep_perm
  · sep_perm

theorem concAbiCallOk_of_abiLowerSoundConcAt {spec : V4CallSpec SepProp} {tp : BitVec 64}
    (hLower : Arm64AbiLowerSoundConcAt onExit entry ctx envCtx cc stackNeed flavor abPred tp fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64), abPred ab →
      (spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnConc arm64V4Arch arm64V4ConcLogic .erased envCtx { tlsBase := tp } fn ab
          (fun rets => |={Mask.top,Mask.top}=> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |={Mask.top,Mask.top}=> (allocaRes fn.allocas ab ∗ spec.post args rets)) (fun out _ => onExit out) args) :
    ConcAbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed spec) flavor := by
  intro rb cap R hsp hcap; dsimp only [V4CallSpec.toAbiSpec]
  obtain ⟨ab, hab, hMt⟩ := arm64ConcAt_frame hLower rb cap R (spec.post (readCallConvArgs cc rb)) (spec.post (readCallConvArgs cc rb)) hsp hcap
  have hStep := sepConj_mono (sepImp_intro ((hWp (readCallConvArgs cc rb) ab hab).trans (uninitBupd_intro arm64V4Arch.logic _)))
    (concCont_merge_or (onExit := onExit) (flavor := flavor) (cc := cc) (rb := rb) (cap := cap) (R := R) (k := spec.post (readCallConvArgs cc rb)))
  refine Entails.trans ?_ ((sepConj_mono_right (concMode ∗ ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ R) hStep).trans (Entails.trans ?_ hMt))
  · sep_perm
  · sep_perm

theorem concFnSpecAt_of_abiLowerSoundConcWith [SepPersistent ctx] {spec : V4CallSpec SepProp} {sig : CallSig} {tp : BitVec 64}
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hLower : Arm64AbiLowerSoundConcWith onExit entry ctx envCtx cc stackNeed flavor abPred fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64), abPred ab →
      (spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnConc arm64V4Arch arm64V4ConcLogic .erased envCtx { tlsBase := tp } fn ab
          (fun rets => |={Mask.top,Mask.top}=> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |={Mask.top,Mask.top}=> (allocaRes fn.allocas ab ∗ spec.post args rets)) (fun out _ => onExit out) args) :
    ctx ⊢ ConcFnSpecAt onExit entry (V4CallSpec.toCallSpec sig spec) :=
  concFnSpecAt_of_concAbiCallOk hSig (concAbiCallOk_of_abiLowerSoundConcAt (hLower tp) hWp)

theorem concFnSpecAt_of_abiLowerSoundConc [SepPersistent ctx] {spec : V4CallSpec SepProp} {sig : CallSig} {tp : BitVec 64}
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hLower : Arm64AbiLowerSoundConc onExit entry ctx envCtx cc stackNeed flavor fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      (spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnConc arm64V4Arch arm64V4ConcLogic .erased envCtx { tlsBase := tp } fn ab
          (fun rets => |={Mask.top,Mask.top}=> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |={Mask.top,Mask.top}=> (allocaRes fn.allocas ab ∗ spec.post args rets)) (fun out _ => onExit out) args) :
    ctx ⊢ ConcFnSpecAt onExit entry (V4CallSpec.toCallSpec sig spec) :=
  concFnSpecAt_of_abiLowerSoundConcWith hSig hLower fun args ab _ => hWp args ab

theorem concFnSpecAt_of_abiLowerSoundConcTpidr [SepPersistent ctx] {spec : V4CallSpec SepProp} {sig : CallSig} (tp : BitVec 64)
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hLower : Arm64AbiLowerSoundConcTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      (spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnConc arm64V4Arch arm64V4ConcLogic .erased envCtx { tlsBase := tp } fn ab
          (fun rets => |={Mask.top,Mask.top}=> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |={Mask.top,Mask.top}=> (allocaRes fn.allocas ab ∗ spec.post args rets)) (fun out _ => onExit out) args) :
    (ctx ∗ tpidrOwn .discarded tp) ⊢ ConcFnSpecAt onExit entry (V4CallSpec.toCallSpec sig spec) :=
  concFnSpecAt_of_concAbiCallOk hSig (concAbiCallOk_of_abiLowerSoundConcAt (hLower tp) fun args ab _ => hWp args ab)

end ConcLowerAdapters

/-! ## 3. Whole-Program Concurrent Linking via Löb Induction (`Arm64ProgLinkedConc`) -/

/-- Whole-program concurrent linking hypothesis (`Arm64AbiLowerSoundConcWith` + `ConcFnSpecAt`),
    supporting arbitrary mutual recursion via `LaterConcFnSpecAt` (`▷`). -/
structure Arm64ProgLinkedConc (onExit : ProcessOutcome → Prop) (ctx : SepProp) [SepPersistent ctx]
    (P : MidProg) (ext : Arm64EnvCtx) (stackOf : SymId → Nat) (flavor : AbiFlavor := .sysv) : Prop where
  extSound : ∀ sym ccId cc sig spec, P.fns sym = none → ext.calls sym ccId spec →
    ext.callConvs.lookup ccId = some cc → callConvToCallSig? cc (stackOf sym) flavor = some sig →
    ctx ⊢ ConcFnSpecAt onExit (ext.symAddr sym) (V4CallSpec.toCallSpec sig spec)
  fnLower : ∀ sym mf cc (ctx' : SepProp) [SepPersistent ctx'] (envCtx : Arm64EnvCtx),
    (ctx' ⊢ ctx) → P.fns sym = some mf → ext.callConvs.lookup mf.cc = some cc →
    envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd → envCtx.callConvs = ext.callConvs →
    (∀ s cId c sig spec, ext.callConvs.lookup cId = some c → callConvToCallSig? c (stackOf s) flavor = some sig →
      envCtx.calls s cId spec → ctx' ⊢ LaterConcFnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig spec)) →
    Arm64AbiLowerSoundConcWith onExit (ext.symAddr sym) ctx' envCtx cc (stackOf sym) flavor mf.abPred mf.fn

/-- Whole-program concurrent linking hypothesis accepting `Arm64AbiLowerSoundConcTpidrWith`. -/
structure Arm64ProgLinkedConcTpidr (onExit : ProcessOutcome → Prop) (ctx : SepProp) [SepPersistent ctx]
    (P : MidProg) (ext : Arm64EnvCtx) (stackOf : SymId → Nat) (flavor : AbiFlavor := .sysv) : Prop where
  extSound : ∀ sym ccId cc sig spec, P.fns sym = none → ext.calls sym ccId spec →
    ext.callConvs.lookup ccId = some cc → callConvToCallSig? cc (stackOf sym) flavor = some sig →
    ctx ⊢ ConcFnSpecAt onExit (ext.symAddr sym) (V4CallSpec.toCallSpec sig spec)
  fnLower : ∀ sym mf cc (ctx' : SepProp) [SepPersistent ctx'] (envCtx : Arm64EnvCtx),
    (ctx' ⊢ ctx) → P.fns sym = some mf → ext.callConvs.lookup mf.cc = some cc →
    envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd → envCtx.callConvs = ext.callConvs →
    (∀ s cId c sig spec, ext.callConvs.lookup cId = some c → callConvToCallSig? c (stackOf s) flavor = some sig →
      envCtx.calls s cId spec → ctx' ⊢ LaterConcFnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig spec)) →
    Arm64AbiLowerSoundConcTpidrWith onExit (ext.symAddr sym) ctx' envCtx cc (stackOf sym) flavor mf.abPred mf.fn

section ProgLinkConcTheorems
variable {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
  {P : MidProg} {ext : Arm64EnvCtx} {tp : BitVec 64} {stackOf : SymId → Nat} {flavor : AbiFlavor}

private theorem prog_link_sound_conc_core (ctxEff : SepProp) [SepPersistent ctxEff]
    (hExt : ∀ sym ccId cc sig spec, P.fns sym = none → ext.calls sym ccId spec →
      ext.callConvs.lookup ccId = some cc → callConvToCallSig? cc (stackOf sym) flavor = some sig →
      ctxEff ⊢ ConcFnSpecAt onExit (ext.symAddr sym) (V4CallSpec.toCallSpec sig spec))
    (hLower : ∀ sym mf cc (ctx' : SepProp) [SepPersistent ctx'] (envCtx : Arm64EnvCtx),
      (ctx' ⊢ ctxEff) → P.fns sym = some mf → ext.callConvs.lookup mf.cc = some cc →
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd → envCtx.callConvs = ext.callConvs →
      (∀ s cId c sig spec, ext.callConvs.lookup cId = some c → callConvToCallSig? c (stackOf s) flavor = some sig →
        envCtx.calls s cId spec → ctx' ⊢ LaterConcFnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig spec)) →
      Arm64AbiLowerSoundConcAt onExit (ext.symAddr sym) ctx' envCtx cc (stackOf sym) flavor mf.abPred tp mf.fn) :
    CallHandlerLe arm64V4Arch.logic
      (wpProgCallConc arm64V4Arch arm64V4ConcLogic .erased P ext { tlsBase := tp } (fun o _ => onExit o))
      (machCallWpConc onExit ctxEff ext stackOf flavor) := by
  let Goal : SepProp :=
    ∀ₛ sym ccId args k,
      wpProgCallConc arm64V4Arch arm64V4ConcLogic .erased P ext { tlsBase := tp } (fun o _ => onExit o)
        sym ccId args k -∗ machCallWpConc onExit ctxEff ext stackOf flavor sym ccId args k
  have hLoeb : emp ⊢ □ Goal := by
    refine loeb_pers <| sepForall_intro fun sym => sepForall_intro fun ccId =>
      sepForall_intro fun args => sepForall_intro fun k => sepImp_intro ?_
    rw [later_pers]
    refine (sepConj_mono_right (□ ▷ Goal) (wpProgCallConc_unfold arm64V4Arch arm64V4ConcLogic .erased P ext
      { tlsBase := tp } (fun o _ => onExit o) sym ccId args k)).trans ?_
    unfold wpProgCallConcStep
    refine (fupd_frame_l Mask.top Mask.top (□ ▷ Goal) _).trans ((fupd_mono ?_).trans (machCallWpConc_fupd_left sym ccId args k))
    rw [sepConj_comm]
    refine sepImp_elim (uninitBupd_elim arm64V4Arch.logic (Q := _)
      (Φ := (□ ▷ Goal) -∗ machCallWpConc onExit ctxEff ext stackOf flavor sym ccId args k) ?_ ?_ ?_)
    · cases hF : P.fns sym with
      | none =>
          refine sepImp_intro <| (sepConj_mono_right _ (affine_elim (□ ▷ Goal))).trans ?_; rw [sepConj_emp]
          exact sepExists_elim fun spec => pure_sepConj_elim_left fun hExtCall =>
            ext_step_to_machCallWpConc fun cc sig hL hS => hExt sym ccId cc sig spec hF hExtCall hL hS
      | some mf =>
          refine sepImp_intro ?_; change (⌜mf.cc = ccId⌝ ∗ _) ∗ □ ▷ Goal ⊢ _; rw [sepConj_assoc]
          refine pure_sepConj_elim_left fun hCcEq => ?_; subst hCcEq
          let ih : SepProp := □ ▷ Goal; let ctx' : SepProp := ctxEff ∗ ih
          haveI : SepPersistent ctx' := sepPersistent_sepConj ctxEff ih
          let callRecIh : CallHandler SepProp := fun s c vs k' => ih -∗ ▷ machCallWpConc onExit ctxEff ext stackOf flavor s c vs k'
          let envIh : Arm64EnvCtx :=
            { symAddr := ext.symAddr, callsInd := ext.callsInd, callConvs := ext.callConvs
              calls := fun s c sp => ∀ vs, sp.pre vs ⊢ callRecIh s c vs (sp.post vs) }
          have hCallImp : CallHandlerLe arm64V4Arch.logic (laterCallHandler arm64V4ConcLogic
              (wpProgCallConc arm64V4Arch arm64V4ConcLogic .erased P ext { tlsBase := tp } (fun o _ => onExit o))) callRecIh :=
            fun s c vs k' => by
              dsimp only [laterCallHandler, arm64V4ConcLogic, callRecIh, ih]
              refine sepImp_intro <| (sepConj_mono_right _ (pers_elim (▷ Goal))).trans ?_; rw [← later_sep]
              refine later_mono ?_; rw [sepConj_comm]
              exact (sepConj_mono_left _ ((sepForall_elim _ s).trans ((sepForall_elim _ c).trans
                ((sepForall_elim _ vs).trans (sepForall_elim _ k'))))).trans (sepImp_elim (Entails.refl _))
          have hEnvSound : ∀ s cId c sig sp, ext.callConvs.lookup cId = some c →
              callConvToCallSig? c (stackOf s) flavor = some sig → envIh.calls s cId sp →
              ctx' ⊢ LaterConcFnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig sp) := by
            intro s cId c sig sp hLookup hSig hCall; have ⟨hNeed, hFlav⟩ := callConvToCallSig?_props hSig
            unfold LaterConcFnSpecAt; refine (SepPersistent.persistent (P := ctx')).trans (pers_mono ?_)
            refine sepForall_intro fun rb => sepForall_intro fun cap => sepForall_intro fun R =>
              sepImp_intro (pure_elim_r fun ⟨hsp, hcap⟩ =>
                sepImp_intro (sepImp_intro (sepImp_intro (sepImp_intro (sepImp_intro (sepImp_intro ?_))))))
            have hPost : ∀ rb', (V4CallSpec.toCallSpec sig sp).post ((V4CallSpec.toCallSpec sig sp).sig.readArgs rb)
                ((V4CallSpec.toCallSpec sig sp).sig.readRets rb') = sp.post (readCallConvArgs c rb) (readCallConvRets c rb') :=
              fun rb' => toCallSpec_post_eq hSig sp rb rb'
            have hFlav' : (V4CallSpec.toCallSpec sig sp).sig.flavor = flavor := hFlav
            rw [toCallSpec_pre_eq hSig sp rb]; simp only [hPost, hFlav']
            have hEval : (ih ∗ sp.pre (readCallConvArgs c rb)) ⊢
                ▷ machCallWpConc onExit ctxEff ext stackOf flavor s cId (readCallConvArgs c rb) (sp.post (readCallConvArgs c rb)) :=
              (sepConj_mono_right ih (hCall (readCallConvArgs c rb))).trans (by rw [sepConj_comm]; exact sepImp_elim (Entails.refl _))
            have hPair := sepConj_mono hEval (later_intro (concMode ∗ ctxEff ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ R ∗
              ((∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗
                sp.post (readCallConvArgs c rb) (readCallConvRets c rb') ∗ R) -∗ MtWp onExit Mask.top rb.x30)))
            refine Entails.trans ?_ (hPair.trans ?_); · dsimp only [ctx']; sep_perm
            rw [← later_sep]
            refine later_mono (Entails.trans ?_ (machCallWpConc_elim ctxEff (sp.post (readCallConvArgs c rb)) R hLookup hSig hsp (hNeed ▸ hcap) rfl)); sep_perm
          refine machCallWpConc_intro fun cc sig rb cap R hLookup _hSig hsp hcap hArgs => ?_; subst hArgs
          obtain ⟨ab, hab, hMt⟩ := arm64ConcAt_frame
            (hLower sym mf cc ctx' envIh (sepConj_elim_left ctxEff ih) hF hLookup rfl rfl rfl hEnvSound) rb cap R k k hsp hcap
          have hStepWp :
              (arm64V4Arch.logic.sepForallT fun ab' : AllocaId → BitVec 64 =>
                arm64V4Arch.logic.sepImp (arm64V4Arch.logic.pure (mf.abPred ab'))
                  (arm64V4Arch.logic.sepImp (midAllocaRes arm64V4Arch.logic mf.fn.allocas ab')
                    (uninitBupd arm64V4Arch.logic
                      (wpFnConc (midArch arm64V4Arch (laterCallHandler arm64V4ConcLogic
                        (wpProgCallConc arm64V4Arch arm64V4ConcLogic .erased P ext { tlsBase := tp } (fun o _ => onExit o))))
                        arm64V4ConcLogic .erased ext { tlsBase := tp } mf.fn ab'
                        (fun r => arm64V4ConcLogic.fupd arm64V4ConcLogic.maskTop arm64V4ConcLogic.maskTop
                          (arm64V4Arch.logic.sepConj (midAllocaRes arm64V4Arch.logic mf.fn.allocas ab') (k r)))
                        (fun r => arm64V4ConcLogic.fupd arm64V4ConcLogic.maskTop arm64V4ConcLogic.maskTop
                          (arm64V4Arch.logic.sepConj (midAllocaRes arm64V4Arch.logic mf.fn.allocas ab') (k r)))
                        (fun o _ => onExit o) (readCallConvArgs cc rb))))) ⊢
              (allocaRes mf.fn.allocas ab -∗
                uninitBupd arm64V4Arch.logic
                  (wpFnConc arm64V4Arch arm64V4ConcLogic .erased envIh { tlsBase := tp } mf.fn ab
                    (fun r => |={Mask.top,Mask.top}=> (allocaRes mf.fn.allocas ab ∗ k r))
                    (fun r => |={Mask.top,Mask.top}=> (allocaRes mf.fn.allocas ab ∗ k r))
                    (fun o _ => onExit o) (readCallConvArgs cc rb))) := by
            refine ((sepForall_elim _ ab).trans (sepImp_elim_pure hab)).trans ?_; rw [midAllocaRes_arm64_eq]
            exact sepImp_intro ((sepImp_elim (Entails.refl _)).trans
              (uninitBupd_mono arm64V4Arch.logic <|
                (wpFnConc_of_call_imp arm64V4Arch arm64V4ConcLogic .erased { tlsBase := tp } mf.fn ab
                  (fun o _ => onExit o) hCallImp ext (fun _ => Entails.refl _) (fun _ => Entails.refl _) _).trans
                (wpFnConc_midArch_to_env arm64V4Arch arm64V4ConcLogic .erased { tlsBase := tp } mf.fn ab
                  (fun o _ => onExit o) callRecIh ext envIh _ _ rfl (fun _ _ _ h => h) (fun _ _ _ h => h) _)))
          have hPair := sepConj_mono hStepWp (concCont_merge_or (onExit := onExit) (flavor := flavor) (cc := cc) (rb := rb) (cap := cap) (R := R) (k := k))
          refine Entails.trans ?_ ((sepConj_mono_right (concMode ∗ ctx' ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ R) hPair).trans (Entails.trans ?_ hMt))
          · dsimp only [ctx', ih]; sep_perm
          · sep_perm
    · exact sepImp_intro (((bupd_frame_r _ _).trans (bupd_mono (sepImp_elim (Entails.refl _)))).trans
        ((bupd_fupd Mask.top _).trans (machCallWpConc_fupd_left sym ccId args k)))
    · intro addr len P_rest hMat
      refine sepImp_intro ?_; change (ptsToUninit addr len ∗ P_rest) ∗ □ ▷ Goal ⊢ _
      refine Entails.trans ?_ (machCallWpConc_elim_uninit sym ccId args k addr len (P_rest ∗ □ ▷ Goal) fun bs hbs => ?_)
      · sep_perm
      · have hM : (ptsTo addr .full bs ∗ P_rest) ⊢ _ := hMat bs hbs
        refine Entails.trans ?_ ((sepConj_mono_left (□ ▷ Goal) hM).trans (sepImp_elim (Entails.refl _))); sep_perm
  intro sym ccId args k
  rw [← emp_sepConj (wpProgCallConc arm64V4Arch arm64V4ConcLogic .erased P ext { tlsBase := tp } (fun o _ => onExit o) sym ccId args k)]
  exact ((sepConj_mono_left _ (hLoeb.trans (pers_elim Goal))).trans (sepConj_mono_left _ ((sepForall_elim _ sym).trans
    ((sepForall_elim _ ccId).trans ((sepForall_elim _ args).trans (sepForall_elim _ k)))))).trans (sepImp_elim (Entails.refl _))

/-- Whole-program concurrent linking soundness (`wpProgCallConc` → `machCallWpConc`) via Löb. -/
theorem prog_link_sound_conc (hLinked : Arm64ProgLinkedConc onExit ctx P ext stackOf flavor) :
    CallHandlerLe arm64V4Arch.logic
      (wpProgCallConc arm64V4Arch arm64V4ConcLogic .erased P ext { tlsBase := tp } (fun o _ => onExit o))
      (machCallWpConc onExit ctx ext stackOf flavor) :=
  prog_link_sound_conc_core ctx hLinked.extSound fun sym mf cc ctx' _ envCtx hCtx hF hCc hS hI hC hE =>
    hLinked.fnLower sym mf cc ctx' envCtx hCtx hF hCc hS hI hC hE tp

/-- Whole-program concurrent linking soundness accepting `Arm64AbiLowerSoundConcTpidrWith` certs. -/
theorem prog_link_sound_conc_tpidr (hLinked : Arm64ProgLinkedConcTpidr onExit ctx P ext stackOf flavor) :
    CallHandlerLe arm64V4Arch.logic
      (wpProgCallConc arm64V4Arch arm64V4ConcLogic .erased P ext { tlsBase := tp } (fun o _ => onExit o))
      (machCallWpConc onExit (ctx ∗ tpidrOwn .discarded tp) ext stackOf flavor) :=
  prog_link_sound_conc_core (ctx ∗ tpidrOwn .discarded tp)
    (fun sym ccId cc sig spec hF hE hL hS => (sepConj_elim_left ctx _).trans (hLinked.extSound sym ccId cc sig spec hF hE hL hS))
    fun sym mf cc ctx' _ envCtx hCtx hF hCc hS hI hC hE rb cap post tailPost hsp hcap => by
      obtain ⟨ab, hab, hMt⟩ := hLinked.fnLower sym mf cc ctx' envCtx (hCtx.trans (sepConj_elim_left ctx _)) hF hCc hS hI hC hE tp rb cap post tailPost hsp hcap
      have hSplit : ctx' ⊢ (ctx' ∗ tpidrOwn .discarded tp) := by
        conv => lhs; rw [pers_dup ctx']
        exact sepConj_mono_right ctx' (hCtx.trans (sepConj_elim_right ctx _))
      let F : SepProp := concMode ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (allocaRes mf.fn.allocas ab -∗ uninitBupd arm64V4Arch.logic
          (wpFnConc arm64V4Arch arm64V4ConcLogic .erased envCtx { tlsBase := tp } mf.fn ab
            (fun rets => |={Mask.top,Mask.top}=> (allocaRes mf.fn.allocas ab ∗ post rets))
            (fun rets => |={Mask.top,Mask.top}=> (allocaRes mf.fn.allocas ab ∗ tailPost rets))
            (fun out _ => onExit out) (readCallConvArgs cc rb))) ∗
        ((∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗
          (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb'))) -∗ MtWp onExit Mask.top rb.x30)
      refine ⟨ab, hab, Entails.trans ?_ ((sepConj_mono_left F hSplit).trans (Entails.trans ?_ hMt))⟩
      · dsimp only [F]; sep_perm
      · dsimp only [F]; sep_perm

end ProgLinkConcTheorems

/-! ## 4. Entry Bridges: `wpProgCallConc` → `ConcFnSpecAt` / `ConcAbiCallOk` -/

section ConcEntryBridges
variable {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
  {P : MidProg} {ext : Arm64EnvCtx} {stackOf : SymId → Nat} {flavor : AbiFlavor}
  {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc} {sig : CallSig} {spec : V4CallSpec SepProp} {tp : BitVec 64}

private theorem concAbiCallOk_of_machCallWpConc_ctx {ctxEff : SepProp} [SepPersistent ctxEff]
    (hLookup : ext.callConvs.lookup ccId = some cc) (hSig : callConvToCallSig? cc (stackOf sym) flavor = some sig)
    (hStep : ∀ args, (ctxEff ∗ spec.pre args) ⊢ machCallWpConc onExit ctxEff ext stackOf flavor sym ccId args (spec.post args)) :
    ConcAbiCallOk onExit (ext.symAddr sym) ctxEff (V4CallSpec.toAbiSpec cc (stackOf sym) spec) flavor := by
  intro rb cap R hsp hcap; dsimp only [V4CallSpec.toAbiSpec]
  have hDup : (ctxEff ∗ spec.pre (readCallConvArgs cc rb)) ⊢ (ctxEff ∗ (ctxEff ∗ spec.pre (readCallConvArgs cc rb))) := by
    conv => lhs; rw [pers_dup ctxEff]
    sep_perm
  let F : SepProp := concMode ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ R ∗
    ((∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗
      spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb') ∗ R) -∗ MtWp onExit Mask.top rb.x30)
  refine Entails.trans ?_ ((sepConj_mono_left F (hDup.trans (sepConj_mono_right ctxEff (hStep (readCallConvArgs cc rb))))).trans
    (Entails.trans ?_ (machCallWpConc_elim ctxEff (spec.post (readCallConvArgs cc rb)) R hLookup hSig hsp hcap rfl)))
  · dsimp only [F]; sep_perm
  · dsimp only [F]; sep_perm

theorem concAbiCallOk_of_wpProgCallConc_ctx (hLinked : Arm64ProgLinkedConc onExit ctx P ext stackOf flavor)
    (hLookup : ext.callConvs.lookup ccId = some cc) (hSig : callConvToCallSig? cc (stackOf sym) flavor = some sig)
    (hWp : ∀ args, (ctx ∗ spec.pre args) ⊢ wpProgCallConc arm64V4Arch arm64V4ConcLogic .erased P ext { tlsBase := tp } (fun o _ => onExit o) sym ccId args (spec.post args)) :
    ConcAbiCallOk onExit (ext.symAddr sym) ctx (V4CallSpec.toAbiSpec cc (stackOf sym) spec) flavor :=
  concAbiCallOk_of_machCallWpConc_ctx hLookup hSig fun args => (hWp args).trans (prog_link_sound_conc (tp := tp) hLinked sym ccId args (spec.post args))

theorem concAbiCallOk_of_wpProgCallConc (hLinked : Arm64ProgLinkedConc onExit ctx P ext stackOf flavor)
    (hLookup : ext.callConvs.lookup ccId = some cc) (hSig : callConvToCallSig? cc (stackOf sym) flavor = some sig)
    (hWp : ∀ args, spec.pre args ⊢ wpProgCallConc arm64V4Arch arm64V4ConcLogic .erased P ext { tlsBase := tp } (fun o _ => onExit o) sym ccId args (spec.post args)) :
    ConcAbiCallOk onExit (ext.symAddr sym) ctx (V4CallSpec.toAbiSpec cc (stackOf sym) spec) flavor :=
  concAbiCallOk_of_wpProgCallConc_ctx hLinked hLookup hSig fun args => (sepConj_elim_right ctx _).trans (hWp args)

theorem concFnSpecAt_of_wpProgCallConc_ctx (hLinked : Arm64ProgLinkedConc onExit ctx P ext stackOf flavor)
    (hLookup : ext.callConvs.lookup ccId = some cc) (hSig : callConvToCallSig? cc (stackOf sym) flavor = some sig)
    (hWp : ∀ args, (ctx ∗ spec.pre args) ⊢ wpProgCallConc arm64V4Arch arm64V4ConcLogic .erased P ext { tlsBase := tp } (fun o _ => onExit o) sym ccId args (spec.post args)) :
    ctx ⊢ ConcFnSpecAt onExit (ext.symAddr sym) (V4CallSpec.toCallSpec sig spec) :=
  concFnSpecAt_of_concAbiCallOk hSig (concAbiCallOk_of_wpProgCallConc_ctx hLinked hLookup hSig hWp)

theorem concFnSpecAt_of_wpProgCallConc (hLinked : Arm64ProgLinkedConc onExit ctx P ext stackOf flavor)
    (hLookup : ext.callConvs.lookup ccId = some cc) (hSig : callConvToCallSig? cc (stackOf sym) flavor = some sig)
    (hWp : ∀ args, spec.pre args ⊢ wpProgCallConc arm64V4Arch arm64V4ConcLogic .erased P ext { tlsBase := tp } (fun o _ => onExit o) sym ccId args (spec.post args)) :
    ctx ⊢ ConcFnSpecAt onExit (ext.symAddr sym) (V4CallSpec.toCallSpec sig spec) :=
  concFnSpecAt_of_concAbiCallOk hSig (concAbiCallOk_of_wpProgCallConc hLinked hLookup hSig hWp)

theorem concFnSpecAt_of_wpProgCallConc_tpidr_ctx (hLinked : Arm64ProgLinkedConcTpidr onExit ctx P ext stackOf flavor)
    (hLookup : ext.callConvs.lookup ccId = some cc) (hSig : callConvToCallSig? cc (stackOf sym) flavor = some sig)
    (hWp : ∀ args, (ctx ∗ spec.pre args) ⊢ wpProgCallConc arm64V4Arch arm64V4ConcLogic .erased P ext { tlsBase := tp } (fun o _ => onExit o) sym ccId args (spec.post args)) :
    (ctx ∗ tpidrOwn .discarded tp) ⊢ ConcFnSpecAt onExit (ext.symAddr sym) (V4CallSpec.toCallSpec sig spec) :=
  concFnSpecAt_of_concAbiCallOk hSig <| concAbiCallOk_of_machCallWpConc_ctx hLookup hSig fun args =>
    ((sepConj_mono_left (spec.pre args) (sepConj_elim_left ctx _)).trans (hWp args)).trans
      (prog_link_sound_conc_tpidr (tp := tp) hLinked sym ccId args (spec.post args))

theorem concFnSpecAt_of_wpProgCallConc_tpidr (hLinked : Arm64ProgLinkedConcTpidr onExit ctx P ext stackOf flavor)
    (hLookup : ext.callConvs.lookup ccId = some cc) (hSig : callConvToCallSig? cc (stackOf sym) flavor = some sig)
    (hWp : ∀ args, spec.pre args ⊢ wpProgCallConc arm64V4Arch arm64V4ConcLogic .erased P ext { tlsBase := tp } (fun o _ => onExit o) sym ccId args (spec.post args)) :
    (ctx ∗ tpidrOwn .discarded tp) ⊢ ConcFnSpecAt onExit (ext.symAddr sym) (V4CallSpec.toCallSpec sig spec) :=
  concFnSpecAt_of_wpProgCallConc_tpidr_ctx hLinked hLookup hSig fun args => (sepConj_elim_right ctx _).trans (hWp args)

theorem concFnSpecAt_of_wpProgCallConc_withTpidr (hLinked : Arm64ProgLinkedConcTpidr onExit ctx P ext stackOf flavor)
    (hLookup : ext.callConvs.lookup ccId = some cc) (hSig : callConvToCallSig? cc (stackOf sym) flavor = some sig)
    (hPreTp : ∀ args, spec.pre args ⊢ ∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗ spec.pre args)
    (hWp : ∀ (tp : BitVec 64) (args : List Val), (ctx ∗ spec.pre args) ⊢ wpProgCallConc arm64V4Arch arm64V4ConcLogic .erased P ext { tlsBase := tp } (fun o _ => onExit o) sym ccId args (spec.post args)) :
    ctx ⊢ ConcFnSpecAt onExit (ext.symAddr sym) (V4CallSpec.toCallSpec sig spec) :=
  concFnSpecAt_of_concAbiCallOk hSig fun rb cap R hsp hcap => by
    dsimp only [V4CallSpec.toAbiSpec]
    let F : SepProp := concMode ∗ ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ R ∗
      ((∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗
        spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb') ∗ R) -∗ MtWp onExit Mask.top rb.x30)
    refine Entails.trans ?_ ((sepConj_mono_left F (hPreTp (readCallConvArgs cc rb))).trans ?_)
    · dsimp only [F]; sep_perm
    · rw [sepExists_sepConj_left]; refine sepExists_elim fun tp' => ?_
      have hOk := concAbiCallOk_of_machCallWpConc_ctx (ctxEff := ctx ∗ tpidrOwn .discarded tp') hLookup hSig fun args =>
        ((sepConj_mono_left (spec.pre args) (sepConj_elim_left ctx _)).trans (hWp tp' args)).trans
          (prog_link_sound_conc_tpidr (tp := tp') hLinked sym ccId args (spec.post args))
      have hCall := hOk rb cap R hsp hcap; dsimp only [V4CallSpec.toAbiSpec] at hCall
      refine Entails.trans ?_ hCall; dsimp only [F]; sep_perm

end ConcEntryBridges

/-! ## 5. Commuting Square (`wpProgCall` ↔ `wpProgCallConc`, `machCallWp` ↔ `machCallWpConc`) -/

section CommutingSquare
variable {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
  {P : MidProg} {ext : Arm64EnvCtx} {tp : BitVec 64} {stackOf : SymId → Nat} {flavor : AbiFlavor}

/-- Top arrow of the commuting square: sequential AArch64 `wpProgCall` → `wpProgCallConc`. -/
theorem wpProgCall_to_wpProgCallConc_arm64 (cfg : Arm64CallCfg)
    (onExitEff : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop) :
    CallHandlerLe arm64V4Arch.logic (wpProgCall arm64V4Arch .erased P ext cfg onExitEff)
      (wpProgCallConc arm64V4Arch arm64V4ConcLogic .erased P ext cfg onExitEff) :=
  wpProgCall_to_wpProgCallConc arm64V4Arch arm64V4ConcLogic .erased P ext cfg onExitEff

omit [SepPersistent ctx] in
/-- Bottom arrow of the commuting square: sequential `machCallWp` (`Reaches`) → `machCallWpConc` (`MtWp`). -/
theorem machCallWp_to_machCallWpConc :
    CallHandlerLe arm64V4Arch.logic (machCallWp onExit ctx ext stackOf flavor) (machCallWpConc onExit ctx ext stackOf flavor) :=
  fun sym ccId args k => by
    unfold machCallWp; refine sepExists_elim fun P_pre => pure_sepConj_elim_left fun hReachAll => ?_
    refine machCallWpConc_intro fun cc sig rb cap R hLookup hSig hsp hcap hArgs => ?_
    have hContAdapt : ((∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗
        k (readCallConvRets cc rb') ∗ R) -∗ MtWp onExit Mask.top rb.x30) ⊢
      (∀ₛ pc', ((⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp cap ∗ k (readCallConvRets cc rb')) ∗ R) -∗ MtWp onExit Mask.top pc') :=
      sepForall_intro fun pc' => sepImp_intro <| by
        rw [sepConj_comm, sepConj_assoc, sepConj_assoc]; refine pure_sepConj_elim_left fun hpc => ?_; subst hpc
        rw [sepConj_comm]
        have hPush : ((∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗ k (readCallConvRets cc rb')) ∗ R) ⊢
            (∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗ k (readCallConvRets cc rb') ∗ R) := by
          rw [sepExists_sepConj_left]; exact sepExists_elim fun rb' => by refine Entails.trans ?_ (sepExists_intro _ rb'); sep_perm
        refine Entails.trans ?_ ((sepConj_mono_right _ hPush).trans (sepImp_elim (Entails.refl _))); sep_perm
    refine Entails.trans ?_ ((sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hContAdapt))).trans
      (reaches_to_mtWp_frame R (hReachAll cc sig hLookup hSig rb cap hsp hcap hArgs))); sep_perm

/-- Left-then-bottom commuting path (`wpProgCall` → `machCallWp` → `machCallWpConc`). -/
theorem wpProgCall_to_machCallWpConc_of_seq (hLinked : Arm64ProgLinked onExit ctx P ext stackOf flavor) :
    CallHandlerLe arm64V4Arch.logic (wpProgCall arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o))
      (machCallWpConc onExit ctx ext stackOf flavor) :=
  fun s c a k => (prog_link_sound (tp := tp) hLinked s c a k).trans (machCallWp_to_machCallWpConc s c a k)

/-- Top-then-right commuting path (`wpProgCall` → `wpProgCallConc` → `machCallWpConc`). -/
theorem wpProgCall_to_machCallWpConc_of_conc (hLinked : Arm64ProgLinkedConc onExit ctx P ext stackOf flavor) :
    CallHandlerLe arm64V4Arch.logic (wpProgCall arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o))
      (machCallWpConc onExit ctx ext stackOf flavor) :=
  fun s c a k => (wpProgCall_to_wpProgCallConc_arm64 { tlsBase := tp } (fun o _ => onExit o) s c a k).trans
    (prog_link_sound_conc (tp := tp) hLinked s c a k)

/-- Lift any sequential `wpProgCall` proof directly into `ConcFnSpecAt` over `Arm64ProgLinkedConc`. -/
theorem concFnSpecAt_of_wpProgCall_via_conc {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc} {sig : CallSig} {spec : V4CallSpec SepProp}
    (hLinked : Arm64ProgLinkedConc onExit ctx P ext stackOf flavor)
    (hLookup : ext.callConvs.lookup ccId = some cc) (hSig : callConvToCallSig? cc (stackOf sym) flavor = some sig)
    (hWp : ∀ args, spec.pre args ⊢ wpProgCall arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o) sym ccId args (spec.post args)) :
    ctx ⊢ ConcFnSpecAt onExit (ext.symAddr sym) (V4CallSpec.toCallSpec sig spec) :=
  concFnSpecAt_of_wpProgCallConc hLinked hLookup hSig fun args =>
    (hWp args).trans (wpProgCall_to_wpProgCallConc_arm64 { tlsBase := tp } (fun o _ => onExit o) sym ccId args (spec.post args))

end CommutingSquare

/-! ## 6. Tier-1 `Mem2Reg` + `BufReaches` / `BufWitness` Concurrent Lifters -/

section Tier1ConcLifters
variable {onExit : ProcessOutcome → Prop} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
  {fn : V4Fn} {plan : Mem2RegPlan} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}

private theorem wpFnTerm_bupd_to_wpFnConc_fupd_arm64 {onExitEff : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop} {args : List Val} :
    wpFnTerm arm64V4Arch .erased envCtx cfg fn ab
      (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets)) (fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets)) onExitEff args ⊢
    wpFnConc arm64V4Arch arm64V4ConcLogic .erased envCtx cfg fn ab
      (fun rets => |={Mask.top,Mask.top}=> (allocaRes fn.allocas ab ∗ post rets))
      (fun rets => |={Mask.top,Mask.top}=> (allocaRes fn.allocas ab ∗ tailPost rets)) onExitEff args :=
  (wpFnTerm_to_wpFnConc arm64V4Arch arm64V4ConcLogic .erased envCtx cfg fn ab _ _ onExitEff args).trans
    (wpFnConc_mono arm64V4Arch arm64V4ConcLogic .erased envCtx cfg fn ab
      (fun _ => bupd_fupd Mask.top _) (fun _ => bupd_fupd Mask.top _) (fun _ _ h => h) args)

private theorem wpFnTerm_bupd_to_wpFnConc_fupd_mid {callRec : CallHandler SepProp}
    {onExitEff : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop} {args : List Val} :
    wpFnTerm (midArch arm64V4Arch callRec) .erased envCtx cfg fn ab
      (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets)) (fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets)) onExitEff args ⊢
    wpFnConc (midArch arm64V4Arch callRec) arm64V4ConcLogic .erased envCtx cfg fn ab
      (fun rets => |={Mask.top,Mask.top}=> (allocaRes fn.allocas ab ∗ post rets))
      (fun rets => |={Mask.top,Mask.top}=> (allocaRes fn.allocas ab ∗ tailPost rets)) onExitEff args :=
  (wpFnTerm_to_wpFnConc (midArch arm64V4Arch callRec) arm64V4ConcLogic .erased envCtx cfg fn ab _ _ onExitEff args).trans
    (wpFnConc_mono (midArch arm64V4Arch callRec) arm64V4ConcLogic .erased envCtx cfg fn ab
      (fun _ => bupd_fupd Mask.top _) (fun _ => bupd_fupd Mask.top _) (fun _ _ h => h) args)

theorem wpFnConc_of_wpPromotedBlock (hValid : checkMem2Reg fn plan = true) {args : List Val} {pre : SepProp}
    (hEntry : (pre ∗ planKeptRes arm64V4Arch.logic fn.allocas plan ab) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit fn plan post tailPost fn.entry args (initRegs plan)) :
    (pre ∗ allocaRes fn.allocas ab) ⊢ wpFnConc arm64V4Arch arm64V4ConcLogic .erased envCtx cfg fn ab
      (fun rets => |={Mask.top,Mask.top}=> (allocaRes fn.allocas ab ∗ post rets))
      (fun rets => |={Mask.top,Mask.top}=> (allocaRes fn.allocas ab ∗ tailPost rets)) (fun o _ => onExit o) args := by
  have hTerm := wpFnTerm_of_wpPromotedBlock arm64V4Arch envCtx cfg ab (fun o _ => onExit o) fn plan hValid pre post tailPost args hEntry
  simp only [boundedAllocas_eq_allocaRes] at hTerm; exact hTerm.trans wpFnTerm_bupd_to_wpFnConc_fupd_arm64

theorem wpFnConc_of_wpPromotedBlock_noKept (hValid : checkMem2Reg fn plan = true) (hNil : plan.kept = []) {args : List Val} {pre : SepProp}
    (hEntry : pre ⊢ arm64WpPromotedBlock envCtx cfg ab onExit fn plan post tailPost fn.entry args (initRegs plan)) :
    (pre ∗ allocaRes fn.allocas ab) ⊢ wpFnConc arm64V4Arch arm64V4ConcLogic .erased envCtx cfg fn ab
      (fun rets => |={Mask.top,Mask.top}=> (allocaRes fn.allocas ab ∗ post rets))
      (fun rets => |={Mask.top,Mask.top}=> (allocaRes fn.allocas ab ∗ tailPost rets)) (fun o _ => onExit o) args := by
  have hTerm := wpFnTerm_of_wpPromotedBlock_noKept arm64V4Arch envCtx cfg ab (fun o _ => onExit o) fn plan hValid hNil pre post tailPost args hEntry
  simp only [boundedAllocas_eq_allocaRes] at hTerm; exact hTerm.trans wpFnTerm_bupd_to_wpFnConc_fupd_arm64

theorem wpFnConc_of_bufWitness (hValid : checkMem2Reg fn plan = true) (hNil : plan.kept = []) {args : List Val} {pre : SepProp}
    (hWit : pre ⊢ BufWitness (promoteFn fn plan) envCtx.symAddr ab cfg.tlsBase fn.entry args (initRegs plan) post) :
    (pre ∗ allocaRes fn.allocas ab) ⊢ wpFnConc arm64V4Arch arm64V4ConcLogic .erased envCtx cfg fn ab
      (fun rets => |={Mask.top,Mask.top}=> (allocaRes fn.allocas ab ∗ post rets))
      (fun rets => |={Mask.top,Mask.top}=> (allocaRes fn.allocas ab ∗ tailPost rets)) (fun o _ => onExit o) args :=
  (wpFnTerm_of_bufWitness hValid hNil hWit).trans wpFnTerm_bupd_to_wpFnConc_fupd_arm64

section ProgTier1
variable {P : MidProg} {ext : Arm64EnvCtx} {sym : SymId} {cc : CallConvId} {mf : MidFn}
  {args : List Val} {Pre : SepProp} {k : List Val → SepProp}

theorem wpProgCallConc_of_wpPromotedBlock (plan : Mem2RegPlan) (hLookup : P.fns sym = some mf) (hCc : mf.cc = cc)
    (hValid : checkMem2Reg mf.fn plan = true)
    (hEntry : ∀ ab, mf.abPred ab → (Pre ∗ planKeptRes arm64V4Arch.logic mf.fn.allocas plan ab) ⊢
      wpPromotedBlock (progArchConc arm64V4Arch arm64V4ConcLogic .erased P ext cfg (fun o _ => onExit o)) ext cfg ab (fun o _ => onExit o) mf.fn plan k k mf.fn.entry args (initRegs plan)) :
    Pre ⊢ wpProgCallConc arm64V4Arch arm64V4ConcLogic .erased P ext cfg (fun o _ => onExit o) sym cc args k :=
  wpProgCallConc_of_wpFnConc hLookup hCc fun ab hab => by
    rw [midAllocaRes_arm64_eq]
    have hTerm := wpFnTerm_of_wpPromotedBlock (progArchConc arm64V4Arch arm64V4ConcLogic .erased P ext cfg (fun o _ => onExit o)) ext cfg ab (fun o _ => onExit o) mf.fn plan hValid Pre k k args (hEntry ab hab)
    dsimp only [progArchConc, midArch] at hTerm; simp only [boundedAllocas_eq_allocaRes] at hTerm
    exact hTerm.trans wpFnTerm_bupd_to_wpFnConc_fupd_mid

theorem wpProgCallConc_of_wpPromotedBlock_noKept (plan : Mem2RegPlan) (hLookup : P.fns sym = some mf) (hCc : mf.cc = cc)
    (hValid : checkMem2Reg mf.fn plan = true) (hNil : plan.kept = [])
    (hEntry : ∀ ab, mf.abPred ab → Pre ⊢ wpPromotedBlock (progArchConc arm64V4Arch arm64V4ConcLogic .erased P ext cfg (fun o _ => onExit o)) ext cfg ab (fun o _ => onExit o) mf.fn plan k k mf.fn.entry args (initRegs plan)) :
    Pre ⊢ wpProgCallConc arm64V4Arch arm64V4ConcLogic .erased P ext cfg (fun o _ => onExit o) sym cc args k :=
  wpProgCallConc_of_wpFnConc hLookup hCc fun ab hab => by
    rw [midAllocaRes_arm64_eq]
    have hTerm := wpFnTerm_of_wpPromotedBlock_noKept (progArchConc arm64V4Arch arm64V4ConcLogic .erased P ext cfg (fun o _ => onExit o)) ext cfg ab (fun o _ => onExit o) mf.fn plan hValid hNil Pre k k args (hEntry ab hab)
    dsimp only [progArchConc, midArch] at hTerm; simp only [boundedAllocas_eq_allocaRes] at hTerm
    exact hTerm.trans wpFnTerm_bupd_to_wpFnConc_fupd_mid

theorem wpProgCallConc_of_bufReaches_noKept {rets : List Val} {m₀ m₁ : BufMem} {F : SepProp}
    (plan : Mem2RegPlan) (hLookup : P.fns sym = some mf) (hCc : mf.cc = cc) (hValid : checkMem2Reg mf.fn plan = true) (hNil : plan.kept = [])
    (hReach : ∀ ab, mf.abPred ab → BufReaches (promoteFn mf.fn plan) ext.symAddr ab cfg.tlsBase (fun out m' => (∃ nrs, out = .ret rets nrs) ∧ m' = m₁) mf.fn.entry args (initRegs plan) m₀)
    (hPost : (interpBufMem arm64V4Arch.logic m₁ ∗ F) ⊢ k rets) :
    (interpBufMem arm64V4Arch.logic m₀ ∗ F) ⊢ wpProgCallConc arm64V4Arch arm64V4ConcLogic .erased P ext cfg (fun o _ => onExit o) sym cc args k :=
  (wpProgCall_of_bufReaches_noKept (A := arm64V4Arch) plan hLookup hCc hValid hNil hReach hPost).trans
    (wpProgCall_to_wpProgCallConc_arm64 cfg (fun o _ => onExit o) sym cc args k)

theorem wpProgCallConc_of_bufWitness (plan : Mem2RegPlan) (hLookup : P.fns sym = some mf) (hCc : mf.cc = cc)
    (hValid : checkMem2Reg mf.fn plan = true) (hNil : plan.kept = [])
    (hWit : ∀ ab, mf.abPred ab → Pre ⊢ BufWitness (promoteFn mf.fn plan) ext.symAddr ab cfg.tlsBase mf.fn.entry args (initRegs plan) k) :
    Pre ⊢ wpProgCallConc arm64V4Arch arm64V4ConcLogic .erased P ext cfg (fun o _ => onExit o) sym cc args k := by
  haveI : BufRawSound arm64BufRawSem
      (progArchConc arm64V4Arch arm64V4ConcLogic .erased P ext cfg (fun o _ => onExit o)) cfg :=
    @instBufRawSoundArm64 (progArchConc arm64V4Arch arm64V4ConcLogic .erased P ext cfg (fun o _ => onExit o))
      (instHasArm64RawMidArch _) cfg
  exact wpProgCallConc_of_wpFnConc hLookup hCc fun ab hab => by
    rw [midAllocaRes_arm64_eq]
    have hTerm : (Pre ∗ allocaRes mf.fn.allocas ab) ⊢
        wpFnTerm (progArchConc arm64V4Arch arm64V4ConcLogic .erased P ext cfg (fun o _ => onExit o)) .erased ext cfg mf.fn ab
          (fun r => |==> (allocaRes mf.fn.allocas ab ∗ k r)) (fun r => |==> (allocaRes mf.fn.allocas ab ∗ k r)) (fun o _ => onExit o) args := by
      refine (sepConj_mono_left _ (hWit ab hab)).trans ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun m₀ => ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun m₁ => ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun F => ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun rets => ?_
      rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hReach => ?_
      have hPost : (interpBufMem arm64V4Arch.logic m₁ ∗ (F ∗ ((interpBufMem arm64V4Arch.logic m₁ ∗ F) -∗ k rets))) ⊢ k rets := by
        rw [← sepConj_assoc, sepConj_comm]; exact sepImp_elim (Entails.refl _)
      have hB := wpFnTerm_of_bufReaches_noKept (progArchConc arm64V4Arch arm64V4ConcLogic .erased P ext cfg (fun o _ => onExit o))
        ext cfg ab (fun o _ => onExit o) (arm64WpSyscall_frame_l .erased cfg _) mf.fn plan hValid hNil args rets m₀ m₁
        (F ∗ ((interpBufMem arm64V4Arch.logic m₁ ∗ F) -∗ k rets)) k k hReach hPost
      dsimp only [progArchConc, midArch] at hB; simp only [boundedAllocas_eq_allocaRes] at hB
      have hB' : ((interpBufMem arm64V4Arch.logic m₀ ∗ (F ∗ ((interpBufMem arm64V4Arch.logic m₁ ∗ F) -∗ k rets))) ∗ allocaRes mf.fn.allocas ab) ⊢ _ := hB
      refine Entails.trans ?_ hB'; sep_perm
    exact hTerm.trans wpFnTerm_bupd_to_wpFnConc_fupd_mid

theorem wpProgCallConc_of_pureReaches {rets : List Val} (plan : Mem2RegPlan) (hLookup : P.fns sym = some mf) (hCc : mf.cc = cc)
    (hValid : checkMem2Reg mf.fn plan = true) (hNil : plan.kept = [])
    (hReach : ∀ ab, mf.abPred ab → BufReaches (promoteFn mf.fn plan) ext.symAddr ab cfg.tlsBase (fun out m' => (∃ nrs, out = .ret rets nrs) ∧ m' = []) mf.fn.entry args (initRegs plan) [])
    (hPost : Pre ⊢ k rets) :
    Pre ⊢ wpProgCallConc arm64V4Arch arm64V4ConcLogic .erased P ext cfg (fun o _ => onExit o) sym cc args k :=
  (wpProgCall_of_pureReaches (A := arm64V4Arch) plan hLookup hCc hValid hNil hReach hPost).trans
    (wpProgCall_to_wpProgCallConc_arm64 cfg (fun o _ => onExit o) sym cc args k)

end ProgTier1

section FnSpecTier1
variable {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor} {sig : CallSig}

theorem concFnSpecAt_of_funcIR_buf_conc (hValid : checkMem2Reg fn plan = true) (hNil : plan.kept = [])
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig) (hLower : Arm64AbiLowerSoundConc onExit entry ctx envCtx cc stackNeed flavor fn)
    (spec : V4CallSpec SepProp) (hProof : ∀ args ab, spec.pre args ⊢ BufWitness (promoteFn fn plan) envCtx.symAddr ab 0#64 fn.entry args (initRegs plan) (spec.post args)) :
    ctx ⊢ ConcFnSpecAt onExit entry (V4CallSpec.toCallSpec sig spec) :=
  concFnSpecAt_of_abiLowerSoundConc (tp := 0#64) hSig hLower fun args ab =>
    wpFnConc_of_bufWitness (cfg := { tlsBase := 0#64 }) hValid hNil (hProof args ab)

theorem concFnSpecAt_of_funcIR_promoted_conc (hValid : checkMem2Reg fn plan = true)
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig) (hLower : Arm64AbiLowerSoundConc onExit entry ctx envCtx cc stackNeed flavor fn)
    (spec : V4CallSpec SepProp)
    (hProof : ∀ args ab, AllocaBounds fn.allocas ab → (spec.pre args ∗ planKeptRes arm64V4Arch.logic fn.allocas plan ab) ⊢
      arm64WpPromotedBlock envCtx { tlsBase := 0#64 } ab onExit fn plan (spec.post args) (spec.post args) fn.entry args (initRegs plan)) :
    ctx ⊢ ConcFnSpecAt onExit entry (V4CallSpec.toCallSpec sig spec) :=
  concFnSpecAt_of_abiLowerSoundConc (tp := 0#64) hSig hLower fun args ab => by
    refine (sepConj_mono_right _ (allocaRes_extract_bounds fn.allocas ab)).trans ?_
    rw [sepConj_comm, sepConj_assoc]; refine pure_sepConj_elim_left fun hB => ?_; rw [sepConj_comm]
    exact wpFnConc_of_wpPromotedBlock (cfg := { tlsBase := 0#64 }) hValid (hProof args ab hB)

theorem concFnSpecAt_of_funcIR_promoted_noKept_conc (hValid : checkMem2Reg fn plan = true) (hNil : plan.kept = [])
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig) (hLower : Arm64AbiLowerSoundConc onExit entry ctx envCtx cc stackNeed flavor fn)
    (spec : V4CallSpec SepProp)
    (hProof : ∀ args ab, AllocaBounds fn.allocas ab → spec.pre args ⊢
      arm64WpPromotedBlock envCtx { tlsBase := 0#64 } ab onExit fn plan (spec.post args) (spec.post args) fn.entry args (initRegs plan)) :
    ctx ⊢ ConcFnSpecAt onExit entry (V4CallSpec.toCallSpec sig spec) :=
  concFnSpecAt_of_abiLowerSoundConc (tp := 0#64) hSig hLower fun args ab => by
    refine (sepConj_mono_right _ (allocaRes_extract_bounds fn.allocas ab)).trans ?_
    rw [sepConj_comm, sepConj_assoc]; refine pure_sepConj_elim_left fun hB => ?_; rw [sepConj_comm]
    exact wpFnConc_of_wpPromotedBlock_noKept (cfg := { tlsBase := 0#64 }) hValid hNil (hProof args ab hB)

end FnSpecTier1

end Tier1ConcLifters

end

end ProofLib.Arm64.V5
