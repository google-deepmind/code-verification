/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.CcTable
public import ProofLib.Arm64.ABI.V2
public import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.Sep.Focus
import ProofLib.Core.Pure.Bytes

/-!
# Shared ProofLib V5 Helpers (`VerifiedLibraries.RustStd.Proofs.V5Helpers`)

Reusable ProofLib V5 glue for `VerifiedLibraries/RustStd/Proofs/` (`Role::Proof`, `0 TCB`):
1. Persistent `tpidrOwn` duplication helpers (`tpidrOwn_dup_left`, `exists_tpidrOwn_dup`,
   `exists_tpidrOwn_dup_frame`) and `roData_ptsTo_discarded`.
2. `abiCallOk_materialize_uninit` and `abiCallOk_bupd_post`.
3. Direct `AbiCallOk` / `FnSpecAt` ↔ `wpFnTerm` bridges for `NoTpidr`, `NoTpidrWith`,
   `Tpidr`, `TpidrMod16`, `TpidrWith`, `TpidrWithTailAlloca`, `TpidrSplit`, and `TpidrCtx`.
4. Pure `Op.isaRaw` steppers (`wpOps_cons_preserveLow64_erased`, `wpOps_cons_simd_erased`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd

open _root_.Arm64 _root_.Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L1 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5 ProofLib.Arm64.V5

public section

/-! ## 1. Persistent `tpidrOwn` Duplication & Stack/ROData Helpers -/

/-- Duplicate a persistent `tpidrOwn .discarded tp` token alongside any spatial resource `P`. -/
theorem tpidrOwn_dup_left (tp : BitVec 64) (P : SepProp) :
    (tpidrOwn .discarded tp ∗ P) ⊢
      (tpidrOwn .discarded tp ∗ (tpidrOwn .discarded tp ∗ P)) := by
  have hDup : tpidrOwn .discarded tp ⊢ tpidrOwn .discarded tp ∗ tpidrOwn .discarded tp :=
    Entails.of_eq (pers_dup (tpidrOwn .discarded tp))
  exact Entails.trans (sepConj_mono_left P hDup) (by sep_perm)

/-- Extract a duplicate persistent `tpidrOwn .discarded tp` witness from any existential
    `∃ₛ tp, tpidrOwn .discarded tp ∗ P tp` while keeping the original existential intact. -/
theorem exists_tpidrOwn_dup (P : BitVec 64 → SepProp) :
    (∃ₛ (tp : BitVec 64), tpidrOwn .discarded tp ∗ P tp) ⊢
      ∃ₛ (tp : BitVec 64), tpidrOwn .discarded tp ∗
        (∃ₛ (tp' : BitVec 64), tpidrOwn .discarded tp' ∗ P tp') := by
  refine sepExists_elim fun tp => ?_
  refine Entails.trans (tpidrOwn_dup_left tp (P tp)) ?_
  refine Entails.trans ?_ (sepExists_intro _ tp)
  exact sepConj_mono_right _ (sepExists_intro (fun tp' => tpidrOwn .discarded tp' ∗ P tp') tp)

/-- Lift a `tpidrOwn` duplication witness `A ⊢ ∃ₛ tp, tpidrOwn .discarded tp ∗ A` across a
    framed resource `A ∗ F`. -/
theorem exists_tpidrOwn_dup_frame {A F : SepProp}
    (hA : A ⊢ ∃ₛ (tp : BitVec 64), tpidrOwn .discarded tp ∗ A) :
    (A ∗ F) ⊢ ∃ₛ (tp : BitVec 64), tpidrOwn .discarded tp ∗ (A ∗ F) := by
  refine Entails.trans (sepConj_mono_left F hA) ?_
  refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) ?_
  exact sepExists_mono fun tp => by sep_perm

/-- Extract a `ptsTo` with `Dfrac.discarded` from a relocation-free `RODataAtomLoaded`. -/
theorem roData_ptsTo_discarded (ro : ObjDataAtom) (pl : LinkPlacement)
    (hrel : ro.relocs = [] := by rfl)
    (hlen : ro.bytes.length = ro.size := by decide) :
    RODataAtomLoaded ro pl ⊢ ptsTo (pl.atomAddr ro.id) .discarded ro.bytes :=
  @ObjLink.roDataAtomLoaded_noRelocs ro pl hrel hlen

/-- Materialize a caller-supplied `ptsToUninit` buffer into `ptsTo` with existential initial bytes
    before invoking an `AbiCallOk` proof. -/
theorem abiCallOk_materialize_uninit {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {spec : AbiSpec} {flavor : AbiFlavor}
    (addr : BitVec 64) (len : Nat) (restPre : MachineRegs → SepProp)
    (hSplit : ∀ rb, spec.pre rb ⊢ ptsToUninit addr len ∗ restPre rb)
    (hRejoin : ∀ (bs : List (BitVec 8)), bs.length = len →
      AbiCallOk onExit entry ctx
        { stackNeed := spec.stackNeed
          pre := fun rb => ptsTo addr .full bs ∗ restPre rb
          post := spec.post } flavor) :
    AbiCallOk onExit entry ctx spec flavor := by
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  refine Reaches.conseq (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hSplit rb))))
    (fun _ => Entails.refl _) ?_
  refine Reaches.conseq (by sep_perm :
      ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (ptsToUninit addr len ∗ restPre rb) ⊢
      ptsToUninit addr len ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ restPre rb))
    (fun _ => Entails.refl _) ?_
  refine Reaches.materialize_uninit addr len fun bs hlen => ?_
  refine Reaches.conseq (by sep_perm :
      ptsTo addr .full bs ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ restPre rb) ⊢
      ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (ptsTo addr .full bs ∗ restPre rb))
    (fun _ => Entails.refl _)
    (AbiCallOk.def_iff.mp (hRejoin bs hlen) rb cap hsp hcap)

/-- Absorb a `|==>` update in an `AbiSpec` postcondition (e.g., reclaiming initialized bytes back to
    `ptsToUninit` on return). -/
theorem abiCallOk_bupd_post {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {spec : AbiSpec} {flavor : AbiFlavor}
    (h : AbiCallOk onExit entry ctx
      { stackNeed := spec.stackNeed
        pre := spec.pre
        post := fun rb rb' => |==> spec.post rb rb' } flavor) :
    AbiCallOk onExit entry ctx spec flavor := by
  rw [AbiCallOk.def_iff] at h ⊢
  intro rb cap hsp hcap
  refine Reaches.bupd_post ?_
  refine Reaches.conseq (Entails.refl _) (fun _ => ?_) (h rb cap hsp hcap)
  refine Entails.trans ?_ (bupd_frame_l _ _)
  refine sepConj_mono_right _ ?_
  refine Entails.trans (sepExists_mono fun rb' => ?_) (bupd_sepExists _)
  refine Entails.trans ?_ (bupd_frame_l _ _)
  refine sepConj_mono_right _ ?_
  refine Entails.trans ?_ (bupd_frame_l _ _)
  refine sepConj_mono_right _ ?_
  exact bupd_frame_l _ _

/-! ## 2. Direct `AbiCallOk` / `FnSpecAt` ↔ `wpFnTerm` Bridges -/

/-- Direct `wpFnTerm` → `AbiCallOk` via `Arm64AbiLowerSoundTermNoTpidr`. -/
theorem abiCallOk_of_v4_noTpidr {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor} {fn : V4Fn}
    {abiSpec : AbiSpec} {v4Spec : V4CallSpec SepProp}
    (hStack : stackNeed ≤ abiSpec.stackNeed)
    (hPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ v4Spec.pre (readCallConvArgs cc rb))
    (hPost : ∀ rb rb' : MachineRegs,
      v4Spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb') ⊢ abiSpec.post rb rb')
    (hLower : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      (v4Spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ v4Spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ v4Spec.post args rets))
          (fun out _ => onExit out) args) :
    AbiCallOk onExit entry ctx abiSpec flavor := by
  have hOk := abiCallOk_of_abiLowerSoundTermNoTpidr hLower hWp
  exact AbiCallOk.conseq hStack hPre hPost hOk

/-- Direct `wpFnTerm` → `AbiCallOk` via `Arm64AbiLowerSoundTermNoTpidr` when `fn.allocas = []`. -/
theorem abiCallOk_of_v4_noTpidr_noAllocas {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor} {fn : V4Fn}
    {abiSpec : AbiSpec} {v4Spec : V4CallSpec SepProp}
    (hAllocas : fn.allocas = [])
    (hStack : stackNeed ≤ abiSpec.stackNeed)
    (hPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ v4Spec.pre (readCallConvArgs cc rb))
    (hPost : ∀ rb rb' : MachineRegs,
      v4Spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb') ⊢ abiSpec.post rb rb')
    (hLower : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      v4Spec.pre args ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
          (v4Spec.post args) (v4Spec.post args) (fun out _ => onExit out) args) :
    AbiCallOk onExit entry ctx abiSpec flavor := by
  have hOk := abiCallOk_of_abiLowerSoundTermNoTpidr hLower fun args ab => by
    have hAllocaEmp : allocaRes fn.allocas ab = emp := by rw [hAllocas]; rfl
    rw [hAllocaEmp, sepConj_emp]
    refine Entails.trans (hWp args ab) ?_
    exact wpFnTerm_mono arm64V4Arch .erased _ _ _ _
      (fun _ => Entails.trans (Entails.of_eq (emp_sepConj _).symm) (bupd_intro _))
      (fun _ => Entails.trans (Entails.of_eq (emp_sepConj _).symm) (bupd_intro _))
      (fun _ _ h => h) _
  exact AbiCallOk.conseq hStack hPre hPost hOk

/-- Direct `wpFnTerm` → `AbiCallOk` via `Arm64AbiLowerSoundTermNoTpidrWith` (exposes `abPred ab`). -/
theorem abiCallOk_of_v4_noTpidrWith {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {abiSpec : AbiSpec} {v4Spec : V4CallSpec SepProp}
    (hStack : stackNeed ≤ abiSpec.stackNeed)
    (hPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ v4Spec.pre (readCallConvArgs cc rb))
    (hPost : ∀ rb rb' : MachineRegs,
      v4Spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb') ⊢ abiSpec.post rb rb')
    (hLower : Arm64AbiLowerSoundTermNoTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64), abPred ab →
      (v4Spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ v4Spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ v4Spec.post args rets))
          (fun out _ => onExit out) args) :
    AbiCallOk onExit entry ctx abiSpec flavor := by
  have hOk := abiCallOk_of_abiLowerSoundTermNoTpidrWith hLower hWp
  exact AbiCallOk.conseq hStack hPre hPost hOk

/-- Direct `wpFnTerm` → `AbiCallOk` via `Arm64AbiLowerSoundTermNoTpidrWith` when `fn.allocas = []`. -/
theorem abiCallOk_of_v4_noTpidrWith_noAllocas {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {abiSpec : AbiSpec} {v4Spec : V4CallSpec SepProp}
    (hAllocas : fn.allocas = [])
    (hStack : stackNeed ≤ abiSpec.stackNeed)
    (hPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ v4Spec.pre (readCallConvArgs cc rb))
    (hPost : ∀ rb rb' : MachineRegs,
      v4Spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb') ⊢ abiSpec.post rb rb')
    (hLower : Arm64AbiLowerSoundTermNoTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64), abPred ab →
      v4Spec.pre args ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
          (v4Spec.post args) (v4Spec.post args) (fun out _ => onExit out) args) :
    AbiCallOk onExit entry ctx abiSpec flavor := by
  have hOk := abiCallOk_of_abiLowerSoundTermNoTpidrWith hLower fun args ab hAb => by
    have hAllocaEmp : allocaRes fn.allocas ab = emp := by rw [hAllocas]; rfl
    rw [hAllocaEmp, sepConj_emp]
    refine Entails.trans (hWp args ab hAb) ?_
    exact wpFnTerm_mono arm64V4Arch .erased _ _ _ _
      (fun _ => Entails.trans (Entails.of_eq (emp_sepConj _).symm) (bupd_intro _))
      (fun _ => Entails.trans (Entails.of_eq (emp_sepConj _).symm) (bupd_intro _))
      (fun _ _ h => h) _
  exact AbiCallOk.conseq hStack hPre hPost hOk

/-- Lift a `wpFnTerm` proof + `Arm64AbiLowerSoundTermTpidr` into any `AbiSpec` with `SepNoTpidr`. -/
theorem abiCallOk_of_v4_tpidr {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor} {fn : V4Fn}
    {abiSpec : AbiSpec} {v4Spec : V4CallSpec SepProp}
    [∀ args, SepNoTpidr (v4Spec.pre args)] [∀ args rets, SepNoTpidr (v4Spec.post args rets)]
    (hStack : stackNeed ≤ abiSpec.stackNeed)
    (hPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ v4Spec.pre (readCallConvArgs cc rb))
    (hPost : ∀ rb rb' : MachineRegs,
      v4Spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb') ⊢ abiSpec.post rb rb')
    (hLower : Arm64AbiLowerSoundTermTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (hWp : ∀ (tp : BitVec 64) (args : List Val) (ab : AllocaId → BitVec 64),
      (v4Spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ v4Spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ v4Spec.post args rets))
          (fun out _ => onExit out) args) :
    AbiCallOk onExit entry ctx abiSpec flavor :=
  abiCallOk_of_abiLowerSoundTermTpidr_conseq hStack hPre hPost hLower hWp

/-- Lift a `wpFnTerm` proof + `Arm64AbiLowerSoundTermTpidrMod16` into any `AbiSpec`. -/
theorem abiCallOk_of_v4_tpidrMod16 {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {mod16 : AllocaId → Nat} {fn : V4Fn} {abiSpec : AbiSpec} {v4Spec : V4CallSpec SepProp}
    [∀ args, SepNoTpidr (v4Spec.pre args)] [∀ args rets, SepNoTpidr (v4Spec.post args rets)]
    (hStack : stackNeed ≤ abiSpec.stackNeed)
    (hPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ v4Spec.pre (readCallConvArgs cc rb))
    (hPost : ∀ rb rb' : MachineRegs,
      v4Spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb') ⊢ abiSpec.post rb rb')
    (hLower : Arm64AbiLowerSoundTermTpidrMod16 onExit entry ctx envCtx cc stackNeed flavor mod16 fn)
    (hWp : ∀ (tp : BitVec 64) (args : List Val) (ab : AllocaId → BitVec 64),
      (∀ s : AllocaId, (ab s).toNat % 16 = mod16 s) →
      (v4Spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ v4Spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ v4Spec.post args rets))
          (fun out _ => onExit out) args) :
    AbiCallOk onExit entry ctx abiSpec flavor :=
  abiCallOk_of_abiLowerSoundTermTpidrMod16_conseq hStack hPre hPost hLower hWp

/-- Lift a `wpFnTerm` proof + `Arm64AbiLowerSoundTermTpidrWith` into an `AbiSpec` whose
    precondition duplicates `tpidrOwn .discarded tp` (zero `SepNoTpidr` instances needed). -/
theorem abiCallOk_of_v4_tpidrWith {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {abiSpec : AbiSpec} {post : MachineRegs → List Val → SepProp}
    (hStack : stackNeed ≤ abiSpec.stackNeed)
    (hPreSplit : ∀ rb : MachineRegs,
      abiSpec.pre rb ⊢ ∃ₛ (tp : BitVec 64), tpidrOwn .discarded tp ∗ abiSpec.pre rb)
    (hPost : ∀ rb rb' : MachineRegs, CalleeSavedPreservedFor flavor rb rb' →
      post rb (readCallConvRets cc rb') ⊢ abiSpec.post rb rb')
    (hLower : Arm64AbiLowerSoundTermTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn)
    (hWp : ∀ (tp : BitVec 64) (rb : MachineRegs) (ab : AllocaId → BitVec 64), abPred ab →
      (abiSpec.pre rb ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ post rb rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ post rb rets))
          (fun out _ => onExit out) (readCallConvArgs cc rb)) :
    AbiCallOk onExit entry ctx abiSpec flavor := by
  rw [AbiCallOk.def_iff]; intro rb cap hsp hcap
  have hCap' : stackNeed ≤ cap := Nat.le_trans hStack hcap
  refine Reaches.mono_pre
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hPreSplit rb)))) ?_
  refine Reaches.mono_pre
    (P' := ∃ₛ tp : BitVec 64,
      ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ tpidrOwn .discarded tp ∗ abiSpec.pre rb)
    (by
      refine Entails.trans (Q := (∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗ abiSpec.pre rb) ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap)) (by sep_perm) ?_
      refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) ?_
      exact sepExists_mono fun tp => by sep_perm) ?_
  refine Reaches.exists_left fun tp => ?_
  obtain ⟨ab, hAb, hReach⟩ := hLower tp rb cap (post rb) (post rb) hsp hCap'
  refine Reaches.conseq ?_ (fun pc' => ?_) hReach
  · refine Entails.trans
      (Q := (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ abiSpec.pre rb) ∗ tpidrOwn .discarded tp)
      (by sep_perm) ?_
    exact sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepImp_intro (Entails.trans (hWp tp rb ab hAb) (uninitBupd_intro arm64V4Arch.logic _))))))
  · refine Entails.trans (sepConj_elim_left _ _) (sepConj_mono_right _ (sepExists_elim fun rb' => ?_))
    refine Entails.trans ?_ (sepExists_intro _ rb')
    refine pure_sepConj_elim_left fun hCs => pure_sepConj_intro_left hCs
      (sepConj_mono_right _ (sepConj_mono_right _ (sepOr_elim (hPost rb rb' hCs) (hPost rb rb' hCs))))

/-- Lift a `wpFnTerm` proof + `Arm64AbiLowerSoundTermTpidr` into an `AbiSpec` whose precondition
    duplicates `tpidrOwn .discarded tp`. -/
theorem abiCallOk_of_v4_tpidrSplit {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor} {fn : V4Fn}
    {abiSpec : AbiSpec} {post : MachineRegs → List Val → SepProp}
    (hStack : stackNeed ≤ abiSpec.stackNeed)
    (hPreSplit : ∀ rb : MachineRegs,
      abiSpec.pre rb ⊢ ∃ₛ (tp : BitVec 64), tpidrOwn .discarded tp ∗ abiSpec.pre rb)
    (hPost : ∀ rb rb' : MachineRegs, CalleeSavedPreservedFor flavor rb rb' →
      post rb (readCallConvRets cc rb') ⊢ abiSpec.post rb rb')
    (hLower : Arm64AbiLowerSoundTermTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (hWp : ∀ (tp : BitVec 64) (rb : MachineRegs) (ab : AllocaId → BitVec 64),
      (abiSpec.pre rb ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ post rb rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ post rb rets))
          (fun out _ => onExit out) (readCallConvArgs cc rb)) :
    AbiCallOk onExit entry ctx abiSpec flavor := by
  have hLowerWith : Arm64AbiLowerSoundTermTpidrWith onExit entry ctx envCtx cc stackNeed flavor
      (fun _ => True) fn := fun tp rb cap p1 p2 hsp hcap => by
    obtain ⟨ab, hR⟩ := hLower tp rb cap p1 p2 hsp hcap
    exact ⟨ab, trivial, hR⟩
  exact abiCallOk_of_v4_tpidrWith hStack hPreSplit hPost hLowerWith fun tp rb ab _ => hWp tp rb ab

/-- Lift a `wpFnTerm` proof + `Arm64AbiLowerSoundTermTpidrWithTailAlloca` into an `AbiSpec`. -/
theorem abiCallOk_of_v4_tpidrWithTailAlloca {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} {envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {abiSpec : AbiSpec} {post : MachineRegs → List Val → SepProp}
    (hStack : stackNeed ≤ abiSpec.stackNeed)
    (hPreSplit : ∀ rb : MachineRegs,
      abiSpec.pre rb ⊢ ∃ₛ (tp : BitVec 64), tpidrOwn .discarded tp ∗ abiSpec.pre rb)
    (hPost : ∀ rb rb' : MachineRegs, CalleeSavedPreservedFor flavor rb rb' →
      post rb (readCallConvRets cc rb') ⊢ abiSpec.post rb rb')
    (hLower : Arm64AbiLowerSoundTermTpidrWithTailAlloca onExit entry ctx envCtx cc stackNeed flavor abPred fn)
    (hWp : ∀ (tp : BitVec 64) (rb : MachineRegs) (ab : AllocaId → BitVec 64), abPred ab →
      (abiSpec.pre rb ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased (envCtx ab) { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ post rb rets))
          (fun rets => |==> post rb rets)
          (fun out _ => onExit out) (readCallConvArgs cc rb)) :
    AbiCallOk onExit entry ctx abiSpec flavor := by
  rw [AbiCallOk.def_iff]; intro rb cap hsp hcap
  have hCap' : stackNeed ≤ cap := Nat.le_trans hStack hcap
  refine Reaches.mono_pre
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hPreSplit rb)))) ?_
  refine Reaches.mono_pre
    (P' := ∃ₛ tp : BitVec 64,
      ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ tpidrOwn .discarded tp ∗ abiSpec.pre rb)
    (by
      refine Entails.trans (Q := (∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗ abiSpec.pre rb) ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap)) (by sep_perm) ?_
      refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) ?_
      exact sepExists_mono fun tp => by sep_perm) ?_
  refine Reaches.exists_left fun tp => ?_
  obtain ⟨ab, hAb, hReach⟩ := hLower tp rb cap (post rb) (post rb) hsp hCap'
  refine Reaches.conseq ?_ (fun pc' => ?_) hReach
  · refine Entails.trans
      (Q := (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ abiSpec.pre rb) ∗ tpidrOwn .discarded tp)
      (by sep_perm) ?_
    exact sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepImp_intro (Entails.trans (hWp tp rb ab hAb) (uninitBupd_intro arm64V4Arch.logic _))))))
  · refine Entails.trans (sepConj_elim_left _ _) (sepConj_mono_right _ (sepExists_elim fun rb' => ?_))
    refine Entails.trans ?_ (sepExists_intro _ rb')
    refine pure_sepConj_elim_left fun hCs => pure_sepConj_intro_left hCs
      (sepConj_mono_right _ (sepConj_mono_right _ (sepOr_elim (hPost rb rb' hCs) (hPost rb rb' hCs))))

/-- Lift a `wpFnTerm` proof + `Arm64AbiLowerSoundTermTpidr` when `ctx` supplies `tpidrOwn`. -/
theorem abiCallOk_of_v4_tpidrCtx {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {tp : BitVec 64} (hTp : ctx ⊢ tpidrOwn .discarded tp)
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {fn : V4Fn} {abiSpec : AbiSpec} {v4Spec : V4CallSpec SepProp}
    (hStack : stackNeed ≤ abiSpec.stackNeed)
    (hPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ v4Spec.pre (readCallConvArgs cc rb))
    (hPost : ∀ rb rb' : MachineRegs,
      v4Spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb') ⊢ abiSpec.post rb rb')
    (hLower : Arm64AbiLowerSoundTermTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      (v4Spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ v4Spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ v4Spec.post args rets))
          (fun out _ => onExit out) args) :
    AbiCallOk onExit entry ctx abiSpec flavor :=
  AbiCallOk.conseq hStack hPre hPost (abiCallOk_of_abiLowerSoundTermTpidr_ctx hTp hLower hWp)

/-- Lift a `wpFnTerm` proof + `Arm64AbiLowerSoundTermTpidr` into `FnSpecAt`. -/
theorem fnSpecAt_of_v4_tpidr {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor} {fn : V4Fn}
    {spec : V4CallSpec SepProp} {sig : CallSig}
    [∀ args, SepNoTpidr (spec.pre args)] [∀ args rets, SepNoTpidr (spec.post args rets)]
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hLower : Arm64AbiLowerSoundTermTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (hWp : ∀ (tp : BitVec 64) (args : List Val) (ab : AllocaId → BitVec 64),
      (spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) args) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig spec) :=
  fnSpecAt_of_abiLowerSoundTermTpidr hSig hLower hWp

/-- Lift a `wpFnTerm` proof + `Arm64AbiLowerSoundTermTpidrMod16` into `FnSpecAt`. -/
theorem fnSpecAt_of_v4_tpidrMod16 {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {mod16 : AllocaId → Nat} {fn : V4Fn} {spec : V4CallSpec SepProp} {sig : CallSig}
    [∀ args, SepNoTpidr (spec.pre args)] [∀ args rets, SepNoTpidr (spec.post args rets)]
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hLower : Arm64AbiLowerSoundTermTpidrMod16 onExit entry ctx envCtx cc stackNeed flavor mod16 fn)
    (hWp : ∀ (tp : BitVec 64) (args : List Val) (ab : AllocaId → BitVec 64),
      (∀ s : AllocaId, (ab s).toNat % 16 = mod16 s) →
      (spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) args) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig spec) :=
  fnSpecAt_of_abiLowerSoundTermTpidrMod16 hSig hLower hWp

/-- Lift a `wpFnTerm` proof + `Arm64AbiLowerSoundTermTpidr` into `FnSpecAt` when `ctx` supplies
    `tpidrOwn .discarded tp`. -/
theorem fnSpecAt_of_v4_tpidrCtx {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {tp : BitVec 64} (hTp : ctx ⊢ tpidrOwn .discarded tp)
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {fn : V4Fn} {spec : V4CallSpec SepProp} {sig : CallSig}
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hLower : Arm64AbiLowerSoundTermTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      (spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) args) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig spec) :=
  fnSpecAt_of_abiLowerSoundTermTpidr_ctx hTp hSig hLower hWp

/-! ## 3. Pure `Op.isaRaw` Erased Steppers -/

/-- Step `Op.isaRaw 0x118` (`preserveLow64` for AAPCS64 `d8..d15` survival across calls). -/
theorem wpOps_cons_preserveLow64_erased
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {vVar : VarId} {vIn : BitVec 128} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P : SepProp}
    (hIn : envGetList env [vVar] = [.v128 vIn])
    (hCont : ∀ vOut : BitVec 128, vOut.truncate 64 = vIn.truncate 64 →
      P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.v128 vOut :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.isaRaw 0x118 [vVar] :: rest) env k := by
  refine wpOps_cons_isaRaw_erased (eff := .pureUndef) (timing := .ditSafe) (retTys := [.v128]) rfl
    fun outs hRel _ => ?_
  rw [hIn] at hRel
  rcases (arm64RawRel_preserveLow64 cfg [.v128 vIn] outs).mp hRel with ⟨v1, vOut, hEqIn, rfl, hTr⟩
  injection hEqIn with hV1
  injection hV1 with hV1'
  subst hV1'
  exact hCont vOut hTr

/-- Step any deterministic SIMD `Op.isaRaw` (`r ≠ 0x118`) via `arm64RawSimdRel_iff_eval`. -/
theorem wpOps_cons_simd_erased
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {r : RawId} {eff : RawEffect} {timing : RawTiming} {retTy : Ty}
    {argVars : List VarId} {outVal : Val} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P : SepProp}
    (hTab : arm64RawTable r = some (eff, timing, [retTy]))
    (hDet : ∀ outs : List Val, arm64RawRel cfg r (envGetList env argVars) outs → outs = [outVal])
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (outVal :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.isaRaw r argVars :: rest) env k := by
  refine wpOps_cons_isaRaw_erased hTab fun outs hRel _ => ?_
  rw [hDet outs hRel]
  exact hCont

end

end VerifiedLibraries.RustStd
