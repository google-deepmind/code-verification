/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5.Arm64Bridge
public import ProofLib.Arm64.V5.GoRepr

import ProofLib.Arm64.Sep.Tactics

/-!
# Go `ABIInternal` & `-8(sp)` Red-Zone ProofLib V5 Bridge (`ProofLib.Arm64.V5.Arm64GoBridge`)

- **Layer / Role**: Untrusted AArch64 ProofLib V5 Go ABI linking & combinator layer
  (`prooflib-arm64`, `Role::Proof`, `0 TCB`).
- **Scope**:
  1. **Frameless Go (`goFpRedZone = false`) Entrypoint Bridges**:
     `abiCallOk_of_wpFnTerm_goInternal[_atSp]`, `abiCallOk_of_singleMidFn_goInternal[_atSp]`,
     and `goAbiCallOk_of_singleMidFn_frameless[_atSp]` (bridging arbitrary `CallConv Arm64Loc`
     including 9+ register args, `x26` closure context, and `x28` goroutine `g` with zero
     `CallSig` restriction).
  2. **Red-Zone Go (`goFpRedZone = true`) `MidProg` Linking & Recursion**:
     `Arm64ExtSoundGo`, `Arm64ExtSoundGoAtSp` (direct + indirect closure/interface calls),
     `machCallWpGo` / `machCallWpGoAtSp`, `goAbiCallOk_of_wpFnTerm[_atSp]`,
     `Arm64ProgLinkedGo` (`empty`/`add`/`single`), `goAbiCallOk_of_wpProgCall`,
     `abiCallOk_of_goWpProgCall`, `Arm64ProgLinkedDepthGo` (`single`, `goAbiCallOk_of_wpProgCallN`),
     and direct strong-induction self-recursion `goAbiCallOk_of_selfRec[_atSp]` (handling
     `AtSp` caller spill slots such as `GoAbiSpill sp0 8`).
  3. **One-Shot Go Wrapper Combinator**:
     `Arm64ExtCalleeGo` (`.ofGoAbiCallOk`, `.ofAbiCallOk_frameless`, `.lowerCallsBridge`),
     `goAbiCallOk_of_midFn_ext`, and `goAbiCallOk_of_midFn_ext_atSp`.
  4. **Go Layout & Address Step Helpers**:
     `goFrameChunksCallerSp_eq`, `go_ab0_eq_sp0_sub[_add_8]`, `go_ab0_eq_callerSp[_add_8]`,
     `go_ab0_add_eq_sp0_add[_of_plus8]`, `go_callerSp_toNat_sub`, and `Arm64EnvCtx.withCallInd`
     simp lemmas.
-/

set_option autoImplicit false

public section

namespace ProofLib.Arm64.V5

open _root_.Arm64 _root_.Arm64.Process
open AtomSep AtomSep.ObjLink AtomSep.ABI.V2 AtomSep.IPM
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5

/-! ## 0. Shared Go Utilities, `withCallInd` Simp Lemmas, & Unified Machine Call Handler -/

/-- Weaken the stack-need bound of a `GoAbiCallOk` contract (`spec.stackNeed ≤ n`). -/
theorem goAbiCallOk_mono_stackNeed {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {spec : AbiSpec} {n : Nat}
    (hle : spec.stackNeed ≤ n) (hok : GoAbiCallOk onExit entry ctx spec) :
    GoAbiCallOk onExit entry ctx { spec with stackNeed := n } :=
  fun rb cap hSpAl h8Le hCap => hok rb cap hSpAl h8Le (Nat.le_trans hle hCap)

@[simp] theorem _root_.ProofLib.Arm64.V4.Arm64EnvCtx.withCallInd_symAddr (env : Arm64EnvCtx)
    (tgt : BitVec 64) (cc : CallConvId) (spec : V4CallSpec SepProp) :
    (env.withCallInd tgt cc spec).symAddr = env.symAddr := rfl

@[simp] theorem _root_.ProofLib.Arm64.V4.Arm64EnvCtx.withCallInd_callConvs (env : Arm64EnvCtx)
    (tgt : BitVec 64) (cc : CallConvId) (spec : V4CallSpec SepProp) :
    (env.withCallInd tgt cc spec).callConvs = env.callConvs := rfl

@[simp] theorem _root_.ProofLib.Arm64.V4.Arm64EnvCtx.withCallInd_calls (env : Arm64EnvCtx)
    (tgt : BitVec 64) (cc : CallConvId) (spec : V4CallSpec SepProp) :
    (env.withCallInd tgt cc spec).calls = env.calls := rfl

@[simp] theorem _root_.ProofLib.Arm64.V4.Arm64EnvCtx.withCallInd_callsInd (env : Arm64EnvCtx)
    (tgt : BitVec 64) (cc : CallConvId) (spec : V4CallSpec SepProp) :
    (env.withCallInd tgt cc spec).callsInd =
      fun a c sp => (a = tgt ∧ c = cc ∧ sp = spec) ∨ env.callsInd a c sp := rfl

/-- Generic `.goInternal` machine call handler parameterized by entry-`sp` guard `spOk` and
    stack resource `stackRes`, unifying frameless, frameless-`AtSp`, red-zone, and red-zone-`AtSp`
    linking with zero `CallSig` restriction. -/
@[expose] def machCallWpGoGen (onExit : ProcessOutcome → Prop) (ctx : SepProp)
    (ext : Arm64EnvCtx) (stackOf : SymId → Nat)
    (spOk : MachineRegs → Prop) (stackRes : MachineRegs → Nat → SepProp) : CallHandler SepProp :=
  fun sym ccId args k =>
    ∃ₛ P_pre : SepProp,
      ⌜∀ (cc : CallConv Arm64Loc),
        ext.callConvs.lookup ccId = some cc →
        ∀ (rb : MachineRegs) (cap : Nat),
          spOk rb → stackOf sym ≤ cap → readCallConvArgs cc rb = args →
          Reaches onExit (ext.symAddr sym) (ctx ∗ regsOwn rb ∗ stackRes rb cap ∗ P_pre)
            (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor .goInternal rb rb'⌝ ∗
              regsOwn rb' ∗ stackRes rb cap ∗ k (readCallConvRets cc rb'))⌝ ∗
      P_pre

@[expose] def machEnvCtxGoGen (onExit : ProcessOutcome → Prop) (ctx : SepProp)
    (ext : Arm64EnvCtx) (stackOf : SymId → Nat)
    (spOk : MachineRegs → Prop) (stackRes : MachineRegs → Nat → SepProp) : Arm64EnvCtx where
  symAddr := ext.symAddr
  calls sym ccId spec :=
    ∀ args, spec.pre args ⊢
      machCallWpGoGen onExit ctx ext stackOf spOk stackRes sym ccId args (spec.post args)
  callsInd := ext.callsInd
  callConvs := ext.callConvs

section GoMachGenInternal
variable {onExit : ProcessOutcome → Prop} {ctx : SepProp} {ext : Arm64EnvCtx}
  {stackOf : SymId → Nat} {spOk : MachineRegs → Prop} {stackRes : MachineRegs → Nat → SepProp}

private theorem machCallWpGoGen_intro {sym : SymId} {ccId : CallConvId}
    {args : List Val} {k : List Val → SepProp} (P_pre : SepProp)
    (h : ∀ (cc : CallConv Arm64Loc), ext.callConvs.lookup ccId = some cc →
      ∀ (rb : MachineRegs) (cap : Nat),
        spOk rb → stackOf sym ≤ cap → readCallConvArgs cc rb = args →
        Reaches onExit (ext.symAddr sym) (ctx ∗ regsOwn rb ∗ stackRes rb cap ∗ P_pre)
          (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor .goInternal rb rb'⌝ ∗
            regsOwn rb' ∗ stackRes rb cap ∗ k (readCallConvRets cc rb'))) :
    P_pre ⊢ machCallWpGoGen onExit ctx ext stackOf spOk stackRes sym ccId args k := by
  unfold machCallWpGoGen
  refine Entails.trans ?_ (sepExists_intro _ P_pre)
  exact pure_sepConj_intro_left h (Entails.refl P_pre)

private theorem reaches_of_machCallWpGoGen {sym : SymId} {ccId : CallConvId}
    {cc : CallConv Arm64Loc} {k : List Val → SepProp} {rb : MachineRegs} {cap : Nat}
    (hLookup : ext.callConvs.lookup ccId = some cc) (hSpOk : spOk rb) (hcap : stackOf sym ≤ cap) :
    Reaches onExit (ext.symAddr sym)
      (ctx ∗ regsOwn rb ∗ stackRes rb cap ∗
        machCallWpGoGen onExit ctx ext stackOf spOk stackRes sym ccId (readCallConvArgs cc rb) k)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor .goInternal rb rb'⌝ ∗
        regsOwn rb' ∗ stackRes rb cap ∗ k (readCallConvRets cc rb')) := by
  unfold machCallWpGoGen
  have hPull : ∀ (Φ : SepProp → Prop),
      (ctx ∗ regsOwn rb ∗ stackRes rb cap ∗ ∃ₛ P_pre : SepProp, ⌜Φ P_pre⌝ ∗ P_pre) ⊢
      (∃ₛ P_pre : SepProp, ⌜Φ P_pre⌝ ∗ (ctx ∗ regsOwn rb ∗ stackRes rb cap ∗ P_pre)) := fun Φ => by
    rw [← sepConj_assoc, ← sepConj_assoc, sepConj_comm _ (sepExists _), sepExists_sepConj_left]
    refine sepExists_elim fun P_pre => Entails.trans ?_ (sepExists_intro _ P_pre); sep_perm
  exact Reaches.mono_pre (hPull _) (Reaches.exists_left fun _ =>
    Reaches.pure_left fun hR => hR cc hLookup rb cap hSpOk hcap rfl)

private theorem machCallWpGoGen_bupd (sym : SymId) (ccId : CallConvId)
    (args : List Val) (k : List Val → SepProp) :
    |==> machCallWpGoGen onExit ctx ext stackOf spOk stackRes sym ccId args k ⊢
      machCallWpGoGen onExit ctx ext stackOf spOk stackRes sym ccId args k :=
  machCallWpGoGen_intro _ fun cc hLookup rb cap hSpOk hcap hArgs => by
    have hPush : (ctx ∗ regsOwn rb ∗ stackRes rb cap ∗
          |==> machCallWpGoGen onExit ctx ext stackOf spOk stackRes sym ccId args k) ⊢
        |==> (ctx ∗ regsOwn rb ∗ stackRes rb cap ∗
          machCallWpGoGen onExit ctx ext stackOf spOk stackRes sym ccId args k) :=
      Entails.trans (sepConj_mono_right _ (Entails.trans (sepConj_mono_right _ (AtomSep.bupd_frame_l _ _))
        (AtomSep.bupd_frame_l _ _))) (AtomSep.bupd_frame_l _ _)
    refine Reaches.bupd_left hPush ?_; rw [← hArgs]
    exact reaches_of_machCallWpGoGen hLookup hSpOk hcap

private theorem machCallWpGoGen_elim_uninit (sym : SymId) (ccId : CallConvId)
    (args : List Val) (k : List Val → SepProp) (addr : BitVec 64) (len : Nat) (R : SepProp)
    (h : ∀ bs : List (BitVec 8), bs.length = len →
      (ptsTo addr .full bs ∗ R) ⊢
        machCallWpGoGen onExit ctx ext stackOf spOk stackRes sym ccId args k) :
    (ptsToUninit addr len ∗ R) ⊢
      machCallWpGoGen onExit ctx ext stackOf spOk stackRes sym ccId args k :=
  machCallWpGoGen_intro (ptsToUninit addr len ∗ R) fun cc hLookup rb cap hSpOk hcap hArgs => by
    refine Reaches.mono_pre
      (P' := ptsToUninit addr len ∗ (ctx ∗ regsOwn rb ∗ stackRes rb cap ∗ R)) (by sep_perm) ?_
    refine Reaches.materialize_uninit addr len fun bs hbs => ?_
    refine Reaches.mono_pre
      (P' := ctx ∗ regsOwn rb ∗ stackRes rb cap ∗ (ptsTo addr .full bs ∗ R)) (by sep_perm) ?_
    refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (h bs hbs)))) ?_
    rw [← hArgs]; exact reaches_of_machCallWpGoGen hLookup hSpOk hcap

private theorem ext_step_to_machCallWpGoGen {sym : SymId} {ccId : CallConvId}
    {args : List Val} {k : List Val → SepProp} {spec : V4CallSpec SepProp}
    (hExtFn : ∀ (cc : CallConv Arm64Loc), ext.callConvs.lookup ccId = some cc →
      ∀ (rb : MachineRegs) (cap : Nat), spOk rb → stackOf sym ≤ cap →
        Reaches onExit (ext.symAddr sym)
          (ctx ∗ regsOwn rb ∗ stackRes rb cap ∗ spec.pre (readCallConvArgs cc rb))
          (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor .goInternal rb rb'⌝ ∗
            regsOwn rb' ∗ stackRes rb cap ∗ spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb'))) :
    (spec.pre args ∗ ∀ₛ rets, spec.post args rets -∗ k rets) ⊢
      machCallWpGoGen onExit ctx ext stackOf spOk stackRes sym ccId args k :=
  machCallWpGoGen_intro _ fun cc hLookup rb cap hSpOk hcap hArgs => by
    have hReach := hExtFn cc hLookup rb cap hSpOk hcap
    rw [hArgs] at hReach
    refine Reaches.conseq (by sep_perm) (fun pc' => ?_)
      (Reaches.frame (R := ∀ₛ rets, spec.post args rets -∗ k rets) hReach)
    rw [sepConj_comm _ (sepForall _), ← sepConj_assoc, sepConj_comm (sepForall _) (pure _), sepConj_assoc]
    refine sepConj_mono_right _ ?_; rw [sepConj_comm (sepForall _), sepExists_sepConj_left]
    refine sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb')
    have hMp : (spec.post args (readCallConvRets cc rb') ∗ (∀ₛ rets, spec.post args rets -∗ k rets)) ⊢
        k (readCallConvRets cc rb') :=
      Entails.trans (sepConj_mono_right _ (sepForall_elim _ (readCallConvRets cc rb'))) (sepImp_mp_symm _ _)
    exact Entails.trans (by sep_perm) (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hMp)))

private theorem midFn_preStep_goGen {tp : BitVec 64} {mf : MidFn} {cc : CallConv Arm64Loc}
    {rb : MachineRegs} {args : List Val} {k : List Val → SepProp} {ab : AllocaId → BitVec 64}
    (hab : mf.abPred ab) (hArgs : readCallConvArgs cc rb = args) :
    (∀ₛ ab' : AllocaId → BitVec 64, ⌜mf.abPred ab'⌝ -∗
      midAllocaRes arm64V4Arch.logic mf.fn.allocas ab' -∗
        uninitBupd arm64V4Arch.logic
          (wpFnTerm (midArch arm64V4Arch (machCallWpGoGen onExit ctx ext stackOf spOk stackRes))
            .erased ext { tlsBase := tp } mf.fn ab'
            (fun rets => |==> (midAllocaRes arm64V4Arch.logic mf.fn.allocas ab' ∗ k rets))
            (fun rets => |==> (midAllocaRes arm64V4Arch.logic mf.fn.allocas ab' ∗ k rets))
            (fun o _ => onExit o) args)) ⊢
    (allocaRes mf.fn.allocas ab -∗
      uninitBupd arm64V4Arch.logic
        (wpFnTerm arm64V4Arch .erased (machEnvCtxGoGen onExit ctx ext stackOf spOk stackRes)
          { tlsBase := tp } mf.fn ab
          (fun rets => |==> (allocaRes mf.fn.allocas ab ∗ k rets))
          (fun rets => |==> (allocaRes mf.fn.allocas ab ∗ k rets))
          (fun o _ => onExit o) (readCallConvArgs cc rb))) := by
  refine Entails.trans (sepForall_elim _ ab)
    (Entails.trans (pure_sepConj_intro_left hab (Entails.refl _))
      (Entails.trans (sepImp_mp_symm _ _) ?_))
  rw [midAllocaRes_arm64_eq, hArgs]
  refine sepImp_intro (Entails.trans (sepImp_mp _ _) ?_)
  exact uninitBupd_mono arm64V4Arch.logic
    (wpFnTerm_midArch_to_env arm64V4Arch .erased
      (machCallWpGoGen onExit ctx ext stackOf spOk stackRes) ext
      (machEnvCtxGoGen onExit ctx ext stackOf spOk stackRes) { tlsBase := tp } mf.fn ab _ _
      (fun o _ => onExit o) rfl (fun _ _ _ hSpec => hSpec) (fun _ _ _ hInd => hInd) args)

private theorem wpProgCall_empty_entails_machCallWpGoGen {tp : BitVec 64}
    (hExt : ∀ sym ccId cc spec, ext.calls sym ccId spec → ext.callConvs.lookup ccId = some cc →
      ∀ (rb : MachineRegs) (cap : Nat), spOk rb → stackOf sym ≤ cap →
        Reaches onExit (ext.symAddr sym)
          (ctx ∗ regsOwn rb ∗ stackRes rb cap ∗ spec.pre (readCallConvArgs cc rb))
          (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor .goInternal rb rb'⌝ ∗
            regsOwn rb' ∗ stackRes rb cap ∗ spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb'))) :
    CallHandlerLe arm64V4Arch.logic
      (wpProgCall arm64V4Arch .erased MidProg.empty ext { tlsBase := tp } (fun o _ => onExit o))
      (machCallWpGoGen onExit ctx ext stackOf spOk stackRes) := by
  refine wpProgCall_ind arm64V4Arch .erased MidProg.empty ext { tlsBase := tp }
    (fun o _ => onExit o) (machCallWpGoGen onExit ctx ext stackOf spOk stackRes) fun sym ccId args k => ?_
  unfold wpProgCallStep
  refine uninitBupd_elim arm64V4Arch.logic ?_ (machCallWpGoGen_bupd sym ccId args k)
    (machCallWpGoGen_elim_uninit sym ccId args k)
  simp only [MidProg.lookup_empty]
  exact sepExists_elim fun spec => pure_sepConj_elim_left fun hC =>
    ext_step_to_machCallWpGoGen fun cc hLk => hExt sym ccId cc spec hC hLk

private theorem wpFnTerm_progEmpty_to_machEnvCtxGoGen {tp : BitVec 64} {fn : V4Fn}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp} {args : List Val}
    (hExt : ∀ sym ccId cc spec, ext.calls sym ccId spec → ext.callConvs.lookup ccId = some cc →
      ∀ (rb : MachineRegs) (cap : Nat), spOk rb → stackOf sym ≤ cap →
        Reaches onExit (ext.symAddr sym)
          (ctx ∗ regsOwn rb ∗ stackRes rb cap ∗ spec.pre (readCallConvArgs cc rb))
          (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor .goInternal rb rb'⌝ ∗
            regsOwn rb' ∗ stackRes rb cap ∗ spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb'))) :
    wpFnTerm (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := tp } (fun o _ => onExit o))
        .erased ext { tlsBase := tp } fn ab post tailPost (fun o _ => onExit o) args ⊢
      wpFnTerm arm64V4Arch .erased (machEnvCtxGoGen onExit ctx ext stackOf spOk stackRes)
        { tlsBase := tp } fn ab post tailPost (fun o _ => onExit o) args :=
  Entails.trans
    (wpFnTerm_of_call_imp arm64V4Arch .erased (wpProgCall_empty_entails_machCallWpGoGen hExt)
      ext { tlsBase := tp } fn ab (fun o _ => onExit o)
      (fun _ => Entails.refl _) (fun _ => Entails.refl _) args)
    (wpFnTerm_midArch_to_env arm64V4Arch .erased
      (machCallWpGoGen onExit ctx ext stackOf spOk stackRes) ext
      (machEnvCtxGoGen onExit ctx ext stackOf spOk stackRes) { tlsBase := tp } fn ab
      post tailPost (fun o _ => onExit o) rfl (fun _ _ _ hSpec => hSpec) (fun _ _ _ hInd => hInd) args)

end GoMachGenInternal

/-! ## 1. Frameless Go (`goFpRedZone = false`) V5 Entrypoint Bridges -/

/-- Direct `wpFnTerm` bridge for frameless Go `ABIInternal` functions (arbitrary `CallConv`). -/
theorem abiCallOk_of_wpFnTerm_goInternal
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn} {spec : V4CallSpec SepProp}
    (hLower : Arm64AbiLowerSoundTermNoTpidrWith onExit entry ctx envCtx cc stackNeed .goInternal abPred fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      abPred ab →
      (spec.pre args ∗ midAllocaRes arm64V4Arch.logic fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
          (fun rets => |==> (midAllocaRes arm64V4Arch.logic fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (midAllocaRes arm64V4Arch.logic fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) args) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed spec) .goInternal :=
  abiCallOk_of_abiLowerSoundTermNoTpidrWith hLower fun args ab hAb => by
    simpa only [midAllocaRes_arm64_eq] using hWp args ab hAb

/-- Direct entry-`sp`-pinned `wpFnTerm` bridge for frameless Go `ABIInternal` functions reading
    incoming caller stack arguments at `[sp0 + off ..)` (e.g. `FrameChunksAbLayoutAt sp0 ... ab`). -/
theorem abiCallOk_of_wpFnTerm_goInternal_atSp
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat}
    {abPred : BitVec 64 → (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {spec : BitVec 64 → V4CallSpec SepProp}
    (hLower : Arm64AbiLowerSoundTermNoTpidrWithTailAllocaAtSp onExit entry ctx envCtx cc stackNeed
      .goInternal abPred fn)
    (hWp : ∀ (sp0 : BitVec 64) (args : List Val) (ab : AllocaId → BitVec 64),
      abPred sp0 ab →
      ((spec sp0).pre args ∗ midAllocaRes arm64V4Arch.logic fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased (envCtx ab) { tlsBase := 0#64 } fn ab
          (fun rets => |==> (midAllocaRes arm64V4Arch.logic fn.allocas ab ∗ (spec sp0).post args rets))
          (fun rets => |==> (spec sp0).post args rets)
          (fun out _ => onExit out) args) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpecWithSp cc stackNeed spec) .goInternal :=
  abiCallOk_of_abiLowerSoundTermNoTpidrWithTailAllocaAtSp hLower fun sp0 args ab hAb => by
    simpa only [midAllocaRes_arm64_eq] using hWp sp0 args ab hAb

@[expose] def machEnvCtxGoFrameless (onExit : ProcessOutcome → Prop)
    (ctx : SepProp) (ext : Arm64EnvCtx) (stackOf : SymId → Nat) : Arm64EnvCtx :=
  machEnvCtxGoGen onExit ctx ext stackOf (fun rb => rb.sp.toNat % 16 = 0)
    (fun rb cap => StackBelow rb.sp cap)

@[expose] def machEnvCtxGoFramelessAtSp (onExit : ProcessOutcome → Prop)
    (ctx : SepProp) (ext : Arm64EnvCtx) (stackOf : SymId → Nat) (callerSp : BitVec 64) :
    Arm64EnvCtx :=
  machEnvCtxGoGen onExit ctx ext stackOf (fun rb => rb.sp = callerSp ∧ rb.sp.toNat % 16 = 0)
    (fun rb cap => StackBelow rb.sp cap)

/-- Single-function Tier-0 `wpProgCall` bridge for frameless Go `ABIInternal` functions
    (supports `prog_enter`/`prog_steps`/`prog_reclaim`/`v5_vcgen` and arbitrary `CallConv`). -/
theorem abiCallOk_of_singleMidFn_goInternal
    {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    {ext : Arm64EnvCtx} {stackOf : SymId → Nat}
    {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn} {spec : V4CallSpec SepProp}
    (hLookup : ext.callConvs.lookup ccId = some cc)
    (hLower : Arm64AbiLowerSoundTermNoTpidrWith onExit (ext.symAddr sym) ctx
      (machEnvCtxGoFrameless onExit ctx ext stackOf) cc (stackOf sym) .goInternal abPred fn)
    (hWp : ∀ args, spec.pre args ⊢
      wpProgCall arm64V4Arch .erased
        (MidProg.add MidProg.empty sym { fn, cc := ccId, abPred }) ext
        { tlsBase := 0#64 } (fun o _ => onExit o) sym ccId args (spec.post args))
    (hExt : ∀ s cId c sp, ext.calls s cId sp → ext.callConvs.lookup cId = some c →
      AbiCallOk onExit (ext.symAddr s) ctx (V4CallSpec.toAbiSpec c (stackOf s) sp) .goInternal := by
      intro _ _ _ _ h; cases h) :
    AbiCallOk onExit (ext.symAddr sym) ctx (V4CallSpec.toAbiSpec cc (stackOf sym) spec) .goInternal := by
  let P : MidProg := MidProg.add MidProg.empty sym { fn, cc := ccId, abPred }
  let spOk : MachineRegs → Prop := fun rb => rb.sp.toNat % 16 = 0
  let sRes : MachineRegs → Nat → SepProp := fun rb cap => StackBelow rb.sp cap
  have hLe : CallHandlerLe arm64V4Arch.logic
      (wpProgCall arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o))
      (machCallWpGoGen onExit ctx ext stackOf spOk sRes) := by
    refine wpProgCall_ind arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o)
      (machCallWpGoGen onExit ctx ext stackOf spOk sRes) fun s cId args k => ?_
    change wpProgCallStep arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o)
        (machCallWpGoGen onExit ctx ext stackOf spOk sRes) s cId args k ⊢
      machCallWpGoGen onExit ctx ext stackOf spOk sRes s cId args k
    unfold wpProgCallStep
    refine uninitBupd_elim arm64V4Arch.logic ?_ (machCallWpGoGen_bupd s cId args k)
      (machCallWpGoGen_elim_uninit s cId args k)
    cases hF : P.fns s with
    | none =>
        exact sepExists_elim fun sp => pure_sepConj_elim_left fun hC =>
          ext_step_to_machCallWpGoGen fun c hL rb cap hsp hcap =>
            (AbiCallOk.def_iff.mp (hExt s cId c sp hC hL)) rb cap hsp hcap
    | some mf =>
        refine pure_sepConj_elim_left fun hCcEq => ?_; subst hCcEq
        by_cases hEq : s = sym
        · subst hEq
          dsimp only [P] at hF; rw [MidProg.lookup_add_eq] at hF; cases hF
          refine machCallWpGoGen_intro _ fun c hLk rb cap hsp hcap hArgs => ?_
          rw [hLookup] at hLk; cases hLk
          obtain ⟨ab, hab, hReach⟩ := hLower 0#64 rb cap k k hsp hcap
          refine Reaches.conseq
            (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
              (midFn_preStep_goGen (mf := { fn, cc := ccId, abPred }) hab hArgs))))
            (fun pc' => sepConj_mono_right _ (sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb')))
            hReach
          exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (sepOr_elim (Entails.refl _) (Entails.refl _))))
        · dsimp only [P] at hF; rw [MidProg.lookup_add_ne _ _ hEq, MidProg.lookup_empty] at hF; cases hF
  rw [AbiCallOk.def_iff]; intro rb cap hsp hcap; dsimp only [V4CallSpec.toAbiSpec]
  exact Reaches.mono_pre
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (Entails.trans (hWp (readCallConvArgs cc rb)) (hLe sym ccId _ _)))))
    (reaches_of_machCallWpGoGen (spOk := spOk) (stackRes := sRes) hLookup hsp hcap)

/-- Single-function `progArch ... MidProg.empty` entry-`sp`-pinned bridge for frameless Go
    `ABIInternal` functions (supports `prog_enter`/`prog_steps`/`prog_ext_call!`/`v5_vcgen` and
    incoming caller stack arguments at `[sp0 + off ..)`). -/
theorem abiCallOk_of_singleMidFn_goInternal_atSp
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {extFn : (AllocaId → BitVec 64) → Arm64EnvCtx} {stackOf : SymId → Nat}
    {callerSpOf : (AllocaId → BitVec 64) → BitVec 64}
    {cc : CallConv Arm64Loc} {entryStack : Nat}
    {abPred : BitVec 64 → (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {spec : BitVec 64 → V4CallSpec SepProp}
    (hLower : Arm64AbiLowerSoundTermNoTpidrWithTailAllocaAtSp onExit entry ctx
      (fun ab => machEnvCtxGoFramelessAtSp onExit ctx (extFn ab) stackOf (callerSpOf ab))
      cc entryStack .goInternal abPred fn)
    (hWp : ∀ (sp0 : BitVec 64) (args : List Val) (ab : AllocaId → BitVec 64),
      abPred sp0 ab →
      ((spec sp0).pre args ∗ midAllocaRes arm64V4Arch.logic fn.allocas ab) ⊢
        wpFnTerm (progArch arm64V4Arch .erased MidProg.empty (extFn ab) { tlsBase := 0#64 }
            (fun o _ => onExit o))
          .erased (extFn ab) { tlsBase := 0#64 } fn ab
          (fun rets => |==> (midAllocaRes arm64V4Arch.logic fn.allocas ab ∗ (spec sp0).post args rets))
          (fun rets => |==> (spec sp0).post args rets)
          (fun o _ => onExit o) args)
    (hExt : ∀ sp0 ab, abPred sp0 ab →
      ∀ s cId c sp, (extFn ab).calls s cId sp → (extFn ab).callConvs.lookup cId = some c →
        AbiCallOk onExit ((extFn ab).symAddr s) ctx
          (V4CallSpec.toAbiSpecAtSp c (stackOf s) (callerSpOf ab) sp) .goInternal := by
      intro _ _ _ _ _ _ _ h; cases h) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpecWithSp cc entryStack spec) .goInternal :=
  abiCallOk_of_wpFnTerm_goInternal_atSp hLower fun sp0 args ab hAb =>
    Entails.trans (hWp sp0 args ab hAb)
      (wpFnTerm_progEmpty_to_machEnvCtxGoGen fun s cId c sp hC hL rb cap hSp hcap =>
        Reaches.mono_pre
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (pure_sepConj_intro_left hSp.1 Entails.rfl))))
          ((AbiCallOk.def_iff.mp (hExt sp0 ab hAb s cId c sp hC hL)) rb cap hSp.2 hcap))

/-- Export `GoAbiCallOk` directly for a 0-stack frameless Go `ABIInternal` leaf so red-zone Go
    callers can invoke it directly via `GoAbiCallOk`. -/
theorem goAbiCallOk_of_singleMidFn_frameless
    {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    {ext : Arm64EnvCtx} {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn} {spec : V4CallSpec SepProp}
    (hLookup : ext.callConvs.lookup ccId = some cc)
    (hLower : Arm64AbiLowerSoundTermNoTpidrWith onExit (ext.symAddr sym) ctx
      (machEnvCtxGoFrameless onExit ctx ext (fun _ => 0)) cc 0 .goInternal abPred fn)
    (hWp : ∀ args, spec.pre args ⊢
      wpProgCall arm64V4Arch .erased
        (MidProg.add MidProg.empty sym { fn, cc := ccId, abPred }) ext
        { tlsBase := 0#64 } (fun o _ => onExit o) sym ccId args (spec.post args))
    (hExt : ∀ s cId c sp, ext.calls s cId sp → ext.callConvs.lookup cId = some c →
      AbiCallOk onExit (ext.symAddr s) ctx (V4CallSpec.toAbiSpec c 0 sp) .goInternal := by
      intro _ _ _ _ h; cases h) :
    GoAbiCallOk onExit (ext.symAddr sym) ctx (V4CallSpec.toAbiSpec cc 0 spec) :=
  goAbiCallOk_of_abiCallOk_zero rfl
    (abiCallOk_of_singleMidFn_goInternal (stackOf := fun _ => 0) hLookup hLower hWp hExt)

/-- Export entry-`sp`-pinned `GoAbiCallOk` for a 0-stack frameless Go `ABIInternal` leaf reading
    incoming caller stack arguments at `[sp0 + off ..)`. -/
theorem goAbiCallOk_of_singleMidFn_frameless_atSp
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {extFn : (AllocaId → BitVec 64) → Arm64EnvCtx}
    {callerSpOf : (AllocaId → BitVec 64) → BitVec 64}
    {cc : CallConv Arm64Loc}
    {abPred : BitVec 64 → (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {spec : BitVec 64 → V4CallSpec SepProp}
    (hLower : Arm64AbiLowerSoundTermNoTpidrWithTailAllocaAtSp onExit entry ctx
      (fun ab => machEnvCtxGoFramelessAtSp onExit ctx (extFn ab) (fun _ => 0) (callerSpOf ab))
      cc 0 .goInternal abPred fn)
    (hWp : ∀ (sp0 : BitVec 64) (args : List Val) (ab : AllocaId → BitVec 64),
      abPred sp0 ab →
      ((spec sp0).pre args ∗ midAllocaRes arm64V4Arch.logic fn.allocas ab) ⊢
        wpFnTerm (progArch arm64V4Arch .erased MidProg.empty (extFn ab) { tlsBase := 0#64 }
            (fun o _ => onExit o))
          .erased (extFn ab) { tlsBase := 0#64 } fn ab
          (fun rets => |==> (midAllocaRes arm64V4Arch.logic fn.allocas ab ∗ (spec sp0).post args rets))
          (fun rets => |==> (spec sp0).post args rets)
          (fun o _ => onExit o) args)
    (hExt : ∀ sp0 ab, abPred sp0 ab →
      ∀ s cId c sp, (extFn ab).calls s cId sp → (extFn ab).callConvs.lookup cId = some c →
        AbiCallOk onExit ((extFn ab).symAddr s) ctx
          (V4CallSpec.toAbiSpecAtSp c 0 (callerSpOf ab) sp) .goInternal := by
      intro _ _ _ _ _ _ _ h; cases h) :
    GoAbiCallOk onExit entry ctx (V4CallSpec.toAbiSpecWithSp cc 0 spec) :=
  goAbiCallOk_of_abiCallOk_zero rfl
    (abiCallOk_of_singleMidFn_goInternal_atSp (stackOf := fun _ => 0) hLower hWp hExt)

/-! ## 2. Red-Zone Go (`goFpRedZone = true`) V5 `MidProg` Linking & Recursion -/

/-- External direct + indirect call soundness for Go `-8(sp)` red-zone `MidProg` linking. -/
@[expose] def Arm64ExtSoundGo (onExit : ProcessOutcome → Prop) (ctx : SepProp)
    (ext : Arm64EnvCtx) (stackOf : SymId → Nat)
    (indStackOf : CallConvId → Nat := fun _ => 0) : Prop :=
  (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sp : V4CallSpec SepProp),
    ext.calls s cId sp → ext.callConvs.lookup cId = some c →
    GoAbiCallOk onExit (ext.symAddr s) ctx (V4CallSpec.toAbiSpec c (stackOf s) sp)) ∧
  (∀ (tgt : BitVec 64) (cId : CallConvId) (c : CallConv Arm64Loc) (sp : V4CallSpec SepProp),
    ext.callsInd tgt cId sp → ext.callConvs.lookup cId = some c →
    GoAbiCallOk onExit tgt ctx (V4CallSpec.toAbiSpec c (indStackOf cId) sp))

/-- Entry-`sp`-pinned external direct + indirect call soundness at call-site `callerSp`. -/
@[expose] def Arm64ExtSoundGoAtSp (onExit : ProcessOutcome → Prop) (ctx : SepProp)
    (ext : Arm64EnvCtx) (stackOf : SymId → Nat) (callerSp : BitVec 64)
    (indStackOf : CallConvId → Nat := fun _ => 0) : Prop :=
  (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sp : V4CallSpec SepProp),
    ext.calls s cId sp → ext.callConvs.lookup cId = some c →
    GoAbiCallOk onExit (ext.symAddr s) ctx (V4CallSpec.toAbiSpecAtSp c (stackOf s) callerSp sp)) ∧
  (∀ (tgt : BitVec 64) (cId : CallConvId) (c : CallConv Arm64Loc) (sp : V4CallSpec SepProp),
    ext.callsInd tgt cId sp → ext.callConvs.lookup cId = some c →
    GoAbiCallOk onExit tgt ctx (V4CallSpec.toAbiSpecAtSp c (indStackOf cId) callerSp sp))

section ExtSoundGoBuilders
variable {onExit : ProcessOutcome → Prop} {ctx : SepProp}
  {ext : Arm64EnvCtx} {stackOf : SymId → Nat} {indStackOf : CallConvId → Nat}

theorem arm64ExtSoundGo_empty (symAddr : SymId → BitVec 64)
    (callConvs : CallConvTable Arm64Loc) (stackOf : SymId → Nat)
    (indStackOf : CallConvId → Nat := fun _ => 0) :
    Arm64ExtSoundGo onExit ctx (Arm64EnvCtx.empty symAddr callConvs) stackOf indStackOf :=
  ⟨fun _ _ _ _ h => False.elim h, fun _ _ _ _ h => False.elim h⟩

theorem arm64ExtSoundGo_withCall {sym : SymId} {ccId : CallConvId}
    {cc : CallConv Arm64Loc} {spec : V4CallSpec SepProp}
    (hPrev : Arm64ExtSoundGo onExit ctx ext stackOf indStackOf)
    (hCc : ext.callConvs.lookup ccId = some cc)
    (hOk : GoAbiCallOk onExit (ext.symAddr sym) ctx (V4CallSpec.toAbiSpec cc (stackOf sym) spec)) :
    Arm64ExtSoundGo onExit ctx (ext.withCall sym ccId spec) stackOf indStackOf :=
  ⟨fun s cId c sp hCall hLk => by
    rcases hCall with ⟨rfl, rfl, rfl⟩ | hOld
    · rw [Arm64EnvCtx.withCall_callConvs, hCc] at hLk; cases hLk; exact hOk
    · exact hPrev.1 s cId c sp hOld hLk,
   hPrev.2⟩

theorem arm64ExtSoundGo_withCall_frameless {sym : SymId} {ccId : CallConvId}
    {cc : CallConv Arm64Loc} {spec : V4CallSpec SepProp}
    (hPrev : Arm64ExtSoundGo onExit ctx ext stackOf indStackOf)
    (hCc : ext.callConvs.lookup ccId = some cc)
    (hOk : AbiCallOk onExit (ext.symAddr sym) ctx (V4CallSpec.toAbiSpec cc 0 spec) .goInternal) :
    Arm64ExtSoundGo onExit ctx (ext.withCall sym ccId spec) stackOf indStackOf :=
  arm64ExtSoundGo_withCall hPrev hCc
    (goAbiCallOk_mono_stackNeed (Nat.zero_le _) (goAbiCallOk_of_abiCallOk_zero rfl hOk))

theorem arm64ExtSoundGo_withCallFam {α : Type _} {sym : SymId} {ccId : CallConvId}
    {cc : CallConv Arm64Loc} {specFam : α → V4CallSpec SepProp}
    (hPrev : Arm64ExtSoundGo onExit ctx ext stackOf indStackOf)
    (hCc : ext.callConvs.lookup ccId = some cc)
    (hOk : ∀ x : α,
      GoAbiCallOk onExit (ext.symAddr sym) ctx (V4CallSpec.toAbiSpec cc (stackOf sym) (specFam x))) :
    Arm64ExtSoundGo onExit ctx (ext.withCallFam sym ccId specFam) stackOf indStackOf :=
  ⟨fun s cId c sp hCall hLk => by
    rcases hCall with ⟨rfl, rfl, x, rfl⟩ | hOld
    · rw [Arm64EnvCtx.withCallFam_callConvs, hCc] at hLk; cases hLk; exact hOk x
    · exact hPrev.1 s cId c sp hOld hLk,
   hPrev.2⟩

theorem arm64ExtSoundGo_withCallInd {tgt : BitVec 64} {ccId : CallConvId}
    {cc : CallConv Arm64Loc} {spec : V4CallSpec SepProp}
    (hPrev : Arm64ExtSoundGo onExit ctx ext stackOf indStackOf)
    (hCc : ext.callConvs.lookup ccId = some cc)
    (hOk : GoAbiCallOk onExit tgt ctx (V4CallSpec.toAbiSpec cc (indStackOf ccId) spec)) :
    Arm64ExtSoundGo onExit ctx (ext.withCallInd tgt ccId spec) stackOf indStackOf :=
  ⟨hPrev.1, fun a cId c sp hCall hLk => by
    rcases hCall with ⟨rfl, rfl, rfl⟩ | hOld
    · rw [Arm64EnvCtx.withCallInd_callConvs, hCc] at hLk; cases hLk; exact hOk
    · exact hPrev.2 a cId c sp hOld hLk⟩

theorem arm64ExtSoundGo_withCallInd_frameless {tgt : BitVec 64} {ccId : CallConvId}
    {cc : CallConv Arm64Loc} {spec : V4CallSpec SepProp}
    (hPrev : Arm64ExtSoundGo onExit ctx ext stackOf indStackOf)
    (hCc : ext.callConvs.lookup ccId = some cc)
    (hOk : AbiCallOk onExit tgt ctx (V4CallSpec.toAbiSpec cc 0 spec) .goInternal) :
    Arm64ExtSoundGo onExit ctx (ext.withCallInd tgt ccId spec) stackOf indStackOf :=
  arm64ExtSoundGo_withCallInd hPrev hCc
    (goAbiCallOk_mono_stackNeed (Nat.zero_le _) (goAbiCallOk_of_abiCallOk_zero rfl hOk))

theorem arm64ExtSoundGoAtSp_empty (symAddr : SymId → BitVec 64)
    (callConvs : CallConvTable Arm64Loc) (stackOf : SymId → Nat) (callerSp : BitVec 64)
    (indStackOf : CallConvId → Nat := fun _ => 0) :
    Arm64ExtSoundGoAtSp onExit ctx (Arm64EnvCtx.empty symAddr callConvs) stackOf callerSp indStackOf :=
  ⟨fun _ _ _ _ h => False.elim h, fun _ _ _ _ h => False.elim h⟩

theorem arm64ExtSoundGoAtSp_of_extSoundGo {callerSp : BitVec 64}
    (h : Arm64ExtSoundGo onExit ctx ext stackOf indStackOf) :
    Arm64ExtSoundGoAtSp onExit ctx ext stackOf callerSp indStackOf :=
  ⟨fun s cId c sp hC hL => goAbiCallOk_toAbiSpecAtSp_of_toAbiSpec (h.1 s cId c sp hC hL),
   fun a cId c sp hC hL => goAbiCallOk_toAbiSpecAtSp_of_toAbiSpec (h.2 a cId c sp hC hL)⟩

theorem arm64ExtSoundGoAtSp_withCall {callerSp : BitVec 64} {sym : SymId} {ccId : CallConvId}
    {cc : CallConv Arm64Loc} {spec : V4CallSpec SepProp}
    (hPrev : Arm64ExtSoundGoAtSp onExit ctx ext stackOf callerSp indStackOf)
    (hCc : ext.callConvs.lookup ccId = some cc)
    (hOk : GoAbiCallOk onExit (ext.symAddr sym) ctx
      (V4CallSpec.toAbiSpecAtSp cc (stackOf sym) callerSp spec)) :
    Arm64ExtSoundGoAtSp onExit ctx (ext.withCall sym ccId spec) stackOf callerSp indStackOf :=
  ⟨fun s cId c sp hCall hLk => by
    rcases hCall with ⟨rfl, rfl, rfl⟩ | hOld
    · rw [Arm64EnvCtx.withCall_callConvs, hCc] at hLk; cases hLk; exact hOk
    · exact hPrev.1 s cId c sp hOld hLk,
   hPrev.2⟩

theorem arm64ExtSoundGoAtSp_withCall_regular {callerSp : BitVec 64} {sym : SymId} {ccId : CallConvId}
    {cc : CallConv Arm64Loc} {spec : V4CallSpec SepProp}
    (hPrev : Arm64ExtSoundGoAtSp onExit ctx ext stackOf callerSp indStackOf)
    (hCc : ext.callConvs.lookup ccId = some cc)
    (hOk : GoAbiCallOk onExit (ext.symAddr sym) ctx (V4CallSpec.toAbiSpec cc (stackOf sym) spec)) :
    Arm64ExtSoundGoAtSp onExit ctx (ext.withCall sym ccId spec) stackOf callerSp indStackOf :=
  arm64ExtSoundGoAtSp_withCall hPrev hCc (goAbiCallOk_toAbiSpecAtSp_of_toAbiSpec hOk)

theorem arm64ExtSoundGoAtSp_withCall_withSp {callerSp : BitVec 64} {sym : SymId} {ccId : CallConvId}
    {cc : CallConv Arm64Loc} {spec : BitVec 64 → V4CallSpec SepProp}
    (hPrev : Arm64ExtSoundGoAtSp onExit ctx ext stackOf callerSp indStackOf)
    (hCc : ext.callConvs.lookup ccId = some cc)
    (hOk : GoAbiCallOk onExit (ext.symAddr sym) ctx
      (V4CallSpec.toAbiSpecWithSp cc (stackOf sym) spec)) :
    Arm64ExtSoundGoAtSp onExit ctx (ext.withCall sym ccId (spec callerSp)) stackOf callerSp indStackOf :=
  arm64ExtSoundGoAtSp_withCall hPrev hCc (goAbiCallOk_toAbiSpecAtSp_of_withSp hOk)

theorem arm64ExtSoundGoAtSp_withCall_frameless {callerSp : BitVec 64} {sym : SymId} {ccId : CallConvId}
    {cc : CallConv Arm64Loc} {spec : V4CallSpec SepProp}
    (hPrev : Arm64ExtSoundGoAtSp onExit ctx ext stackOf callerSp indStackOf)
    (hCc : ext.callConvs.lookup ccId = some cc)
    (hOk : AbiCallOk onExit (ext.symAddr sym) ctx (V4CallSpec.toAbiSpec cc 0 spec) .goInternal) :
    Arm64ExtSoundGoAtSp onExit ctx (ext.withCall sym ccId spec) stackOf callerSp indStackOf :=
  arm64ExtSoundGoAtSp_withCall_regular hPrev hCc
    (goAbiCallOk_mono_stackNeed (Nat.zero_le _) (goAbiCallOk_of_abiCallOk_zero rfl hOk))

theorem arm64ExtSoundGoAtSp_withCall_frameless_withSp {callerSp : BitVec 64} {sym : SymId}
    {ccId : CallConvId} {cc : CallConv Arm64Loc} {spec : BitVec 64 → V4CallSpec SepProp}
    (hPrev : Arm64ExtSoundGoAtSp onExit ctx ext stackOf callerSp indStackOf)
    (hCc : ext.callConvs.lookup ccId = some cc)
    (hOk : AbiCallOk onExit (ext.symAddr sym) ctx (V4CallSpec.toAbiSpecWithSp cc 0 spec) .goInternal) :
    Arm64ExtSoundGoAtSp onExit ctx (ext.withCall sym ccId (spec callerSp)) stackOf callerSp indStackOf :=
  arm64ExtSoundGoAtSp_withCall_withSp hPrev hCc
    (goAbiCallOk_mono_stackNeed (Nat.zero_le _) (goAbiCallOk_of_abiCallOk_zero rfl hOk))

theorem arm64ExtSoundGoAtSp_withCallFam {α : Type _} {callerSp : BitVec 64} {sym : SymId}
    {ccId : CallConvId} {cc : CallConv Arm64Loc} {specFam : α → V4CallSpec SepProp}
    (hPrev : Arm64ExtSoundGoAtSp onExit ctx ext stackOf callerSp indStackOf)
    (hCc : ext.callConvs.lookup ccId = some cc)
    (hOk : ∀ x : α, GoAbiCallOk onExit (ext.symAddr sym) ctx
      (V4CallSpec.toAbiSpecAtSp cc (stackOf sym) callerSp (specFam x))) :
    Arm64ExtSoundGoAtSp onExit ctx (ext.withCallFam sym ccId specFam) stackOf callerSp indStackOf :=
  ⟨fun s cId c sp hCall hLk => by
    rcases hCall with ⟨rfl, rfl, x, rfl⟩ | hOld
    · rw [Arm64EnvCtx.withCallFam_callConvs, hCc] at hLk; cases hLk; exact hOk x
    · exact hPrev.1 s cId c sp hOld hLk,
   hPrev.2⟩

theorem arm64ExtSoundGoAtSp_withCallInd {callerSp : BitVec 64} {tgt : BitVec 64} {ccId : CallConvId}
    {cc : CallConv Arm64Loc} {spec : V4CallSpec SepProp}
    (hPrev : Arm64ExtSoundGoAtSp onExit ctx ext stackOf callerSp indStackOf)
    (hCc : ext.callConvs.lookup ccId = some cc)
    (hOk : GoAbiCallOk onExit tgt ctx
      (V4CallSpec.toAbiSpecAtSp cc (indStackOf ccId) callerSp spec)) :
    Arm64ExtSoundGoAtSp onExit ctx (ext.withCallInd tgt ccId spec) stackOf callerSp indStackOf :=
  ⟨hPrev.1, fun a cId c sp hCall hLk => by
    rcases hCall with ⟨rfl, rfl, rfl⟩ | hOld
    · rw [Arm64EnvCtx.withCallInd_callConvs, hCc] at hLk; cases hLk; exact hOk
    · exact hPrev.2 a cId c sp hOld hLk⟩

theorem arm64ExtSoundGoAtSp_withCallInd_regular {callerSp : BitVec 64} {tgt : BitVec 64}
    {ccId : CallConvId} {cc : CallConv Arm64Loc} {spec : V4CallSpec SepProp}
    (hPrev : Arm64ExtSoundGoAtSp onExit ctx ext stackOf callerSp indStackOf)
    (hCc : ext.callConvs.lookup ccId = some cc)
    (hOk : GoAbiCallOk onExit tgt ctx (V4CallSpec.toAbiSpec cc (indStackOf ccId) spec)) :
    Arm64ExtSoundGoAtSp onExit ctx (ext.withCallInd tgt ccId spec) stackOf callerSp indStackOf :=
  arm64ExtSoundGoAtSp_withCallInd hPrev hCc (goAbiCallOk_toAbiSpecAtSp_of_toAbiSpec hOk)

theorem arm64ExtSoundGoAtSp_withCallInd_frameless {callerSp : BitVec 64} {tgt : BitVec 64}
    {ccId : CallConvId} {cc : CallConv Arm64Loc} {spec : V4CallSpec SepProp}
    (hPrev : Arm64ExtSoundGoAtSp onExit ctx ext stackOf callerSp indStackOf)
    (hCc : ext.callConvs.lookup ccId = some cc)
    (hOk : AbiCallOk onExit tgt ctx (V4CallSpec.toAbiSpec cc 0 spec) .goInternal) :
    Arm64ExtSoundGoAtSp onExit ctx (ext.withCallInd tgt ccId spec) stackOf callerSp indStackOf :=
  arm64ExtSoundGoAtSp_withCallInd_regular hPrev hCc
    (goAbiCallOk_mono_stackNeed (Nat.zero_le _) (goAbiCallOk_of_abiCallOk_zero rfl hOk))

end ExtSoundGoBuilders

/-- Go `-8(sp)` red-zone machine call handler & environment for V5 `MidProg` linking. -/
@[expose] def machCallWpGo (onExit : ProcessOutcome → Prop)
    (ctx : SepProp) (ext : Arm64EnvCtx) (stackOf : SymId → Nat) : CallHandler SepProp :=
  machCallWpGoGen onExit ctx ext stackOf (fun rb => rb.sp.toNat % 16 = 0 ∧ 8 ≤ rb.sp.toNat)
    (fun rb cap => StackBelow (rb.sp - 8#64) cap)

@[expose] def machEnvCtxGo (onExit : ProcessOutcome → Prop)
    (ctx : SepProp) (ext : Arm64EnvCtx) (stackOf : SymId → Nat) : Arm64EnvCtx :=
  machEnvCtxGoGen onExit ctx ext stackOf (fun rb => rb.sp.toNat % 16 = 0 ∧ 8 ≤ rb.sp.toNat)
    (fun rb cap => StackBelow (rb.sp - 8#64) cap)

/-- Entry-`sp`-pinned Go `-8(sp)` red-zone machine call handler & environment at `callerSp`. -/
@[expose] def machCallWpGoAtSp (onExit : ProcessOutcome → Prop)
    (ctx : SepProp) (ext : Arm64EnvCtx) (stackOf : SymId → Nat) (callerSp : BitVec 64) :
    CallHandler SepProp :=
  machCallWpGoGen onExit ctx ext stackOf
    (fun rb => rb.sp = callerSp ∧ rb.sp.toNat % 16 = 0 ∧ 8 ≤ rb.sp.toNat)
    (fun rb cap => StackBelow (rb.sp - 8#64) cap)

@[expose] def machEnvCtxGoAtSp (onExit : ProcessOutcome → Prop)
    (ctx : SepProp) (ext : Arm64EnvCtx) (stackOf : SymId → Nat) (callerSp : BitVec 64) :
    Arm64EnvCtx :=
  machEnvCtxGoGen onExit ctx ext stackOf
    (fun rb => rb.sp = callerSp ∧ rb.sp.toNat % 16 = 0 ∧ 8 ≤ rb.sp.toNat)
    (fun rb cap => StackBelow (rb.sp - 8#64) cap)

private theorem reaches_of_machCallWpGo {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    {ext : Arm64EnvCtx} {stackOf : SymId → Nat} {sym : SymId} {ccId : CallConvId}
    {cc : CallConv Arm64Loc} {k : List Val → SepProp} {rb : MachineRegs} {cap : Nat}
    (hLookup : ext.callConvs.lookup ccId = some cc)
    (hsp : rb.sp.toNat % 16 = 0) (h8 : 8 ≤ rb.sp.toNat) (hcap : stackOf sym ≤ cap) :
    Reaches onExit (ext.symAddr sym)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb.sp - 8#64) cap ∗
        machCallWpGo onExit ctx ext stackOf sym ccId (readCallConvArgs cc rb) k)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor .goInternal rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow (rb.sp - 8#64) cap ∗ k (readCallConvRets cc rb')) :=
  reaches_of_machCallWpGoGen
    (spOk := fun rb => rb.sp.toNat % 16 = 0 ∧ 8 ≤ rb.sp.toNat)
    (stackRes := fun rb cap => StackBelow (rb.sp - 8#64) cap)
    hLookup ⟨hsp, h8⟩ hcap

private theorem reaches_of_machCallWpGoAtSp {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    {ext : Arm64EnvCtx} {stackOf : SymId → Nat} {callerSp : BitVec 64} {sym : SymId}
    {ccId : CallConvId} {cc : CallConv Arm64Loc} {k : List Val → SepProp}
    {rb : MachineRegs} {cap : Nat}
    (hLookup : ext.callConvs.lookup ccId = some cc)
    (hSpEq : rb.sp = callerSp) (hsp : rb.sp.toNat % 16 = 0) (h8 : 8 ≤ rb.sp.toNat)
    (hcap : stackOf sym ≤ cap) :
    Reaches onExit (ext.symAddr sym)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb.sp - 8#64) cap ∗
        machCallWpGoAtSp onExit ctx ext stackOf callerSp sym ccId (readCallConvArgs cc rb) k)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor .goInternal rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow (rb.sp - 8#64) cap ∗ k (readCallConvRets cc rb')) :=
  reaches_of_machCallWpGoGen
    (spOk := fun rb => rb.sp = callerSp ∧ rb.sp.toNat % 16 = 0 ∧ 8 ≤ rb.sp.toNat)
    (stackRes := fun rb cap => StackBelow (rb.sp - 8#64) cap)
    hLookup ⟨hSpEq, hsp, h8⟩ hcap

theorem machEnvCtxGo_goAbiCallOk {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    {ext : Arm64EnvCtx} {stackOf : SymId → Nat} {sym : SymId} {ccId : CallConvId}
    {cc : CallConv Arm64Loc} {spec : V4CallSpec SepProp}
    (hLookup : ext.callConvs.lookup ccId = some cc)
    (hCall : (machEnvCtxGo onExit ctx ext stackOf).calls sym ccId spec) :
    GoAbiCallOk onExit (ext.symAddr sym) ctx (V4CallSpec.toAbiSpec cc (stackOf sym) spec) := by
  intro rb cap hsp h8 hcap; dsimp only [V4CallSpec.toAbiSpec]
  exact Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hCall _))))
    (reaches_of_machCallWpGo hLookup hsp h8 hcap)

theorem machEnvCtxGoAtSp_goAbiCallOk {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    {ext : Arm64EnvCtx} {stackOf : SymId → Nat} {callerSp : BitVec 64}
    {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc} {spec : V4CallSpec SepProp}
    (hLookup : ext.callConvs.lookup ccId = some cc)
    (hCall : (machEnvCtxGoAtSp onExit ctx ext stackOf callerSp).calls sym ccId spec) :
    GoAbiCallOk onExit (ext.symAddr sym) ctx
      (V4CallSpec.toAbiSpecAtSp cc (stackOf sym) callerSp spec) := by
  intro rb cap hsp h8 hcap; dsimp only [V4CallSpec.toAbiSpecAtSp]
  refine Reaches.mono_pre (P' := ⌜rb.sp = callerSp⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow (rb.sp - 8#64) cap ∗ spec.pre (readCallConvArgs cc rb)))
    (by sep_perm) (Reaches.pure_left fun hSpEq => ?_)
  exact Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hCall _))))
    (reaches_of_machCallWpGoAtSp hLookup hSpEq hsp h8 hcap)

/-- Single-function Go `-8(sp)` red-zone bridge from `wpFnTerm` (under `progArch ... MidProg.empty`,
    enabling `prog_enter`, `prog_steps`, `prog_ext_call!`, `prog_ind_call!`, `prog_reclaim`,
    and `v5_vcgen`) directly to `GoAbiCallOk`. -/
theorem goAbiCallOk_of_wpFnTerm
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {ext : Arm64EnvCtx} {stackOf : SymId → Nat} {indStackOf : CallConvId → Nat}
    {cc : CallConv Arm64Loc} {entryStack : Nat} {abPred : (AllocaId → BitVec 64) → Prop}
    {fn : V4Fn} {spec : V4CallSpec SepProp}
    (hExt : Arm64ExtSoundGo onExit ctx ext stackOf indStackOf)
    (hLower : Arm64GoAbiLowerSoundTermNoTpidrWith onExit entry ctx
      (machEnvCtxGo onExit ctx ext stackOf) cc entryStack abPred fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      abPred ab →
      (spec.pre args ∗ midAllocaRes arm64V4Arch.logic fn.allocas ab) ⊢
        wpFnTerm (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := 0#64 }
            (fun o _ => onExit o))
          .erased ext { tlsBase := 0#64 } fn ab
          (fun rets => |==> (midAllocaRes arm64V4Arch.logic fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (midAllocaRes arm64V4Arch.logic fn.allocas ab ∗ spec.post args rets))
          (fun o _ => onExit o) args) :
    GoAbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc entryStack spec) :=
  goAbiCallOk_of_goLowerSoundTermNoTpidrWith hLower fun args ab hAb => by
    rw [← midAllocaRes_arm64_eq]
    exact Entails.trans (hWp args ab hAb)
      (wpFnTerm_progEmpty_to_machEnvCtxGoGen fun s cId c sp hC hL rb cap hSp hcap =>
        hExt.1 s cId c sp hC hL rb cap hSp.1 hSp.2 hcap)

/-- Entry-`sp`-pinned Go `-8(sp)` red-zone bridge from `wpFnTerm` (under `progArch ... MidProg.empty`)
    directly to `GoAbiCallOk ... (V4CallSpec.toAbiSpecWithSp cc entryStack spec)`. -/
theorem goAbiCallOk_of_wpFnTerm_atSp
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {extFn : (AllocaId → BitVec 64) → Arm64EnvCtx}
    {stackOf : SymId → Nat} {indStackOf : CallConvId → Nat}
    {callerSpOf : (AllocaId → BitVec 64) → BitVec 64}
    {cc : CallConv Arm64Loc} {entryStack : Nat}
    {abPred : BitVec 64 → (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {spec : BitVec 64 → V4CallSpec SepProp}
    (hExt : ∀ sp0 ab, abPred sp0 ab →
      Arm64ExtSoundGoAtSp onExit ctx (extFn ab) stackOf (callerSpOf ab) indStackOf)
    (hLower : Arm64GoAbiLowerSoundTermNoTpidrWithAtSp onExit entry ctx
      (fun ab => machEnvCtxGoAtSp onExit ctx (extFn ab) stackOf (callerSpOf ab))
      cc entryStack abPred fn)
    (hWp : ∀ (sp0 : BitVec 64) (args : List Val) (ab : AllocaId → BitVec 64),
      abPred sp0 ab →
      ((spec sp0).pre args ∗ midAllocaRes arm64V4Arch.logic fn.allocas ab) ⊢
        wpFnTerm (progArch arm64V4Arch .erased MidProg.empty (extFn ab) { tlsBase := 0#64 }
            (fun o _ => onExit o))
          .erased (extFn ab) { tlsBase := 0#64 } fn ab
          (fun rets => |==> (midAllocaRes arm64V4Arch.logic fn.allocas ab ∗ (spec sp0).post args rets))
          (fun rets => |==> (midAllocaRes arm64V4Arch.logic fn.allocas ab ∗ (spec sp0).post args rets))
          (fun o _ => onExit o) args) :
    GoAbiCallOk onExit entry ctx (V4CallSpec.toAbiSpecWithSp cc entryStack spec) :=
  goAbiCallOk_of_goLowerSoundTermNoTpidrWithAtSp hLower fun sp0 args ab hAb => by
    rw [← midAllocaRes_arm64_eq]
    exact Entails.trans (hWp sp0 args ab hAb)
      (wpFnTerm_progEmpty_to_machEnvCtxGoGen fun s cId c sp hC hL rb cap hSp hcap =>
        Reaches.mono_pre
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (pure_sepConj_intro_left hSp.1 Entails.rfl))))
          ((hExt sp0 ab hAb).1 s cId c sp hC hL rb cap hSp.2.1 hSp.2.2 hcap))

/-- Multi-function Go `-8(sp)` red-zone `MidProg` machine linking hypothesis. -/
structure Arm64ProgLinkedGo (onExit : ProcessOutcome → Prop) (ctx : SepProp)
    (P : MidProg) (ext : Arm64EnvCtx) (stackOf : SymId → Nat) : Prop where
  extSound :
    ∀ (sym : SymId) (ccId : CallConvId) (cc : CallConv Arm64Loc) (spec : V4CallSpec SepProp),
      P.fns sym = none → ext.calls sym ccId spec → ext.callConvs.lookup ccId = some cc →
      GoAbiCallOk onExit (ext.symAddr sym) ctx (V4CallSpec.toAbiSpec cc (stackOf sym) spec)
  fnLower :
    ∀ (sym : SymId) (mf : MidFn) (cc : CallConv Arm64Loc) (envCtx : Arm64EnvCtx),
      P.fns sym = some mf → ext.callConvs.lookup mf.cc = some cc →
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd → envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (spec : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c → envCtx.calls s cId spec →
        GoAbiCallOk onExit (ext.symAddr s) ctx (V4CallSpec.toAbiSpec c (stackOf s) spec)) →
      Arm64GoAbiLowerSoundTermNoTpidrWith onExit (ext.symAddr sym) ctx envCtx cc (stackOf sym)
        mf.abPred mf.fn

section ProgLinkedGo
variable {onExit : ProcessOutcome → Prop} {ctx : SepProp}
  {P : MidProg} {ext : Arm64EnvCtx} {tp : BitVec 64} {stackOf : SymId → Nat}

theorem prog_link_go_sound (hLinked : Arm64ProgLinkedGo onExit ctx P ext stackOf) :
    CallHandlerLe arm64V4Arch.logic
      (wpProgCall arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o))
      (machCallWpGo onExit ctx ext stackOf) := by
  refine wpProgCall_ind arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o)
    (machCallWpGo onExit ctx ext stackOf) fun sym ccId args k => ?_
  change wpProgCallStep arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o)
      (machCallWpGo onExit ctx ext stackOf) sym ccId args k ⊢
    machCallWpGo onExit ctx ext stackOf sym ccId args k
  unfold wpProgCallStep
  refine uninitBupd_elim arm64V4Arch.logic ?_ (machCallWpGoGen_bupd sym ccId args k)
    (machCallWpGoGen_elim_uninit sym ccId args k)
  cases hF : P.fns sym with
  | none =>
      exact sepExists_elim fun spec => pure_sepConj_elim_left fun hExt =>
        ext_step_to_machCallWpGoGen fun cc hL rb cap hSp hcap =>
          hLinked.extSound sym ccId cc spec hF hExt hL rb cap hSp.1 hSp.2 hcap
  | some mf =>
      refine pure_sepConj_elim_left fun hCcEq => ?_; subst hCcEq
      refine machCallWpGoGen_intro _ fun cc hLookup rb cap hSp hcap hArgs => ?_
      obtain ⟨ab, hab, hReach⟩ := hLinked.fnLower sym mf cc (machEnvCtxGo onExit ctx ext stackOf)
        hF hLookup rfl rfl rfl (fun _ _ _ _ hL hC => machEnvCtxGo_goAbiCallOk hL hC)
        tp rb cap k k hSp.1 hSp.2 hcap
      refine Reaches.conseq
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (midFn_preStep_goGen hab hArgs))))
        (fun pc' => sepConj_mono_right _ (sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb')))
        hReach
      exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepOr_elim (Entails.refl _) (Entails.refl _))))

theorem arm64ProgLinkedGo_empty {indStackOf : CallConvId → Nat}
    (hExt : Arm64ExtSoundGo onExit ctx ext stackOf indStackOf) :
    Arm64ProgLinkedGo onExit ctx MidProg.empty ext stackOf where
  extSound s cId c sp _ hC hL := hExt.1 s cId c sp hC hL
  fnLower _ _ _ _ hLk := by rw [MidProg.lookup_empty] at hLk; cases hLk

theorem arm64ProgLinkedGo_add {sym : SymId} {mf : MidFn} {cc : CallConv Arm64Loc}
    (hPrev : Arm64ProgLinkedGo onExit ctx P ext stackOf)
    (hCc : ext.callConvs.lookup mf.cc = some cc)
    (hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd → envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c → envCtx.calls s cId sp →
        GoAbiCallOk onExit (ext.symAddr s) ctx (V4CallSpec.toAbiSpec c (stackOf s) sp)) →
      Arm64GoAbiLowerSoundTermNoTpidrWith onExit (ext.symAddr sym) ctx envCtx cc (stackOf sym)
        mf.abPred mf.fn) :
    Arm64ProgLinkedGo onExit ctx (MidProg.add P sym mf) ext stackOf where
  extSound s cId c sp hNone hCall hLk := by
    by_cases hEq : s = sym
    · subst hEq; rw [MidProg.lookup_add_eq] at hNone; cases hNone
    · rw [MidProg.lookup_add_ne _ _ hEq] at hNone
      exact hPrev.extSound s cId c sp hNone hCall hLk
  fnLower s mf' c envCtx hLookup hC hSym hInd hConv hEnv := by
    by_cases hEq : s = sym
    · subst hEq; rw [MidProg.lookup_add_eq] at hLookup; cases hLookup
      rw [hCc] at hC; cases hC; exact hLower envCtx hSym hInd hConv hEnv
    · rw [MidProg.lookup_add_ne _ _ hEq] at hLookup
      exact hPrev.fnLower s mf' c envCtx hLookup hC hSym hInd hConv hEnv

theorem Arm64ProgLinkedGo.add {sym : SymId} {mf : MidFn} {cc : CallConv Arm64Loc}
    (hPrev : Arm64ProgLinkedGo onExit ctx P ext stackOf)
    (hCc : ext.callConvs.lookup mf.cc = some cc)
    (hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd → envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c → envCtx.calls s cId sp →
        GoAbiCallOk onExit (ext.symAddr s) ctx (V4CallSpec.toAbiSpec c (stackOf s) sp)) →
      Arm64GoAbiLowerSoundTermNoTpidrWith onExit (ext.symAddr sym) ctx envCtx cc (stackOf sym)
        mf.abPred mf.fn) :
    Arm64ProgLinkedGo onExit ctx (MidProg.add P sym mf) ext stackOf :=
  arm64ProgLinkedGo_add hPrev hCc hLower

theorem arm64ProgLinkedGo_single {indStackOf : CallConvId → Nat}
    {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    (hExt : Arm64ExtSoundGo onExit ctx ext stackOf indStackOf)
    (hCc : ext.callConvs.lookup ccId = some cc)
    (hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd → envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c → envCtx.calls s cId sp →
        GoAbiCallOk onExit (ext.symAddr s) ctx (V4CallSpec.toAbiSpec c (stackOf s) sp)) →
      Arm64GoAbiLowerSoundTermNoTpidrWith onExit (ext.symAddr sym) ctx envCtx cc (stackOf sym)
        abPred fn) :
    Arm64ProgLinkedGo onExit ctx (MidProg.add MidProg.empty sym { fn, cc := ccId, abPred }) ext stackOf :=
  arm64ProgLinkedGo_add (arm64ProgLinkedGo_empty hExt) hCc hLower

theorem goAbiCallOk_of_wpProgCall_ctx [SepPersistent ctx]
    (hLinked : Arm64ProgLinkedGo onExit ctx P ext stackOf)
    {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc} {spec : V4CallSpec SepProp}
    (hLookup : ext.callConvs.lookup ccId = some cc)
    (hWp : ∀ args, (ctx ∗ spec.pre args) ⊢
      wpProgCall arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o) sym ccId args
        (spec.post args)) :
    GoAbiCallOk onExit (ext.symAddr sym) ctx (V4CallSpec.toAbiSpec cc (stackOf sym) spec) := by
  intro rb cap hsp h8 hcap; dsimp only [V4CallSpec.toAbiSpec]
  have hDup : ctx ⊢ ctx ∗ ctx := Entails.of_eq (pers_dup ctx)
  have hMach := Entails.trans (hWp (readCallConvArgs cc rb))
    (prog_link_go_sound (tp := tp) hLinked sym ccId (readCallConvArgs cc rb) (spec.post (readCallConvArgs cc rb)))
  exact Reaches.mono_pre
    (Entails.trans (sepConj_mono_left _ hDup)
      (Entails.trans (by sep_perm)
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hMach)))))
    (reaches_of_machCallWpGo hLookup hsp h8 hcap)

theorem goAbiCallOk_of_wpProgCall (hLinked : Arm64ProgLinkedGo onExit ctx P ext stackOf)
    {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc} {spec : V4CallSpec SepProp}
    (hLookup : ext.callConvs.lookup ccId = some cc)
    (hWp : ∀ args, spec.pre args ⊢
      wpProgCall arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o) sym ccId args
        (spec.post args)) :
    GoAbiCallOk onExit (ext.symAddr sym) ctx (V4CallSpec.toAbiSpec cc (stackOf sym) spec) := by
  intro rb cap hsp h8 hcap; dsimp only [V4CallSpec.toAbiSpec]
  have hMach := Entails.trans (hWp (readCallConvArgs cc rb))
    (prog_link_go_sound (tp := 0#64) hLinked sym ccId (readCallConvArgs cc rb) (spec.post (readCallConvArgs cc rb)))
  exact Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hMach)))
    (reaches_of_machCallWpGo hLookup hsp h8 hcap)

/-- Export top-level `AbiCallOk ... .goInternal` (adding `+ 8` red-zone headroom) from a linked
    Go `-8(sp)` red-zone `wpProgCall` proof. -/
theorem abiCallOk_of_goWpProgCall (hLinked : Arm64ProgLinkedGo onExit ctx P ext stackOf)
    {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc} {spec : V4CallSpec SepProp}
    (hLookup : ext.callConvs.lookup ccId = some cc)
    (hWp : ∀ args, spec.pre args ⊢
      wpProgCall arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o) sym ccId args
        (spec.post args)) :
    AbiCallOk onExit (ext.symAddr sym) ctx (V4CallSpec.toAbiSpec cc (stackOf sym + 8) spec) .goInternal :=
  abiCallOk_of_goAbiCallOk (goAbiCallOk_of_wpProgCall hLinked hLookup hWp)

end ProgLinkedGo

/-! ### 2.1 Depth-Indexed & Direct `AtSp` Self-Recursion for Go Red-Zone Functions -/

/-- Depth-indexed whole-program linking for recursive Go `-8(sp)` red-zone `MidProg` clusters. -/
structure Arm64ProgLinkedDepthGo (onExit : ProcessOutcome → Prop) (ctx : SepProp)
    (P : MidProg) (ext : Arm64EnvCtx) (stackOf : Nat → SymId → Nat) : Prop where
  extSound :
    ∀ (d : Nat) (sym : SymId) (ccId : CallConvId) (cc : CallConv Arm64Loc) (spec : V4CallSpec SepProp),
      P.fns sym = none → ext.calls sym ccId spec → ext.callConvs.lookup ccId = some cc →
      GoAbiCallOk onExit (ext.symAddr sym) ctx (V4CallSpec.toAbiSpec cc (stackOf d sym) spec)
  fnLower :
    ∀ (d : Nat) (sym : SymId) (mf : MidFn) (cc : CallConv Arm64Loc) (envCtx : Arm64EnvCtx),
      P.fns sym = some mf → ext.callConvs.lookup mf.cc = some cc →
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd → envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (spec : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c → envCtx.calls s cId spec →
        GoAbiCallOk onExit (ext.symAddr s) ctx (V4CallSpec.toAbiSpec c (stackOf d s) spec)) →
      Arm64GoAbiLowerSoundTermNoTpidrWith onExit (ext.symAddr sym) ctx envCtx cc
        (stackOf (d + 1) sym) mf.abPred mf.fn

section ProgLinkedDepthGo
variable {onExit : ProcessOutcome → Prop} {ctx : SepProp}
  {P : MidProg} {ext : Arm64EnvCtx} {tp : BitVec 64} {stackOf : Nat → SymId → Nat}

theorem prog_link_depth_go_sound (hLinked : Arm64ProgLinkedDepthGo onExit ctx P ext stackOf) :
    ∀ d : Nat, CallHandlerLe arm64V4Arch.logic
      (wpProgCallN arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o) d)
      (machCallWpGo onExit ctx ext (stackOf d)) := by
  intro d
  induction d with
  | zero =>
      intro sym ccId args k
      dsimp only [wpProgCallN]
      refine uninitBupd_elim arm64V4Arch.logic ?_ (machCallWpGoGen_bupd sym ccId args k)
        (machCallWpGoGen_elim_uninit sym ccId args k)
      cases hF : P.fns sym with
      | some _ => exact pure_elim False.elim
      | none =>
          exact sepExists_elim fun spec => pure_sepConj_elim_left fun hExt =>
            ext_step_to_machCallWpGoGen fun cc hL rb cap hSp hcap =>
              hLinked.extSound 0 sym ccId cc spec hF hExt hL rb cap hSp.1 hSp.2 hcap
  | succ d ih =>
      intro sym ccId args k
      refine Entails.trans (wpProgCallStep_mono arm64V4Arch .erased P ext { tlsBase := tp }
        (fun o _ => onExit o) ih (fun _ => Entails.refl _) sym ccId args) ?_
      unfold wpProgCallStep
      refine uninitBupd_elim arm64V4Arch.logic ?_ (machCallWpGoGen_bupd sym ccId args k)
        (machCallWpGoGen_elim_uninit sym ccId args k)
      cases hF : P.fns sym with
      | none =>
          exact sepExists_elim fun spec => pure_sepConj_elim_left fun hExt =>
            ext_step_to_machCallWpGoGen fun cc hL rb cap hSp hcap =>
              hLinked.extSound (d + 1) sym ccId cc spec hF hExt hL rb cap hSp.1 hSp.2 hcap
      | some mf =>
          refine pure_sepConj_elim_left fun hCcEq => ?_; subst hCcEq
          refine machCallWpGoGen_intro _ fun cc hLookup rb cap hSp hcap hArgs => ?_
          obtain ⟨ab, hab, hReach⟩ := hLinked.fnLower d sym mf cc
            (machEnvCtxGo onExit ctx ext (stackOf d))
            hF hLookup rfl rfl rfl (fun _ _ _ _ hL hC => machEnvCtxGo_goAbiCallOk hL hC)
            tp rb cap k k hSp.1 hSp.2 hcap
          refine Reaches.conseq
            (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (midFn_preStep_goGen hab hArgs))))
            (fun pc' => sepConj_mono_right _ (sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb')))
            hReach
          exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (sepOr_elim (Entails.refl _) (Entails.refl _))))

theorem arm64ProgLinkedDepthGo_single {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    (hExt : ∀ d s cId c sp, ext.calls s cId sp → ext.callConvs.lookup cId = some c →
      GoAbiCallOk onExit (ext.symAddr s) ctx (V4CallSpec.toAbiSpec c (stackOf d s) sp))
    (hCc : ext.callConvs.lookup ccId = some cc)
    (hLower : ∀ (d : Nat) (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd → envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c → envCtx.calls s cId sp →
        GoAbiCallOk onExit (ext.symAddr s) ctx (V4CallSpec.toAbiSpec c (stackOf d s) sp)) →
      Arm64GoAbiLowerSoundTermNoTpidrWith onExit (ext.symAddr sym) ctx envCtx cc
        (stackOf (d + 1) sym) abPred fn) :
    Arm64ProgLinkedDepthGo onExit ctx (MidProg.add MidProg.empty sym { fn, cc := ccId, abPred })
      ext stackOf where
  extSound d s cId c sp _ hCall hLk := hExt d s cId c sp hCall hLk
  fnLower d s mf c envCtx hLookup hC hSym hInd hConv hEnv := by
    by_cases hEq : s = sym
    · subst hEq; rw [MidProg.lookup_add_eq] at hLookup; cases hLookup
      rw [hCc] at hC; cases hC; exact hLower d envCtx hSym hInd hConv hEnv
    · rw [MidProg.lookup_add_ne _ _ hEq, MidProg.lookup_empty] at hLookup; cases hLookup

theorem goAbiCallOk_of_wpProgCallN_ctx [SepPersistent ctx]
    (hLinked : Arm64ProgLinkedDepthGo onExit ctx P ext stackOf)
    {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc} {spec : V4CallSpec SepProp}
    (maxD : Nat) (hLookup : ext.callConvs.lookup ccId = some cc)
    (hWp : ∀ args, (ctx ∗ spec.pre args) ⊢
      wpProgCallN arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o) maxD sym ccId
        args (spec.post args)) :
    GoAbiCallOk onExit (ext.symAddr sym) ctx (V4CallSpec.toAbiSpec cc (stackOf maxD sym) spec) := by
  intro rb cap hsp h8 hcap; dsimp only [V4CallSpec.toAbiSpec]
  have hDup : ctx ⊢ ctx ∗ ctx := Entails.of_eq (pers_dup ctx)
  have hMach := Entails.trans (hWp (readCallConvArgs cc rb))
    (prog_link_depth_go_sound (tp := tp) hLinked maxD sym ccId (readCallConvArgs cc rb)
      (spec.post (readCallConvArgs cc rb)))
  exact Reaches.mono_pre
    (Entails.trans (sepConj_mono_left _ hDup)
      (Entails.trans (by sep_perm)
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hMach)))))
    (reaches_of_machCallWpGo hLookup hsp h8 hcap)

theorem goAbiCallOk_of_wpProgCallN (hLinked : Arm64ProgLinkedDepthGo onExit ctx P ext stackOf)
    {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc} {spec : V4CallSpec SepProp}
    (maxD : Nat) (hLookup : ext.callConvs.lookup ccId = some cc)
    (hWp : ∀ args, spec.pre args ⊢
      wpProgCallN arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o) maxD sym ccId
        args (spec.post args)) :
    GoAbiCallOk onExit (ext.symAddr sym) ctx (V4CallSpec.toAbiSpec cc (stackOf maxD sym) spec) := by
  intro rb cap hsp h8 hcap; dsimp only [V4CallSpec.toAbiSpec]
  have hMach := Entails.trans (hWp (readCallConvArgs cc rb))
    (prog_link_depth_go_sound (tp := 0#64) hLinked maxD sym ccId (readCallConvArgs cc rb)
      (spec.post (readCallConvArgs cc rb)))
  exact Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hMach)))
    (reaches_of_machCallWpGo hLookup hsp h8 hcap)

theorem abiCallOk_of_goWpProgCallN (hLinked : Arm64ProgLinkedDepthGo onExit ctx P ext stackOf)
    {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc} {spec : V4CallSpec SepProp}
    (maxD : Nat) (hLookup : ext.callConvs.lookup ccId = some cc)
    (hWp : ∀ args, spec.pre args ⊢
      wpProgCallN arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o) maxD sym ccId
        args (spec.post args)) :
    AbiCallOk onExit (ext.symAddr sym) ctx
      (V4CallSpec.toAbiSpec cc (stackOf maxD sym + 8) spec) .goInternal :=
  abiCallOk_of_goAbiCallOk (goAbiCallOk_of_wpProgCallN hLinked maxD hLookup hWp)

end ProgLinkedDepthGo

/-- Callee stack-need map for direct strong-induction Go self-recursion (`goAbiCallOk_of_selfRec_atSp`):
    at depth `0` self-calls are unreachable (`0`), and at depth `d + 1` self-calls use `selfStack d`. -/
@[expose] def goSelfRecStackOf (selfSym : SymId) (selfStack : Nat → Nat)
    (extStackOf : SymId → Nat) (d : Nat) (s : SymId) : Nat :=
  if s == selfSym then (if d == 0 then 0 else selfStack (d - 1)) else extStackOf s

/-- Call environment for direct strong-induction Go self-recursion, registering all strictly smaller
    depths `d' < d` at call-site `callerSp` via `Arm64EnvCtx.withCallFam`. -/
@[expose] def goSelfRecEnv (ext : Arm64EnvCtx) (selfSym : SymId) (selfCcId : CallConvId)
    (spec : Nat → BitVec 64 → V4CallSpec SepProp) (callerSp : BitVec 64) (d : Nat) : Arm64EnvCtx :=
  ext.withCallFam selfSym selfCcId (fun (p : { d' : Nat // d' < d }) => spec p.1 callerSp)

/-- Direct strong-induction `AtSp` self-recursion combinator for Go `-8(sp)` red-zone functions
    whose specification depends on entry `sp0` (e.g. caller spill slots `GoAbiSpill sp0 8` and
    goroutine stack-split guards). Proves `∀ d, GoAbiCallOk ... (toAbiSpecWithSp cc (selfStack d) (spec d))`
    from a single `wpFnTerm` body proof where `prog_ext_call!` steps every recursive call `d' < d`
    at `callerSpOf ab` (no `MidProg`/`Arm64ProgLinkedDepthGo` ceremony required). -/
theorem goAbiCallOk_of_selfRec_atSp
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {selfSym : SymId} {selfCcId : CallConvId} {cc : CallConv Arm64Loc}
    {extFn : (AllocaId → BitVec 64) → Arm64EnvCtx}
    {extStackOf : SymId → Nat} {indStackOf : CallConvId → Nat}
    {callerSpOf : (AllocaId → BitVec 64) → BitVec 64}
    {abPred : BitVec 64 → (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    (selfStack : Nat → Nat) (spec : Nat → BitVec 64 → V4CallSpec SepProp)
    (hMono : ∀ d₁ d₂, d₁ ≤ d₂ → selfStack d₁ ≤ selfStack d₂)
    (hSelfAddr : ∀ sp0 ab, abPred sp0 ab → (extFn ab).symAddr selfSym = entry)
    (hSelfCc : ∀ sp0 ab, abPred sp0 ab → (extFn ab).callConvs.lookup selfCcId = some cc)
    (hSelfNotInExt : ∀ sp0 ab, abPred sp0 ab → ∀ cId sp, ¬ (extFn ab).calls selfSym cId sp)
    (hExt : ∀ sp0 ab, abPred sp0 ab →
      Arm64ExtSoundGoAtSp onExit ctx (extFn ab) extStackOf (callerSpOf ab) indStackOf)
    (hLower : ∀ (d : Nat) (envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx),
      (∀ sp0 ab, abPred sp0 ab → (envCtx ab).symAddr = (extFn ab).symAddr) →
      (∀ sp0 ab, abPred sp0 ab → (envCtx ab).callsInd = (extFn ab).callsInd) →
      (∀ sp0 ab, abPred sp0 ab → (envCtx ab).callConvs = (extFn ab).callConvs) →
      (∀ sp0 ab, abPred sp0 ab →
        Arm64ExtSoundGoAtSp onExit ctx (envCtx ab)
          (goSelfRecStackOf selfSym selfStack extStackOf d) (callerSpOf ab) indStackOf) →
      Arm64GoAbiLowerSoundTermNoTpidrWithAtSp onExit entry ctx envCtx cc (selfStack d) abPred fn)
    (hWp : ∀ (d : Nat) (sp0 : BitVec 64) (args : List Val) (ab : AllocaId → BitVec 64),
      abPred sp0 ab →
      ((spec d sp0).pre args ∗ midAllocaRes arm64V4Arch.logic fn.allocas ab) ⊢
        wpFnTerm
          (progArch arm64V4Arch .erased MidProg.empty
            (goSelfRecEnv (extFn ab) selfSym selfCcId spec (callerSpOf ab) d)
            { tlsBase := 0#64 } (fun o _ => onExit o))
          .erased (goSelfRecEnv (extFn ab) selfSym selfCcId spec (callerSpOf ab) d)
          { tlsBase := 0#64 } fn ab
          (fun rets => |==> (midAllocaRes arm64V4Arch.logic fn.allocas ab ∗ (spec d sp0).post args rets))
          (fun rets => |==> (midAllocaRes arm64V4Arch.logic fn.allocas ab ∗ (spec d sp0).post args rets))
          (fun o _ => onExit o) args) :
    ∀ d : Nat, GoAbiCallOk onExit entry ctx (V4CallSpec.toAbiSpecWithSp cc (selfStack d) (spec d)) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
      have hRecExt : ∀ sp0 ab, abPred sp0 ab →
          Arm64ExtSoundGoAtSp onExit ctx
            (goSelfRecEnv (extFn ab) selfSym selfCcId spec (callerSpOf ab) d)
            (goSelfRecStackOf selfSym selfStack extStackOf d) (callerSpOf ab) indStackOf := by
        intro sp0 ab hAb
        refine ⟨fun s cId c sp hCall hLk => ?_, (hExt sp0 ab hAb).2⟩
        dsimp only [goSelfRecEnv] at hCall hLk ⊢
        rcases hCall with ⟨rfl, rfl, p, rfl⟩ | hOld
        · rw [Arm64EnvCtx.withCallFam_callConvs, hSelfCc sp0 ab hAb] at hLk; cases hLk
          rw [Arm64EnvCtx.withCallFam_symAddr, hSelfAddr sp0 ab hAb]
          have hGe : selfStack p.1 ≤ goSelfRecStackOf s selfStack extStackOf d s := by
            unfold goSelfRecStackOf
            cases d with
            | zero => exact absurd p.2 (Nat.not_lt_zero _)
            | succ d' =>
                have hNeZ : (d' + 1 == 0) = false := by
                  simp only [beq_eq_false_iff_ne]; omega
                simp only [beq_self_eq_true, ↓reduceIte, hNeZ, Bool.false_eq_true, Nat.add_sub_cancel]
                exact hMono p.1 d' (Nat.le_of_lt_succ p.2)
          exact goAbiCallOk_mono_stackNeed hGe (goAbiCallOk_toAbiSpecAtSp_of_withSp (ih p.1 p.2))
        · have hNe : s ≠ selfSym := fun hEq => hSelfNotInExt sp0 ab hAb cId sp (hEq ▸ hOld)
          have hStkEq : goSelfRecStackOf selfSym selfStack extStackOf d s = extStackOf s := by
            simp [goSelfRecStackOf, beq_eq_false_iff_ne.mpr hNe]
          rw [hStkEq, Arm64EnvCtx.withCallFam_symAddr]
          exact (hExt sp0 ab hAb).1 s cId c sp hOld hLk
      refine goAbiCallOk_of_wpFnTerm_atSp hRecExt ?_ (hWp d)
      refine hLower d
        (fun ab => machEnvCtxGoAtSp onExit ctx
          (goSelfRecEnv (extFn ab) selfSym selfCcId spec (callerSpOf ab) d)
          (goSelfRecStackOf selfSym selfStack extStackOf d) (callerSpOf ab))
        (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) ?_
      intro sp0 ab hAb
      exact ⟨fun _ _ _ _ hC hL => machEnvCtxGoAtSp_goAbiCallOk hL hC, (hRecExt sp0 ab hAb).2⟩

/-- Lift `goAbiCallOk_of_selfRec_atSp` to top-level `AbiCallOk ... .goInternal` (`+ 8` bytes). -/
theorem abiCallOk_of_selfRec_atSp
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {cc : CallConv Arm64Loc} {selfStack : Nat → Nat} {spec : Nat → BitVec 64 → V4CallSpec SepProp}
    (hGo : ∀ d : Nat, GoAbiCallOk onExit entry ctx (V4CallSpec.toAbiSpecWithSp cc (selfStack d) (spec d))) :
    ∀ d : Nat,
      AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpecWithSp cc (selfStack d + 8) (spec d)) .goInternal :=
  fun d => abiCallOk_of_goAbiCallOk (hGo d)

/-- Stack-pointer-independent specialization of `goAbiCallOk_of_selfRec_atSp`. -/
theorem goAbiCallOk_of_selfRec
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {selfSym : SymId} {selfCcId : CallConvId} {cc : CallConv Arm64Loc}
    {ext : Arm64EnvCtx} {extStackOf : SymId → Nat} {indStackOf : CallConvId → Nat}
    {callerSpOf : (AllocaId → BitVec 64) → BitVec 64}
    {abPred : BitVec 64 → (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    (selfStack : Nat → Nat) (spec : Nat → V4CallSpec SepProp)
    (hMono : ∀ d₁ d₂, d₁ ≤ d₂ → selfStack d₁ ≤ selfStack d₂)
    (hSelfAddr : ext.symAddr selfSym = entry)
    (hSelfCc : ext.callConvs.lookup selfCcId = some cc)
    (hSelfNotInExt : ∀ cId sp, ¬ ext.calls selfSym cId sp)
    (hExt : Arm64ExtSoundGo onExit ctx ext extStackOf indStackOf)
    (hLower : ∀ (d : Nat) (envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx),
      (∀ sp0 ab, abPred sp0 ab → (envCtx ab).symAddr = ext.symAddr) →
      (∀ sp0 ab, abPred sp0 ab → (envCtx ab).callsInd = ext.callsInd) →
      (∀ sp0 ab, abPred sp0 ab → (envCtx ab).callConvs = ext.callConvs) →
      (∀ sp0 ab, abPred sp0 ab →
        Arm64ExtSoundGoAtSp onExit ctx (envCtx ab)
          (goSelfRecStackOf selfSym selfStack extStackOf d) (callerSpOf ab) indStackOf) →
      Arm64GoAbiLowerSoundTermNoTpidrWithAtSp onExit entry ctx envCtx cc (selfStack d) abPred fn)
    (hWp : ∀ (d : Nat) (sp0 : BitVec 64) (args : List Val) (ab : AllocaId → BitVec 64),
      abPred sp0 ab →
      ((spec d).pre args ∗ midAllocaRes arm64V4Arch.logic fn.allocas ab) ⊢
        wpFnTerm
          (progArch arm64V4Arch .erased MidProg.empty
            (goSelfRecEnv ext selfSym selfCcId (fun d' _ => spec d') (callerSpOf ab) d)
            { tlsBase := 0#64 } (fun o _ => onExit o))
          .erased (goSelfRecEnv ext selfSym selfCcId (fun d' _ => spec d') (callerSpOf ab) d)
          { tlsBase := 0#64 } fn ab
          (fun rets => |==> (midAllocaRes arm64V4Arch.logic fn.allocas ab ∗ (spec d).post args rets))
          (fun rets => |==> (midAllocaRes arm64V4Arch.logic fn.allocas ab ∗ (spec d).post args rets))
          (fun o _ => onExit o) args) :
    ∀ d : Nat, GoAbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc (selfStack d) (spec d)) := by
  have hAt := goAbiCallOk_of_selfRec_atSp (extFn := fun _ => ext) (extStackOf := extStackOf)
    (indStackOf := indStackOf) (callerSpOf := callerSpOf) (abPred := abPred) (fn := fn)
    selfStack (fun d _ => spec d) hMono
    (fun _ _ _ => hSelfAddr) (fun _ _ _ => hSelfCc) (fun _ _ _ => hSelfNotInExt)
    (fun _ _ _ => arm64ExtSoundGoAtSp_of_extSoundGo hExt) hLower hWp
  intro d rb cap hSpAl h8Le hCap
  exact hAt d rb cap hSpAl h8Le hCap

/-! ## 3. One-Shot Go Wrapper Combinator (`Arm64ExtCalleeGo` & `goAbiCallOk_of_midFn_ext`) -/

/-- Bundled external direct callee entry for one-shot Go `-8(sp)` red-zone wrapper linking. -/
structure Arm64ExtCalleeGo (onExit : ProcessOutcome → Prop) (ctx : SepProp)
    (ccTable : CallConvTable Arm64Loc) where
  sym : SymId
  ccId : CallConvId
  addr : BitVec 64
  stackNeed : Nat
  cc : CallConv Arm64Loc
  spec : V4CallSpec SepProp
  hCc : ccTable.lookup ccId = some cc
  sound : GoAbiCallOk onExit addr ctx (V4CallSpec.toAbiSpec cc stackNeed spec)

section MidFnExtGoCombinator
variable {onExit : ProcessOutcome → Prop} {ctx : SepProp} {ccTable : CallConvTable Arm64Loc}

/-- Construct an `Arm64ExtCalleeGo` directly from a `GoAbiCallOk` theorem. -/
@[expose] def Arm64ExtCalleeGo.ofGoAbiCallOk (sym : SymId) (ccId : CallConvId)
    (addr : BitVec 64) (stackNeed : Nat) {cc : CallConv Arm64Loc}
    (spec : V4CallSpec SepProp)
    (hOk : GoAbiCallOk onExit addr ctx (V4CallSpec.toAbiSpec cc stackNeed spec))
    (hCc : ccTable.lookup ccId = some cc := by decide) :
    Arm64ExtCalleeGo onExit ctx ccTable where
  sym := sym; ccId := ccId; addr := addr; stackNeed := stackNeed
  cc := cc; spec := spec; hCc := hCc; sound := hOk

/-- Construct an `Arm64ExtCalleeGo` from a 0-stack frameless `.goInternal` `AbiCallOk` theorem. -/
@[expose] def Arm64ExtCalleeGo.ofAbiCallOk_frameless (sym : SymId) (ccId : CallConvId)
    (addr : BitVec 64) {cc : CallConv Arm64Loc} (spec : V4CallSpec SepProp)
    (hOk : AbiCallOk onExit addr ctx (V4CallSpec.toAbiSpec cc 0 spec) .goInternal)
    (hCc : ccTable.lookup ccId = some cc := by decide) :
    Arm64ExtCalleeGo onExit ctx ccTable where
  sym := sym; ccId := ccId; addr := addr; stackNeed := 0
  cc := cc; spec := spec; hCc := hCc
  sound := goAbiCallOk_of_abiCallOk_zero rfl hOk

@[expose] def Arm64ExtCalleeGo.symAddrOf (entrySym : SymId) (entryAddr : BitVec 64)
    (callees : List (Arm64ExtCalleeGo onExit ctx ccTable))
    (extraSymAddr : SymId → BitVec 64 := fun _ => 0#64) : SymId → BitVec 64 :=
  callees.foldr (fun c f s => if s == c.sym then c.addr else f s)
    (fun s => if s == entrySym then entryAddr else extraSymAddr s)

@[expose] def Arm64ExtCalleeGo.stackOf (entrySym : SymId) (entryStack : Nat)
    (callees : List (Arm64ExtCalleeGo onExit ctx ccTable)) : SymId → Nat :=
  callees.foldr (fun c f s => if s == c.sym then c.stackNeed else f s)
    (fun s => if s == entrySym then entryStack else 0)

@[expose] def Arm64ExtCalleeGo.maxCalleeStack
    (callees : List (Arm64ExtCalleeGo onExit ctx ccTable)) : Nat :=
  callees.foldr (fun c acc => Nat.max c.stackNeed acc) 0

@[expose] def Arm64ExtCalleeGo.envCtxOf (entrySym : SymId) (entryAddr : BitVec 64)
    (callees : List (Arm64ExtCalleeGo onExit ctx ccTable))
    (extraSymAddr : SymId → BitVec 64 := fun _ => 0#64) : Arm64EnvCtx :=
  callees.foldr (fun c env => env.withCall c.sym c.ccId c.spec)
    (Arm64EnvCtx.empty (Arm64ExtCalleeGo.symAddrOf entrySym entryAddr callees extraSymAddr) ccTable)

@[expose] def Arm64ExtCalleeGo.progOf (entrySym : SymId) (entryCcId : CallConvId) (fn : V4Fn)
    (abPred : (AllocaId → BitVec 64) → Prop := fun _ => True) : MidProg :=
  MidProg.add MidProg.empty entrySym { fn := fn, cc := entryCcId, abPred := abPred }

private theorem goSymAddrOf_mem_of_nodup {entrySym : SymId} {entryAddr : BitVec 64}
    {extraSymAddr : SymId → BitVec 64}
    (callees : List (Arm64ExtCalleeGo onExit ctx ccTable))
    (hNodup : (callees.map (·.sym)).Nodup) :
    ∀ c ∈ callees, Arm64ExtCalleeGo.symAddrOf entrySym entryAddr callees extraSymAddr c.sym = c.addr := by
  induction callees with
  | nil => intro c hc; cases hc
  | cons hd tl ih =>
      simp only [List.map_cons, List.nodup_cons] at hNodup
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hMem
      · simp [Arm64ExtCalleeGo.symAddrOf]
      · have hNe : c.sym ≠ hd.sym := fun hEq => hNodup.1 (hEq ▸ List.mem_map_of_mem hMem)
        simp only [Arm64ExtCalleeGo.symAddrOf, List.foldr_cons, beq_eq_false_iff_ne.mpr hNe,
          Bool.false_eq_true, ↓reduceIte]
        exact ih hNodup.2 c hMem

private theorem goSymAddrOf_entry_of_not_mem {entrySym : SymId} {entryAddr : BitVec 64}
    {extraSymAddr : SymId → BitVec 64}
    (callees : List (Arm64ExtCalleeGo onExit ctx ccTable))
    (hNotMem : entrySym ∉ callees.map (·.sym)) :
    Arm64ExtCalleeGo.symAddrOf entrySym entryAddr callees extraSymAddr entrySym = entryAddr := by
  induction callees with
  | nil => simp [Arm64ExtCalleeGo.symAddrOf]
  | cons hd tl ih =>
      simp only [List.map_cons, List.mem_cons, not_or] at hNotMem
      simp only [Arm64ExtCalleeGo.symAddrOf, List.foldr_cons, beq_eq_false_iff_ne.mpr hNotMem.1,
        Bool.false_eq_true, ↓reduceIte]
      exact ih hNotMem.2

private theorem goStackOf_mem_of_nodup {entrySym : SymId} {entryStack : Nat}
    (callees : List (Arm64ExtCalleeGo onExit ctx ccTable))
    (hNodup : (callees.map (·.sym)).Nodup) :
    ∀ c ∈ callees, Arm64ExtCalleeGo.stackOf entrySym entryStack callees c.sym = c.stackNeed := by
  induction callees with
  | nil => intro c hc; cases hc
  | cons hd tl ih =>
      simp only [List.map_cons, List.nodup_cons] at hNodup
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hMem
      · simp [Arm64ExtCalleeGo.stackOf]
      · have hNe : c.sym ≠ hd.sym := fun hEq => hNodup.1 (hEq ▸ List.mem_map_of_mem hMem)
        simp only [Arm64ExtCalleeGo.stackOf, List.foldr_cons, beq_eq_false_iff_ne.mpr hNe,
          Bool.false_eq_true, ↓reduceIte]
        exact ih hNodup.2 c hMem

private theorem goStackOf_entry_of_not_mem {entrySym : SymId} {entryStack : Nat}
    (callees : List (Arm64ExtCalleeGo onExit ctx ccTable))
    (hNotMem : entrySym ∉ callees.map (·.sym)) :
    Arm64ExtCalleeGo.stackOf entrySym entryStack callees entrySym = entryStack := by
  induction callees with
  | nil => simp [Arm64ExtCalleeGo.stackOf]
  | cons hd tl ih =>
      simp only [List.map_cons, List.mem_cons, not_or] at hNotMem
      simp only [Arm64ExtCalleeGo.stackOf, List.foldr_cons, beq_eq_false_iff_ne.mpr hNotMem.1,
        Bool.false_eq_true, ↓reduceIte]
      exact ih hNotMem.2

private theorem goFoldr_withCall_fields (base : Arm64EnvCtx)
    (cs : List (Arm64ExtCalleeGo onExit ctx ccTable)) :
    (cs.foldr (fun c env => env.withCall c.sym c.ccId c.spec) base).symAddr = base.symAddr ∧
    (cs.foldr (fun c env => env.withCall c.sym c.ccId c.spec) base).callConvs = base.callConvs ∧
    (cs.foldr (fun c env => env.withCall c.sym c.ccId c.spec) base).callsInd = base.callsInd := by
  induction cs with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons _ _ ih => exact ih

@[simp] theorem Arm64ExtCalleeGo.envCtxOf_symAddr (entrySym : SymId) (entryAddr : BitVec 64)
    (callees : List (Arm64ExtCalleeGo onExit ctx ccTable))
    (extraSymAddr : SymId → BitVec 64) :
    (Arm64ExtCalleeGo.envCtxOf entrySym entryAddr callees extraSymAddr).symAddr =
      Arm64ExtCalleeGo.symAddrOf entrySym entryAddr callees extraSymAddr :=
  (goFoldr_withCall_fields _ callees).1

@[simp] theorem Arm64ExtCalleeGo.envCtxOf_callConvs (entrySym : SymId) (entryAddr : BitVec 64)
    (callees : List (Arm64ExtCalleeGo onExit ctx ccTable))
    (extraSymAddr : SymId → BitVec 64) :
    (Arm64ExtCalleeGo.envCtxOf entrySym entryAddr callees extraSymAddr).callConvs = ccTable :=
  (goFoldr_withCall_fields _ callees).2.1

@[simp] theorem Arm64ExtCalleeGo.envCtxOf_callsInd (entrySym : SymId) (entryAddr : BitVec 64)
    (callees : List (Arm64ExtCalleeGo onExit ctx ccTable))
    (extraSymAddr : SymId → BitVec 64) :
    (Arm64ExtCalleeGo.envCtxOf entrySym entryAddr callees extraSymAddr).callsInd =
      (fun _ _ _ => False) :=
  (goFoldr_withCall_fields _ callees).2.2

theorem Arm64ExtCalleeGo.extSound (entrySym : SymId) (entryAddr : BitVec 64) (entryStack : Nat)
    (callees : List (Arm64ExtCalleeGo onExit ctx ccTable))
    (extraSymAddr : SymId → BitVec 64 := fun _ => 0#64)
    (hNodup : (callees.map (·.sym)).Nodup := by decide) :
    Arm64ExtSoundGo onExit ctx
      (Arm64ExtCalleeGo.envCtxOf entrySym entryAddr callees extraSymAddr)
      (Arm64ExtCalleeGo.stackOf entrySym entryStack callees) := by
  have hSym := goSymAddrOf_mem_of_nodup (entrySym := entrySym) (entryAddr := entryAddr)
    (extraSymAddr := extraSymAddr) callees hNodup
  have hStk := goStackOf_mem_of_nodup (entrySym := entrySym) (entryStack := entryStack)
    callees hNodup
  let sa := Arm64ExtCalleeGo.symAddrOf entrySym entryAddr callees extraSymAddr
  let st := Arm64ExtCalleeGo.stackOf entrySym entryStack callees
  have hFold : ∀ (cs : List (Arm64ExtCalleeGo onExit ctx ccTable)),
      (∀ c ∈ cs, sa c.sym = c.addr ∧ st c.sym = c.stackNeed) →
      Arm64ExtSoundGo onExit ctx
        (cs.foldr (fun c env => env.withCall c.sym c.ccId c.spec) (Arm64EnvCtx.empty sa ccTable)) st := by
    intro cs hCompat
    induction cs with
    | nil => exact arm64ExtSoundGo_empty sa ccTable st
    | cons hd tl ih =>
        have hPrev := ih fun c hc => hCompat c (List.mem_cons_of_mem hd hc)
        have ⟨hA, hS⟩ := hCompat hd (List.mem_cons_self ..)
        have ⟨hPrevSa, hPrevCc, _⟩ := goFoldr_withCall_fields (Arm64EnvCtx.empty sa ccTable) tl
        refine arm64ExtSoundGo_withCall (cc := hd.cc) hPrev ?_ ?_
        · rw [hPrevCc]; exact hd.hCc
        · rw [hPrevSa]; dsimp only [Arm64EnvCtx.empty]; rw [hA, hS]; exact hd.sound
  exact hFold callees fun c hc => ⟨hSym c hc, hStk c hc⟩

theorem Arm64ExtCalleeGo.extSoundAtSp (entrySym : SymId) (entryAddr : BitVec 64) (entryStack : Nat)
    (callerSp : BitVec 64) (callees : List (Arm64ExtCalleeGo onExit ctx ccTable))
    (extraSymAddr : SymId → BitVec 64 := fun _ => 0#64)
    (hNodup : (callees.map (·.sym)).Nodup := by decide) :
    Arm64ExtSoundGoAtSp onExit ctx
      (Arm64ExtCalleeGo.envCtxOf entrySym entryAddr callees extraSymAddr)
      (Arm64ExtCalleeGo.stackOf entrySym entryStack callees) callerSp :=
  arm64ExtSoundGoAtSp_of_extSoundGo
    (Arm64ExtCalleeGo.extSound entrySym entryAddr entryStack callees extraSymAddr hNodup)

/-- 1-line bridge from `Arm64ProgLinkedGo`'s `hEnvCalls` to `arm64AtomBridge_goLowerSoundTermNoTpidrWith`'s
    `hCalls` obligation. -/
theorem Arm64ExtCalleeGo.lowerCallsBridge {pl : LinkPlacement}
    {envCtx : Arm64EnvCtx} {symAddr : SymId → BitVec 64} {stackOf : SymId → Nat}
    {calleesDesc : List Arm64AtomCalleeDesc}
    (hEnvCalls : ∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sp : V4CallSpec SepProp),
      ccTable.lookup cId = some c → envCtx.calls s cId sp →
      GoAbiCallOk onExit (symAddr s) ctx (V4CallSpec.toAbiSpec c (stackOf s) sp))
    (hTarget : ∀ desc ∈ calleesDesc,
      pl.isUndefWeakTarget desc.target = false ∧
      pl.resolveTarget desc.target desc.addend = symAddr desc.sym) :
    ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc) (spec : V4CallSpec SepProp),
      desc ∈ calleesDesc → ccTable.lookup desc.ccId = some calleeCc → desc.flavor = .goInternal →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      GoAbiCallOk onExit (pl.resolveTarget desc.target desc.addend) ctx
        (V4CallSpec.toAbiSpec calleeCc (stackOf desc.sym) spec) := by
  intro desc calleeCc spec hMem hLk _ hCall
  obtain ⟨hWeak, hAddr⟩ := hTarget desc hMem
  refine ⟨hWeak, ?_⟩; rw [hAddr]
  exact hEnvCalls desc.sym desc.ccId calleeCc spec hLk hCall

/-- `AtSp` counterpart of `Arm64ExtCalleeGo.lowerCallsBridge` for
    `arm64AtomBridge_goLowerSoundTermNoTpidrAtSp`. -/
theorem Arm64ExtCalleeGo.lowerCallsBridge_atSp {pl : LinkPlacement}
    {envCtx : Arm64EnvCtx} {symAddr : SymId → BitVec 64} {stackOf : SymId → Nat}
    {callerSp : BitVec 64} {calleesDesc : List Arm64AtomCalleeDesc}
    (hEnvCalls : ∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sp : V4CallSpec SepProp),
      ccTable.lookup cId = some c → envCtx.calls s cId sp →
      GoAbiCallOk onExit (symAddr s) ctx (V4CallSpec.toAbiSpecAtSp c (stackOf s) callerSp sp))
    (hTarget : ∀ desc ∈ calleesDesc,
      pl.isUndefWeakTarget desc.target = false ∧
      pl.resolveTarget desc.target desc.addend = symAddr desc.sym) :
    ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc) (spec : V4CallSpec SepProp),
      desc ∈ calleesDesc → ccTable.lookup desc.ccId = some calleeCc → desc.flavor = .goInternal →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      GoAbiCallOk onExit (pl.resolveTarget desc.target desc.addend) ctx
        (V4CallSpec.toAbiSpecAtSp calleeCc (stackOf desc.sym) callerSp spec) := by
  intro desc calleeCc spec hMem hLk _ hCall
  obtain ⟨hWeak, hAddr⟩ := hTarget desc hMem
  refine ⟨hWeak, ?_⟩; rw [hAddr]
  exact hEnvCalls desc.sym desc.ccId calleeCc spec hLk hCall

theorem arm64ProgLinkedGo_midFn_ext {entrySym : SymId} {entryCcId : CallConvId}
    {entryAddr : BitVec 64} {entryStack : Nat} {cc : CallConv Arm64Loc} {fn : V4Fn}
    {abPred : (AllocaId → BitVec 64) → Prop}
    {callees : List (Arm64ExtCalleeGo onExit ctx ccTable)}
    {extraSymAddr : SymId → BitVec 64}
    (hEntryCc : ccTable.lookup entryCcId = some cc)
    (hNodup : (callees.map (·.sym)).Nodup := by decide)
    (hSelfNotIn : entrySym ∉ callees.map (·.sym) := by decide)
    (hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = Arm64ExtCalleeGo.symAddrOf entrySym entryAddr callees extraSymAddr →
      envCtx.callsInd = (fun _ _ _ => False) →
      envCtx.callConvs = ccTable →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sp : V4CallSpec SepProp),
        ccTable.lookup cId = some c → envCtx.calls s cId sp →
        GoAbiCallOk onExit
          (Arm64ExtCalleeGo.symAddrOf entrySym entryAddr callees extraSymAddr s) ctx
          (V4CallSpec.toAbiSpec c (Arm64ExtCalleeGo.stackOf entrySym entryStack callees s) sp)) →
      Arm64GoAbiLowerSoundTermNoTpidrWith onExit entryAddr ctx envCtx cc entryStack abPred fn) :
    Arm64ProgLinkedGo onExit ctx
      (Arm64ExtCalleeGo.progOf entrySym entryCcId fn abPred)
      (Arm64ExtCalleeGo.envCtxOf entrySym entryAddr callees extraSymAddr)
      (Arm64ExtCalleeGo.stackOf entrySym entryStack callees) where
  extSound s cId c sp _ hCall hLk :=
    (Arm64ExtCalleeGo.extSound entrySym entryAddr entryStack callees extraSymAddr hNodup).1 s cId c sp hCall hLk
  fnLower s mf c envCtx hLookup hC hSym hInd hConv hEnv := by
    have hExtSa := Arm64ExtCalleeGo.envCtxOf_symAddr entrySym entryAddr callees extraSymAddr
    have hExtCc := Arm64ExtCalleeGo.envCtxOf_callConvs entrySym entryAddr callees extraSymAddr
    have hExtInd := Arm64ExtCalleeGo.envCtxOf_callsInd entrySym entryAddr callees extraSymAddr
    by_cases hEq : s = entrySym
    · subst hEq
      unfold Arm64ExtCalleeGo.progOf at hLookup
      rw [MidProg.lookup_add_eq] at hLookup; cases hLookup
      rw [hExtCc, hEntryCc] at hC; cases hC
      rw [hExtSa, goSymAddrOf_entry_of_not_mem callees hSelfNotIn,
          goStackOf_entry_of_not_mem callees hSelfNotIn]
      exact hLower envCtx (hSym.trans hExtSa) (hInd.trans hExtInd) (hConv.trans hExtCc)
        (fun s' cId' c' sp' hLk' hCall' => by
          have := hEnv s' cId' c' sp' (by rw [hExtCc]; exact hLk') hCall'
          rwa [hExtSa] at this)
    · unfold Arm64ExtCalleeGo.progOf at hLookup
      rw [MidProg.lookup_add_ne _ _ hEq, MidProg.lookup_empty] at hLookup; cases hLookup

/-- **One-shot Go `-8(sp)` red-zone wrapper combinator** for a single function with 0..N external
    direct callees (`Arm64ExtCalleeGo`). -/
theorem goAbiCallOk_of_midFn_ext
    (sym : SymId) (ccId : CallConvId) {cc : CallConv Arm64Loc}
    {entryAddr : BitVec 64} {abPred : (AllocaId → BitVec 64) → Prop}
    (fn : V4Fn) (callees : List (Arm64ExtCalleeGo onExit ctx ccTable))
    (entryStack : Nat) (spec : V4CallSpec SepProp)
    (extraSymAddr : SymId → BitVec 64 := fun _ => 0#64)
    (hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = Arm64ExtCalleeGo.symAddrOf sym entryAddr callees extraSymAddr →
      envCtx.callsInd = (fun _ _ _ => False) →
      envCtx.callConvs = ccTable →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sp : V4CallSpec SepProp),
        ccTable.lookup cId = some c → envCtx.calls s cId sp →
        GoAbiCallOk onExit
          (Arm64ExtCalleeGo.symAddrOf sym entryAddr callees extraSymAddr s) ctx
          (V4CallSpec.toAbiSpec c (Arm64ExtCalleeGo.stackOf sym entryStack callees s) sp)) →
      Arm64GoAbiLowerSoundTermNoTpidrWith onExit entryAddr ctx envCtx cc entryStack abPred fn)
    (hWp : ∀ args, spec.pre args ⊢
      wpProgCall arm64V4Arch .erased
        (Arm64ExtCalleeGo.progOf sym ccId fn abPred)
        (Arm64ExtCalleeGo.envCtxOf sym entryAddr callees extraSymAddr)
        { tlsBase := 0#64 } (fun o _ => onExit o) sym ccId args (spec.post args))
    (hEntryCc : ccTable.lookup ccId = some cc := by decide)
    (hNodup : (callees.map (·.sym)).Nodup := by
      dsimp only [List.map, Arm64ExtCalleeGo.ofGoAbiCallOk, Arm64ExtCalleeGo.ofAbiCallOk_frameless]
      decide)
    (hSelfNotIn : sym ∉ callees.map (·.sym) := by
      dsimp only [List.map, Arm64ExtCalleeGo.ofGoAbiCallOk, Arm64ExtCalleeGo.ofAbiCallOk_frameless]
      decide) :
    GoAbiCallOk onExit entryAddr ctx (V4CallSpec.toAbiSpec cc entryStack spec) := by
  have hLinked := arm64ProgLinkedGo_midFn_ext (extraSymAddr := extraSymAddr)
    hEntryCc hNodup hSelfNotIn hLower
  have hRes := goAbiCallOk_of_wpProgCall hLinked
    (by rw [Arm64ExtCalleeGo.envCtxOf_callConvs]; exact hEntryCc) hWp
  rwa [Arm64ExtCalleeGo.envCtxOf_symAddr, goSymAddrOf_entry_of_not_mem callees hSelfNotIn,
       goStackOf_entry_of_not_mem callees hSelfNotIn] at hRes

/-- **One-shot entry-`sp`-pinned Go `-8(sp)` red-zone wrapper combinator** (`AtSp`) for a single
    function with 0..N external direct callees (`Arm64ExtCalleeGo`) whose spec depends on entry
    `sp0` (e.g. `GoAbiSpill sp0 8` or stack-split guard invariants). -/
theorem goAbiCallOk_of_midFn_ext_atSp
    (sym : SymId) {cc : CallConv Arm64Loc} {entryAddr : BitVec 64}
    {abPred : BitVec 64 → (AllocaId → BitVec 64) → Prop}
    (callerSpOf : (AllocaId → BitVec 64) → BitVec 64)
    (fn : V4Fn) (callees : List (Arm64ExtCalleeGo onExit ctx ccTable))
    (entryStack : Nat) (spec : BitVec 64 → V4CallSpec SepProp)
    (extraSymAddr : SymId → BitVec 64 := fun _ => 0#64)
    (hLower : Arm64GoAbiLowerSoundTermNoTpidrWithAtSp onExit entryAddr ctx
      (fun ab => machEnvCtxGoAtSp onExit ctx
        (Arm64ExtCalleeGo.envCtxOf sym entryAddr callees extraSymAddr)
        (Arm64ExtCalleeGo.stackOf sym entryStack callees) (callerSpOf ab))
      cc entryStack abPred fn)
    (hWp : ∀ (sp0 : BitVec 64) (args : List Val) (ab : AllocaId → BitVec 64),
      abPred sp0 ab →
      ((spec sp0).pre args ∗ midAllocaRes arm64V4Arch.logic fn.allocas ab) ⊢
        wpFnTerm
          (progArch arm64V4Arch .erased MidProg.empty
            (Arm64ExtCalleeGo.envCtxOf sym entryAddr callees extraSymAddr)
            { tlsBase := 0#64 } (fun o _ => onExit o))
          .erased (Arm64ExtCalleeGo.envCtxOf sym entryAddr callees extraSymAddr)
          { tlsBase := 0#64 } fn ab
          (fun rets => |==> (midAllocaRes arm64V4Arch.logic fn.allocas ab ∗ (spec sp0).post args rets))
          (fun rets => |==> (midAllocaRes arm64V4Arch.logic fn.allocas ab ∗ (spec sp0).post args rets))
          (fun o _ => onExit o) args)
    (hNodup : (callees.map (·.sym)).Nodup := by
      dsimp only [List.map, Arm64ExtCalleeGo.ofGoAbiCallOk, Arm64ExtCalleeGo.ofAbiCallOk_frameless]
      decide) :
    GoAbiCallOk onExit entryAddr ctx (V4CallSpec.toAbiSpecWithSp cc entryStack spec) :=
  goAbiCallOk_of_wpFnTerm_atSp
    (fun _ ab _ => Arm64ExtCalleeGo.extSoundAtSp sym entryAddr entryStack (callerSpOf ab)
      callees extraSymAddr hNodup)
    hLower hWp

end MidFnExtGoCombinator

/-! ## 4. Go Ergonomic V5 Step Helpers (`GoFrameChunksAbLayoutAt` & Stack Arithmetic) -/

/-- Rewrite `goFrameChunksCallerSp frameSize chunks ab` to `sp0 - frameSize`. -/
theorem goFrameChunksCallerSp_eq {sp0 : BitVec 64} {frameSize : Nat}
    {chunks : List FrameChunk} {ab : AllocaId → BitVec 64}
    (h : GoFrameChunksAbLayoutAt sp0 frameSize chunks ab) :
    goFrameChunksCallerSp frameSize chunks ab = sp0 - BitVec.ofNat 64 frameSize :=
  h.callerSp_eq

/-- When local alloca slot `0` starts at `-(frameSize : Int)`, `ab 0 = sp0 - frameSize`. -/
theorem go_ab0_eq_sp0_sub {sp0 : BitVec 64} {frameSize : Nat}
    {chunks : List FrameChunk} {ab : AllocaId → BitVec 64}
    (h : GoFrameChunksAbLayoutAt sp0 frameSize chunks ab)
    (hOff : frameChunkAllocaOffAt (-(frameSize : Int) - 8) chunks 0 = -(frameSize : Int) := by rfl) :
    ab 0 = sp0 - BitVec.ofNat 64 frameSize := by
  rw [h.ab_eq_sp0_add_off 0, hOff, L1.intToBv64, BitVec.ofInt_neg, BitVec.ofInt_natCast,
    ← BitVec.sub_eq_add_neg]

/-- When local alloca slot `0` starts at `-(frameSize : Int) + 8` (immediately above saved `x30`
    at `[sp_after + 0]`), `ab 0 = sp0 - frameSize + 8`. -/
theorem go_ab0_eq_sp0_sub_add_8 {sp0 : BitVec 64} {frameSize : Nat}
    {chunks : List FrameChunk} {ab : AllocaId → BitVec 64}
    (h : GoFrameChunksAbLayoutAt sp0 frameSize chunks ab)
    (hOff : frameChunkAllocaOffAt (-(frameSize : Int) - 8) chunks 0 = -(frameSize : Int) + 8 := by rfl) :
    ab 0 = sp0 - BitVec.ofNat 64 frameSize + 8#64 := by
  rw [h.ab_eq_sp0_add_off 0, hOff, L1.intToBv64, BitVec.ofInt_add, BitVec.ofInt_neg,
    BitVec.ofInt_natCast]
  bv_omega

/-- Identify `ab 0` with `goFrameChunksCallerSp` when slot `0` starts at `-frameSize`. -/
theorem go_ab0_eq_callerSp {sp0 : BitVec 64} {frameSize : Nat}
    {chunks : List FrameChunk} {ab : AllocaId → BitVec 64}
    (h : GoFrameChunksAbLayoutAt sp0 frameSize chunks ab)
    (hOff : frameChunkAllocaOffAt (-(frameSize : Int) - 8) chunks 0 = -(frameSize : Int) := by rfl) :
    ab 0 = goFrameChunksCallerSp frameSize chunks ab := by
  rw [h.callerSp_eq, go_ab0_eq_sp0_sub h hOff]

/-- Identify `ab 0` with `goFrameChunksCallerSp + 8` (the outgoing callee's `GoAbiSpill` base
    `[sp_callee + 8]`) when slot `0` starts at `-frameSize + 8`. -/
theorem go_ab0_eq_callerSp_add_8 {sp0 : BitVec 64} {frameSize : Nat}
    {chunks : List FrameChunk} {ab : AllocaId → BitVec 64}
    (h : GoFrameChunksAbLayoutAt sp0 frameSize chunks ab)
    (hOff : frameChunkAllocaOffAt (-(frameSize : Int) - 8) chunks 0 = -(frameSize : Int) + 8 := by rfl) :
    ab 0 = goFrameChunksCallerSp frameSize chunks ab + 8#64 := by
  rw [h.callerSp_eq, go_ab0_eq_sp0_sub_add_8 h hOff]

/-- Rewrite `ab 0 + (frameSize + k)` to `sp0 + k` (for caller spill slots `[sp_entry + 8]`,
    `[sp_entry + 16]`, ...) when slot `0` starts at `-frameSize`. -/
theorem go_ab0_add_eq_sp0_add {sp0 : BitVec 64} {frameSize : Nat}
    {chunks : List FrameChunk} {ab : AllocaId → BitVec 64} (k : Nat)
    (h : GoFrameChunksAbLayoutAt sp0 frameSize chunks ab)
    (hOff : frameChunkAllocaOffAt (-(frameSize : Int) - 8) chunks 0 = -(frameSize : Int) := by rfl) :
    ab 0 + BitVec.ofNat 64 (frameSize + k) = sp0 + BitVec.ofNat 64 k :=
  h.ab0_add_eq_sp0_add k hOff

/-- Rewrite `ab 0 + (frameSize + k)` to `sp0 + (k + 8)` (e.g. `k = 0` maps `ab 0 + frameSize`
    to `sp0 + 8` for `[sp_entry + 8]`) when slot `0` starts at `-frameSize + 8`. -/
theorem go_ab0_add_eq_sp0_add_of_plus8 {sp0 : BitVec 64} {frameSize : Nat}
    {chunks : List FrameChunk} {ab : AllocaId → BitVec 64} (k : Nat)
    (h : GoFrameChunksAbLayoutAt sp0 frameSize chunks ab)
    (hOff : frameChunkAllocaOffAt (-(frameSize : Int) - 8) chunks 0 = -(frameSize : Int) + 8 := by rfl) :
    ab 0 + BitVec.ofNat 64 (frameSize + k) = sp0 + BitVec.ofNat 64 (k + 8) := by
  rw [go_ab0_eq_sp0_sub_add_8 h hOff]
  have h1 : BitVec.ofNat 64 (frameSize + k) = BitVec.ofNat 64 frameSize + BitVec.ofNat 64 k := by
    bv_omega
  have h2 : BitVec.ofNat 64 (k + 8) = BitVec.ofNat 64 k + 8#64 := by bv_omega
  rw [h1, h2]; bv_omega

/-- Natural-number value of `goFrameChunksCallerSp` without wrap-around, for propagating
    `GoStackGuard` bounds (`guard.toNat < callerSp.toNat`) into recursive or nested Go calls. -/
theorem go_callerSp_toNat_sub {sp0 : BitVec 64} {frameSize : Nat}
    {chunks : List FrameChunk} {ab : AllocaId → BitVec 64}
    (h : GoFrameChunksAbLayoutAt sp0 frameSize chunks ab)
    (hLe : frameSize ≤ sp0.toNat) :
    (goFrameChunksCallerSp frameSize chunks ab).toNat = sp0.toNat - frameSize := by
  rw [h.callerSp_eq]
  have hSmall : frameSize < 2 ^ 64 := Nat.lt_of_le_of_lt hLe sp0.isLt
  have hBvLe : BitVec.ofNat 64 frameSize ≤ sp0 := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hSmall]
    exact hLe
  rw [BitVec.toNat_sub_of_le hBvLe, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hSmall]

end ProofLib.Arm64.V5
