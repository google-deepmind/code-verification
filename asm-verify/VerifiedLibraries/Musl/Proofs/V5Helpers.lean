/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import VerifiedLibraries.Musl.Proofs.Interfaces
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.Effects.Hoare

/-!
# ProofLib V5 Helpers for `VerifiedLibraries.Musl` (`VerifiedLibraries.Musl.Proofs.V5Helpers`)

- **Layer / Role**: Untrusted internal proof infrastructure (`Role::Proof`, `0 TCB`).
- **Purpose**: Supplements `ProofLib.Arm64.V5` (`MidProg` / `wpProgCall` / `Arm64Bridge`) with
  `VerifiedLibraries.Musl`-specific erased-mode helpers:
  1. `ptsTo_noWrap`, `effStep_erased_any`, `reaches_intro_effErased`, `reaches_elim_effErased`,
  2. `fnSpecAt_of_abiCallOk_v5` and `effErased`-exposing `MidProg` entry bridges
     (`abiCallOk_of_wpProgCall_tpidr_eff`, `abiCallOk_of_wpProgCall_noTpidr_eff`),
  3. Direct `midArch arm64V4Arch Φ` erased-mode steppers for `SYS_read` (fd 0) and `SYS_write`
     (fd 1), plus `wpMidOps_assert` and `ptsTo_encodeLE_w*`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.V5Helpers

open Arm64 Arm64.Process
open AtomSep AtomSep.ObjLink AtomSep.ABI.V2 AtomSep.Effects
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Musl

private theorem reaches_of_machCallWp_aux {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} {ext : Arm64EnvCtx} {stackOf : SymId → Nat} {flavor : AbiFlavor}
    {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc}
    {sig : CallSig} {k : List Val → SepProp} {rb : MachineRegs} {cap : Nat}
    (hLookup : ext.callConvs.lookup ccId = some cc)
    (hSig : callConvToCallSig? cc (stackOf sym) flavor = some sig)
    (hsp : rb.sp.toNat % 16 = 0) (hcap : stackOf sym ≤ cap) :
    Reaches onExit (ext.symAddr sym)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        machCallWp onExit ctx ext stackOf flavor sym ccId (readCallConvArgs cc rb) k)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp cap ∗ k (readCallConvRets cc rb')) := by
  unfold machCallWp
  have hPull : ∀ (Φ : SepProp → Prop),
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ∃ₛ P_pre : SepProp, ⌜Φ P_pre⌝ ∗ P_pre) ⊢
      (∃ₛ P_pre : SepProp, ⌜Φ P_pre⌝ ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ P_pre)) := fun Φ => by
    rw [← sepConj_assoc, ← sepConj_assoc, sepConj_comm _ (sepExists _), sepExists_sepConj_left]
    refine sepExists_elim fun P_pre => Entails.trans ?_ (sepExists_intro _ P_pre); sep_perm
  exact Reaches.mono_pre (hPull _)
    (Reaches.exists_left fun _ => Reaches.pure_left fun hR => hR cc sig hLookup hSig rb cap hsp hcap rfl)

private theorem sepConj_sepExists_pull_aux {α : Type _} (P : SepProp) (Q : α → SepProp) :
    (P ∗ ∃ₛ x, Q x) ⊢ ∃ₛ x, P ∗ Q x := by
  rw [sepConj_comm, sepExists_sepConj_left]
  exact sepExists_mono fun _ => by sep_perm

public section

/-! ## 1. Pure & Effect Utilities -/

/-- Extract `addr.toNat + bs.length ≤ 2 ^ 64` from any `ptsTo` assertion. -/
theorem ptsTo_noWrap {addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} :
    ptsTo addr dq bs ⊢ ⌜addr.toNat + bs.length ≤ 2 ^ 64⌝ ∗ ptsTo addr dq bs := by
  by_cases hne : bs = []
  · subst hne
    exact pure_sepConj_intro_left (by have := addr.isLt; simp; omega) (Entails.refl _)
  · refine Entails.trans (AtomSep.assert_pure_left (ptsTo_va_bound hne)) ?_
    refine pure_sepConj_elim_left fun hVa => pure_sepConj_intro_left ?_ (Entails.refl _)
    have hLim : USER_VA_LIMIT ≤ 2 ^ 64 := by decide
    omega

/-- Any effect list satisfies erased `EffStep`. -/
theorem effStep_erased_any :
    EffStep (fun _ => True) (fun _ => True) id
      (effectsIgnored ∗ ctTraceIgnored ∗ syscallTraceIgnored ∗ emp ∗ memCreditsUnbounded)
      (effectsIgnored ∗ ctTraceIgnored ∗ syscallTraceIgnored ∗ emp ∗ memCreditsUnbounded) :=
  EffStep.ofChannels .ignored .ignored .ignored .any .unbounded

/-- Introduce persistent `effErased` into any `Reaches` goal at zero precondition cost. -/
theorem reaches_intro_effErased {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (effErased ∗ P) post) :
    Reaches onExit pc P post := by
  rw [Reaches.iff_execAt] at h ⊢
  refine Entails.trans (Q := effErased -∗ ExecAt onExit pc) ?_ effErased_elim_execAt
  exact sepImp_intro (Entails.trans (by sep_perm) h)

/-- Eliminate `effErased` from the precondition of `Reaches` (alias of `reaches_intro_effErased`). -/
theorem reaches_elim_effErased {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (effErased ∗ P) post) :
    Reaches onExit pc P post :=
  reaches_intro_effErased h

/-- Lift an `AbiCallOk` contract into `FnSpecAt` for any compatible `V4CallSpec`. -/
theorem fnSpecAt_of_abiCallOk_v5 {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx]
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {sig : CallSig}
    {abiSpec : AbiSpec} {v4Spec : V4CallSpec SepProp}
    (hSig : callConvToCallSig? cc stackNeed .sysv = some sig)
    (hFlav : sig.flavor = .sysv)
    (hStack : abiSpec.stackNeed ≤ stackNeed)
    (hPre : ∀ rb : MachineRegs, v4Spec.pre (readCallConvArgs cc rb) ⊢ abiSpec.pre rb)
    (hPost : ∀ rb rb' : MachineRegs,
      abiSpec.post rb rb' ⊢ v4Spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb'))
    (hOk : AbiCallOk onExit entry ctx abiSpec) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig v4Spec) := by
  apply fnSpecAt_of_abiCallOk
  rw [V4CallSpec.toCallSpec_toAbiSpec_eq hSig]
  change AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed v4Spec) sig.flavor
  rw [hFlav]
  exact AbiCallOk.conseq hStack hPre hPost hOk

theorem ptsTo_encodeLE_w8 (a : BitVec 64) (dq : Dfrac) (v : BitVec 8) :
    ptsTo a dq (Val.encodeLE .w8 (.int .w8 v)) = ptsToU8 a dq v := rfl
theorem ptsTo_encodeLE_w16 (a : BitVec 64) (dq : Dfrac) (v : BitVec 16) :
    ptsTo a dq (Val.encodeLE .w16 (.int .w16 v)) = ptsToU16 a dq v := rfl
theorem ptsTo_encodeLE_w32 (a : BitVec 64) (dq : Dfrac) (v : BitVec 32) :
    ptsTo a dq (Val.encodeLE .w32 (.int .w32 v)) = ptsToU32 a dq v := rfl
theorem ptsTo_encodeLE_w64 (a : BitVec 64) (dq : Dfrac) (v : BitVec 64) :
    ptsTo a dq (Val.encodeLE .w64 (.int .w64 v)) = ptsToU64 a dq v := rfl

/-! ## 2. `effErased`-Exposing `MidProg` Entry Bridges -/

/-- Export `AbiCallOk` from `wpProgCall` + `Arm64ProgLinkedTpidr` exposing persistent `effErased`
    for non-exiting `SVC #0` syscalls (`SYS_read`, `SYS_write`) when `spec` is `SepNoTpidr`. -/
theorem abiCallOk_of_wpProgCall_tpidr_eff
    {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx] [SepNoTpidrOwn ctx]
    {P : MidProg} {ext : Arm64EnvCtx} {stackOf : SymId → Nat} {flavor : AbiFlavor}
    {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc} {sig : CallSig}
    {spec : V4CallSpec SepProp}
    [∀ args, SepNoTpidr (spec.pre args)] [∀ args rets, SepNoTpidr (spec.post args rets)]
    (hLinked : Arm64ProgLinkedTpidr onExit ctx P ext stackOf flavor)
    (hLookup : ext.callConvs.lookup ccId = some cc)
    (hSig : callConvToCallSig? cc (stackOf sym) flavor = some sig)
    (hWp : ∀ (tp : BitVec 64) (args : List Val), (effErased ∗ ctx ∗ spec.pre args) ⊢
      wpProgCall arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o) sym ccId args (spec.post args)) :
    AbiCallOk onExit (ext.symAddr sym) ctx (V4CallSpec.toAbiSpec cc (stackOf sym) spec) flavor := by
  rw [AbiCallOk.def_iff]; intro rb cap hsp hcap; dsimp only [V4CallSpec.toAbiSpec]
  refine reaches_intro_effErased ?_
  refine reaches_elim_tpidr_discarded fun tp => ?_
  have hDup : ctx ⊢ ctx ∗ ctx := Entails.of_eq (pers_dup ctx)
  have hTpDup : tpidrOwn .discarded tp ⊢ tpidrOwn .discarded tp ∗ tpidrOwn .discarded tp :=
    Entails.of_eq (pers_dup (tpidrOwn .discarded tp))
  have hMach := Entails.trans (hWp tp (readCallConvArgs cc rb))
    (prog_link_sound_tpidr hLinked sym ccId (readCallConvArgs cc rb) (spec.post (readCallConvArgs cc rb)))
  have hFramed := Reaches.frame (tpidrOwn .discarded tp)
    (reaches_of_machCallWp_aux (onExit := onExit) (ctx := ctx ∗ tpidrOwn .discarded tp)
      (k := spec.post (readCallConvArgs cc rb)) hLookup hSig hsp hcap)
  refine Reaches.mono_pre ?_ hFramed
  refine Entails.trans (sepConj_mono (sepConj_mono_right _ (sepConj_mono_left _ hDup)) hTpDup) ?_
  refine Entails.trans (by sep_perm :
      (effErased ∗ (ctx ∗ ctx) ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre (readCallConvArgs cc rb)) ∗
        (tpidrOwn .discarded tp ∗ tpidrOwn .discarded tp) ⊢
      ((ctx ∗ tpidrOwn .discarded tp) ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (effErased ∗ ctx ∗ spec.pre (readCallConvArgs cc rb))) ∗ tpidrOwn .discarded tp) ?_
  exact sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hMach)))

/-- Export `AbiCallOk` from `wpProgCall` + `Arm64ProgLinkedTpidr` exposing persistent `effErased`
    when `spec.pre` carries its own `tpidrOwn .discarded tp` (e.g. via `ErrnoOwn`). -/
theorem abiCallOk_of_wpProgCall_withTpidr_eff
    {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {P : MidProg} {ext : Arm64EnvCtx} {stackOf : SymId → Nat} {flavor : AbiFlavor}
    {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc} {sig : CallSig}
    {spec : V4CallSpec SepProp}
    (hLinked : Arm64ProgLinkedTpidr onExit ctx P ext stackOf flavor)
    (hLookup : ext.callConvs.lookup ccId = some cc)
    (hSig : callConvToCallSig? cc (stackOf sym) flavor = some sig)
    (hPreTp : ∀ args, spec.pre args ⊢ ∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗ spec.pre args)
    (hWp : ∀ (tp : BitVec 64) (args : List Val), (effErased ∗ ctx ∗ spec.pre args) ⊢
      wpProgCall arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o) sym ccId args (spec.post args)) :
    AbiCallOk onExit (ext.symAddr sym) ctx (V4CallSpec.toAbiSpec cc (stackOf sym) spec) flavor := by
  rw [AbiCallOk.def_iff]; intro rb cap hsp hcap; dsimp only [V4CallSpec.toAbiSpec]
  refine reaches_intro_effErased ?_
  have hPull : (effErased ∗ ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre (readCallConvArgs cc rb)) ⊢
        ∃ₛ tp : BitVec 64, (ctx ∗ tpidrOwn .discarded tp) ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          (effErased ∗ ctx ∗ spec.pre (readCallConvArgs cc rb)) := by
    refine Entails.trans
      (sepConj_mono_right _ (sepConj_mono (Entails.of_eq (pers_dup ctx))
        (sepConj_mono_right _ (sepConj_mono_right _ (hPreTp _))))) ?_
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_sepExists_pull_aux _ _)))) ?_
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_sepExists_pull_aux _ _))) ?_
    refine Entails.trans (sepConj_mono_right _ (sepConj_sepExists_pull_aux _ _)) ?_
    exact Entails.trans (sepConj_sepExists_pull_aux _ _) (sepExists_mono fun _ => by sep_perm)
  refine Reaches.mono_pre hPull (Reaches.exists_left fun tp => ?_)
  exact Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (Entails.trans (hWp tp _) (prog_link_sound_tpidr hLinked sym ccId _ _)))))
    (reaches_of_machCallWp_aux hLookup hSig hsp hcap)

/-! ## 3. `midArch arm64V4Arch Φ` Op Steppers (`assert`, `SYS_read`, `SYS_write`) -/

section MidArchSteppers

variable {Φ : CallHandler SepProp} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
  {ab : AllocaId → BitVec 64}
  {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
  {rest : List Op} {env : List Val} {k : List Val → SepProp} {P : SepProp}

/-- Step an `.assert` op in `midArch arm64V4Arch Φ`. -/
theorem wpMidOps_assert {condVar : VarId}
    (hCond : (envGet env condVar).asBool = true)
    (hCont : P ⊢ wpOps (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit rest env k) :
    P ⊢ wpOps (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit (.assert condVar :: rest) env k := by
  have heq := wpOp_assert_true_eq (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit condVar env
    (fun env' => wpOps (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit rest env' k) hCond
  change P ⊢ wpOp (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit (.assert condVar) env
    (fun env' => wpOps (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit rest env' k)
  exact heq.symm ▸ hCont

private theorem wpMidOps_syscall_erased {nrVar : VarId} {argVars : List VarId} {sc : SyscallId}
    (hWl : arm64SyscallContract.whitelist (envGet env nrVar).as64 = some sc) (hNonExit : sc.isExiting = false)
    (hReach : ∀ (onExit' : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop),
      (∀ o tr, onExit o tr → onExit' o tr) →
      ∀ (pc : BitVec 64) (rb : MachineRegs) (dq : Dfrac),
        pc.toNat % 4 = 0 → arm64SyscallRegsMatch (envGet env nrVar).as64 (envGetList env argVars) rb →
        ∃ (retVal : BitVec 64),
          ReachesEffAt onExit' pc (P ∗ arm64SyscallSite pc rb dq cfg.tlsBase) (pc + 4#64)
            (tpidrOwn dq cfg.tlsBase ∗ regsOwn { rb with x0 := retVal } ∗
              wpOps (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit rest (.int .w64 retVal :: env) k)) :
    P ⊢ wpOps (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit (.syscall nrVar argVars :: rest) env k := by
  change P ⊢ wpOp (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit (.syscall nrVar argVars) env _
  rw [wpOp_syscall_erased_eq (midArch arm64V4Arch Φ) envCtx cfg ab onExit nrVar argVars env _]
  dsimp only [midArch]
  refine arm64V4Arch_wpSyscall_of_reachesEffAt hWl hNonExit fun onExit' hSub pc rb dq tr hAl hMatch => ?_
  obtain ⟨retVal, hStep⟩ := hReach onExit' hSub pc rb dq hAl hMatch
  exact ⟨retVal, tr, ReachesEffAt.conseq (by simp only [arm64SyscallLeakRes_erased]; sep_perm) hStep
    (by simp only [arm64DitInv, arm64SyscallLeakRes_erased]; sep_perm)⟩

/-- Erased-mode `SYS_read` (fd 0) stepper into `ptsToUninit buf count.toNat` in `midArch`. -/
theorem wpMidOps_syscall_read_stdin {nrVar fdVar bufVar cntVar : VarId} {restArgs : List VarId}
    {buf cnt : BitVec 64} {rem : List (BitVec 8)}
    (hNr : (envGet env nrVar).as64 = SYS_READ)
    (hFd : (envGet env fdVar).as64.truncate 32 = 0#32)
    (hBuf : (envGet env bufVar).as64 = buf)
    (hCnt : (envGet env cntVar).as64 = cnt)
    (hZero : cnt = 0#64 → buf.toNat ≤ USER_VA_LIMIT)
    (hCont :
      let n := min cnt.toNat MAX_RW_COUNT
      let chunk := rem.take n
      (effErased ∗ ptsTo buf .full chunk ∗
        ptsToUninit (buf + BitVec.ofNat 64 chunk.length) (cnt.toNat - chunk.length) ∗
        stdinStream (rem.drop n) ∗ P) ⊢
      wpOps (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit rest
        (.int .w64 (BitVec.ofNat 64 chunk.length) :: env) k) :
    (effErased ∗ ptsToUninit buf cnt.toNat ∗ stdinStream rem ∗ P) ⊢
      wpOps (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit
        (.syscall nrVar (fdVar :: bufVar :: cntVar :: restArgs) :: rest) env k := by
  have hWl : arm64SyscallContract.whitelist (envGet env nrVar).as64 = some .read := by
    rw [hNr]; rfl
  refine wpMidOps_syscall_erased hWl rfl fun onExit' _ pc rb dq hAl hMatch => ?_
  have hNrR : rb.x8 = SYS_READ := by rw [hMatch.1, hNr]
  have hX0 : rb.x0 = (envGet env fdVar).as64 := hMatch.2.1 _ rfl
  have hX1 : rb.x1 = buf := by rw [← hBuf]; exact hMatch.2.2.1 _ rfl
  have hX2 : rb.x2 = cnt := by rw [← hCnt]; exact hMatch.2.2.2.1 _ rfl
  let n := min cnt.toNat MAX_RW_COUNT
  let chunk := rem.take n
  refine ⟨BitVec.ofNat 64 chunk.length, ?_⟩
  have hStep := ReachesEff.step_sys_read_stdin_clamped_eff (onExit := onExit')
    (pc := pc) (rb := rb) (rem := rem) hAl hNrR (by rw [hX0]; exact hFd)
    effStep_erased_any trivial (fun hz => by rw [hX1]; exact hZero (by rw [← hX2]; exact hz))
  have hFramed := ReachesEff.frame (effErased ∗ tpidrOwn dq cfg.tlsBase ∗ P) hStep
  have hPtsUninit : ptsToUninit rb.x1 rb.x2.toNat = ptsToUninit buf cnt.toNat := by rw [hX1, hX2]
  have hPtsBuf : ptsTo rb.x1 .full (rem.take (min rb.x2.toNat MAX_RW_COUNT)) = ptsTo buf .full chunk := by
    rw [hX1, hX2]
  have hPtsRem : ptsToUninit (rb.x1 + BitVec.ofNat 64 (rem.take (min rb.x2.toNat MAX_RW_COUNT)).length)
      (rb.x2.toNat - (rem.take (min rb.x2.toNat MAX_RW_COUNT)).length) =
      ptsToUninit (buf + BitVec.ofNat 64 chunk.length) (cnt.toNat - chunk.length) := by
    rw [hX1, hX2]
  have hDropEq : rem.drop (min rb.x2.toNat MAX_RW_COUNT) = rem.drop n := by rw [hX2]
  have hLenEq : (rem.take (min rb.x2.toNat MAX_RW_COUNT)).length = chunk.length := by rw [hX2]
  refine ReachesEff.conseq ?_ hFramed (fun pc' => ?_)
  · dsimp only [arm64SyscallSite]
    rw [hPtsUninit]
    refine Entails.trans (Q := (effErased ∗ effErased) ∗
        (ptsToUninit buf cnt.toNat ∗ stdinStream rem ∗ P ∗
          codeAt pc (leBytes32 svc0InstrWord) ∗ regsOwn rb ∗ tpidrOwn dq cfg.tlsBase))
      (by rw [← pers_dup effErased]; sep_perm) ?_
    exact Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ effErased_to_channels)) (by sep_perm)
  · rw [hPtsBuf, hPtsRem, hDropEq, hLenEq]
    refine Entails.trans
      (Q := ⌜pc' = pc + 4#64⌝ ∗
        ((effectsIgnored ∗ ctTraceIgnored ∗ syscallTraceIgnored ∗ emp ∗ memCreditsUnbounded) ∗
          (tpidrOwn dq cfg.tlsBase ∗ regsOwn { rb with x0 := BitVec.ofNat 64 chunk.length } ∗
            (effErased ∗ ptsTo buf .full chunk ∗
              ptsToUninit (buf + BitVec.ofNat 64 chunk.length) (cnt.toNat - chunk.length) ∗
              stdinStream (rem.drop n) ∗ P))))
      (by sep_perm) ?_
    refine sepConj_mono_right _ (Entails.trans (sepConj_elim_right _ _) ?_)
    exact sepConj_mono_right _ (sepConj_mono_right _ hCont)

/-- Erased-mode `SYS_write` (fd 1) stepper from `ptsTo buf dq bs` in `midArch`. -/
theorem wpMidOps_syscall_write_stdout {nrVar fdVar bufVar cntVar : VarId} {restArgs : List VarId}
    {buf : BitVec 64} {dq : Dfrac} {bs outBytes : List (BitVec 8)}
    (hNr : (envGet env nrVar).as64 = SYS_WRITE)
    (hFd : (envGet env fdVar).as64.truncate 32 = 1#32)
    (hBuf : (envGet env bufVar).as64 = buf)
    (hCnt : (envGet env cntVar).as64.toNat = bs.length)
    (hZero : bs = [] → buf.toNat ≤ USER_VA_LIMIT)
    (hCont :
      let n := min bs.length MAX_RW_COUNT
      (effErased ∗ ptsTo buf dq bs ∗ stdoutStream (outBytes ++ bs.take n) ∗ P) ⊢
      wpOps (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit rest
        (.int .w64 (BitVec.ofNat 64 n) :: env) k) :
    (effErased ∗ ptsTo buf dq bs ∗ stdoutStream outBytes ∗ P) ⊢
      wpOps (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit
        (.syscall nrVar (fdVar :: bufVar :: cntVar :: restArgs) :: rest) env k := by
  have hWl : arm64SyscallContract.whitelist (envGet env nrVar).as64 = some .write := by
    rw [hNr]; rfl
  refine wpMidOps_syscall_erased hWl rfl fun onExit' _ pc rb dqTp hAl hMatch => ?_
  have hNrR : rb.x8 = SYS_WRITE := by rw [hMatch.1, hNr]
  have hX0 : rb.x0 = (envGet env fdVar).as64 := hMatch.2.1 _ rfl
  have hX1 : rb.x1 = buf := by rw [← hBuf]; exact hMatch.2.2.1 _ rfl
  have hX2 : rb.x2.toNat = bs.length := by rw [← hCnt]; exact congrArg BitVec.toNat (hMatch.2.2.2.1 _ rfl)
  let n := min bs.length MAX_RW_COUNT
  refine ⟨BitVec.ofNat 64 n, ?_⟩
  have hStep := ReachesEff.step_sys_write_stdout_clamped_eff (onExit := onExit')
    (pc := pc) (rb := rb) (dq := dq) (bs := bs) (outBytes := outBytes)
    hAl hNrR (by rw [hX0]; exact hFd) hX2
    effStep_erased_any trivial (fun hNil => by rw [hX1]; exact hZero hNil)
  have hFramed := ReachesEff.frame (effErased ∗ tpidrOwn dqTp cfg.tlsBase ∗ P) hStep
  have hPtsBuf : ptsTo rb.x1 dq bs = ptsTo buf dq bs := by rw [hX1]
  refine ReachesEff.conseq ?_ hFramed (fun pc' => ?_)
  · dsimp only [arm64SyscallSite]
    rw [hPtsBuf]
    refine Entails.trans (Q := (effErased ∗ effErased) ∗
        (ptsTo buf dq bs ∗ stdoutStream outBytes ∗ P ∗
          codeAt pc (leBytes32 svc0InstrWord) ∗ regsOwn rb ∗ tpidrOwn dqTp cfg.tlsBase))
      (by rw [← pers_dup effErased]; sep_perm) ?_
    exact Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ effErased_to_channels)) (by sep_perm)
  · rw [hPtsBuf]
    refine Entails.trans
      (Q := ⌜pc' = pc + 4#64⌝ ∗
        ((effectsIgnored ∗ ctTraceIgnored ∗ syscallTraceIgnored ∗ emp ∗ memCreditsUnbounded) ∗
          (tpidrOwn dqTp cfg.tlsBase ∗ regsOwn { rb with x0 := BitVec.ofNat 64 n } ∗
            (effErased ∗ ptsTo buf dq bs ∗ stdoutStream (outBytes ++ bs.take n) ∗ P))))
      (by sep_perm) ?_
    refine sepConj_mono_right _ (Entails.trans (sepConj_elim_right _ _) ?_)
    exact sepConj_mono_right _ (sepConj_mono_right _ hCont)

end MidArchSteppers

end

end VerifiedLibraries.Musl.V5Helpers
