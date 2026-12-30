/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V5
public import ProofLib.Arm64.V4.Arm64Abi
public import ProofLib.Arm64.V4.Arm64AtomBridge
public import ProofLib.Arm64.V4.Arm64ErasedBridges
public import ProofLib.Arm64.V5.Arm64RawStep

import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.Effects.Hoare

/-!
# ProofLib V5 Consolidated AArch64 Bridge (`ProofLib.Arm64.V5.Arm64Bridge`)

- **Layer / Role**: Untrusted AArch64 verification bridge (`prooflib-arm64`, `Role::Proof`, `0 TCB`).
- **Architecture** — ONE consolidated AArch64 linking layer + ONE uniform `AbiCallOk` seam, with
  thin Tier-1 wrappers layered directly on top (zero duplicate Arm64 linking):
  1. **Section 1 — Tier 0 `MidProg` Linking (`NoTpidr` & `Tpidr` / `WithTpidr`)**:
     `instHasSyscallFrameArm64`, `machCallWp` / `machEnvCtx`, `Arm64ProgLinked`, `prog_link_sound`,
     `arm64NoTpidr_to_tpidr`, `Arm64ProgLinkedTpidr`, `prog_link_sound_tpidr`, and entry bridges
     `{abiCallOk,fnSpecAt}_of_wpProgCall[_noTpidr,_ctx,_tpidr,_tpidr_ctx,_withTpidr,_gpr]`.
  2. **Section 2 — Uniform `AbiCallOk` Escape-Hatch Seam**:
     `V4CallSpec.ofCallSpecExact`, `fnSpecAt_ofCallSpecExact`, `v4SpecExact`,
     `fnSpecAt_of_abiCallOk_seam`, `fnSpecAt_v4CallSpecRet1_seam`, `abiCallOk_seam_fnSpecAt`,
     `wpProgOps_call_ext_gpr{0,1}`, and `wpProgTerm_tailCall_ext_gpr1`.
  3. **Section 3 — Thin Tier-1 (`Mem2Reg` + `BufReaches` + `liftedCall`) Wrappers**:
     `arm64WpFuncM`, `arm64WpPromotedBlock`, `abiCallOk_of_funcIR_buf_*`,
     `fnSpecAt_of_funcIR_buf_*`, `abiCallOk_of_funcIR_promoted_*`, `fnSpecAt_of_funcIR_promoted_*`,
     `arm64WpFuncM_liftedCall_1[_some]`, `arm64WpFuncM_{call,tailCall}_seam`, and
     `arm64WpPromotedBlock_of_bufReaches`.
  4. **Section 4 — Single-Function `FnSpecAt` / `AbiCallOk` Export Helpers & External Callee Combinators**:
     `Arm64EnvCtx.withCall`, `abiCallOk_of_fnSpecAt_{exact,c}`, `fnSpecAt_of_abiCallOk_ofCallSpecExact`,
     `{abiCallOk,fnSpecAt}_of_singleMidFn_{noTpidr,tpidr}`, and `fnSpecAt_of_callSpec_funcIR_*`.
-/

set_option autoImplicit false

public section

namespace ProofLib.Arm64.V5

open _root_.Arm64 _root_.Arm64.Process
open AtomSep AtomSep.ObjLink AtomSep.ABI.V2 AtomSep.IPM
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5

export ProofLib.Arm64.V4.Bridges (matchGprList)

/-! ## 0. Shared Foundations (`allocaRes`, `HasSyscallFrame`, Certificate Adapters) -/

theorem midAllocaResAux_arm64_eq (idx : Nat) (allocas : List AllocaSlot) (ab : AllocaId → BitVec 64) :
    midAllocaResAux arm64V4Arch.logic idx allocas ab = allocaResAux idx allocas ab := by
  induction allocas generalizing idx with
  | nil => rfl
  | cons d rest ih =>
      show (⌜(ab idx).toNat + d.size ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab idx) d.size ∗
        midAllocaResAux arm64V4Arch.logic (idx + 1) rest ab) =
        (⌜(ab idx).toNat + d.size ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab idx) d.size ∗ allocaResAux (idx + 1) rest ab)
      rw [ih (idx + 1)]

@[simp] theorem midAllocaRes_arm64_eq (allocas : List AllocaSlot) (ab : AllocaId → BitVec 64) :
    midAllocaRes arm64V4Arch.logic allocas ab = allocaRes allocas ab := midAllocaResAux_arm64_eq 0 allocas ab

private theorem boundedAllocasAux_arm64_eq (idx : Nat) (allocas : List AllocaSlot) (ab : AllocaId → BitVec 64) :
    boundedAllocasAux arm64V4Arch.logic idx allocas ab = allocaResAux idx allocas ab := by
  induction allocas generalizing idx with
  | nil => rfl
  | cons d rest ih =>
      show (⌜(ab idx).toNat + d.size ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab idx) d.size ∗
        boundedAllocasAux arm64V4Arch.logic (idx + 1) rest ab) =
        (⌜(ab idx).toNat + d.size ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab idx) d.size ∗ allocaResAux (idx + 1) rest ab)
      rw [ih (idx + 1)]

@[simp] theorem boundedAllocas_eq_allocaRes (allocas : List AllocaSlot) (ab : AllocaId → BitVec 64) :
    boundedAllocas arm64V4Arch.logic allocas ab = allocaRes allocas ab := boundedAllocasAux_arm64_eq 0 allocas ab
@[simp] theorem interpBufMem_arm64_nil : interpBufMem arm64V4Arch.logic [] = emp := rfl
@[simp] theorem interpBufMem_arm64_init (a : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (rest : BufMem) :
    interpBufMem arm64V4Arch.logic (.init a dq bs :: rest) = (ptsTo a dq bs ∗ interpBufMem arm64V4Arch.logic rest) := rfl
@[simp] theorem interpBufMem_arm64_uninit (a : BitVec 64) (n : Nat) (rest : BufMem) :
    interpBufMem arm64V4Arch.logic (.uninit a n :: rest) = (ptsToUninit a n ∗ interpBufMem arm64V4Arch.logic rest) := rfl
@[simp] theorem outCellRes_arm64_none (a : BitVec 64) (w : MemW) :
    outCellRes arm64V4Arch.logic (a, w, none) = ptsToUninit a w.bytes := rfl
@[simp] theorem outCellRes_arm64_some (a : BitVec 64) (w : MemW) (v : Val) :
    outCellRes arm64V4Arch.logic (a, w, some v) = ptsTo a .full (Val.encodeLE w v) := rfl

theorem arm64WpSyscall_frame_l (lm : LeakModel) (cfg : Arm64CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop) :
    SyscallFrameHyp arm64V4Arch lm cfg onExit := by
  intro R nr args k
  change (R ∗ arm64WpSyscall lm cfg onExit nr args k) ⊢ arm64WpSyscall lm cfg onExit nr args (fun r => R ∗ k r)
  cases lm with
  | traced => rw [arm64WpSyscall_traced, sepConj_comm]; exact pure_sepConj_elim_left False.elim
  | erased =>
  unfold arm64WpSyscall
  cases hwl : arm64SyscallContract.whitelist nr with
  | none => rw [sepConj_comm]; exact pure_sepConj_elim_left False.elim
  | some sc =>
      refine sepForall_intro fun pc => sepForall_intro fun rb => sepForall_intro fun dq => sepForall_intro fun tr => ?_
      refine Entails.trans (sepConj_mono_right R (sepForall_elim _ pc)) ?_
      refine Entails.trans (sepConj_mono_right R (sepForall_elim _ rb)) ?_
      refine Entails.trans (sepConj_mono_right R (sepForall_elim _ dq)) ?_
      refine Entails.trans (sepConj_mono_right R (sepForall_elim _ tr)) (sepImp_intro ?_)
      rw [sepConj_comm]; refine pure_sepConj_elim_left fun hMatch => ?_
      have hMp1 : ∀ Q, (⌜pc.toNat % 4 = 0 ∧ arm64SyscallRegsMatch nr args rb⌝ -∗ Q) ⊢ Q :=
        fun Q => Entails.trans (pure_sepConj_intro_left hMatch (Entails.refl _)) (sepImp_mp_symm _ _)
      refine Entails.trans (sepConj_mono_right R (hMp1 _)) (sepImp_intro ?_)
      rw [sepConj_assoc]; refine Entails.trans (sepConj_mono_right R (sepImp_mp _ _)) ?_
      cases sc.isExiting with
      | true => dsimp only; rw [sepConj_comm]; exact ExecAtEff.frame_drop R (Entails.refl _)
      | false =>
          dsimp only; refine sepForall_intro fun onExit' => ?_
          refine Entails.trans (sepConj_mono_right R (sepForall_elim _ onExit')) (sepImp_intro ?_)
          rw [sepConj_comm]; refine pure_sepConj_elim_left fun hSub => ?_
          have hMp2 : ∀ Q, (⌜∀ o tr, onExit o tr → onExit' o tr⌝ -∗ Q) ⊢ Q :=
            fun Q => Entails.trans (pure_sepConj_intro_left hSub (Entails.refl _)) (sepImp_mp_symm _ _)
          refine Entails.trans (sepConj_mono_right R (hMp2 _)) ?_
          rw [sepConj_comm]; refine Entails.trans (AtomSep.Effects.wpAtEff_frame R) (AtomSep.Effects.wpAtEff_mono fun _ => ?_)
          rw [sepConj_comm, ← sepConj_assoc, sepConj_comm R _, sepConj_assoc]; refine sepConj_mono_right _ ?_
          rw [← sepConj_assoc, sepConj_comm R _, sepConj_assoc]; refine sepConj_mono_right _ ?_
          rw [← sepConj_assoc, sepConj_comm R _, sepConj_assoc]; refine sepConj_mono_right _ ?_
          rw [sepConj_comm, sepExists_sepConj_left]; refine sepExists_elim fun r => Entails.trans ?_ (sepExists_intro _ r)
          rw [sepExists_sepConj_left]; refine sepExists_elim fun tr' => Entails.trans ?_ (sepExists_intro _ tr')
          sep_perm

instance instHasSyscallFrameArm64 (lm : LeakModel) : HasSyscallFrame arm64V4Arch lm where
  frame_l := fun cfg onExit => arm64WpSyscall_frame_l lm cfg onExit

instance instHasSyscallFrameArm64MidArch (lm : LeakModel) (callRec : CallHandler SepProp) :
    HasSyscallFrame (midArch arm64V4Arch callRec) lm where
  frame_l := fun cfg onExit => arm64WpSyscall_frame_l lm cfg onExit

instance instHasSyscallFrameArm64ProgArch (lm lm' : LeakModel) (P : MidProg)
    (ext : arm64V4Arch.EnvCtx) (cfg : arm64V4Arch.CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop) :
    HasSyscallFrame (progArch arm64V4Arch lm' P ext cfg onExit) lm where
  frame_l := fun cfg onExit => arm64WpSyscall_frame_l lm cfg onExit

instance instHasSyscallFrameArm64ProgArchN (lm lm' : LeakModel) (P : MidProg)
    (ext : arm64V4Arch.EnvCtx) (cfg : arm64V4Arch.CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop) (d : Nat) :
    HasSyscallFrame (progArchN arm64V4Arch lm' P ext cfg onExit d) lm where
  frame_l := fun cfg onExit => arm64WpSyscall_frame_l lm cfg onExit

/-! ### Concrete `SepProp` Framing & Monotonicity Helpers (Zero `IpmLogic` Leakage, Implicit `A`) -/

/-- Concrete `SepProp` left-framing for `wpBlockTerm`: infers `A` (works for `arm64V4Arch`,
    `progArch arm64V4Arch ...`, `progArchN arm64V4Arch ...`) and keeps `⊢`/`∗` concrete so
    `sep_perm` works directly on subgoals without `IpmLogic.{Entails,sepConj}` leakage. -/
theorem wpBlockTerm_frame {A : V4Arch SepProp} {lm : LeakModel}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {blkId : BlockId} {args : List Val}
    (R : SepProp)
    (hSys : SyscallFrameHyp A lm cfg onExit := by
      first | exact HasSyscallFrame.frame_l _ _
            | (intro R' nr a' k'; try dsimp only [progArch, progArchN, midArch]; exact arm64WpSyscall_frame_l _ _ _ R' nr a' k'))
    (hLogic : A.logic = arm64V4Arch.logic := by rfl) :
    (R ∗ wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit blkId args) ⊢
      wpBlockTerm A lm envCtx cfg fn ab (fun vs => R ∗ post vs) (fun vs => R ∗ tailPost vs) onExit blkId args := by
  have h := wpBlockTerm_frame_l A lm envCtx cfg fn ab post tailPost onExit hSys R blkId args
  rw [hLogic] at h; exact h

/-- Concrete `SepProp` right-framing for `wpBlockTerm`. -/
theorem wpBlockTerm_frame_r {A : V4Arch SepProp} {lm : LeakModel}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {blkId : BlockId} {args : List Val}
    (R : SepProp)
    (hSys : SyscallFrameHyp A lm cfg onExit := by
      first | exact HasSyscallFrame.frame_l _ _
            | (intro R' nr a' k'; try dsimp only [progArch, progArchN, midArch]; exact arm64WpSyscall_frame_l _ _ _ R' nr a' k'))
    (hLogic : A.logic = arm64V4Arch.logic := by rfl) :
    (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit blkId args ∗ R) ⊢
      wpBlockTerm A lm envCtx cfg fn ab (fun vs => post vs ∗ R) (fun vs => tailPost vs ∗ R) onExit blkId args := by
  refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_
  refine Entails.trans (wpBlockTerm_frame R hSys hLogic) ?_
  have h := ProofLib.V4.wpBlockTerm_mono A lm envCtx cfg fn ab
    (post1 := fun vs => R ∗ post vs) (post2 := fun vs => post vs ∗ R)
    (tailPost1 := fun vs => R ∗ tailPost vs) (tailPost2 := fun vs => tailPost vs ∗ R)
    (onExit1 := onExit) (onExit2 := onExit)
    (fun vs => by rw [hLogic]; exact Entails.of_eq (sepConj_comm _ _))
    (fun vs => by rw [hLogic]; exact Entails.of_eq (sepConj_comm _ _))
    (fun _ _ h => h) blkId args
  rw [hLogic] at h; exact h

/-- Concrete `SepProp` monotonicity for `wpBlockTerm`: infers `A` and keeps `⊢` concrete (no
    `IpmLogic.Entails` leakage in `hPost`/`hTail`). -/
theorem wpBlockTerm_mono_sep {A : V4Arch SepProp} {lm : LeakModel}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post1 post2 tailPost1 tailPost2 : List Val → SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {blkId : BlockId} {args : List Val}
    (hPost : ∀ vs, post1 vs ⊢ post2 vs)
    (hTail : ∀ vs, tailPost1 vs ⊢ tailPost2 vs)
    (hLogic : A.logic = arm64V4Arch.logic := by rfl) :
    wpBlockTerm A lm envCtx cfg fn ab post1 tailPost1 onExit blkId args ⊢
      wpBlockTerm A lm envCtx cfg fn ab post2 tailPost2 onExit blkId args := by
  have h := ProofLib.V4.wpBlockTerm_mono A lm envCtx cfg fn ab
    (onExit1 := onExit) (onExit2 := onExit)
    (fun vs => by rw [hLogic]; exact hPost vs)
    (fun vs => by rw [hLogic]; exact hTail vs)
    (fun _ _ h => h) blkId args
  rw [hLogic] at h; exact h

/-- Concrete `SepProp` left-framing for `wpProgCall` (infers `A`, zero `IpmLogic` leakage). -/
theorem wpProgCall_frame {A : V4Arch SepProp} {lm : LeakModel}
    {P : MidProg} {ext : A.EnvCtx} {cfg : A.CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {sym : SymId} {cc : CallConvId} {args : List Val} {k : List Val → SepProp}
    (R : SepProp)
    (hSys : SyscallFrameHyp A lm cfg onExit := by
      first | exact HasSyscallFrame.frame_l _ _
            | (intro R' nr a' k'; try dsimp only [progArch, progArchN, midArch]; exact arm64WpSyscall_frame_l _ _ _ R' nr a' k'))
    (hLogic : A.logic = arm64V4Arch.logic := by rfl) :
    (R ∗ wpProgCall A lm P ext cfg onExit sym cc args k) ⊢
      wpProgCall A lm P ext cfg onExit sym cc args (fun r => R ∗ k r) := by
  have h := wpProgCall_frame_l A lm P ext cfg onExit hSys sym cc args k R
  rw [hLogic] at h; exact h

/-- Concrete `SepProp` right-framing for `wpProgCall`. -/
theorem wpProgCall_frame_r {A : V4Arch SepProp} {lm : LeakModel}
    {P : MidProg} {ext : A.EnvCtx} {cfg : A.CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {sym : SymId} {cc : CallConvId} {args : List Val} {k : List Val → SepProp}
    (R : SepProp)
    (hSys : SyscallFrameHyp A lm cfg onExit := by
      first | exact HasSyscallFrame.frame_l _ _
            | (intro R' nr a' k'; try dsimp only [progArch, progArchN, midArch]; exact arm64WpSyscall_frame_l _ _ _ R' nr a' k'))
    (hLogic : A.logic = arm64V4Arch.logic := by rfl) :
    (wpProgCall A lm P ext cfg onExit sym cc args k ∗ R) ⊢
      wpProgCall A lm P ext cfg onExit sym cc args (fun r => k r ∗ R) := by
  refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_
  refine Entails.trans (wpProgCall_frame R hSys hLogic) ?_
  have h := wpProgCall_mono (A := A) (lm := lm) (P := P) (ext := ext) (cfg := cfg) (onExit := onExit)
    (sym := sym) (cc := cc) (args := args)
    (k₁ := fun r => R ∗ k r) (k₂ := fun r => k r ∗ R)
    (fun r => by rw [hLogic]; exact Entails.of_eq (sepConj_comm _ _))
  rw [hLogic] at h; exact h

/-- Concrete `SepProp` monotonicity for `wpProgCall`: infers `A` and keeps `⊢` concrete. -/
theorem wpProgCall_mono_sep {A : V4Arch SepProp} {lm : LeakModel}
    {P : MidProg} {ext : A.EnvCtx} {cfg : A.CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {sym : SymId} {cc : CallConvId} {args : List Val} {k₁ k₂ : List Val → SepProp}
    (hk : ∀ r, k₁ r ⊢ k₂ r)
    (hLogic : A.logic = arm64V4Arch.logic := by rfl) :
    wpProgCall A lm P ext cfg onExit sym cc args k₁ ⊢
      wpProgCall A lm P ext cfg onExit sym cc args k₂ := by
  have h := wpProgCall_mono (A := A) (lm := lm) (P := P) (ext := ext) (cfg := cfg) (onExit := onExit)
    (sym := sym) (cc := cc) (args := args)
    (k₁ := k₁) (k₂ := k₂) (fun r => by rw [hLogic]; exact hk r)
  rw [hLogic] at h; exact h

private theorem callConvToCallSig?_flavor {cc : CallConv Arm64Loc} {sn : Nat} {flavor : AbiFlavor}
    {sig : CallSig} (hSig : callConvToCallSig? cc sn flavor = some sig) : sig.flavor = flavor := by
  unfold callConvToCallSig? at hSig
  cases hA : cc.argLocs.mapM arm64LocToRegLoc? <;> cases hR : cc.retLocs.mapM arm64LocToRegLoc? <;>
    simp [hA, hR, callConvToCallSigAux] at hSig
  subst hSig; rfl

private theorem sepConj_sepExists_pull {α : Sort _} (P : SepProp) (Φ : α → SepProp) :
    (P ∗ ∃ₛ x, Φ x) ⊢ ∃ₛ x, P ∗ Φ x := by
  rw [sepConj_comm, sepExists_sepConj_left]; exact sepExists_mono fun _ => Entails.of_eq (sepConj_comm _ _)

private theorem fnSpecAt_of_toAbiSpec {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {cc : CallConv Arm64Loc} {sn : Nat} {flavor : AbiFlavor}
    {sig : CallSig} {spec : V4CallSpec SepProp}
    (hSig : callConvToCallSig? cc sn flavor = some sig)
    (hAbi : AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc sn spec) flavor) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig spec) := by
  have hFlav := callConvToCallSig?_flavor hSig
  apply fnSpecAt_of_abiCallOk; rw [V4CallSpec.toCallSpec_toAbiSpec_eq hSig]
  dsimp only [V4CallSpec.toCallSpec]; rw [hFlav]; exact hAbi

section CertAdapters
variable {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} {envCtx : Arm64EnvCtx}
  {cc : CallConv Arm64Loc} {stackNeed sn₁ sn₂ : Nat} {flavor : AbiFlavor}
  {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}

theorem arm64NoTpidr_to_with (h : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc stackNeed flavor fn) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit entry ctx envCtx cc stackNeed flavor (fun _ => True) fn := fun tp rb cap p t hsp hcap => by
  obtain ⟨ab, hR⟩ := h tp rb cap p t hsp hcap; exact ⟨ab, trivial, hR⟩
theorem arm64NoTpidr_to_tpidr (h : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc stackNeed flavor fn) :
    Arm64AbiLowerSoundTermTpidr onExit entry ctx envCtx cc stackNeed flavor fn := fun tp rb cap p t hsp hcap => by
  obtain ⟨ab, hR⟩ := h tp rb cap p t hsp hcap; exact ⟨ab, Reaches.frame (R := tpidrOwn .discarded tp) hR⟩
theorem arm64NoTpidrWith_to_tpidrWith (h : Arm64AbiLowerSoundTermNoTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn) :
    Arm64AbiLowerSoundTermTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn := h.to_tpidr
theorem arm64Tpidr_to_with (h : Arm64AbiLowerSoundTermTpidr onExit entry ctx envCtx cc stackNeed flavor fn) :
    Arm64AbiLowerSoundTermTpidrWith onExit entry ctx envCtx cc stackNeed flavor (fun _ => True) fn := fun tp rb cap p t hsp hcap => by
  obtain ⟨ab, hR⟩ := h tp rb cap p t hsp hcap; exact ⟨ab, trivial, hR⟩
theorem arm64NoTpidrWith_mono_stackNeed (hle : sn₁ ≤ sn₂)
    (h : Arm64AbiLowerSoundTermNoTpidrWith onExit entry ctx envCtx cc sn₁ flavor abPred fn) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit entry ctx envCtx cc sn₂ flavor abPred fn :=
  fun tp rb cap p t hsp hcap => h tp rb cap p t hsp (Nat.le_trans hle hcap)
theorem arm64TpidrWith_mono_stackNeed (hle : sn₁ ≤ sn₂)
    (h : Arm64AbiLowerSoundTermTpidrWith onExit entry ctx envCtx cc sn₁ flavor abPred fn) :
    Arm64AbiLowerSoundTermTpidrWith onExit entry ctx envCtx cc sn₂ flavor abPred fn :=
  fun tp rb cap p t hsp hcap => h tp rb cap p t hsp (Nat.le_trans hle hcap)
@[expose] def pullbackEnvCtx (envHi : Arm64EnvCtx) (symMap : SymId → SymId)
    (ccMap : CallConvId → CallConvId) (localConvs : CallConvTable Arm64Loc) : Arm64EnvCtx where
  symAddr s := envHi.symAddr (symMap s); calls s c spec := envHi.calls (symMap s) (ccMap c) spec
  callsInd tgt c spec := envHi.callsInd tgt (ccMap c) spec; callConvs := localConvs
theorem arm64NoTpidrWith_remapSyms {envHi : Arm64EnvCtx} {localConvs : CallConvTable Arm64Loc}
    (symMap : SymId → SymId) (ccMap : CallConvId → CallConvId)
    (h : Arm64AbiLowerSoundTermNoTpidrWith onExit entry ctx (pullbackEnvCtx envHi symMap ccMap localConvs) cc stackNeed flavor abPred fn) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit entry ctx envHi cc stackNeed flavor abPred (remapV4Fn symMap ccMap fn) := fun tp rb cap post tailPost hsp hcap => by
  obtain ⟨ab, hab, hReach⟩ := h tp rb cap post tailPost hsp hcap
  refine ⟨ab, hab, Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepImp_intro (Entails.trans (sepImp_mp _ _) ?_))))) hReach⟩
  exact uninitBupd_mono arm64V4Arch.logic
    (wpFnTerm_remapSyms arm64V4Arch .erased symMap ccMap envHi (pullbackEnvCtx envHi symMap ccMap localConvs)
      { tlsBase := tp } fn ab _ _ (fun o _ => onExit o) (fun _ => rfl) (fun _ _ _ hC => hC) (fun _ _ _ hI => hI) (readCallConvArgs cc rb))
theorem arm64TpidrWith_remapSyms {envHi : Arm64EnvCtx} {localConvs : CallConvTable Arm64Loc}
    (symMap : SymId → SymId) (ccMap : CallConvId → CallConvId)
    (h : Arm64AbiLowerSoundTermTpidrWith onExit entry ctx (pullbackEnvCtx envHi symMap ccMap localConvs) cc stackNeed flavor abPred fn) :
    Arm64AbiLowerSoundTermTpidrWith onExit entry ctx envHi cc stackNeed flavor abPred (remapV4Fn symMap ccMap fn) := fun tp rb cap post tailPost hsp hcap => by
  obtain ⟨ab, hab, hReach⟩ := h tp rb cap post tailPost hsp hcap
  refine ⟨ab, hab, Reaches.mono_pre (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepImp_intro (Entails.trans (sepImp_mp _ _) ?_)))))) hReach⟩
  exact uninitBupd_mono arm64V4Arch.logic
    (wpFnTerm_remapSyms arm64V4Arch .erased symMap ccMap envHi (pullbackEnvCtx envHi symMap ccMap localConvs)
      { tlsBase := tp } fn ab _ _ (fun o _ => onExit o) (fun _ => rfl) (fun _ _ _ hC => hC) (fun _ _ _ hI => hI) (readCallConvArgs cc rb))
end CertAdapters

/-! ## 1. Tier 0 `MidProg` Linking (`NoTpidr` & `Tpidr` / `WithTpidr`) -/

@[expose] def machCallWp (onExit : ProcessOutcome → Prop)
    (ctx : SepProp) (ext : Arm64EnvCtx) (stackOf : SymId → Nat) (flavor : AbiFlavor) : CallHandler SepProp :=
  fun sym ccId args k =>
    ∃ₛ P_pre : SepProp,
      ⌜∀ (cc : CallConv Arm64Loc) (sig : CallSig),
        ext.callConvs.lookup ccId = some cc → callConvToCallSig? cc (stackOf sym) flavor = some sig →
        ∀ (rb : MachineRegs) (cap : Nat),
          rb.sp.toNat % 16 = 0 → stackOf sym ≤ cap → readCallConvArgs cc rb = args →
          Reaches onExit (ext.symAddr sym) (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ P_pre)
            (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗
              regsOwn rb' ∗ StackBelow rb.sp cap ∗ k (readCallConvRets cc rb'))⌝ ∗
      P_pre

@[expose] def machEnvCtx (onExit : ProcessOutcome → Prop)
    (ctx : SepProp) (ext : Arm64EnvCtx) (stackOf : SymId → Nat) (flavor : AbiFlavor) : Arm64EnvCtx where
  symAddr := ext.symAddr
  calls sym ccId spec := ∀ args, spec.pre args ⊢ machCallWp onExit ctx ext stackOf flavor sym ccId args (spec.post args)
  callsInd := ext.callsInd
  callConvs := ext.callConvs

section MidProgLink
variable {onExit : ProcessOutcome → Prop} {ctx : SepProp} {ext : Arm64EnvCtx}
  {stackOf : SymId → Nat} {flavor : AbiFlavor}

private theorem machCallWp_intro {sym : SymId} {ccId : CallConvId} {args : List Val}
    {k : List Val → SepProp} (P_pre : SepProp)
    (h : ∀ (cc : CallConv Arm64Loc) (sig : CallSig), ext.callConvs.lookup ccId = some cc →
      callConvToCallSig? cc (stackOf sym) flavor = some sig → ∀ (rb : MachineRegs) (cap : Nat),
      rb.sp.toNat % 16 = 0 → stackOf sym ≤ cap → readCallConvArgs cc rb = args →
      Reaches onExit (ext.symAddr sym) (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ P_pre)
        (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp cap ∗ k (readCallConvRets cc rb'))) :
    P_pre ⊢ machCallWp onExit ctx ext stackOf flavor sym ccId args k := by
  unfold machCallWp; refine Entails.trans ?_ (sepExists_intro _ P_pre)
  exact pure_sepConj_intro_left h (Entails.refl P_pre)

private theorem reaches_of_machCallWp {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc}
    {sig : CallSig} {k : List Val → SepProp} {rb : MachineRegs} {cap : Nat}
    (hLookup : ext.callConvs.lookup ccId = some cc) (hSig : callConvToCallSig? cc (stackOf sym) flavor = some sig)
    (hsp : rb.sp.toNat % 16 = 0) (hcap : stackOf sym ≤ cap) :
    Reaches onExit (ext.symAddr sym)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ machCallWp onExit ctx ext stackOf flavor sym ccId (readCallConvArgs cc rb) k)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp cap ∗ k (readCallConvRets cc rb')) := by
  unfold machCallWp
  have hPull : ∀ (Φ : SepProp → Prop),
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ∃ₛ P_pre : SepProp, ⌜Φ P_pre⌝ ∗ P_pre) ⊢
      (∃ₛ P_pre : SepProp, ⌜Φ P_pre⌝ ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ P_pre)) := fun Φ => by
    rw [← sepConj_assoc, ← sepConj_assoc, sepConj_comm _ (sepExists _), sepExists_sepConj_left]
    refine sepExists_elim fun P_pre => Entails.trans ?_ (sepExists_intro _ P_pre); sep_perm
  exact Reaches.mono_pre (hPull _) (Reaches.exists_left fun _ => Reaches.pure_left fun hR => hR cc sig hLookup hSig rb cap hsp hcap rfl)

private theorem machCallWp_bupd (sym : SymId) (ccId : CallConvId) (args : List Val) (k : List Val → SepProp) :
    |==> machCallWp onExit ctx ext stackOf flavor sym ccId args k ⊢ machCallWp onExit ctx ext stackOf flavor sym ccId args k :=
  machCallWp_intro _ fun cc sig hLookup hSig rb cap hsp hcap hArgs => by
    have hPush : (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ |==> machCallWp onExit ctx ext stackOf flavor sym ccId args k) ⊢
        |==> (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ machCallWp onExit ctx ext stackOf flavor sym ccId args k) :=
      Entails.trans (sepConj_mono_right _ (Entails.trans (sepConj_mono_right _ (AtomSep.bupd_frame_l _ _))
        (AtomSep.bupd_frame_l _ _))) (AtomSep.bupd_frame_l _ _)
    refine Reaches.bupd_left hPush ?_; rw [← hArgs]; exact reaches_of_machCallWp hLookup hSig hsp hcap

private theorem machCallWp_elim_uninit (sym : SymId) (ccId : CallConvId) (args : List Val)
    (k : List Val → SepProp) (addr : BitVec 64) (len : Nat) (R : SepProp)
    (h : ∀ bs : List (BitVec 8), bs.length = len → (ptsTo addr .full bs ∗ R) ⊢ machCallWp onExit ctx ext stackOf flavor sym ccId args k) :
    (ptsToUninit addr len ∗ R) ⊢ machCallWp onExit ctx ext stackOf flavor sym ccId args k :=
  machCallWp_intro (ptsToUninit addr len ∗ R) fun cc sig hLookup hSig rb cap hsp hcap hArgs => by
    refine Reaches.mono_pre (by sep_perm : (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (ptsToUninit addr len ∗ R)) ⊢
        (ptsToUninit addr len ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ R))) ?_
    refine Reaches.materialize_uninit addr len fun bs hbs => ?_
    refine Reaches.mono_pre (by sep_perm : (ptsTo addr .full bs ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ R)) ⊢
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (ptsTo addr .full bs ∗ R))) ?_
    refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (h bs hbs)))) ?_
    rw [← hArgs]; exact reaches_of_machCallWp hLookup hSig hsp hcap

theorem machEnvCtx_fnSpecAt [SepPersistent ctx] {sym : SymId} {ccId : CallConvId}
    {cc : CallConv Arm64Loc} {sig : CallSig} {spec : V4CallSpec SepProp}
    (hLookup : ext.callConvs.lookup ccId = some cc) (hSig : callConvToCallSig? cc (stackOf sym) flavor = some sig)
    (hCall : (machEnvCtx onExit ctx ext stackOf flavor).calls sym ccId spec) :
    ctx ⊢ FnSpecAt onExit (ext.symAddr sym) (V4CallSpec.toCallSpec sig spec) :=
  fnSpecAt_of_toAbiSpec hSig (by
    rw [AbiCallOk.def_iff]; intro rb cap hsp hcap; dsimp only [V4CallSpec.toAbiSpec]
    exact Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hCall _))))
      (reaches_of_machCallWp hLookup hSig hsp hcap))

private theorem ext_step_to_machCallWp [SepPersistent ctx] {sym : SymId} {ccId : CallConvId}
    {args : List Val} {k : List Val → SepProp} {spec : V4CallSpec SepProp}
    (hExtFn : ∀ (cc : CallConv Arm64Loc) (sig : CallSig),
      ext.callConvs.lookup ccId = some cc → callConvToCallSig? cc (stackOf sym) flavor = some sig →
      ctx ⊢ FnSpecAt onExit (ext.symAddr sym) (V4CallSpec.toCallSpec sig spec)) :
    (spec.pre args ∗ ∀ₛ rets, spec.post args rets -∗ k rets) ⊢ machCallWp onExit ctx ext stackOf flavor sym ccId args k :=
  machCallWp_intro _ fun cc sig hLookup hSig rb cap hsp hcap hArgs => by
    have hAbi := abiCallOk_of_fnSpecAt (hExtFn cc sig hLookup hSig)
    have hFlav := callConvToCallSig?_flavor hSig
    rw [V4CallSpec.toCallSpec_toAbiSpec_eq hSig] at hAbi; dsimp only [V4CallSpec.toCallSpec] at hAbi
    rw [hFlav, AbiCallOk.def_iff] at hAbi
    have hReach := hAbi rb cap hsp hcap; dsimp only [V4CallSpec.toAbiSpec] at hReach; rw [hArgs] at hReach
    refine Reaches.conseq (by sep_perm) (fun pc' => ?_) (Reaches.frame (R := ∀ₛ rets, spec.post args rets -∗ k rets) hReach)
    rw [sepConj_comm _ (sepForall _), ← sepConj_assoc, sepConj_comm (sepForall _) (pure _), sepConj_assoc]
    refine sepConj_mono_right _ ?_; rw [sepConj_comm (sepForall _), sepExists_sepConj_left]
    refine sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb')
    have hMp : (spec.post args (readCallConvRets cc rb') ∗ (∀ₛ rets, spec.post args rets -∗ k rets)) ⊢ k (readCallConvRets cc rb') :=
      Entails.trans (sepConj_mono_right _ (sepForall_elim _ (readCallConvRets cc rb'))) (sepImp_mp_symm _ _)
    exact Entails.trans (by sep_perm) (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hMp)))

private theorem midFn_preStep {tp : BitVec 64} {mf : MidFn} {cc : CallConv Arm64Loc} {rb : MachineRegs}
    {args : List Val} {k : List Val → SepProp} {ab : AllocaId → BitVec 64}
    (hab : mf.abPred ab) (hArgs : readCallConvArgs cc rb = args) :
    (∀ₛ ab' : AllocaId → BitVec 64, ⌜mf.abPred ab'⌝ -∗
      midAllocaRes arm64V4Arch.logic mf.fn.allocas ab' -∗
        uninitBupd arm64V4Arch.logic
          (wpFnTerm (midArch arm64V4Arch (machCallWp onExit ctx ext stackOf flavor)) .erased ext
            { tlsBase := tp } mf.fn ab'
            (fun rets => |==> (midAllocaRes arm64V4Arch.logic mf.fn.allocas ab' ∗ k rets))
            (fun rets => |==> (midAllocaRes arm64V4Arch.logic mf.fn.allocas ab' ∗ k rets)) (fun o _ => onExit o) args)) ⊢
    (allocaRes mf.fn.allocas ab -∗
      uninitBupd arm64V4Arch.logic
        (wpFnTerm arm64V4Arch .erased (machEnvCtx onExit ctx ext stackOf flavor) { tlsBase := tp } mf.fn ab
          (fun rets => |==> (allocaRes mf.fn.allocas ab ∗ k rets))
          (fun rets => |==> (allocaRes mf.fn.allocas ab ∗ k rets)) (fun o _ => onExit o) (readCallConvArgs cc rb))) := by
  refine Entails.trans (sepForall_elim _ ab) (Entails.trans (pure_sepConj_intro_left hab (Entails.refl _))
    (Entails.trans (sepImp_mp_symm _ _) ?_))
  rw [midAllocaRes_arm64_eq, hArgs]; refine sepImp_intro (Entails.trans (sepImp_mp _ _) ?_)
  exact uninitBupd_mono arm64V4Arch.logic
    (wpFnTerm_midArch_to_env arm64V4Arch .erased (machCallWp onExit ctx ext stackOf flavor) ext
      (machEnvCtx onExit ctx ext stackOf flavor) { tlsBase := tp } mf.fn ab _ _ (fun o _ => onExit o)
      rfl (fun _ _ _ hSpec => hSpec) (fun _ _ _ hInd => hInd) args)

end MidProgLink

/-- Whole-program machine linking hypothesis (`NoTpidr[With]` internal certificates). -/
structure Arm64ProgLinked (onExit : ProcessOutcome → Prop) (ctx : SepProp) [SepPersistent ctx]
    (P : MidProg) (ext : Arm64EnvCtx) (stackOf : SymId → Nat) (flavor : AbiFlavor := .sysv) : Prop where
  extSound :
    ∀ (sym : SymId) (ccId : CallConvId) (cc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
      P.fns sym = none → ext.calls sym ccId spec → ext.callConvs.lookup ccId = some cc →
      callConvToCallSig? cc (stackOf sym) flavor = some sig →
      ctx ⊢ FnSpecAt onExit (ext.symAddr sym) (V4CallSpec.toCallSpec sig spec)
  fnLower :
    ∀ (sym : SymId) (mf : MidFn) (cc : CallConv Arm64Loc) (envCtx : Arm64EnvCtx),
      P.fns sym = some mf → ext.callConvs.lookup mf.cc = some cc →
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd → envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c → callConvToCallSig? c (stackOf s) flavor = some sig →
        envCtx.calls s cId spec → ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig spec)) →
      Arm64AbiLowerSoundTermNoTpidrWith onExit (ext.symAddr sym) ctx envCtx cc (stackOf sym) flavor mf.abPred mf.fn

/-- Whole-program machine linking hypothesis accepting `Arm64AbiLowerSoundTermTpidrWith` certs. -/
structure Arm64ProgLinkedTpidr (onExit : ProcessOutcome → Prop) (ctx : SepProp) [SepPersistent ctx]
    (P : MidProg) (ext : Arm64EnvCtx) (stackOf : SymId → Nat) (flavor : AbiFlavor := .sysv) : Prop where
  extSound :
    ∀ (sym : SymId) (ccId : CallConvId) (cc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
      P.fns sym = none → ext.calls sym ccId spec → ext.callConvs.lookup ccId = some cc →
      callConvToCallSig? cc (stackOf sym) flavor = some sig →
      ctx ⊢ FnSpecAt onExit (ext.symAddr sym) (V4CallSpec.toCallSpec sig spec)
  fnLower :
    ∀ (sym : SymId) (mf : MidFn) (cc : CallConv Arm64Loc) (ctx' : SepProp) [SepPersistent ctx'] (envCtx : Arm64EnvCtx),
      (ctx' ⊢ ctx) → P.fns sym = some mf → ext.callConvs.lookup mf.cc = some cc →
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd → envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c → callConvToCallSig? c (stackOf s) flavor = some sig →
        envCtx.calls s cId spec → ctx' ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig spec)) →
      Arm64AbiLowerSoundTermTpidrWith onExit (ext.symAddr sym) ctx' envCtx cc (stackOf sym) flavor mf.abPred mf.fn

section ProgLinkTheorems
variable {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
  {P : MidProg} {ext : Arm64EnvCtx} {tp : BitVec 64} {stackOf : SymId → Nat} {flavor : AbiFlavor}

theorem prog_link_sound (hLinked : Arm64ProgLinked onExit ctx P ext stackOf flavor) :
    CallHandlerLe arm64V4Arch.logic
      (wpProgCall arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o))
      (machCallWp onExit ctx ext stackOf flavor) := by
  refine wpProgCall_ind arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o)
    (machCallWp onExit ctx ext stackOf flavor) fun sym ccId args k => ?_
  change wpProgCallStep arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o)
      (machCallWp onExit ctx ext stackOf flavor) sym ccId args k ⊢ machCallWp onExit ctx ext stackOf flavor sym ccId args k
  unfold wpProgCallStep
  refine uninitBupd_elim arm64V4Arch.logic ?_ (machCallWp_bupd sym ccId args k) (machCallWp_elim_uninit sym ccId args k)
  cases hF : P.fns sym with
  | none =>
      exact sepExists_elim fun spec => pure_sepConj_elim_left fun hExt =>
        ext_step_to_machCallWp fun cc sig hL hS => hLinked.extSound sym ccId cc sig spec hF hExt hL hS
  | some mf =>
      refine pure_sepConj_elim_left fun hCcEq => ?_; subst hCcEq
      refine machCallWp_intro _ fun cc sig hLookup _hSig rb cap hsp hcap hArgs => ?_
      obtain ⟨ab, hab, hReach⟩ := hLinked.fnLower sym mf cc (machEnvCtx onExit ctx ext stackOf flavor)
        hF hLookup rfl rfl rfl (fun _ _ _ _ _ hL hS hC => machEnvCtx_fnSpecAt hL hS hC) tp rb cap k k hsp hcap
      refine Reaches.conseq (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (midFn_preStep hab hArgs))))
        (fun pc' => sepConj_mono_right _ (sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb'))) hReach
      exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepOr_elim (Entails.refl _) (Entails.refl _))))

theorem prog_link_sound_tpidr (hLinked : Arm64ProgLinkedTpidr onExit ctx P ext stackOf flavor) :
    CallHandlerLe arm64V4Arch.logic
      (wpProgCall arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o))
      (machCallWp onExit (ctx ∗ tpidrOwn .discarded tp) ext stackOf flavor) := by
  let ctxTp : SepProp := ctx ∗ tpidrOwn .discarded tp
  haveI : SepPersistent ctxTp := inferInstance
  have hCtxSub : ctxTp ⊢ ctx := sepConj_elim_left ctx (tpidrOwn .discarded tp)
  refine wpProgCall_ind arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o)
    (machCallWp onExit ctxTp ext stackOf flavor) fun sym ccId args k => ?_
  change wpProgCallStep arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o)
      (machCallWp onExit ctxTp ext stackOf flavor) sym ccId args k ⊢ machCallWp onExit ctxTp ext stackOf flavor sym ccId args k
  unfold wpProgCallStep
  refine uninitBupd_elim arm64V4Arch.logic ?_ (machCallWp_bupd sym ccId args k) (machCallWp_elim_uninit sym ccId args k)
  cases hF : P.fns sym with
  | none =>
      exact sepExists_elim fun spec => pure_sepConj_elim_left fun hExt =>
        ext_step_to_machCallWp fun cc sig hL hS => Entails.trans hCtxSub (hLinked.extSound sym ccId cc sig spec hF hExt hL hS)
  | some mf =>
      refine pure_sepConj_elim_left fun hCcEq => ?_; subst hCcEq
      refine machCallWp_intro _ fun cc sig hLookup _hSig rb cap hsp hcap hArgs => ?_
      obtain ⟨ab, hab, hReach⟩ := hLinked.fnLower sym mf cc ctxTp (machEnvCtx onExit ctxTp ext stackOf flavor)
        hCtxSub hF hLookup rfl rfl rfl (fun _ _ _ _ _ hL hS hC => machEnvCtx_fnSpecAt hL hS hC) tp rb cap k k hsp hcap
      have hDup : ctxTp ⊢ ctxTp ∗ tpidrOwn .discarded tp := by
        dsimp only [ctxTp]; exact Entails.trans (sepConj_mono_right ctx (Entails.of_eq (pers_dup _))) (by sep_perm)
      refine Reaches.conseq
        (Entails.trans (sepConj_mono hDup (sepConj_mono_right _ (sepConj_mono_right _ (midFn_preStep hab hArgs)))) (by sep_perm))
        (fun pc' => Entails.trans (sepConj_elim_left _ (tpidrOwn .discarded tp))
          (sepConj_mono_right _ (sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb')))) hReach
      exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepOr_elim (Entails.refl _) (Entails.refl _))))

/-! ### 1.1 Entry Bridges (`NoTpidr`, `Tpidr`, `Tpidr_ctx`, `WithTpidr`) -/

variable {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc} {sig : CallSig} {spec : V4CallSpec SepProp}

theorem abiCallOk_of_wpProgCall_ctx (hLinked : Arm64ProgLinked onExit ctx P ext stackOf flavor)
    (hLookup : ext.callConvs.lookup ccId = some cc) (hSig : callConvToCallSig? cc (stackOf sym) flavor = some sig)
    (hWp : ∀ args, (ctx ∗ spec.pre args) ⊢
      wpProgCall arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o) sym ccId args (spec.post args)) :
    AbiCallOk onExit (ext.symAddr sym) ctx (V4CallSpec.toAbiSpec cc (stackOf sym) spec) flavor := by
  rw [AbiCallOk.def_iff]; intro rb cap hsp hcap; dsimp only [V4CallSpec.toAbiSpec]
  refine Reaches.mono_pre (Entails.trans (sepConj_mono_left _ (Entails.of_eq (pers_dup ctx))) (by sep_perm :
      ((ctx ∗ ctx) ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre (readCallConvArgs cc rb)) ⊢
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (ctx ∗ spec.pre (readCallConvArgs cc rb))))) ?_
  refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (Entails.trans (hWp _) (prog_link_sound hLinked sym ccId _ _))))) ?_
  exact reaches_of_machCallWp hLookup hSig hsp hcap

theorem abiCallOk_of_wpProgCall (hLinked : Arm64ProgLinked onExit ctx P ext stackOf flavor)
    (hLookup : ext.callConvs.lookup ccId = some cc) (hSig : callConvToCallSig? cc (stackOf sym) flavor = some sig)
    (hWp : ∀ args, spec.pre args ⊢ wpProgCall arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o) sym ccId args (spec.post args)) :
    AbiCallOk onExit (ext.symAddr sym) ctx (V4CallSpec.toAbiSpec cc (stackOf sym) spec) flavor :=
  abiCallOk_of_wpProgCall_ctx hLinked hLookup hSig fun args => Entails.trans (sepConj_elim_right ctx _) (hWp args)
abbrev abiCallOk_of_wpProgCall_noTpidr := @abiCallOk_of_wpProgCall
theorem fnSpecAt_of_wpProgCall_ctx (hLinked : Arm64ProgLinked onExit ctx P ext stackOf flavor)
    (hLookup : ext.callConvs.lookup ccId = some cc) (hSig : callConvToCallSig? cc (stackOf sym) flavor = some sig)
    (hWp : ∀ args, (ctx ∗ spec.pre args) ⊢ wpProgCall arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o) sym ccId args (spec.post args)) :
    ctx ⊢ FnSpecAt onExit (ext.symAddr sym) (V4CallSpec.toCallSpec sig spec) :=
  fnSpecAt_of_toAbiSpec hSig (abiCallOk_of_wpProgCall_ctx hLinked hLookup hSig hWp)
theorem fnSpecAt_of_wpProgCall (hLinked : Arm64ProgLinked onExit ctx P ext stackOf flavor)
    (hLookup : ext.callConvs.lookup ccId = some cc) (hSig : callConvToCallSig? cc (stackOf sym) flavor = some sig)
    (hWp : ∀ args, spec.pre args ⊢ wpProgCall arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o) sym ccId args (spec.post args)) :
    ctx ⊢ FnSpecAt onExit (ext.symAddr sym) (V4CallSpec.toCallSpec sig spec) :=
  fnSpecAt_of_toAbiSpec hSig (abiCallOk_of_wpProgCall hLinked hLookup hSig hWp)
abbrev fnSpecAt_of_wpProgCall_noTpidr := @fnSpecAt_of_wpProgCall
theorem abiCallOk_of_wpProgCall_tpidr_ctx [∀ args, SepNoTpidr (spec.pre args)] [∀ args rets, SepNoTpidr (spec.post args rets)]
    (hLinked : Arm64ProgLinkedTpidr onExit ctx P ext stackOf flavor)
    (hLookup : ext.callConvs.lookup ccId = some cc) (hSig : callConvToCallSig? cc (stackOf sym) flavor = some sig)
    (hWp : ∀ (tp : BitVec 64) (args : List Val), (ctx ∗ spec.pre args) ⊢
      wpProgCall arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o) sym ccId args (spec.post args)) :
    AbiCallOk onExit (ext.symAddr sym) ctx (V4CallSpec.toAbiSpec cc (stackOf sym) spec) flavor := by
  rw [AbiCallOk.def_iff]; intro rb cap hsp hcap; dsimp only [V4CallSpec.toAbiSpec]
  refine reaches_elim_tpidr_discarded fun tp => ?_
  have hReach : Reaches onExit (ext.symAddr sym)
      ((ctx ∗ tpidrOwn .discarded tp) ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (ctx ∗ spec.pre (readCallConvArgs cc rb)))
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp cap ∗ spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb')) :=
    Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (Entails.trans (hWp tp _) (prog_link_sound_tpidr hLinked sym ccId _ _)))))
      (reaches_of_machCallWp hLookup hSig hsp hcap)
  refine Reaches.mono_pre (Entails.trans (sepConj_mono (sepConj_mono_left _ (Entails.of_eq (pers_dup ctx)))
    (Entails.of_eq (pers_dup (tpidrOwn .discarded tp)))) (by sep_perm)) (Reaches.frame (R := tpidrOwn .discarded tp) hReach)
theorem abiCallOk_of_wpProgCall_tpidr [∀ args, SepNoTpidr (spec.pre args)] [∀ args rets, SepNoTpidr (spec.post args rets)]
    (hLinked : Arm64ProgLinkedTpidr onExit ctx P ext stackOf flavor)
    (hLookup : ext.callConvs.lookup ccId = some cc) (hSig : callConvToCallSig? cc (stackOf sym) flavor = some sig)
    (hWp : ∀ (tp : BitVec 64) (args : List Val), spec.pre args ⊢
      wpProgCall arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o) sym ccId args (spec.post args)) :
    AbiCallOk onExit (ext.symAddr sym) ctx (V4CallSpec.toAbiSpec cc (stackOf sym) spec) flavor :=
  abiCallOk_of_wpProgCall_tpidr_ctx hLinked hLookup hSig fun tp args => Entails.trans (sepConj_elim_right ctx _) (hWp tp args)
theorem fnSpecAt_of_wpProgCall_tpidr_ctx [∀ args, SepNoTpidr (spec.pre args)] [∀ args rets, SepNoTpidr (spec.post args rets)]
    (hLinked : Arm64ProgLinkedTpidr onExit ctx P ext stackOf flavor)
    (hLookup : ext.callConvs.lookup ccId = some cc) (hSig : callConvToCallSig? cc (stackOf sym) flavor = some sig)
    (hWp : ∀ (tp : BitVec 64) (args : List Val), (ctx ∗ spec.pre args) ⊢
      wpProgCall arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o) sym ccId args (spec.post args)) :
    ctx ⊢ FnSpecAt onExit (ext.symAddr sym) (V4CallSpec.toCallSpec sig spec) :=
  fnSpecAt_of_toAbiSpec hSig (abiCallOk_of_wpProgCall_tpidr_ctx hLinked hLookup hSig hWp)
theorem fnSpecAt_of_wpProgCall_tpidr [∀ args, SepNoTpidr (spec.pre args)] [∀ args rets, SepNoTpidr (spec.post args rets)]
    (hLinked : Arm64ProgLinkedTpidr onExit ctx P ext stackOf flavor)
    (hLookup : ext.callConvs.lookup ccId = some cc) (hSig : callConvToCallSig? cc (stackOf sym) flavor = some sig)
    (hWp : ∀ (tp : BitVec 64) (args : List Val), spec.pre args ⊢
      wpProgCall arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o) sym ccId args (spec.post args)) :
    ctx ⊢ FnSpecAt onExit (ext.symAddr sym) (V4CallSpec.toCallSpec sig spec) :=
  fnSpecAt_of_toAbiSpec hSig (abiCallOk_of_wpProgCall_tpidr hLinked hLookup hSig hWp)
theorem abiCallOk_of_wpProgCall_withTpidr (hLinked : Arm64ProgLinkedTpidr onExit ctx P ext stackOf flavor)
    (hLookup : ext.callConvs.lookup ccId = some cc) (hSig : callConvToCallSig? cc (stackOf sym) flavor = some sig)
    (hPreTp : ∀ args, spec.pre args ⊢ ∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗ spec.pre args)
    (hWp : ∀ (tp : BitVec 64) (args : List Val), (ctx ∗ spec.pre args) ⊢
      wpProgCall arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o) sym ccId args (spec.post args)) :
    AbiCallOk onExit (ext.symAddr sym) ctx (V4CallSpec.toAbiSpec cc (stackOf sym) spec) flavor := by
  rw [AbiCallOk.def_iff]; intro rb cap hsp hcap; dsimp only [V4CallSpec.toAbiSpec]
  have hPull : (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre (readCallConvArgs cc rb)) ⊢
        ∃ₛ tp : BitVec 64, (ctx ∗ tpidrOwn .discarded tp) ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          (ctx ∗ spec.pre (readCallConvArgs cc rb)) := by
    refine Entails.trans (sepConj_mono (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right _ (sepConj_mono_right _ (hPreTp _)))) ?_
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_sepExists_pull _ _))) ?_
    exact Entails.trans (sepConj_mono_right _ (sepConj_sepExists_pull _ _))
      (Entails.trans (sepConj_sepExists_pull _ _) (sepExists_mono fun _ => by sep_perm))
  refine Reaches.mono_pre hPull (Reaches.exists_left fun tp => ?_)
  exact Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (Entails.trans (hWp tp _) (prog_link_sound_tpidr hLinked sym ccId _ _)))))
    (reaches_of_machCallWp hLookup hSig hsp hcap)
theorem fnSpecAt_of_wpProgCall_withTpidr (hLinked : Arm64ProgLinkedTpidr onExit ctx P ext stackOf flavor)
    (hLookup : ext.callConvs.lookup ccId = some cc) (hSig : callConvToCallSig? cc (stackOf sym) flavor = some sig)
    (hPreTp : ∀ args, spec.pre args ⊢ ∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗ spec.pre args)
    (hWp : ∀ (tp : BitVec 64) (args : List Val), (ctx ∗ spec.pre args) ⊢
      wpProgCall arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o) sym ccId args (spec.post args)) :
    ctx ⊢ FnSpecAt onExit (ext.symAddr sym) (V4CallSpec.toCallSpec sig spec) :=
  fnSpecAt_of_toAbiSpec hSig (abiCallOk_of_wpProgCall_withTpidr hLinked hLookup hSig hPreTp hWp)
end ProgLinkTheorems

/-! ## 2. Uniform `AbiCallOk` Escape-Hatch Seam -/

@[expose] def V4CallSpec.ofCallSpecExact (ccId : CallConvId) (nArgs nRets : Nat) (spec : CallSpec) : V4CallSpec SepProp :=
  mkV4GprSpec ccId nArgs nRets (fun xs => spec.pre (xs.map AbiVal.gpr)) (fun xs rs => spec.post (xs.map AbiVal.gpr) (rs.map AbiVal.gpr))

instance sepNoTpidr_ofCallSpecExact_pre (ccId : CallConvId) (nArgs nRets : Nat) (spec : CallSpec)
    [∀ xs, SepNoTpidr (spec.pre xs)] (args : List Val) : SepNoTpidr ((V4CallSpec.ofCallSpecExact ccId nArgs nRets spec).pre args) :=
  sepNoTpidr_mkV4GprSpec_pre ccId nArgs nRets _ _ args
instance sepNoTpidr_ofCallSpecExact_post (ccId : CallConvId) (nArgs nRets : Nat) (spec : CallSpec)
    [∀ xs rs, SepNoTpidr (spec.post xs rs)] (args rets : List Val) : SepNoTpidr ((V4CallSpec.ofCallSpecExact ccId nArgs nRets spec).post args rets) :=
  sepNoTpidr_mkV4GprSpec_post ccId nArgs nRets _ _ args rets

@[expose] def v4SpecExact (ccId : CallConvId) (expectedArgs : List Val)
    (preRes : SepProp) (postRes : List Val → SepProp) : V4CallSpec SepProp where
  cc := ccId; pre cArgs := ⌜cArgs = expectedArgs⌝ ∗ preRes; post _ cRets := postRes cRets

theorem matchGprList_0_elim {rets : List Val} {k : List (BitVec 64) → SepProp} :
    matchGprList 0 rets k ⊢ (⌜rets = []⌝ ∗ k []) := by
  cases rets with | nil => exact pure_sepConj_intro_left rfl (Entails.refl _) | cons _ _ => exact pure_elim False.elim

theorem matchGprList_1_elim {rets : List Val} {k : List (BitVec 64) → SepProp} :
    matchGprList 1 rets k ⊢ (∃ₛ r0 : BitVec 64, ⌜rets = [.int .w64 r0]⌝ ∗ k [r0]) := by
  cases rets with
  | nil => exact pure_elim False.elim
  | cons v rest => cases v with
    | int w x => cases w <;> try exact pure_elim False.elim
                 cases rest with
                 | nil => exact Entails.trans (pure_sepConj_intro_left rfl (Entails.refl _))
                            (sepExists_intro (fun r0 => ⌜[Val.int .w64 x] = [.int .w64 r0]⌝ ∗ k [r0]) x)
                 | cons _ _ => exact pure_elim False.elim
    | v128 _ | bool _ => exact pure_elim False.elim

theorem matchGprList_2_elim {rets : List Val} {k : List (BitVec 64) → SepProp} :
    matchGprList 2 rets k ⊢ (∃ₛ r0 : BitVec 64, ∃ₛ r1 : BitVec 64, ⌜rets = [.int .w64 r0, .int .w64 r1]⌝ ∗ k [r0, r1]) := by
  cases rets with
  | nil => exact pure_elim False.elim
  | cons v0 rest => cases v0 with
    | int w0 x0 => cases w0 <;> try exact pure_elim False.elim
                   cases rest with
                   | nil => exact pure_elim False.elim
                   | cons v1 rest' => cases v1 with
                     | int w1 x1 => cases w1 <;> try exact pure_elim False.elim
                                    cases rest' with
                                    | nil => refine Entails.trans ?_ (sepExists_intro _ x0)
                                             refine Entails.trans ?_ (sepExists_intro _ x1)
                                             exact pure_sepConj_intro_left rfl (Entails.refl _)
                                    | cons _ _ => exact pure_elim False.elim
                     | v128 _ | bool _ => exact pure_elim False.elim
    | v128 _ | bool _ => exact pure_elim False.elim

private theorem matchGprList_map_int64 (xs : List (BitVec 64)) (k : List (BitVec 64) → SepProp) :
    matchGprList xs.length (xs.map (Val.int .w64)) k = k xs := by
  induction xs generalizing k with | nil => rfl | cons x rest ih => exact ih (fun vs => k (x :: vs))

/-- Reduce `matchGprList n (xs.map (Val.int .w64)) k` to `k xs` given `xs.length = n`. -/
theorem matchGprList_map_int64_eq {n : Nat} {xs : List (BitVec 64)} (hLen : xs.length = n)
    (k : List (BitVec 64) → SepProp) :
    matchGprList n (xs.map (Val.int .w64)) k = k xs := by
  subst hLen; exact matchGprList_map_int64 xs k

@[expose] def aapcs64GprVals : Nat → MachineRegs → List (BitVec 64)
  | 0, _ => [] | 1, rb => [rb.x0] | 2, rb => [rb.x0, rb.x1] | 3, rb => [rb.x0, rb.x1, rb.x2]
  | 4, rb => [rb.x0, rb.x1, rb.x2, rb.x3] | 5, rb => [rb.x0, rb.x1, rb.x2, rb.x3, rb.x4]
  | 6, rb => [rb.x0, rb.x1, rb.x2, rb.x3, rb.x4, rb.x5] | 7, rb => [rb.x0, rb.x1, rb.x2, rb.x3, rb.x4, rb.x5, rb.x6]
  | _, rb => [rb.x0, rb.x1, rb.x2, rb.x3, rb.x4, rb.x5, rb.x6, rb.x7]

private theorem matchGprList_aapcs64GprVals (n : Nat) (hn : n ≤ 8) (rb : MachineRegs) (k : List (BitVec 64) → SepProp) :
    matchGprList n ((aapcs64GprLocs n).map (Arm64Loc.readMachineRegs rb)) k = k (aapcs64GprVals n rb) := by
  match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => rfl

private theorem readRegLoc_gprs_eq (n : Nat) (hn : n ≤ 8) (rb : MachineRegs) :
    (RegLoc.gprs n).map (fun r => r.read rb) = (aapcs64GprVals n rb).map AbiVal.gpr := by
  match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => rfl

private theorem aapcs64_match_args (nArgs nRets : Nat) (hA : nArgs ≤ 8) (rb : MachineRegs) (k : List (BitVec 64) → SepProp) :
    matchGprList nArgs (readCallConvArgs (aapcs64CallConv nArgs nRets 0 0 false) rb) k = k (aapcs64GprVals nArgs rb) := by
  dsimp only [readCallConvArgs, aapcs64CallConv, mkArm64CallConv, aapcs64VecLocs, List.take_zero]
  simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]; exact matchGprList_aapcs64GprVals nArgs hA rb k

private theorem aapcs64_match_rets (nArgs nRets : Nat) (hR : nRets ≤ 8) (rb : MachineRegs) (k : List (BitVec 64) → SepProp) :
    matchGprList nRets (readCallConvRets (aapcs64CallConv nArgs nRets 0 0 false) rb) k = k (aapcs64GprVals nRets rb) := by
  dsimp only [readCallConvRets, aapcs64CallConv, mkArm64CallConv, aapcs64VecLocs, List.take_zero]
  simp only [List.append_nil]; exact matchGprList_aapcs64GprVals nRets hR rb k

private theorem wpProgCall_unpack_gprList {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    {P : MidProg} {ext : Arm64EnvCtx} {tp : BitVec 64} {sym : SymId} {ccId : CallConvId}
    {nRets : Nat} {preFn : List (BitVec 64) → SepProp}
    {postFn : List (BitVec 64) → List (BitVec 64) → SepProp}
    (n : Nat) (vs : List Val) (acc : List (BitVec 64))
    (hBody : ∀ xs : List (BitVec 64), xs.length = acc.length + n → (ctx ∗ preFn xs) ⊢
      wpProgCall arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o) sym ccId
        (xs.map (Val.int .w64)) (fun rets => matchGprList nRets rets (postFn xs))) :
    (ctx ∗ matchGprList n vs (fun rest => preFn (acc ++ rest))) ⊢
      wpProgCall arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o) sym ccId
        (acc.map (Val.int .w64) ++ vs)
        (fun rets => matchGprList n vs (fun rest => matchGprList nRets rets (postFn (acc ++ rest)))) := by
  induction n generalizing vs acc with
  | zero => cases vs with
    | nil => simp only [matchGprList, List.append_nil]; exact hBody acc (by omega)
    | cons _ _ => dsimp only [matchGprList]; rw [sepConj_comm]; exact pure_sepConj_elim_left False.elim
  | succ n ih => cases vs with
    | nil => dsimp only [matchGprList]; rw [sepConj_comm]; exact pure_sepConj_elim_left False.elim
    | cons v tl => cases v with
      | int w x =>
          cases w <;> try (dsimp only [matchGprList]; rw [sepConj_comm]; exact pure_sepConj_elim_left False.elim)
          dsimp only [matchGprList]
          rw [show acc.map (Val.int .w64) ++ (.int .w64 x :: tl) = (acc ++ [x]).map (Val.int .w64) ++ tl by simp]
          have h1 : (fun rest => preFn (acc ++ x :: rest)) = (fun rest => preFn ((acc ++ [x]) ++ rest)) := by funext _; simp
          have h2 : (fun rets => matchGprList n tl (fun rest => matchGprList nRets rets (postFn (acc ++ x :: rest)))) =
              (fun rets => matchGprList n tl (fun rest => matchGprList nRets rets (postFn ((acc ++ [x]) ++ rest)))) := by
            funext _; congr 1; funext _; simp
          rw [h1, h2]; exact ih tl (acc ++ [x]) (fun xs hLen => hBody xs (by simp at hLen ⊢; omega))
      | v128 _ | bool _ => dsimp only [matchGprList]; rw [sepConj_comm]; exact pure_sepConj_elim_left False.elim

theorem abiCallOk_of_wpProgCall_gpr {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {P : MidProg} {ext : Arm64EnvCtx} {tp : BitVec 64} {stackOf : SymId → Nat} {flavor : AbiFlavor}
    {sym : SymId} {ccId : CallConvId} {nArgs nRets : Nat} {abiSpec : AbiSpec}
    (hLinked : Arm64ProgLinked onExit ctx P ext stackOf flavor)
    (hLookup : ext.callConvs.lookup ccId = some (aapcs64CallConv nArgs nRets 0 0 false))
    (hStack : stackOf sym ≤ abiSpec.stackNeed)
    (preFn : List (BitVec 64) → SepProp) (postFn : List (BitVec 64) → List (BitVec 64) → SepProp)
    (hPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ preFn (aapcs64GprVals nArgs rb))
    (hPost : ∀ rb rb' : MachineRegs, postFn (aapcs64GprVals nArgs rb) (aapcs64GprVals nRets rb') ⊢ abiSpec.post rb rb')
    (hWp : ∀ xs : List (BitVec 64), xs.length = nArgs → (ctx ∗ preFn xs) ⊢
      wpProgCall arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o) sym ccId
        (xs.map (Val.int .w64)) (fun rets => matchGprList nRets rets (postFn xs)))
    (hA : nArgs ≤ 8 := by omega) (hR : nRets ≤ 8 := by omega) :
    AbiCallOk onExit (ext.symAddr sym) ctx abiSpec flavor := by
  let v4Spec := mkV4GprSpec ccId nArgs nRets preFn postFn
  have hCore := abiCallOk_of_wpProgCall_ctx (spec := v4Spec) hLinked hLookup
    (callConvToCallSig?_aapcs64C nArgs nRets (stackOf sym) flavor hA hR) fun args => by
    simpa [v4Spec, mkV4GprSpec] using
      wpProgCall_unpack_gprList nArgs args [] (fun xs hLen => hWp xs (by simpa using hLen))
  rw [AbiCallOk.def_iff] at hCore ⊢; intro rb cap hsp hcap
  refine Reaches.conseq (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (by
      dsimp only [V4CallSpec.toAbiSpec, v4Spec, mkV4GprSpec]; rw [aapcs64_match_args nArgs nRets hA rb]; exact hPre rb))))
    (fun pc' => sepConj_mono_right _ (sepExists_elim fun rb' => by
      refine Entails.trans ?_ (sepExists_intro _ rb')
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
      dsimp only [V4CallSpec.toAbiSpec, v4Spec, mkV4GprSpec]
      rw [aapcs64_match_args nArgs nRets hA rb, aapcs64_match_rets nArgs nRets hR rb']; exact hPost rb rb'))
    (hCore rb cap hsp (Nat.le_trans hStack hcap))

theorem fnSpecAt_of_wpProgCall_gpr {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {P : MidProg} {ext : Arm64EnvCtx} {tp : BitVec 64} {stackOf : SymId → Nat} {flavor : AbiFlavor}
    {sym : SymId} {ccId : CallConvId} {nArgs nRets : Nat}
    (hLinked : Arm64ProgLinked onExit ctx P ext stackOf flavor)
    (hLookup : ext.callConvs.lookup ccId = some (aapcs64CallConv nArgs nRets 0 0 false))
    (preFn : List (BitVec 64) → SepProp) (postFn : List (BitVec 64) → List (BitVec 64) → SepProp)
    (hWp : ∀ xs : List (BitVec 64), xs.length = nArgs → (ctx ∗ preFn xs) ⊢
      wpProgCall arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o) sym ccId
        (xs.map (Val.int .w64)) (fun rets => matchGprList nRets rets (postFn xs)))
    (hA : nArgs ≤ 8 := by omega) (hR : nRets ≤ 8 := by omega) :
    ctx ⊢ FnSpecAt onExit (ext.symAddr sym)
      (V4CallSpec.toCallSpec (CallSig.c nArgs nRets (stackOf sym) flavor) (mkV4GprSpec ccId nArgs nRets preFn postFn)) :=
  fnSpecAt_of_toAbiSpec (callConvToCallSig?_aapcs64C nArgs nRets (stackOf sym) flavor hA hR)
    (abiCallOk_of_wpProgCall_gpr (abiSpec := V4CallSpec.toAbiSpec
      (aapcs64CallConv nArgs nRets 0 0 false) (stackOf sym) (mkV4GprSpec ccId nArgs nRets preFn postFn))
      hLinked hLookup (Nat.le_refl _) preFn postFn
      (fun rb => by dsimp only [V4CallSpec.toAbiSpec, mkV4GprSpec]; rw [aapcs64_match_args nArgs nRets hA rb]; exact Entails.refl _)
      (fun rb rb' => by dsimp only [V4CallSpec.toAbiSpec, mkV4GprSpec]; rw [aapcs64_match_args nArgs nRets hA rb, aapcs64_match_rets nArgs nRets hR rb']; exact Entails.refl _)
      hWp hA hR)

theorem abiCallOk_bupd_pre {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {spec : AbiSpec} {flavor : AbiFlavor} (hok : AbiCallOk onExit entry ctx spec flavor) :
    AbiCallOk onExit entry ctx { spec with pre := fun rb => |==> spec.pre rb } flavor := by
  rw [AbiCallOk.def_iff] at hok ⊢; intro rb cap hsp hle
  refine Reaches.bupd_left (Q := ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre rb) ?_ (hok rb cap hsp hle)
  exact Entails.trans (sepConj_mono_right ctx (Entails.trans (sepConj_mono_right (regsOwn rb)
    (AtomSep.bupd_frame_l (StackBelow rb.sp cap) (spec.pre rb))) (AtomSep.bupd_frame_l _ _))) (AtomSep.bupd_frame_l _ _)

section UniformSeam
variable {onExit : ProcessOutcome → Prop} {entry addr : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}

theorem fnSpecAt_ofCallSpecExact {ccId : CallConvId} {nArgs nRets sn stackNeed : Nat} {spec : CallSpec}
    (hSigEq : spec.sig = CallSig.c nArgs nRets sn flavor) (hStack : sn ≤ stackNeed)
    (hFn : ctx ⊢ FnSpecAt onExit addr spec) (hA : nArgs ≤ 8 := by omega) (hR : nRets ≤ 8 := by omega) :
    ctx ⊢ FnSpecAt onExit addr
      (V4CallSpec.toCallSpec (CallSig.c nArgs nRets stackNeed flavor) (V4CallSpec.ofCallSpecExact ccId nArgs nRets spec)) := by
  have hAbi : AbiCallOk onExit addr ctx spec.toAbiSpec flavor := by have h0 := abiCallOk_of_fnSpecAt hFn; rw [hSigEq] at h0; exact h0
  refine fnSpecAt_of_abiCallOk_v4 (cc := aapcs64CallConv nArgs nRets 0 0 false)
    (callConvToCallSig?_aapcs64C nArgs nRets stackNeed flavor hA hR)
    (by dsimp only [CallSpec.toAbiSpec]; rw [hSigEq]; exact hStack)
    (fun rb => by
      dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, CallSpec.toAbiSpec, CallSig.readArgs]
      rw [hSigEq, aapcs64_match_args nArgs nRets hA rb]; dsimp only [CallSig.c]; rw [readRegLoc_gprs_eq nArgs hA rb]; exact Entails.refl _)
    (fun rb rb' => by
      dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, CallSpec.toAbiSpec, CallSig.readArgs, CallSig.readRets]
      rw [hSigEq, aapcs64_match_args nArgs nRets hA rb, aapcs64_match_rets nArgs nRets hR rb']
      dsimp only [CallSig.c]; rw [readRegLoc_gprs_eq nArgs hA rb, readRegLoc_gprs_eq nRets hR rb']; exact Entails.refl _) hAbi

theorem fnSpecAt_of_abiCallOk_seam {cc : CallConv Arm64Loc} {stackNeed : Nat} {sig : CallSig}
    {abiSpec : AbiSpec} {v4Spec : V4CallSpec SepProp}
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig) (hStack : abiSpec.stackNeed ≤ stackNeed)
    (hPre : ∀ rb : MachineRegs, v4Spec.pre (readCallConvArgs cc rb) ⊢ abiSpec.pre rb)
    (hPost : ∀ rb rb' : MachineRegs, CalleeSavedPreservedFor flavor rb rb' →
      abiSpec.post rb rb' ⊢ v4Spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb'))
    (hOk : AbiCallOk onExit entry ctx abiSpec flavor) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig v4Spec) :=
  fnSpecAt_of_toAbiSpec hSig (by
    rw [AbiCallOk.def_iff] at hOk ⊢; intro rb cap hsp hcap; dsimp only [V4CallSpec.toAbiSpec]
    exact Reaches.conseq (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hPre rb))))
      (fun pc' => sepConj_mono_right _ (sepExists_mono fun rb' =>
        pure_sepConj_elim_left fun hcs => pure_sepConj_intro_left hcs (sepConj_mono_right _ (sepConj_mono_right _ (hPost rb rb' hcs)))))
      (hOk rb cap hsp (Nat.le_trans hStack hcap)))

theorem abiCallOk_seam_fnSpecAt {cc : CallConv Arm64Loc} {stackNeed : Nat} {sig : CallSig}
    {abiSpec : AbiSpec} {v4Spec : V4CallSpec SepProp}
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig) (hStack : abiSpec.stackNeed ≤ stackNeed)
    (hPre : ∀ rb : MachineRegs, v4Spec.pre (readCallConvArgs cc rb) ⊢ abiSpec.pre rb)
    (hPost : ∀ rb rb' : MachineRegs, abiSpec.post rb rb' ⊢ v4Spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb'))
    (hOk : AbiCallOk onExit entry ctx abiSpec flavor) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig v4Spec) :=
  fnSpecAt_of_abiCallOk_seam hSig hStack hPre (fun rb rb' _ => hPost rb rb') hOk

theorem fnSpecAt_v4CallSpecRet1_seam {ccId : CallConvId} {nArgs stackNeed : Nat} {abiSpec : AbiSpec}
    {pre : List (BitVec 64) → SepProp} {post : List (BitVec 64) → BitVec 64 → SepProp}
    (hStack : abiSpec.stackNeed ≤ stackNeed)
    (hPre : ∀ rb : MachineRegs, pre (aapcs64GprVals nArgs rb) ⊢ abiSpec.pre rb)
    (hPost : ∀ rb rb' : MachineRegs, abiSpec.post rb rb' ⊢ post (aapcs64GprVals nArgs rb) rb'.x0)
    (hOk : AbiCallOk onExit entry ctx abiSpec flavor) (hA : nArgs ≤ 8 := by omega) :
    ctx ⊢ FnSpecAt onExit entry
      (V4CallSpec.toCallSpec (CallSig.c nArgs 1 stackNeed flavor)
        (mkV4GprSpec ccId nArgs 1 pre (fun xs rs => match rs with | [r0] => post xs r0 | _ => ⌜False⌝))) :=
  fnSpecAt_of_abiCallOk_seam (cc := aapcs64CallConv nArgs 1 0 0 false)
    (callConvToCallSig?_aapcs64C nArgs 1 stackNeed flavor hA (by omega)) hStack
    (fun rb => by dsimp only [mkV4GprSpec]; rw [aapcs64_match_args nArgs 1 hA rb]; exact hPre rb)
    (fun rb rb' _ => by dsimp only [mkV4GprSpec]; rw [aapcs64_match_args nArgs 1 hA rb, aapcs64_match_rets nArgs 1 (by omega) rb']; exact hPost rb rb') hOk

theorem fnSpecAt_v4SpecExact_of_abiCallOk {cc : CallConv Arm64Loc} {stackNeed : Nat} {sig : CallSig}
    {ccId : CallConvId} {abi : AbiSpec} {expectedArgs : List Val} {preRes : SepProp} {postRes : List Val → SepProp}
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig) (hStack : abi.stackNeed ≤ stackNeed) (hOk : AbiCallOk onExit entry ctx abi flavor)
    (hPre : ∀ rb : MachineRegs, readCallConvArgs cc rb = expectedArgs → preRes ⊢ abi.pre rb)
    (hPost : ∀ rb rb' : MachineRegs, abi.post rb rb' ⊢ postRes (readCallConvRets cc rb')) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig (v4SpecExact ccId expectedArgs preRes postRes)) :=
  abiCallOk_seam_fnSpecAt hSig hStack (fun rb => pure_sepConj_elim_left fun hEq => hPre rb hEq) hPost hOk
theorem fnSpecAt_v4SpecExact_of_abiCallOk_bupd {cc : CallConv Arm64Loc} {stackNeed : Nat} {sig : CallSig}
    {ccId : CallConvId} {abi : AbiSpec} {expectedArgs : List Val} {preRes : SepProp} {postRes : List Val → SepProp}
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig) (hStack : abi.stackNeed ≤ stackNeed) (hOk : AbiCallOk onExit entry ctx abi flavor)
    (hPre : ∀ rb : MachineRegs, readCallConvArgs cc rb = expectedArgs → preRes ⊢ abi.pre rb)
    (hPost : ∀ rb rb' : MachineRegs, abi.post rb rb' ⊢ postRes (readCallConvRets cc rb')) :
    ctx ⊢ FnSpecAt onExit entry
      (V4CallSpec.toCallSpec sig { v4SpecExact ccId expectedArgs preRes postRes with pre := fun cArgs => ⌜cArgs = expectedArgs⌝ ∗ (|==> preRes) }) :=
  abiCallOk_seam_fnSpecAt (abiSpec := { abi with pre := fun rb => |==> abi.pre rb }) hSig hStack
    (fun rb => pure_sepConj_elim_left fun hEq => AtomSep.bupd_mono (hPre rb hEq)) hPost (abiCallOk_bupd_pre hOk)
end UniformSeam

section ExtCalls
variable {onExit : ProcessOutcome → Prop} {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
  {ab : AllocaId → BitVec 64} {sym : SymId} {cc : CallConvId} {argVars : List VarId} {rest : List Op}
  {env : List Val} {k : List Val → SepProp} {nArgs : Nat}
  {preFn : List (BitVec 64) → SepProp} {postFn : List (BitVec 64) → List (BitVec 64) → SepProp}
  {xs : List (BitVec 64)} {Pre F : SepProp}

/-- Concrete-`AtomSep` external `Op.call` stepper (zero `IpmLogic.Entails`/`sepConj` leakage). -/
theorem arm64WpProgOps_call_ext {spec : V4CallSpec SepProp}
    (hNone : P.fns sym = none) (hExt : ext.calls sym cc spec)
    (hPre : Pre ⊢ spec.pre (envGetList env argVars) ∗ F)
    (hCont : ∀ rets : List Val, (spec.post (envGetList env argVars) rets ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext cfg ab (fun o _ => onExit o) rest (rets.reverse ++ env) k) :
    Pre ⊢ wpOps (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext cfg ab (fun o _ => onExit o) (.call sym cc argVars :: rest) env k :=
  wpProgOps_call_ext (A := arm64V4Arch) (lm := .erased) hNone hExt hPre hCont

/-- Concrete-`AtomSep` `bupd`-precondition external `Op.call` stepper. -/
theorem arm64WpProgOps_call_ext_bupd {spec : V4CallSpec SepProp}
    (hNone : P.fns sym = none) (hExt : ext.calls sym cc spec)
    (hPre : Pre ⊢ |==> (spec.pre (envGetList env argVars) ∗ F))
    (hCont : ∀ rets : List Val, (spec.post (envGetList env argVars) rets ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext cfg ab (fun o _ => onExit o) rest (rets.reverse ++ env) k) :
    Pre ⊢ wpOps (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext cfg ab (fun o _ => onExit o) (.call sym cc argVars :: rest) env k :=
  wpProgOps_call_ext_bupd (A := arm64V4Arch) (lm := .erased) hNone hExt hPre hCont

/-- Concrete-`AtomSep` external `Term.tailCall` stepper. -/
theorem arm64WpProgTerm_tailCall_ext {blkId : BlockId} {jump : BlockId → List Val → SepProp}
    {post tailPost : List Val → SepProp} {spec : V4CallSpec SepProp}
    (hNone : P.fns sym = none) (hExt : ext.calls sym cc spec)
    (hPre : Pre ⊢ spec.pre (envGetList env argVars) ∗ F)
    (hCont : ∀ rets : List Val, (spec.post (envGetList env argVars) rets ∗ F) ⊢ tailPost rets) :
    Pre ⊢ wpTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext blkId jump post tailPost (.tailCall sym cc argVars) env :=
  wpProgTerm_tailCall_ext (A := arm64V4Arch) (lm := .erased) hNone hExt hPre hCont

/-- Concrete-`AtomSep` frame-free (`F = emp`) external `Term.tailCall` stepper. -/
theorem arm64WpProgTerm_tailCall_ext_noFrame {blkId : BlockId} {jump : BlockId → List Val → SepProp}
    {post tailPost : List Val → SepProp} {spec : V4CallSpec SepProp}
    (hNone : P.fns sym = none) (hExt : ext.calls sym cc spec)
    (hPre : Pre ⊢ spec.pre (envGetList env argVars))
    (hCont : ∀ rets : List Val, spec.post (envGetList env argVars) rets ⊢ tailPost rets) :
    Pre ⊢ wpTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext blkId jump post tailPost (.tailCall sym cc argVars) env :=
  wpProgTerm_tailCall_ext_noFrame (A := arm64V4Arch) (lm := .erased) hNone hExt hPre hCont

/-- Concrete-`AtomSep` external `Term.tailCall` stepper when `spec.pre (envGetList env argVars) = emp`. -/
theorem arm64WpProgTerm_tailCall_ext_empPre {blkId : BlockId} {jump : BlockId → List Val → SepProp}
    {post tailPost : List Val → SepProp} {spec : V4CallSpec SepProp}
    (hNone : P.fns sym = none) (hExt : ext.calls sym cc spec)
    (hCont : ∀ rets : List Val, (spec.post (envGetList env argVars) rets ∗ Pre) ⊢ tailPost rets)
    (hEmp : spec.pre (envGetList env argVars) = emp := by rfl) :
    Pre ⊢ wpTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext blkId jump post tailPost (.tailCall sym cc argVars) env :=
  wpProgTerm_tailCall_ext_empPre (A := arm64V4Arch) (lm := .erased) hNone hExt hCont hEmp

/-- Concrete-`AtomSep` `bupd`-precondition external `Term.tailCall` stepper. -/
theorem arm64WpProgTerm_tailCall_ext_bupd {blkId : BlockId} {jump : BlockId → List Val → SepProp}
    {post tailPost : List Val → SepProp} {spec : V4CallSpec SepProp}
    (hNone : P.fns sym = none) (hExt : ext.calls sym cc spec)
    (hPre : Pre ⊢ |==> (spec.pre (envGetList env argVars) ∗ F))
    (hCont : ∀ rets : List Val, (spec.post (envGetList env argVars) rets ∗ F) ⊢ tailPost rets) :
    Pre ⊢ wpTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext blkId jump post tailPost (.tailCall sym cc argVars) env :=
  wpProgTerm_tailCall_ext_bupd (A := arm64V4Arch) (lm := .erased) hNone hExt hPre hCont

theorem wpProgOps_call_ext_gpr1 (hNone : P.fns sym = none) (hExt : ext.calls sym cc (mkV4GprSpec cc nArgs 1 preFn postFn))
    (hArgs : envGetList env argVars = xs.map (Val.int .w64)) (hLen : xs.length = nArgs) (hPre : Pre ⊢ (preFn xs ∗ F))
    (hCont : ∀ r0 : BitVec 64, (postFn xs [r0] ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext cfg ab (fun o _ => onExit o) rest (.int .w64 r0 :: env) k) :
    Pre ⊢ wpOps (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext cfg ab (fun o _ => onExit o) (.call sym cc argVars :: rest) env k := by
  refine wpProgOps_call_ext (A := arm64V4Arch) (lm := .erased) (F := F) (spec := mkV4GprSpec cc nArgs 1 preFn postFn) hNone hExt ?_ ?_
  · dsimp only [mkV4GprSpec]; rw [hArgs, ← hLen, matchGprList_map_int64]; exact hPre
  · intro rets; dsimp only [mkV4GprSpec]; rw [hArgs, ← hLen, matchGprList_map_int64]
    refine Entails.trans (sepConj_mono_left F matchGprList_1_elim) ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun r0 => ?_; rw [sepConj_assoc]; exact pure_sepConj_elim_left fun hEq => by subst hEq; exact hCont r0

/-- Concrete-`AtomSep` `bupd`-precondition 1-GPR-return external call stepper. -/
theorem wpProgOps_call_ext_gpr1_bupd (hNone : P.fns sym = none) (hExt : ext.calls sym cc (mkV4GprSpec cc nArgs 1 preFn postFn))
    (hArgs : envGetList env argVars = xs.map (Val.int .w64)) (hLen : xs.length = nArgs) (hPre : Pre ⊢ |==> (preFn xs ∗ F))
    (hCont : ∀ r0 : BitVec 64, (postFn xs [r0] ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext cfg ab (fun o _ => onExit o) rest (.int .w64 r0 :: env) k) :
    Pre ⊢ wpOps (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext cfg ab (fun o _ => onExit o) (.call sym cc argVars :: rest) env k := by
  refine wpProgOps_call_ext_bupd (A := arm64V4Arch) (lm := .erased) (F := F) (spec := mkV4GprSpec cc nArgs 1 preFn postFn) hNone hExt ?_ ?_
  · dsimp only [mkV4GprSpec]; rw [hArgs, ← hLen, matchGprList_map_int64]; exact hPre
  · intro rets; dsimp only [mkV4GprSpec]; rw [hArgs, ← hLen, matchGprList_map_int64]
    refine Entails.trans (sepConj_mono_left F matchGprList_1_elim) ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun r0 => ?_; rw [sepConj_assoc]; exact pure_sepConj_elim_left fun hEq => by subst hEq; exact hCont r0

theorem wpProgOps_call_ext_gpr0 (hNone : P.fns sym = none) (hExt : ext.calls sym cc (mkV4GprSpec cc nArgs 0 preFn postFn))
    (hArgs : envGetList env argVars = xs.map (Val.int .w64)) (hLen : xs.length = nArgs) (hPre : Pre ⊢ (preFn xs ∗ F))
    (hCont : (postFn xs [] ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext cfg ab (fun o _ => onExit o) rest env k) :
    Pre ⊢ wpOps (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext cfg ab (fun o _ => onExit o) (.call sym cc argVars :: rest) env k := by
  refine wpProgOps_call_ext (A := arm64V4Arch) (lm := .erased) (F := F) (spec := mkV4GprSpec cc nArgs 0 preFn postFn) hNone hExt ?_ ?_
  · dsimp only [mkV4GprSpec]; rw [hArgs, ← hLen, matchGprList_map_int64]; exact hPre
  · intro rets; dsimp only [mkV4GprSpec]; rw [hArgs, ← hLen, matchGprList_map_int64]
    refine Entails.trans (sepConj_mono_left F matchGprList_0_elim) ?_; rw [sepConj_assoc]; exact pure_sepConj_elim_left fun hEq => by subst hEq; exact hCont

/-- Concrete-`AtomSep` `bupd`-precondition void (0-GPR-return) external call stepper. -/
theorem wpProgOps_call_ext_gpr0_bupd (hNone : P.fns sym = none) (hExt : ext.calls sym cc (mkV4GprSpec cc nArgs 0 preFn postFn))
    (hArgs : envGetList env argVars = xs.map (Val.int .w64)) (hLen : xs.length = nArgs) (hPre : Pre ⊢ |==> (preFn xs ∗ F))
    (hCont : (postFn xs [] ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext cfg ab (fun o _ => onExit o) rest env k) :
    Pre ⊢ wpOps (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext cfg ab (fun o _ => onExit o) (.call sym cc argVars :: rest) env k := by
  refine wpProgOps_call_ext_bupd (A := arm64V4Arch) (lm := .erased) (F := F) (spec := mkV4GprSpec cc nArgs 0 preFn postFn) hNone hExt ?_ ?_
  · dsimp only [mkV4GprSpec]; rw [hArgs, ← hLen, matchGprList_map_int64]; exact hPre
  · intro rets; dsimp only [mkV4GprSpec]; rw [hArgs, ← hLen, matchGprList_map_int64]
    refine Entails.trans (sepConj_mono_left F matchGprList_0_elim) ?_; rw [sepConj_assoc]; exact pure_sepConj_elim_left fun hEq => by subst hEq; exact hCont

theorem wpProgTerm_tailCall_ext_gpr1 {blkId : BlockId} {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    (hNone : P.fns sym = none) (hExt : ext.calls sym cc (mkV4GprSpec cc nArgs 1 preFn postFn))
    (hArgs : envGetList env argVars = xs.map (Val.int .w64)) (hLen : xs.length = nArgs) (hPre : Pre ⊢ (preFn xs ∗ F))
    (hCont : ∀ r0 : BitVec 64, (postFn xs [r0] ∗ F) ⊢ tailPost [.int .w64 r0]) :
    Pre ⊢ wpTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext blkId jump post tailPost (.tailCall sym cc argVars) env := by
  refine wpProgTerm_tailCall_ext (A := arm64V4Arch) (lm := .erased) (F := F) (spec := mkV4GprSpec cc nArgs 1 preFn postFn) hNone hExt ?_ ?_
  · dsimp only [mkV4GprSpec]; rw [hArgs, ← hLen, matchGprList_map_int64]; exact hPre
  · intro rets; dsimp only [mkV4GprSpec]; rw [hArgs, ← hLen, matchGprList_map_int64]
    refine Entails.trans (sepConj_mono_left F matchGprList_1_elim) ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun r0 => ?_; rw [sepConj_assoc]; exact pure_sepConj_elim_left fun hEq => by subst hEq; exact hCont r0

/-- Concrete-`AtomSep` `bupd`-precondition 1-GPR-return external tail-call stepper. -/
theorem wpProgTerm_tailCall_ext_gpr1_bupd {blkId : BlockId} {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    (hNone : P.fns sym = none) (hExt : ext.calls sym cc (mkV4GprSpec cc nArgs 1 preFn postFn))
    (hArgs : envGetList env argVars = xs.map (Val.int .w64)) (hLen : xs.length = nArgs) (hPre : Pre ⊢ |==> (preFn xs ∗ F))
    (hCont : ∀ r0 : BitVec 64, (postFn xs [r0] ∗ F) ⊢ tailPost [.int .w64 r0]) :
    Pre ⊢ wpTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext blkId jump post tailPost (.tailCall sym cc argVars) env := by
  refine wpProgTerm_tailCall_ext_bupd (A := arm64V4Arch) (lm := .erased) (F := F) (spec := mkV4GprSpec cc nArgs 1 preFn postFn) hNone hExt ?_ ?_
  · dsimp only [mkV4GprSpec]; rw [hArgs, ← hLen, matchGprList_map_int64]; exact hPre
  · intro rets; dsimp only [mkV4GprSpec]; rw [hArgs, ← hLen, matchGprList_map_int64]
    refine Entails.trans (sepConj_mono_left F matchGprList_1_elim) ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun r0 => ?_; rw [sepConj_assoc]; exact pure_sepConj_elim_left fun hEq => by subst hEq; exact hCont r0

/-- Concrete-`AtomSep` 2-GPR-return (`x0, x1`) external call stepper. -/
theorem wpProgOps_call_ext_gpr2 (hNone : P.fns sym = none) (hExt : ext.calls sym cc (mkV4GprSpec cc nArgs 2 preFn postFn))
    (hArgs : envGetList env argVars = xs.map (Val.int .w64)) (hLen : xs.length = nArgs) (hPre : Pre ⊢ (preFn xs ∗ F))
    (hCont : ∀ r0 r1 : BitVec 64, (postFn xs [r0, r1] ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext cfg ab (fun o _ => onExit o) rest (.int .w64 r1 :: .int .w64 r0 :: env) k) :
    Pre ⊢ wpOps (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext cfg ab (fun o _ => onExit o) (.call sym cc argVars :: rest) env k := by
  refine wpProgOps_call_ext (A := arm64V4Arch) (lm := .erased) (F := F) (spec := mkV4GprSpec cc nArgs 2 preFn postFn) hNone hExt ?_ ?_
  · dsimp only [mkV4GprSpec]; rw [hArgs, ← hLen, matchGprList_map_int64]; exact hPre
  · intro rets; dsimp only [mkV4GprSpec]; rw [hArgs, ← hLen, matchGprList_map_int64]
    refine Entails.trans (sepConj_mono_left F matchGprList_2_elim) ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun r0 => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun r1 => ?_
    rw [sepConj_assoc]; exact pure_sepConj_elim_left fun hEq => by subst hEq; exact hCont r0 r1

/-- Concrete-`AtomSep` `bupd`-precondition 2-GPR-return (`x0, x1`) external call stepper. -/
theorem wpProgOps_call_ext_gpr2_bupd (hNone : P.fns sym = none) (hExt : ext.calls sym cc (mkV4GprSpec cc nArgs 2 preFn postFn))
    (hArgs : envGetList env argVars = xs.map (Val.int .w64)) (hLen : xs.length = nArgs) (hPre : Pre ⊢ |==> (preFn xs ∗ F))
    (hCont : ∀ r0 r1 : BitVec 64, (postFn xs [r0, r1] ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext cfg ab (fun o _ => onExit o) rest (.int .w64 r1 :: .int .w64 r0 :: env) k) :
    Pre ⊢ wpOps (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext cfg ab (fun o _ => onExit o) (.call sym cc argVars :: rest) env k := by
  refine wpProgOps_call_ext_bupd (A := arm64V4Arch) (lm := .erased) (F := F) (spec := mkV4GprSpec cc nArgs 2 preFn postFn) hNone hExt ?_ ?_
  · dsimp only [mkV4GprSpec]; rw [hArgs, ← hLen, matchGprList_map_int64]; exact hPre
  · intro rets; dsimp only [mkV4GprSpec]; rw [hArgs, ← hLen, matchGprList_map_int64]
    refine Entails.trans (sepConj_mono_left F matchGprList_2_elim) ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun r0 => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun r1 => ?_
    rw [sepConj_assoc]; exact pure_sepConj_elim_left fun hEq => by subst hEq; exact hCont r0 r1

/-- Concrete-`AtomSep` 0-GPR-return external tail-call stepper. -/
theorem wpProgTerm_tailCall_ext_gpr0 {blkId : BlockId} {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    (hNone : P.fns sym = none) (hExt : ext.calls sym cc (mkV4GprSpec cc nArgs 0 preFn postFn))
    (hArgs : envGetList env argVars = xs.map (Val.int .w64)) (hLen : xs.length = nArgs) (hPre : Pre ⊢ (preFn xs ∗ F))
    (hCont : (postFn xs [] ∗ F) ⊢ tailPost []) :
    Pre ⊢ wpTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext blkId jump post tailPost (.tailCall sym cc argVars) env := by
  refine wpProgTerm_tailCall_ext (A := arm64V4Arch) (lm := .erased) (F := F) (spec := mkV4GprSpec cc nArgs 0 preFn postFn) hNone hExt ?_ ?_
  · dsimp only [mkV4GprSpec]; rw [hArgs, ← hLen, matchGprList_map_int64]; exact hPre
  · intro rets; dsimp only [mkV4GprSpec]; rw [hArgs, ← hLen, matchGprList_map_int64]
    refine Entails.trans (sepConj_mono_left F matchGprList_0_elim) ?_
    rw [sepConj_assoc]; exact pure_sepConj_elim_left fun hEq => by subst hEq; exact hCont

/-- Concrete-`AtomSep` `bupd`-precondition 0-GPR-return external tail-call stepper. -/
theorem wpProgTerm_tailCall_ext_gpr0_bupd {blkId : BlockId} {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    (hNone : P.fns sym = none) (hExt : ext.calls sym cc (mkV4GprSpec cc nArgs 0 preFn postFn))
    (hArgs : envGetList env argVars = xs.map (Val.int .w64)) (hLen : xs.length = nArgs) (hPre : Pre ⊢ |==> (preFn xs ∗ F))
    (hCont : (postFn xs [] ∗ F) ⊢ tailPost []) :
    Pre ⊢ wpTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext blkId jump post tailPost (.tailCall sym cc argVars) env := by
  refine wpProgTerm_tailCall_ext_bupd (A := arm64V4Arch) (lm := .erased) (F := F) (spec := mkV4GprSpec cc nArgs 0 preFn postFn) hNone hExt ?_ ?_
  · dsimp only [mkV4GprSpec]; rw [hArgs, ← hLen, matchGprList_map_int64]; exact hPre
  · intro rets; dsimp only [mkV4GprSpec]; rw [hArgs, ← hLen, matchGprList_map_int64]
    refine Entails.trans (sepConj_mono_left F matchGprList_0_elim) ?_
    rw [sepConj_assoc]; exact pure_sepConj_elim_left fun hEq => by subst hEq; exact hCont

/-- Concrete-`AtomSep` 2-GPR-return (`x0, x1`) external tail-call stepper. -/
theorem wpProgTerm_tailCall_ext_gpr2 {blkId : BlockId} {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    (hNone : P.fns sym = none) (hExt : ext.calls sym cc (mkV4GprSpec cc nArgs 2 preFn postFn))
    (hArgs : envGetList env argVars = xs.map (Val.int .w64)) (hLen : xs.length = nArgs) (hPre : Pre ⊢ (preFn xs ∗ F))
    (hCont : ∀ r0 r1 : BitVec 64, (postFn xs [r0, r1] ∗ F) ⊢ tailPost [.int .w64 r0, .int .w64 r1]) :
    Pre ⊢ wpTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext blkId jump post tailPost (.tailCall sym cc argVars) env := by
  refine wpProgTerm_tailCall_ext (A := arm64V4Arch) (lm := .erased) (F := F) (spec := mkV4GprSpec cc nArgs 2 preFn postFn) hNone hExt ?_ ?_
  · dsimp only [mkV4GprSpec]; rw [hArgs, ← hLen, matchGprList_map_int64]; exact hPre
  · intro rets; dsimp only [mkV4GprSpec]; rw [hArgs, ← hLen, matchGprList_map_int64]
    refine Entails.trans (sepConj_mono_left F matchGprList_2_elim) ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun r0 => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun r1 => ?_
    rw [sepConj_assoc]; exact pure_sepConj_elim_left fun hEq => by subst hEq; exact hCont r0 r1

/-- Concrete-`AtomSep` `bupd`-precondition 2-GPR-return (`x0, x1`) external tail-call stepper. -/
theorem wpProgTerm_tailCall_ext_gpr2_bupd {blkId : BlockId} {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    (hNone : P.fns sym = none) (hExt : ext.calls sym cc (mkV4GprSpec cc nArgs 2 preFn postFn))
    (hArgs : envGetList env argVars = xs.map (Val.int .w64)) (hLen : xs.length = nArgs) (hPre : Pre ⊢ |==> (preFn xs ∗ F))
    (hCont : ∀ r0 r1 : BitVec 64, (postFn xs [r0, r1] ∗ F) ⊢ tailPost [.int .w64 r0, .int .w64 r1]) :
    Pre ⊢ wpTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext blkId jump post tailPost (.tailCall sym cc argVars) env := by
  refine wpProgTerm_tailCall_ext_bupd (A := arm64V4Arch) (lm := .erased) (F := F) (spec := mkV4GprSpec cc nArgs 2 preFn postFn) hNone hExt ?_ ?_
  · dsimp only [mkV4GprSpec]; rw [hArgs, ← hLen, matchGprList_map_int64]; exact hPre
  · intro rets; dsimp only [mkV4GprSpec]; rw [hArgs, ← hLen, matchGprList_map_int64]
    refine Entails.trans (sepConj_mono_left F matchGprList_2_elim) ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun r0 => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun r1 => ?_
    rw [sepConj_assoc]; exact pure_sepConj_elim_left fun hEq => by subst hEq; exact hCont r0 r1
end ExtCalls

/-! ## 3. Thin Tier-1 (`Mem2Reg` + `BufReaches` + `liftedCall`) Wrappers -/

@[expose] def AllocaBounds (allocas : List AllocaSlot) (ab : AllocaId → BitVec 64) : Prop :=
  ∀ (i : Nat) (d : AllocaSlot), allocas[i]? = some d → (ab i).toNat + d.size ≤ 2 ^ 64
private theorem allocaResAux_extract_bounds : ∀ (idx : Nat) (allocas : List AllocaSlot) (ab : AllocaId → BitVec 64),
    allocaResAux idx allocas ab ⊢ (⌜∀ (i : Nat) (d : AllocaSlot), allocas[i]? = some d → (ab (idx + i)).toNat + d.size ≤ 2 ^ 64⌝ ∗ allocaResAux idx allocas ab)
  | _, [], _ => pure_sepConj_intro_left (fun _ _ h => by simp at h) (Entails.refl _)
  | idx, d :: rest, ab => by
      simp only [allocaResAux]; refine pure_sepConj_elim_left fun h0 => ?_
      refine Entails.trans (sepConj_mono_right _ (allocaResAux_extract_bounds (idx + 1) rest ab)) ?_
      rw [sepConj_left_comm]; refine pure_sepConj_elim_left fun hRest => ?_
      refine pure_sepConj_intro_left (fun i d' hi => ?_) (pure_sepConj_intro_left h0 (Entails.refl _))
      cases i with | zero => simp at hi; subst hi; simpa using h0 | succ i' => simp at hi; simpa [Nat.add_assoc, Nat.add_comm 1 i'] using hRest i' d' hi
theorem allocaRes_extract_bounds (allocas : List AllocaSlot) (ab : AllocaId → BitVec 64) :
    allocaRes allocas ab ⊢ (⌜AllocaBounds allocas ab⌝ ∗ allocaRes allocas ab) := by simpa [AllocaBounds, allocaRes] using allocaResAux_extract_bounds 0 allocas ab
private theorem with_allocaBounds {allocas : List AllocaSlot} {ab : AllocaId → BitVec 64} {P Q : SepProp}
    (h : AllocaBounds allocas ab → (P ∗ boundedAllocas arm64V4Arch.logic allocas ab) ⊢ Q) : (P ∗ boundedAllocas arm64V4Arch.logic allocas ab) ⊢ Q := by
  rw [boundedAllocas_eq_allocaRes]; refine Entails.trans (sepConj_mono_right P (allocaRes_extract_bounds allocas ab)) ?_
  rw [sepConj_left_comm]; refine pure_sepConj_elim_left fun hB => ?_; rw [← boundedAllocas_eq_allocaRes]; exact h hB
@[expose] def arm64WpFuncM (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (onExit : ProcessOutcome → Prop)
    {α : Type} (post : α → SepProp) (tailPost : List Val → SepProp) (m : FuncM α) : SepProp :=
  wpFuncM arm64V4Arch envCtx cfg (fun o _ => onExit o) post tailPost m
@[expose] def arm64WpPromotedBlock (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → Prop) (fn : V4Fn) (plan : Mem2RegPlan) (post tailPost : List Val → SepProp)
    (blkId : BlockId) (args : List Val) (regs : RegEnv) : SepProp :=
  wpPromotedBlock arm64V4Arch envCtx cfg ab (fun o _ => onExit o) fn plan post tailPost blkId args regs

section Tier1Rules
variable {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
  {α : Type} {fn : V4Fn} {plan : Mem2RegPlan} {Q : α → SepProp} {Qtail post tailPost : List Val → SepProp}
@[simp] theorem arm64WpFuncM_ret {a : α} : arm64WpFuncM envCtx cfg onExit Q Qtail (.ret a) = Q a := rfl
theorem arm64WpPromotedBlock_step (hValid : checkMem2Reg fn plan = true) {blkId : BlockId} {args : List Val} {regs : RegEnv} :
    arm64WpFuncM envCtx cfg onExit
      (fun out => match out with
        | .jump nb nvs nrs => arm64WpPromotedBlock envCtx cfg ab onExit fn plan post tailPost nb nvs nrs
        | .ret vals _ => |==> (planKeptRes arm64V4Arch.logic fn.allocas plan ab ∗ post vals))
      (fun vals => |==> (planKeptRes arm64V4Arch.logic fn.allocas plan ab ∗ tailPost vals))
      (evalPromotedBlockStep (promoteFn fn plan) envCtx.symAddr ab cfg.tlsBase blkId args regs) ⊢
    arm64WpPromotedBlock envCtx cfg ab onExit fn plan post tailPost blkId args regs :=
  wpPromotedBlock_step arm64V4Arch envCtx cfg ab (fun o _ => onExit o) (arm64WpSyscall_frame_l .erased cfg _) fn plan hValid post tailPost blkId args regs
theorem arm64WpPromotedBlock_loop_nat (loopBlk : BlockId) (Inv : Nat → List Val → RegEnv → SepProp)
    (hStep : ∀ n args regs, (∀ m < n, ∀ args' regs', Inv m args' regs' ⊢ arm64WpPromotedBlock envCtx cfg ab onExit fn plan post tailPost loopBlk args' regs') →
      Inv n args regs ⊢ arm64WpPromotedBlock envCtx cfg ab onExit fn plan post tailPost loopBlk args regs) :
    ∀ n args regs, Inv n args regs ⊢ arm64WpPromotedBlock envCtx cfg ab onExit fn plan post tailPost loopBlk args regs :=
  wpPromotedBlock_loop_nat arm64V4Arch envCtx cfg ab (fun o _ => onExit o) fn plan post tailPost loopBlk Inv hStep
theorem arm64WpPromotedBlock_of_bufReaches (hValid : checkMem2Reg fn plan = true)
    {raw : BufRawSem} [BufRawSound raw arm64V4Arch cfg]
    {Stop : StepOutcome → BufMem → Prop} {F : SepProp} {b : BlockId} {vs : List Val} {rs : RegEnv} {m : BufMem}
    (hReach : BufReaches (promoteFn fn plan) envCtx.symAddr ab cfg.tlsBase Stop b vs rs m raw)
    (hJump : ∀ nb nvs nrs m', Stop (.jump nb nvs nrs) m' → (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢ arm64WpPromotedBlock envCtx cfg ab onExit fn plan post tailPost nb nvs nrs)
    (hRet : ∀ vals nrs m', Stop (.ret vals nrs) m' → (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢ |==> (planKeptRes arm64V4Arch.logic fn.allocas plan ab ∗ post vals)) :
    (interpBufMem arm64V4Arch.logic m ∗ F) ⊢ arm64WpPromotedBlock envCtx cfg ab onExit fn plan post tailPost b vs rs :=
  wpPromotedBlock_of_bufReaches arm64V4Arch envCtx cfg ab (fun o _ => onExit o) (arm64WpSyscall_frame_l .erased cfg _) fn plan hValid post tailPost Stop F hReach hJump hRet
theorem arm64WpFuncM_call {sym : SymId} {cc : CallConvId} {args : List Val} {k : List Val → FuncM α}
    (spec : V4CallSpec SepProp) {P F : SepProp} (hCall : envCtx.calls sym cc spec) (hPre : P ⊢ spec.pre args ∗ F)
    (hCont : ∀ rets, (F ∗ spec.post args rets) ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail (k rets)) : P ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail (.call sym cc args k) :=
  Entails.trans hPre (wpFuncM_call_intro arm64V4Arch envCtx cfg (fun o _ => onExit o) spec hCall hCont)
theorem arm64WpFuncM_call_bupd_pre {sym : SymId} {cc : CallConvId} {args : List Val} {k : List Val → FuncM α}
    (spec : V4CallSpec SepProp) {P F : SepProp}
    (hCall : envCtx.calls sym cc { spec with pre := fun vs => |==> spec.pre vs })
    (hPre : P ⊢ (|==> spec.pre args) ∗ F)
    (hCont : ∀ rets, (F ∗ spec.post args rets) ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail (k rets)) :
    P ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail (.call sym cc args k) :=
  wpFuncM_call_bupd_pre arm64V4Arch envCtx cfg (fun o _ => onExit o) spec hCall hPre hCont
/-- Concrete-`SepProp` Tier-1 external call rule under `progArch arm64V4Arch` accepting a `|==>`
    precondition (e.g., `ptsTo` → `|==> ptsToUninit` reclamation) without leaking `IpmLogic`. -/
theorem arm64WpFuncM_call_bupd {P_prog : MidProg} {sym : SymId} {cc : CallConvId} {args : List Val}
    {k : List Val → FuncM α} {spec : V4CallSpec SepProp} {Pre F : SepProp}
    (hNotIn : P_prog.fns sym = none) (hExt : envCtx.calls sym cc spec)
    (hPre : Pre ⊢ |==> (spec.pre args ∗ F))
    (hCont : ∀ rets, (spec.post args rets ∗ F) ⊢
      wpFuncM (progArch arm64V4Arch .erased P_prog envCtx cfg (fun o _ => onExit o))
        envCtx cfg (fun o _ => onExit o) Q Qtail (k rets)) :
    Pre ⊢ wpFuncM (progArch arm64V4Arch .erased P_prog envCtx cfg (fun o _ => onExit o))
      envCtx cfg (fun o _ => onExit o) Q Qtail (.call sym cc args k) :=
  wpFuncM_call_bupd (A := arm64V4Arch) (P := P_prog) (ext := envCtx) (cfg := cfg)
    (onExit := fun o _ => onExit o) hNotIn hExt hPre hCont
theorem arm64WpFuncM_tailCall {sym : SymId} {cc : CallConvId} {args : List Val}
    (spec : V4CallSpec SepProp) {P F : SepProp} (hCall : envCtx.calls sym cc spec) (hPre : P ⊢ spec.pre args ∗ F)
    (hCont : ∀ rets, (F ∗ spec.post args rets) ⊢ Qtail rets) : P ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail (.tailCall sym cc args) :=
  Entails.trans hPre (wpFuncM_tailCall_intro arm64V4Arch envCtx cfg (fun o _ => onExit o) spec hCall hCont)
abbrev arm64WpFuncM_call_seam := @arm64WpFuncM_call
abbrev arm64WpFuncM_tailCall_seam := @arm64WpFuncM_tailCall
theorem arm64WpFuncM_liftedCall_1 {sym : SymId} {cc : CallConvId} {args : List Val}
    {a : BitVec 64} {w : MemW} {ov : Option Val} {k : List Val → List (Option Val) → FuncM α}
    (spec : V4CallSpec SepProp) {Pre P F : SepProp} (hCall : envCtx.calls sym cc spec) (hSplit : Pre ⊢ P ∗ F)
    (hPre : (P ∗ outCellRes arm64V4Arch.logic (a, w, ov)) ⊢ spec.pre args)
    (hPost : ∀ rets, (F ∗ spec.post args rets) ⊢
      ∃ₛ nv : Option Val, ⌜match nv with | none => True | some v => v.ty = w.toTy⌝ ∗
        outCellRes arm64V4Arch.logic (a, w, nv) ∗ arm64WpFuncM envCtx cfg onExit Q Qtail (k rets [nv])) :
    Pre ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail (.liftedCall sym cc args [(a, w, ov)] k) :=
  Entails.trans hSplit (wpFuncM_liftedCall_1_intro arm64V4Arch envCtx cfg (fun o _ => onExit o) spec hCall hPre hPost)
theorem arm64WpFuncM_liftedCall_1_some {sym : SymId} {cc : CallConvId} {args : List Val}
    {a : BitVec 64} {w : MemW} {ov : Option Val} {k : List Val → List (Option Val) → FuncM α}
    (spec : V4CallSpec SepProp) {Pre P F : SepProp} (hCall : envCtx.calls sym cc spec) (hSplit : Pre ⊢ P ∗ F)
    (hPre : (P ∗ outCellRes arm64V4Arch.logic (a, w, ov)) ⊢ spec.pre args)
    (hPost : ∀ rets, (F ∗ spec.post args rets) ⊢
      ∃ₛ v : Val, ⌜v.ty = w.toTy⌝ ∗ ptsTo a .full (Val.encodeLE w v) ∗ arm64WpFuncM envCtx cfg onExit Q Qtail (k rets [some v])) :
    Pre ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail (.liftedCall sym cc args [(a, w, ov)] k) :=
  arm64WpFuncM_liftedCall_1 spec hCall hSplit hPre fun rets =>
    Entails.trans (hPost rets) (sepExists_elim fun v => sepExists_intro
      (fun nv => ⌜match nv with | none => True | some v => v.ty = w.toTy⌝ ∗
        outCellRes arm64V4Arch.logic (a, w, nv) ∗ arm64WpFuncM envCtx cfg onExit Q Qtail (k rets [nv])) (some v))

/-- Existential `BufReaches` witness connecting pure buffer execution (with full AArch64
    `arm64BufRawSem` `FuncM.isaRaw` support) to a `SepProp` postcondition. -/
abbrev BufWitness (pfn : PromotedFn) (symAddr : SymId → BitVec 64)
    (ab : AllocaId → BitVec 64) (tp : BitVec 64) (entry : BlockId)
    (args : List Val) (init : RegEnv) (post : List Val → SepProp) : SepProp :=
  ∃ₛ (m₀ m₁ : BufMem) (F : SepProp) (rets : List Val),
    ⌜BufReaches pfn symAddr ab tp (fun out m' => (∃ nrs, out = .ret rets nrs) ∧ m' = m₁)
      entry args init m₀ arm64BufRawSem⌝ ∗
    interpBufMem arm64V4Arch.logic m₀ ∗ F ∗ ((interpBufMem arm64V4Arch.logic m₁ ∗ F) -∗ post rets)

theorem wpFnTerm_of_bufWitness (hValid : checkMem2Reg fn plan = true) (hNil : plan.kept = [])
    {args : List Val} {pre : SepProp}
    (hWit : pre ⊢ BufWitness (promoteFn fn plan) envCtx.symAddr ab cfg.tlsBase fn.entry args (initRegs plan) post) :
    (pre ∗ allocaRes fn.allocas ab) ⊢
      wpFnTerm arm64V4Arch .erased envCtx cfg fn ab
        (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
        (fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets)) (fun o _ => onExit o) args := by
  rw [← boundedAllocas_eq_allocaRes fn.allocas ab]
  refine Entails.trans (sepConj_mono_left _ hWit) ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun m₀ => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun m₁ => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun F => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun rets => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hReach => ?_
  refine wpFnTerm_of_bufReaches_noKept arm64V4Arch envCtx cfg ab (fun o _ => onExit o)
    (arm64WpSyscall_frame_l .erased cfg _) fn plan hValid hNil args rets m₀ m₁
    (F ∗ ((interpBufMem arm64V4Arch.logic m₁ ∗ F) -∗ post rets)) post tailPost hReach ?_
  change (interpBufMem arm64V4Arch.logic m₁ ∗ (F ∗ ((interpBufMem arm64V4Arch.logic m₁ ∗ F) -∗ post rets))) ⊢ post rets
  exact Entails.trans (by sep_perm : _ ⊢ (((interpBufMem arm64V4Arch.logic m₁ ∗ F) -∗ post rets) ∗ (interpBufMem arm64V4Arch.logic m₁ ∗ F)))
    (sepImp_elim (Entails.refl _))

theorem bufWitness_intro {raw : BufRawSem}
    {pfn : PromotedFn} {symAddr : SymId → BitVec 64} {tp : BitVec 64}
    {entry : BlockId} {args rets : List Val} {init : RegEnv} {m₀ m₁ : BufMem} {F P : SepProp}
    (hReach : BufReaches pfn symAddr ab tp (fun out m' => (∃ nrs, out = .ret rets nrs) ∧ m' = m₁) entry args init m₀ raw)
    (hPre : P ⊢ interpBufMem arm64V4Arch.logic m₀ ∗ F) (hPost : (interpBufMem arm64V4Arch.logic m₁ ∗ F) ⊢ post rets)
    (hLe : BufRawLe raw arm64BufRawSem := by first | exact ProofLib.Core.V5.instBufRawLeRefl _ | exact ProofLib.Core.V5.instBufRawLeEmpty _) :
    P ⊢ BufWitness pfn symAddr ab tp entry args init post := by
  letI : BufRawLe raw arm64BufRawSem := hLe
  refine Entails.trans ?_ (sepExists_intro _ m₀); refine Entails.trans ?_ (sepExists_intro _ m₁)
  refine Entails.trans ?_ (sepExists_intro _ F); refine Entails.trans ?_ (sepExists_intro _ rets)
  refine pure_sepConj_intro_left (BufReaches.mono_raw hReach) (Entails.trans hPre ?_)
  have hWand : emp ⊢ ((interpBufMem arm64V4Arch.logic m₁ ∗ F) -∗ post rets) := sepImp_intro (by rw [emp_sepConj]; exact hPost)
  rw [show (interpBufMem arm64V4Arch.logic m₀ ∗ F) = (interpBufMem arm64V4Arch.logic m₀ ∗ F ∗ emp) by sep_perm]
  exact sepConj_mono_right _ (sepConj_mono_right _ hWand)

end Tier1Rules

section Tier1Entries
variable {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
  {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
  {sig : CallSig} {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn} {plan : Mem2RegPlan}

theorem abiCallOk_of_funcIR_buf_noTpidr (hValid : checkMem2Reg fn plan = true) (hNil : plan.kept = [])
    (hLower : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc stackNeed flavor fn) (spec : V4CallSpec SepProp)
    (hProof : ∀ args ab, spec.pre args ⊢ BufWitness (promoteFn fn plan) envCtx.symAddr ab 0#64 fn.entry args (initRegs plan) (spec.post args)) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed spec) flavor :=
  abiCallOk_of_abiLowerSoundTermNoTpidr hLower fun args ab => wpFnTerm_of_bufWitness hValid hNil (hProof args ab)

/-- Tier-1 `BufReaches` `NoTpidr` export directly to an arbitrary target `AbiSpec` via consequence. -/
theorem abiCallOk_of_funcIR_buf_noTpidr_conseq {abiSpec : AbiSpec}
    (hValid : checkMem2Reg fn plan = true) (hNil : plan.kept = [])
    (hStack : stackNeed ≤ abiSpec.stackNeed)
    (hLower : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (spec : V4CallSpec SepProp)
    (hPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ spec.pre (readCallConvArgs cc rb))
    (hPost : ∀ rb rb' : MachineRegs, spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb') ⊢ abiSpec.post rb rb')
    (hProof : ∀ args ab, spec.pre args ⊢ BufWitness (promoteFn fn plan) envCtx.symAddr ab 0#64 fn.entry args (initRegs plan) (spec.post args)) :
    AbiCallOk onExit entry ctx abiSpec flavor := by
  have hBase := abiCallOk_of_funcIR_buf_noTpidr hValid hNil hLower spec hProof
  rw [AbiCallOk.def_iff] at hBase ⊢
  intro rb cap hsp hcap
  exact Reaches.conseq
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hPre rb))))
    (fun _ => sepConj_mono_right _ (sepExists_mono fun rb' =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hPost rb rb')))))
    (hBase rb cap hsp (Nat.le_trans hStack hcap))
theorem abiCallOk_of_funcIR_buf_tpidr [SepPersistent ctx] (hValid : checkMem2Reg fn plan = true) (hNil : plan.kept = [])
    (hLower : Arm64AbiLowerSoundTermTpidr onExit entry ctx envCtx cc stackNeed flavor fn) (spec : V4CallSpec SepProp)
    [∀ args, SepNoTpidr (spec.pre args)] [∀ args rets, SepNoTpidr (spec.post args rets)]
    (hProof : ∀ tp args ab, spec.pre args ⊢ BufWitness (promoteFn fn plan) envCtx.symAddr ab tp fn.entry args (initRegs plan) (spec.post args)) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed spec) flavor :=
  abiCallOk_of_abiLowerSoundTermTpidr hLower fun tp args ab => wpFnTerm_of_bufWitness hValid hNil (hProof tp args ab)
theorem abiCallOk_of_funcIR_buf_tpidrWith_withTpidr [SepPersistent ctx] (hValid : checkMem2Reg fn plan = true) (hNil : plan.kept = [])
    (tp : BitVec 64) (spec : V4CallSpec SepProp) (hLower : Arm64AbiLowerSoundTermTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn)
    (hProof : ∀ args ab, abPred ab → (spec.pre args ∗ tpidrOwn .discarded tp) ⊢
      BufWitness (promoteFn fn plan) envCtx.symAddr ab tp fn.entry args (initRegs plan) (spec.post args)) :
    AbiCallOk onExit entry ctx
      { stackNeed, pre := fun rb => tpidrOwn .discarded tp ∗ spec.pre (readCallConvArgs cc rb),
        post := fun rb rb' => tpidrOwn .discarded tp ∗ spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb') } flavor :=
  abiCallOk_of_abiLowerSoundTermTpidrWith_withTpidr tp spec hLower fun args ab hAb => by
    rw [show (spec.pre args ∗ tpidrOwn .discarded tp ∗ allocaRes fn.allocas ab) = ((spec.pre args ∗ tpidrOwn .discarded tp) ∗ allocaRes fn.allocas ab) by sep_perm]
    exact wpFnTerm_of_bufWitness hValid hNil (hProof args ab hAb)
theorem fnSpecAt_of_funcIR_buf_noTpidr [SepPersistent ctx] (hValid : checkMem2Reg fn plan = true) (hNil : plan.kept = [])
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hLower : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc stackNeed flavor fn) (spec : V4CallSpec SepProp)
    (hProof : ∀ args ab, spec.pre args ⊢ BufWitness (promoteFn fn plan) envCtx.symAddr ab 0#64 fn.entry args (initRegs plan) (spec.post args)) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig spec) :=
  fnSpecAt_of_abiLowerSoundTermNoTpidr hSig hLower fun args ab => wpFnTerm_of_bufWitness hValid hNil (hProof args ab)
theorem fnSpecAt_of_funcIR_buf_tpidr [SepPersistent ctx] (hValid : checkMem2Reg fn plan = true) (hNil : plan.kept = [])
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hLower : Arm64AbiLowerSoundTermTpidr onExit entry ctx envCtx cc stackNeed flavor fn) (spec : V4CallSpec SepProp)
    [∀ args, SepNoTpidr (spec.pre args)] [∀ args rets, SepNoTpidr (spec.post args rets)]
    (hProof : ∀ tp args ab, spec.pre args ⊢ BufWitness (promoteFn fn plan) envCtx.symAddr ab tp fn.entry args (initRegs plan) (spec.post args)) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig spec) :=
  fnSpecAt_of_abiLowerSoundTermTpidr hSig hLower fun tp args ab => wpFnTerm_of_bufWitness hValid hNil (hProof tp args ab)
theorem abiCallOk_of_funcIR_promoted_noTpidr (hValid : checkMem2Reg fn plan = true)
    (hLower : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc stackNeed flavor fn) (spec : V4CallSpec SepProp)
    (hProof : ∀ args ab, AllocaBounds fn.allocas ab → (spec.pre args ∗ planKeptRes arm64V4Arch.logic fn.allocas plan ab) ⊢
      arm64WpPromotedBlock envCtx { tlsBase := 0#64 } ab onExit fn plan (spec.post args) (spec.post args) fn.entry args (initRegs plan)) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed spec) flavor :=
  abiCallOk_of_abiLowerSoundTermNoTpidr hLower fun args ab => by
    rw [← boundedAllocas_eq_allocaRes fn.allocas ab]
    exact with_allocaBounds fun hB => wpFnTerm_of_wpPromotedBlock arm64V4Arch envCtx { tlsBase := 0#64 } ab (fun o _ => onExit o)
      fn plan hValid (spec.pre args) (spec.post args) (spec.post args) args (hProof args ab hB)
theorem fnSpecAt_of_funcIR_promoted_noTpidr [SepPersistent ctx] (hValid : checkMem2Reg fn plan = true)
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hLower : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc stackNeed flavor fn) (spec : V4CallSpec SepProp)
    (hProof : ∀ args ab, AllocaBounds fn.allocas ab → (spec.pre args ∗ planKeptRes arm64V4Arch.logic fn.allocas plan ab) ⊢
      arm64WpPromotedBlock envCtx { tlsBase := 0#64 } ab onExit fn plan (spec.post args) (spec.post args) fn.entry args (initRegs plan)) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig spec) :=
  fnSpecAt_of_toAbiSpec hSig (abiCallOk_of_funcIR_promoted_noTpidr hValid hLower spec hProof)
theorem abiCallOk_of_funcIR_promoted_noKept_noTpidr (hValid : checkMem2Reg fn plan = true) (hNil : plan.kept = [])
    (hLower : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc stackNeed flavor fn) (spec : V4CallSpec SepProp)
    (hProof : ∀ args ab, AllocaBounds fn.allocas ab →
      spec.pre args ⊢ arm64WpPromotedBlock envCtx { tlsBase := 0#64 } ab onExit fn plan (spec.post args) (spec.post args) fn.entry args (initRegs plan)) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed spec) flavor :=
  abiCallOk_of_abiLowerSoundTermNoTpidr hLower fun args ab => by
    rw [← boundedAllocas_eq_allocaRes fn.allocas ab]
    exact with_allocaBounds fun hB => wpFnTerm_of_wpPromotedBlock_noKept arm64V4Arch envCtx { tlsBase := 0#64 } ab (fun o _ => onExit o)
      fn plan hValid hNil (spec.pre args) (spec.post args) (spec.post args) args (hProof args ab hB)
theorem abiCallOk_of_funcIR_promoted_noKept_tpidr [SepPersistent ctx] (hValid : checkMem2Reg fn plan = true) (hNil : plan.kept = [])
    (hLower : Arm64AbiLowerSoundTermTpidr onExit entry ctx envCtx cc stackNeed flavor fn) (spec : V4CallSpec SepProp)
    [∀ args, SepNoTpidr (spec.pre args)] [∀ args rets, SepNoTpidr (spec.post args rets)]
    (hProof : ∀ tp args ab, AllocaBounds fn.allocas ab →
      spec.pre args ⊢ arm64WpPromotedBlock envCtx { tlsBase := tp } ab onExit fn plan (spec.post args) (spec.post args) fn.entry args (initRegs plan)) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed spec) flavor :=
  abiCallOk_of_abiLowerSoundTermTpidr hLower fun tp args ab => by
    rw [← boundedAllocas_eq_allocaRes fn.allocas ab]
    exact with_allocaBounds fun hB => wpFnTerm_of_wpPromotedBlock_noKept arm64V4Arch envCtx { tlsBase := tp } ab (fun o _ => onExit o)
      fn plan hValid hNil (spec.pre args) (spec.post args) (spec.post args) args (hProof tp args ab hB)
theorem fnSpecAt_of_funcIR_promoted_noKept_tpidr [SepPersistent ctx] (hValid : checkMem2Reg fn plan = true) (hNil : plan.kept = [])
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hLower : Arm64AbiLowerSoundTermTpidr onExit entry ctx envCtx cc stackNeed flavor fn) (spec : V4CallSpec SepProp)
    [∀ args, SepNoTpidr (spec.pre args)] [∀ args rets, SepNoTpidr (spec.post args rets)]
    (hProof : ∀ tp args ab, AllocaBounds fn.allocas ab →
      spec.pre args ⊢ arm64WpPromotedBlock envCtx { tlsBase := tp } ab onExit fn plan (spec.post args) (spec.post args) fn.entry args (initRegs plan)) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig spec) :=
  fnSpecAt_of_toAbiSpec hSig (abiCallOk_of_funcIR_promoted_noKept_tpidr hValid hNil hLower spec hProof)
theorem abiCallOk_of_funcIR_promoted_noKept_tpidrWith_withTpidr [SepPersistent ctx] (hValid : checkMem2Reg fn plan = true) (hNil : plan.kept = [])
    (tp : BitVec 64) (spec : V4CallSpec SepProp) (hLower : Arm64AbiLowerSoundTermTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn)
    (hProof : ∀ args ab, abPred ab → AllocaBounds fn.allocas ab → (spec.pre args ∗ tpidrOwn .discarded tp) ⊢
      arm64WpPromotedBlock envCtx { tlsBase := tp } ab onExit fn plan (spec.post args) (spec.post args) fn.entry args (initRegs plan)) :
    AbiCallOk onExit entry ctx
      { stackNeed, pre := fun rb => tpidrOwn .discarded tp ∗ spec.pre (readCallConvArgs cc rb),
        post := fun rb rb' => tpidrOwn .discarded tp ∗ spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb') } flavor :=
  abiCallOk_of_abiLowerSoundTermTpidrWith_withTpidr tp spec hLower fun args ab hAb => by
    rw [← boundedAllocas_eq_allocaRes fn.allocas ab]
    rw [show (spec.pre args ∗ tpidrOwn .discarded tp ∗ boundedAllocas arm64V4Arch.logic fn.allocas ab) =
      ((spec.pre args ∗ tpidrOwn .discarded tp) ∗ boundedAllocas arm64V4Arch.logic fn.allocas ab) by sep_perm]
    exact with_allocaBounds fun hB => wpFnTerm_of_wpPromotedBlock_noKept arm64V4Arch envCtx { tlsBase := tp } ab (fun o _ => onExit o)
      fn plan hValid hNil (spec.pre args ∗ tpidrOwn .discarded tp) (spec.post args) (spec.post args) args (hProof args ab hAb hB)
end Tier1Entries

/-! ## 4. Single-Function `FnSpecAt` / `AbiCallOk` Export Helpers & External Callee Combinators -/

/-- Alias to `ProofLib.Arm64.V4.Arm64EnvCtx.withCall` so dot-notation `env.withCall` and
    `ProofLib.Arm64.V5.Arm64EnvCtx.withCall` always refer to the single canonical definition
    (zero V4/V5 dot-notation shadowing). -/
protected abbrev Arm64EnvCtx.withCall := @_root_.ProofLib.Arm64.V4.Arm64EnvCtx.withCall

@[simp] theorem Arm64EnvCtx.withCall_self (env : Arm64EnvCtx)
    (sym : SymId) (cc : CallConvId) (spec : V4CallSpec SepProp) :
    (env.withCall sym cc spec).calls sym cc spec :=
  Or.inl ⟨rfl, rfl, rfl⟩

theorem Arm64EnvCtx.withCall_prev {env : Arm64EnvCtx}
    {sym s : SymId} {cc c : CallConvId} {spec sp : V4CallSpec SepProp} (h : env.calls s c sp) :
    (env.withCall sym cc spec).calls s c sp :=
  Or.inr h

@[simp] theorem _root_.ProofLib.Arm64.V4.Arm64EnvCtx.withCall_symAddr (env : Arm64EnvCtx)
    (sym : SymId) (cc : CallConvId) (spec : V4CallSpec SepProp) :
    (env.withCall sym cc spec).symAddr = env.symAddr := rfl

@[simp] theorem _root_.ProofLib.Arm64.V4.Arm64EnvCtx.withCall_callConvs (env : Arm64EnvCtx)
    (sym : SymId) (cc : CallConvId) (spec : V4CallSpec SepProp) :
    (env.withCall sym cc spec).callConvs = env.callConvs := rfl

@[simp] theorem _root_.ProofLib.Arm64.V4.Arm64EnvCtx.withCall_callsInd (env : Arm64EnvCtx)
    (sym : SymId) (cc : CallConvId) (spec : V4CallSpec SepProp) :
    (env.withCall sym cc spec).callsInd = env.callsInd := rfl

@[simp] theorem _root_.ProofLib.Arm64.V4.Arm64EnvCtx.withCall_calls (env : Arm64EnvCtx)
    (sym : SymId) (cc : CallConvId) (spec : V4CallSpec SepProp) (s : SymId) (c : CallConvId)
    (sp : V4CallSpec SepProp) :
    (env.withCall sym cc spec).calls s c sp ↔
      (s = sym ∧ c = cc ∧ sp = spec) ∨ env.calls s c sp :=
  Iff.rfl

/-- Extend an `Arm64EnvCtx` with a parametric family of external callee contracts indexed by `α`
    (for polymorphic callees whose specs vary across call sites). -/
@[expose] def _root_.ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam {α : Type _} (env : Arm64EnvCtx)
    (sym : SymId) (cc : CallConvId) (specFam : α → V4CallSpec SepProp) : Arm64EnvCtx :=
  { env with calls := fun s c sp => (s = sym ∧ c = cc ∧ ∃ x, sp = specFam x) ∨ env.calls s c sp }

@[simp] theorem _root_.ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam_self {α : Type _}
    (env : Arm64EnvCtx) (sym : SymId) (cc : CallConvId) (specFam : α → V4CallSpec SepProp)
    (x : α) :
    (env.withCallFam sym cc specFam).calls sym cc (specFam x) :=
  Or.inl ⟨rfl, rfl, x, rfl⟩

theorem _root_.ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam_prev {α : Type _} {env : Arm64EnvCtx}
    {sym s : SymId} {cc c : CallConvId} {specFam : α → V4CallSpec SepProp}
    {sp : V4CallSpec SepProp} (h : env.calls s c sp) :
    (env.withCallFam sym cc specFam).calls s c sp :=
  Or.inr h

@[simp] theorem _root_.ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam_symAddr {α : Type _}
    (env : Arm64EnvCtx) (sym : SymId) (cc : CallConvId) (specFam : α → V4CallSpec SepProp) :
    (env.withCallFam sym cc specFam).symAddr = env.symAddr := rfl

@[simp] theorem _root_.ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam_callConvs {α : Type _}
    (env : Arm64EnvCtx) (sym : SymId) (cc : CallConvId) (specFam : α → V4CallSpec SepProp) :
    (env.withCallFam sym cc specFam).callConvs = env.callConvs := rfl

@[simp] theorem _root_.ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam_callsInd {α : Type _}
    (env : Arm64EnvCtx) (sym : SymId) (cc : CallConvId) (specFam : α → V4CallSpec SepProp) :
    (env.withCallFam sym cc specFam).callsInd = env.callsInd := rfl

/-- Alias for `Arm64EnvCtx.withCallFam` registering a parametric external callee family
    (e.g., `memcpy`/`realloc` contracts indexed by payload length or allocator state). -/
abbrev _root_.ProofLib.Arm64.V4.Arm64EnvCtx.withCallParam {α : Type _} (env : Arm64EnvCtx)
    (sym : SymId) (cc : CallConvId) (specFam : α → V4CallSpec SepProp) : Arm64EnvCtx :=
  env.withCallFam sym cc specFam

section SingleFnExports
variable {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
  {flavor : AbiFlavor}

/-- 1-line paired `AbiCallOk` export from an already-proved `FnSpecAt` with C signature. -/
theorem abiCallOk_of_fnSpecAt_exact {nArgs nRets sn : Nat} {spec : CallSpec}
    (hSigEq : spec.sig = CallSig.c nArgs nRets sn flavor)
    (hFn : ctx ⊢ FnSpecAt onExit entry spec) :
    AbiCallOk onExit entry ctx spec.toAbiSpec flavor := by
  have h0 := abiCallOk_of_fnSpecAt hFn; rw [hSigEq] at h0; exact h0

/-- Export `AbiCallOk` for a custom `AbiSpec` from a proved `FnSpecAt` with C signature. -/
theorem abiCallOk_of_fnSpecAt_c {nArgs nRets sn : Nat} {spec : CallSpec} {abiSpec : AbiSpec}
    (hSigEq : spec.sig = CallSig.c nArgs nRets sn flavor) (hStack : sn ≤ abiSpec.stackNeed)
    (hPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ spec.pre ((aapcs64GprVals nArgs rb).map AbiVal.gpr))
    (hPost : ∀ rb rb' : MachineRegs,
      spec.post ((aapcs64GprVals nArgs rb).map AbiVal.gpr) ((aapcs64GprVals nRets rb').map AbiVal.gpr) ⊢
        abiSpec.post rb rb')
    (hFn : ctx ⊢ FnSpecAt onExit entry spec) (hA : nArgs ≤ 8 := by omega) (hR : nRets ≤ 8 := by omega) :
    AbiCallOk onExit entry ctx abiSpec flavor := by
  have hAbi := abiCallOk_of_fnSpecAt_exact hSigEq hFn
  rw [AbiCallOk.def_iff] at hAbi ⊢; intro rb cap hsp hcap
  refine Reaches.conseq (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (by
      dsimp only [CallSpec.toAbiSpec, CallSig.readArgs]; rw [hSigEq]; dsimp only [CallSig.c]
      rw [readRegLoc_gprs_eq nArgs hA rb]; exact hPre rb))))
    (fun pc' => sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (by
        dsimp only [CallSpec.toAbiSpec, CallSig.readArgs, CallSig.readRets]; rw [hSigEq]; dsimp only [CallSig.c]
        rw [readRegLoc_gprs_eq nArgs hA rb, readRegLoc_gprs_eq nRets hR rb']; exact hPost rb rb')))))
    (hAbi rb cap hsp (Nat.le_trans (by dsimp only [CallSpec.toAbiSpec]; rw [hSigEq]; exact hStack) hcap))

/-- Convert a `V4CallSpec.ofCallSpecExact` `AbiCallOk` directly to `ctx ⊢ FnSpecAt onExit entry spec`. -/
theorem fnSpecAt_of_abiCallOk_ofCallSpecExact {ccId : CallConvId} {nArgs nRets sn stackNeed : Nat}
    {spec : CallSpec} (hSigEq : spec.sig = CallSig.c nArgs nRets sn flavor) (hStack : stackNeed ≤ sn)
    (hOk : AbiCallOk onExit entry ctx
      (V4CallSpec.toAbiSpec (aapcs64CallConv nArgs nRets 0 0 false) stackNeed
        (V4CallSpec.ofCallSpecExact ccId nArgs nRets spec)) flavor)
    (hA : nArgs ≤ 8 := by omega) (hR : nRets ≤ 8 := by omega) :
    ctx ⊢ FnSpecAt onExit entry spec := by
  have hSpecAbi : AbiCallOk onExit entry ctx spec.toAbiSpec flavor := by
    rw [AbiCallOk.def_iff] at hOk ⊢; intro rb cap hsp hcap
    refine Reaches.conseq (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (by
        dsimp only [V4CallSpec.toAbiSpec, V4CallSpec.ofCallSpecExact, mkV4GprSpec, CallSpec.toAbiSpec, CallSig.readArgs]
        rw [hSigEq, aapcs64_match_args nArgs nRets hA rb]; dsimp only [CallSig.c]
        rw [readRegLoc_gprs_eq nArgs hA rb]; exact Entails.refl _))))
      (fun pc' => sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (by
          dsimp only [V4CallSpec.toAbiSpec, V4CallSpec.ofCallSpecExact, mkV4GprSpec, CallSpec.toAbiSpec, CallSig.readArgs, CallSig.readRets]
          rw [hSigEq, aapcs64_match_args nArgs nRets hA rb, aapcs64_match_rets nArgs nRets hR rb']
          dsimp only [CallSig.c]; rw [readRegLoc_gprs_eq nArgs hA rb, readRegLoc_gprs_eq nRets hR rb']; exact Entails.refl _)))))
      (hOk rb cap hsp (Nat.le_trans hStack (by dsimp only [CallSpec.toAbiSpec] at hcap; rw [hSigEq] at hcap; exact hcap)))
  exact fnSpecAt_of_abiCallOk (by rw [hSigEq]; exact hSpecAbi)

/-- Single-function Tier-0 (`MidProg`) `Arm64ProgLinked` builder (`NoTpidr` cert + external callees `ext`). -/
theorem arm64ProgLinked_single {ext : Arm64EnvCtx} {stackOf : SymId → Nat}
    {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc} {fn : V4Fn}
    (hExt : ∀ s cId c sig sp, ext.calls s cId sp → ext.callConvs.lookup cId = some c →
      callConvToCallSig? c (stackOf s) flavor = some sig → ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig sp))
    (hCc : ext.callConvs.lookup ccId = some cc)
    (hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd → envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : CallSig) (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c → callConvToCallSig? c (stackOf s) flavor = some sig →
        envCtx.calls s cId sp → ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit (ext.symAddr sym) ctx envCtx cc (stackOf sym) flavor fn) :
    Arm64ProgLinked onExit ctx (MidProg.add MidProg.empty sym { fn, cc := ccId }) ext stackOf flavor where
  extSound s cId c sig sp _ hCall hLk hSig := hExt s cId c sig sp hCall hLk hSig
  fnLower s mf c envCtx hLookup hC hSym hInd hConv hEnv := by
    by_cases hEq : s = sym
    · subst hEq; rw [MidProg.lookup_add_eq] at hLookup; cases hLookup
      rw [hCc] at hC; cases hC; exact arm64NoTpidr_to_with (hLower envCtx hSym hInd hConv hEnv)
    · rw [MidProg.lookup_add_ne _ _ hEq, MidProg.lookup_empty] at hLookup; cases hLookup

/-- 1-line single-function Tier-0 (`MidProg`) `AbiCallOk` export (`NoTpidr` cert + external callees `ext`). -/
theorem abiCallOk_of_singleMidFn_noTpidr {ext : Arm64EnvCtx} {stackOf : SymId → Nat}
    {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc} {sig : CallSig} {fn : V4Fn}
    {spec : V4CallSpec SepProp}
    (hExt : ∀ s cId c sig' sp, ext.calls s cId sp → ext.callConvs.lookup cId = some c →
      callConvToCallSig? c (stackOf s) flavor = some sig' → ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp))
    (hLookup : ext.callConvs.lookup ccId = some cc) (hSig : callConvToCallSig? cc (stackOf sym) flavor = some sig)
    (hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd → envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig) (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c → callConvToCallSig? c (stackOf s) flavor = some sig' →
        envCtx.calls s cId sp → ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit (ext.symAddr sym) ctx envCtx cc (stackOf sym) flavor fn)
    (hWp : ∀ args, spec.pre args ⊢
      wpProgCall arm64V4Arch .erased (MidProg.add MidProg.empty sym { fn, cc := ccId }) ext
        { tlsBase := 0#64 } (fun o _ => onExit o) sym ccId args (spec.post args)) :
    AbiCallOk onExit (ext.symAddr sym) ctx (V4CallSpec.toAbiSpec cc (stackOf sym) spec) flavor :=
  abiCallOk_of_wpProgCall_noTpidr (arm64ProgLinked_single hExt hLookup hLower) hLookup hSig hWp

/-- 1-line single-function Tier-0 (`MidProg`) `AbiCallOk` export (`NoTpidr` cert + persistent `ctx` in WP). -/
theorem abiCallOk_of_singleMidFn_noTpidr_ctx {ext : Arm64EnvCtx} {stackOf : SymId → Nat}
    {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc} {sig : CallSig} {fn : V4Fn}
    {spec : V4CallSpec SepProp}
    (hExt : ∀ s cId c sig' sp, ext.calls s cId sp → ext.callConvs.lookup cId = some c →
      callConvToCallSig? c (stackOf s) flavor = some sig' → ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp))
    (hLookup : ext.callConvs.lookup ccId = some cc) (hSig : callConvToCallSig? cc (stackOf sym) flavor = some sig)
    (hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd → envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig) (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c → callConvToCallSig? c (stackOf s) flavor = some sig' →
        envCtx.calls s cId sp → ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit (ext.symAddr sym) ctx envCtx cc (stackOf sym) flavor fn)
    (hWp : ∀ args, (ctx ∗ spec.pre args) ⊢
      wpProgCall arm64V4Arch .erased (MidProg.add MidProg.empty sym { fn, cc := ccId }) ext
        { tlsBase := 0#64 } (fun o _ => onExit o) sym ccId args (spec.post args)) :
    AbiCallOk onExit (ext.symAddr sym) ctx (V4CallSpec.toAbiSpec cc (stackOf sym) spec) flavor :=
  abiCallOk_of_wpProgCall_ctx (arm64ProgLinked_single hExt hLookup hLower) hLookup hSig hWp

/-- 1-line single-function Tier-0 (`MidProg`) `FnSpecAt` export (`NoTpidr` cert + external callees `ext`). -/
theorem fnSpecAt_of_singleMidFn_noTpidr {ext : Arm64EnvCtx} {stackOf : SymId → Nat}
    {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc} {sig : CallSig} {fn : V4Fn}
    {spec : V4CallSpec SepProp}
    (hExt : ∀ s cId c sig' sp, ext.calls s cId sp → ext.callConvs.lookup cId = some c →
      callConvToCallSig? c (stackOf s) flavor = some sig' → ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp))
    (hLookup : ext.callConvs.lookup ccId = some cc) (hSig : callConvToCallSig? cc (stackOf sym) flavor = some sig)
    (hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd → envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig) (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c → callConvToCallSig? c (stackOf s) flavor = some sig' →
        envCtx.calls s cId sp → ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit (ext.symAddr sym) ctx envCtx cc (stackOf sym) flavor fn)
    (hWp : ∀ args, spec.pre args ⊢
      wpProgCall arm64V4Arch .erased (MidProg.add MidProg.empty sym { fn, cc := ccId }) ext
        { tlsBase := 0#64 } (fun o _ => onExit o) sym ccId args (spec.post args)) :
    ctx ⊢ FnSpecAt onExit (ext.symAddr sym) (V4CallSpec.toCallSpec sig spec) :=
  fnSpecAt_of_toAbiSpec hSig (abiCallOk_of_singleMidFn_noTpidr hExt hLookup hSig hLower hWp)

/-- 1-line single-function Tier-0 (`MidProg`) `FnSpecAt` export (`NoTpidr` cert + persistent `ctx` in WP). -/
theorem fnSpecAt_of_singleMidFn_noTpidr_ctx {ext : Arm64EnvCtx} {stackOf : SymId → Nat}
    {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc} {sig : CallSig} {fn : V4Fn}
    {spec : V4CallSpec SepProp}
    (hExt : ∀ s cId c sig' sp, ext.calls s cId sp → ext.callConvs.lookup cId = some c →
      callConvToCallSig? c (stackOf s) flavor = some sig' → ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp))
    (hLookup : ext.callConvs.lookup ccId = some cc) (hSig : callConvToCallSig? cc (stackOf sym) flavor = some sig)
    (hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd → envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig) (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c → callConvToCallSig? c (stackOf s) flavor = some sig' →
        envCtx.calls s cId sp → ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit (ext.symAddr sym) ctx envCtx cc (stackOf sym) flavor fn)
    (hWp : ∀ args, (ctx ∗ spec.pre args) ⊢
      wpProgCall arm64V4Arch .erased (MidProg.add MidProg.empty sym { fn, cc := ccId }) ext
        { tlsBase := 0#64 } (fun o _ => onExit o) sym ccId args (spec.post args)) :
    ctx ⊢ FnSpecAt onExit (ext.symAddr sym) (V4CallSpec.toCallSpec sig spec) :=
  fnSpecAt_of_toAbiSpec hSig (abiCallOk_of_singleMidFn_noTpidr_ctx hExt hLookup hSig hLower hWp)

/-- Single-function Tier-0 (`MidProg`) `Arm64ProgLinkedTpidr` builder for one function calling external callees `ext`. -/
theorem arm64ProgLinkedTpidr_single {ext : Arm64EnvCtx} {stackOf : SymId → Nat}
    {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc} {fn : V4Fn}
    (hExt : ∀ s cId c sig sp, ext.calls s cId sp → ext.callConvs.lookup cId = some c →
      callConvToCallSig? c (stackOf s) flavor = some sig → ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig sp))
    (hCc : ext.callConvs.lookup ccId = some cc)
    (hLower : ∀ (ctx' : SepProp) [SepPersistent ctx'] (envCtx : Arm64EnvCtx),
      (ctx' ⊢ ctx) → envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd → envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : CallSig) (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c → callConvToCallSig? c (stackOf s) flavor = some sig →
        envCtx.calls s cId sp → ctx' ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig sp)) →
      Arm64AbiLowerSoundTermTpidr onExit (ext.symAddr sym) ctx' envCtx cc (stackOf sym) flavor fn) :
    Arm64ProgLinkedTpidr onExit ctx (MidProg.add MidProg.empty sym { fn, cc := ccId }) ext stackOf flavor where
  extSound s cId c sig sp _ hCall hLk hSig := hExt s cId c sig sp hCall hLk hSig
  fnLower s mf c ctx' _ envCtx hCtx hLookup hC hSym hInd hConv hEnv := by
    by_cases hEq : s = sym
    · subst hEq; rw [MidProg.lookup_add_eq] at hLookup; cases hLookup
      rw [hCc] at hC; cases hC; exact arm64Tpidr_to_with (hLower ctx' envCtx hCtx hSym hInd hConv hEnv)
    · rw [MidProg.lookup_add_ne _ _ hEq, MidProg.lookup_empty] at hLookup; cases hLookup

/-- 1-line single-function Tier-0 (`MidProg`) `AbiCallOk` export (with `Tpidr` cert + external callees `ext`). -/
theorem abiCallOk_of_singleMidFn_tpidr {ext : Arm64EnvCtx} {stackOf : SymId → Nat}
    {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc} {sig : CallSig} {fn : V4Fn}
    {spec : V4CallSpec SepProp} [∀ args, SepNoTpidr (spec.pre args)] [∀ args rets, SepNoTpidr (spec.post args rets)]
    (hExt : ∀ s cId c sig' sp, ext.calls s cId sp → ext.callConvs.lookup cId = some c →
      callConvToCallSig? c (stackOf s) flavor = some sig' → ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp))
    (hLookup : ext.callConvs.lookup ccId = some cc) (hSig : callConvToCallSig? cc (stackOf sym) flavor = some sig)
    (hLower : ∀ (ctx' : SepProp) [SepPersistent ctx'] (envCtx : Arm64EnvCtx),
      (ctx' ⊢ ctx) → envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd → envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig) (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c → callConvToCallSig? c (stackOf s) flavor = some sig' →
        envCtx.calls s cId sp → ctx' ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermTpidr onExit (ext.symAddr sym) ctx' envCtx cc (stackOf sym) flavor fn)
    (hWp : ∀ tp args, spec.pre args ⊢
      wpProgCall arm64V4Arch .erased (MidProg.add MidProg.empty sym { fn, cc := ccId }) ext
        { tlsBase := tp } (fun o _ => onExit o) sym ccId args (spec.post args)) :
    AbiCallOk onExit (ext.symAddr sym) ctx (V4CallSpec.toAbiSpec cc (stackOf sym) spec) flavor :=
  abiCallOk_of_wpProgCall_tpidr (arm64ProgLinkedTpidr_single hExt hLookup hLower) hLookup hSig hWp

/-- 1-line single-function Tier-0 (`MidProg`) `FnSpecAt` export (with `Tpidr` cert + external callees `ext`). -/
theorem fnSpecAt_of_singleMidFn_tpidr {ext : Arm64EnvCtx} {stackOf : SymId → Nat}
    {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc} {sig : CallSig} {fn : V4Fn}
    {spec : V4CallSpec SepProp} [∀ args, SepNoTpidr (spec.pre args)] [∀ args rets, SepNoTpidr (spec.post args rets)]
    (hExt : ∀ s cId c sig' sp, ext.calls s cId sp → ext.callConvs.lookup cId = some c →
      callConvToCallSig? c (stackOf s) flavor = some sig' → ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp))
    (hLookup : ext.callConvs.lookup ccId = some cc) (hSig : callConvToCallSig? cc (stackOf sym) flavor = some sig)
    (hLower : ∀ (ctx' : SepProp) [SepPersistent ctx'] (envCtx : Arm64EnvCtx),
      (ctx' ⊢ ctx) → envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd → envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig) (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c → callConvToCallSig? c (stackOf s) flavor = some sig' →
        envCtx.calls s cId sp → ctx' ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermTpidr onExit (ext.symAddr sym) ctx' envCtx cc (stackOf sym) flavor fn)
    (hWp : ∀ tp args, spec.pre args ⊢
      wpProgCall arm64V4Arch .erased (MidProg.add MidProg.empty sym { fn, cc := ccId }) ext
        { tlsBase := tp } (fun o _ => onExit o) sym ccId args (spec.post args)) :
    ctx ⊢ FnSpecAt onExit (ext.symAddr sym) (V4CallSpec.toCallSpec sig spec) :=
  fnSpecAt_of_toAbiSpec hSig (abiCallOk_of_singleMidFn_tpidr hExt hLookup hSig hLower hWp)

/-- 1-line single-function Tier-1 (`BufReaches`) export directly to any target V2 `CallSpec`. -/
theorem fnSpecAt_of_callSpec_funcIR_buf_tpidr {envCtx : Arm64EnvCtx} {ccId : CallConvId}
    {nArgs nRets sn stackNeed : Nat} {fn : V4Fn} {plan : Mem2RegPlan} {spec : CallSpec}
    [∀ xs, SepNoTpidr (spec.pre xs)] [∀ xs rs, SepNoTpidr (spec.post xs rs)]
    (hValid : checkMem2Reg fn plan = true) (hNil : plan.kept = [])
    (hSigEq : spec.sig = CallSig.c nArgs nRets sn flavor) (hStack : stackNeed ≤ sn)
    (hLower : Arm64AbiLowerSoundTermTpidr onExit entry ctx envCtx (aapcs64CallConv nArgs nRets 0 0 false) stackNeed flavor fn)
    (hProof : ∀ tp args ab, (V4CallSpec.ofCallSpecExact ccId nArgs nRets spec).pre args ⊢
      BufWitness (promoteFn fn plan) envCtx.symAddr ab tp fn.entry args (initRegs plan)
        ((V4CallSpec.ofCallSpecExact ccId nArgs nRets spec).post args))
    (hA : nArgs ≤ 8 := by omega) (hR : nRets ≤ 8 := by omega) :
    ctx ⊢ FnSpecAt onExit entry spec :=
  fnSpecAt_of_abiCallOk_ofCallSpecExact hSigEq hStack
    (abiCallOk_of_funcIR_buf_tpidr hValid hNil hLower (V4CallSpec.ofCallSpecExact ccId nArgs nRets spec) hProof) hA hR

/-- 1-line single-function Tier-1 (`Mem2Reg`, `plan.kept = []`, with external callees in `envCtx`)
    export directly to any target V2 `CallSpec`. -/
theorem fnSpecAt_of_callSpec_funcIR_promoted_noKept_tpidr {envCtx : Arm64EnvCtx} {ccId : CallConvId}
    {nArgs nRets sn stackNeed : Nat} {fn : V4Fn} {plan : Mem2RegPlan} {spec : CallSpec}
    [∀ xs, SepNoTpidr (spec.pre xs)] [∀ xs rs, SepNoTpidr (spec.post xs rs)]
    (hValid : checkMem2Reg fn plan = true) (hNil : plan.kept = [])
    (hSigEq : spec.sig = CallSig.c nArgs nRets sn flavor) (hStack : stackNeed ≤ sn)
    (hLower : Arm64AbiLowerSoundTermTpidr onExit entry ctx envCtx (aapcs64CallConv nArgs nRets 0 0 false) stackNeed flavor fn)
    (hProof : ∀ tp args ab, AllocaBounds fn.allocas ab →
      (V4CallSpec.ofCallSpecExact ccId nArgs nRets spec).pre args ⊢
        arm64WpPromotedBlock envCtx { tlsBase := tp } ab onExit fn plan
          ((V4CallSpec.ofCallSpecExact ccId nArgs nRets spec).post args)
          ((V4CallSpec.ofCallSpecExact ccId nArgs nRets spec).post args)
          fn.entry args (initRegs plan))
    (hA : nArgs ≤ 8 := by omega) (hR : nRets ≤ 8 := by omega) :
    ctx ⊢ FnSpecAt onExit entry spec :=
  fnSpecAt_of_abiCallOk_ofCallSpecExact hSigEq hStack
    (abiCallOk_of_funcIR_promoted_noKept_tpidr hValid hNil hLower
      (V4CallSpec.ofCallSpecExact ccId nArgs nRets spec) hProof) hA hR

end SingleFnExports

/-! ## 6. Depth-Indexed Machine Linking (`Arm64ProgLinkedDepth[Tpidr]`) for `frameSize > 0` Recursion -/

/-- Depth-indexed whole-program machine linking (`NoTpidrWith`): allows self-recursive and
    mutually-recursive internal functions with `frameSize > 0` via depth-indexed stack bounds
    `stackOf : Nat → SymId → Nat` (e.g. `stackOf d sym = baseStack + d * frameSize`). -/
structure Arm64ProgLinkedDepth (onExit : ProcessOutcome → Prop) (ctx : SepProp) [SepPersistent ctx]
    (P : MidProg) (ext : Arm64EnvCtx) (stackOf : Nat → SymId → Nat) (flavor : AbiFlavor := .sysv) : Prop where
  extSound :
    ∀ (d : Nat) (sym : SymId) (ccId : CallConvId) (cc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
      P.fns sym = none → ext.calls sym ccId spec → ext.callConvs.lookup ccId = some cc →
      callConvToCallSig? cc (stackOf d sym) flavor = some sig →
      ctx ⊢ FnSpecAt onExit (ext.symAddr sym) (V4CallSpec.toCallSpec sig spec)
  fnLower :
    ∀ (d : Nat) (sym : SymId) (mf : MidFn) (cc : CallConv Arm64Loc) (envCtx : Arm64EnvCtx),
      P.fns sym = some mf → ext.callConvs.lookup mf.cc = some cc →
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd → envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c → callConvToCallSig? c (stackOf d s) flavor = some sig →
        envCtx.calls s cId spec → ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig spec)) →
      Arm64AbiLowerSoundTermNoTpidrWith onExit (ext.symAddr sym) ctx envCtx cc (stackOf (d + 1) sym) flavor mf.abPred mf.fn

/-- Depth-indexed whole-program machine linking accepting `Arm64AbiLowerSoundTermTpidrWith` certs. -/
structure Arm64ProgLinkedDepthTpidr (onExit : ProcessOutcome → Prop) (ctx : SepProp) [SepPersistent ctx]
    (P : MidProg) (ext : Arm64EnvCtx) (stackOf : Nat → SymId → Nat) (flavor : AbiFlavor := .sysv) : Prop where
  extSound :
    ∀ (d : Nat) (sym : SymId) (ccId : CallConvId) (cc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
      P.fns sym = none → ext.calls sym ccId spec → ext.callConvs.lookup ccId = some cc →
      callConvToCallSig? cc (stackOf d sym) flavor = some sig →
      ctx ⊢ FnSpecAt onExit (ext.symAddr sym) (V4CallSpec.toCallSpec sig spec)
  fnLower :
    ∀ (d : Nat) (sym : SymId) (mf : MidFn) (cc : CallConv Arm64Loc) (ctx' : SepProp) [SepPersistent ctx'] (envCtx : Arm64EnvCtx),
      (ctx' ⊢ ctx) → P.fns sym = some mf → ext.callConvs.lookup mf.cc = some cc →
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd → envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c → callConvToCallSig? c (stackOf d s) flavor = some sig →
        envCtx.calls s cId spec → ctx' ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig spec)) →
      Arm64AbiLowerSoundTermTpidrWith onExit (ext.symAddr sym) ctx' envCtx cc (stackOf (d + 1) sym) flavor mf.abPred mf.fn

section DepthLinkTheorems
variable {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
  {P : MidProg} {ext : Arm64EnvCtx} {tp : BitVec 64} {stackOf : Nat → SymId → Nat} {flavor : AbiFlavor}

/-- Soundness of depth-indexed `wpProgCallN` into `machCallWp` at stack bound `stackOf d`. -/
theorem prog_link_depth_sound (hLinked : Arm64ProgLinkedDepth onExit ctx P ext stackOf flavor) :
    ∀ d : Nat, CallHandlerLe arm64V4Arch.logic
      (wpProgCallN arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o) d)
      (machCallWp onExit ctx ext (stackOf d) flavor) := by
  intro d
  induction d with
  | zero =>
      intro sym ccId args k
      dsimp only [wpProgCallN]
      refine uninitBupd_elim arm64V4Arch.logic ?_ (machCallWp_bupd sym ccId args k) (machCallWp_elim_uninit sym ccId args k)
      cases hF : P.fns sym with
      | some _ => exact pure_elim False.elim
      | none =>
          exact sepExists_elim fun spec => pure_sepConj_elim_left fun hExt =>
            ext_step_to_machCallWp fun cc sig hL hS => hLinked.extSound 0 sym ccId cc sig spec hF hExt hL hS
  | succ d ih =>
      intro sym ccId args k
      refine Entails.trans (wpProgCallStep_mono arm64V4Arch .erased P ext { tlsBase := tp }
        (fun o _ => onExit o) ih (fun _ => Entails.refl _) sym ccId args) ?_
      unfold wpProgCallStep
      refine uninitBupd_elim arm64V4Arch.logic ?_ (machCallWp_bupd sym ccId args k) (machCallWp_elim_uninit sym ccId args k)
      cases hF : P.fns sym with
      | none =>
          exact sepExists_elim fun spec => pure_sepConj_elim_left fun hExt =>
            ext_step_to_machCallWp fun cc sig hL hS => hLinked.extSound (d + 1) sym ccId cc sig spec hF hExt hL hS
      | some mf =>
          refine pure_sepConj_elim_left fun hCcEq => ?_; subst hCcEq
          refine machCallWp_intro _ fun cc sig hLookup _hSig rb cap hsp hcap hArgs => ?_
          obtain ⟨ab, hab, hReach⟩ := hLinked.fnLower d sym mf cc (machEnvCtx onExit ctx ext (stackOf d) flavor)
            hF hLookup rfl rfl rfl (fun _ _ _ _ _ hL hS hC => machEnvCtx_fnSpecAt hL hS hC) tp rb cap k k hsp hcap
          refine Reaches.conseq (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (midFn_preStep hab hArgs))))
            (fun pc' => sepConj_mono_right _ (sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb'))) hReach
          exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepOr_elim (Entails.refl _) (Entails.refl _))))

/-- Soundness of depth-indexed `wpProgCallN` with `Tpidr` certs into `machCallWp` at `stackOf d`. -/
theorem prog_link_depth_sound_tpidr (hLinked : Arm64ProgLinkedDepthTpidr onExit ctx P ext stackOf flavor) :
    ∀ d : Nat, CallHandlerLe arm64V4Arch.logic
      (wpProgCallN arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o) d)
      (machCallWp onExit (ctx ∗ tpidrOwn .discarded tp) ext (stackOf d) flavor) := by
  let ctxTp : SepProp := ctx ∗ tpidrOwn .discarded tp
  haveI : SepPersistent ctxTp := inferInstance
  have hCtxSub : ctxTp ⊢ ctx := sepConj_elim_left ctx (tpidrOwn .discarded tp)
  intro d
  induction d with
  | zero =>
      intro sym ccId args k
      dsimp only [wpProgCallN]
      refine uninitBupd_elim arm64V4Arch.logic ?_ (machCallWp_bupd sym ccId args k) (machCallWp_elim_uninit sym ccId args k)
      cases hF : P.fns sym with
      | some _ => exact pure_elim False.elim
      | none =>
          exact sepExists_elim fun spec => pure_sepConj_elim_left fun hExt =>
            ext_step_to_machCallWp fun cc sig hL hS =>
              Entails.trans hCtxSub (hLinked.extSound 0 sym ccId cc sig spec hF hExt hL hS)
  | succ d ih =>
      intro sym ccId args k
      refine Entails.trans (wpProgCallStep_mono arm64V4Arch .erased P ext { tlsBase := tp }
        (fun o _ => onExit o) ih (fun _ => Entails.refl _) sym ccId args) ?_
      unfold wpProgCallStep
      refine uninitBupd_elim arm64V4Arch.logic ?_ (machCallWp_bupd sym ccId args k) (machCallWp_elim_uninit sym ccId args k)
      cases hF : P.fns sym with
      | none =>
          exact sepExists_elim fun spec => pure_sepConj_elim_left fun hExt =>
            ext_step_to_machCallWp fun cc sig hL hS =>
              Entails.trans hCtxSub (hLinked.extSound (d + 1) sym ccId cc sig spec hF hExt hL hS)
      | some mf =>
          refine pure_sepConj_elim_left fun hCcEq => ?_; subst hCcEq
          refine machCallWp_intro _ fun cc sig hLookup _hSig rb cap hsp hcap hArgs => ?_
          obtain ⟨ab, hab, hReach⟩ := hLinked.fnLower d sym mf cc ctxTp (machEnvCtx onExit ctxTp ext (stackOf d) flavor)
            hCtxSub hF hLookup rfl rfl rfl (fun _ _ _ _ _ hL hS hC => machEnvCtx_fnSpecAt hL hS hC) tp rb cap k k hsp hcap
          have hDup : ctxTp ⊢ ctxTp ∗ tpidrOwn .discarded tp := by
            dsimp only [ctxTp]; exact Entails.trans (sepConj_mono_right ctx (Entails.of_eq (pers_dup _))) (by sep_perm)
          refine Reaches.conseq
            (Entails.trans (sepConj_mono hDup (sepConj_mono_right _ (sepConj_mono_right _ (midFn_preStep hab hArgs)))) (by sep_perm))
            (fun pc' => Entails.trans (sepConj_elim_left _ (tpidrOwn .discarded tp))
              (sepConj_mono_right _ (sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb')))) hReach
          exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepOr_elim (Entails.refl _) (Entails.refl _))))

/-- Export `AbiCallOk` at depth bound `maxD` (`stackNeed := stackOf maxD sym`) from a depth-indexed
    `wpProgCallN` proof (works for self-recursive functions with `frameSize > 0`). -/
theorem abiCallOk_of_wpProgCallN_ctx (hLinked : Arm64ProgLinkedDepth onExit ctx P ext stackOf flavor)
    {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc} {sig : CallSig} {spec : V4CallSpec SepProp}
    (maxD : Nat) (hLookup : ext.callConvs.lookup ccId = some cc)
    (hSig : callConvToCallSig? cc (stackOf maxD sym) flavor = some sig)
    (hWp : ∀ args, (ctx ∗ spec.pre args) ⊢
      wpProgCallN arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o) maxD sym ccId args (spec.post args)) :
    AbiCallOk onExit (ext.symAddr sym) ctx (V4CallSpec.toAbiSpec cc (stackOf maxD sym) spec) flavor := by
  rw [AbiCallOk.def_iff]; intro rb cap hsp hcap; dsimp only [V4CallSpec.toAbiSpec]
  have hDup : ctx ⊢ ctx ∗ ctx := Entails.of_eq (pers_dup ctx)
  have hMach := Entails.trans (hWp (readCallConvArgs cc rb))
    (prog_link_depth_sound (tp := tp) hLinked maxD sym ccId (readCallConvArgs cc rb) (spec.post (readCallConvArgs cc rb)))
  exact Reaches.mono_pre
    (Entails.trans (sepConj_mono_left _ hDup)
      (Entails.trans (by sep_perm : (ctx ∗ ctx) ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre (readCallConvArgs cc rb) ⊢
          ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (ctx ∗ spec.pre (readCallConvArgs cc rb)))
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hMach)))))
    (reaches_of_machCallWp hLookup hSig hsp hcap)

theorem abiCallOk_of_wpProgCallN_noTpidr (hLinked : Arm64ProgLinkedDepth onExit ctx P ext stackOf flavor)
    {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc} {sig : CallSig} {spec : V4CallSpec SepProp}
    (maxD : Nat) (hLookup : ext.callConvs.lookup ccId = some cc)
    (hSig : callConvToCallSig? cc (stackOf maxD sym) flavor = some sig)
    (hWp : ∀ args, spec.pre args ⊢
      wpProgCallN arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o) maxD sym ccId args (spec.post args)) :
    AbiCallOk onExit (ext.symAddr sym) ctx (V4CallSpec.toAbiSpec cc (stackOf maxD sym) spec) flavor :=
  abiCallOk_of_wpProgCallN_ctx hLinked maxD hLookup hSig fun args =>
    Entails.trans (sepConj_elim_right ctx _) (hWp args)

theorem fnSpecAt_of_wpProgCallN_noTpidr (hLinked : Arm64ProgLinkedDepth onExit ctx P ext stackOf flavor)
    {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc} {sig : CallSig} {spec : V4CallSpec SepProp}
    (maxD : Nat) (hLookup : ext.callConvs.lookup ccId = some cc)
    (hSig : callConvToCallSig? cc (stackOf maxD sym) flavor = some sig)
    (hWp : ∀ args, spec.pre args ⊢
      wpProgCallN arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o) maxD sym ccId args (spec.post args)) :
    ctx ⊢ FnSpecAt onExit (ext.symAddr sym) (V4CallSpec.toCallSpec sig spec) :=
  fnSpecAt_of_toAbiSpec hSig (abiCallOk_of_wpProgCallN_noTpidr hLinked maxD hLookup hSig hWp)

theorem abiCallOk_of_wpProgCallN_tpidr (hLinked : Arm64ProgLinkedDepthTpidr onExit ctx P ext stackOf flavor)
    {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc} {sig : CallSig} {spec : V4CallSpec SepProp}
    (maxD : Nat) [∀ args, SepNoTpidr (spec.pre args)] [∀ args rets, SepNoTpidr (spec.post args rets)]
    (hLookup : ext.callConvs.lookup ccId = some cc)
    (hSig : callConvToCallSig? cc (stackOf maxD sym) flavor = some sig)
    (hWp : ∀ tp args, spec.pre args ⊢
      wpProgCallN arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o) maxD sym ccId args (spec.post args)) :
    AbiCallOk onExit (ext.symAddr sym) ctx (V4CallSpec.toAbiSpec cc (stackOf maxD sym) spec) flavor := by
  rw [AbiCallOk.def_iff]; intro rb cap hsp hcap; dsimp only [V4CallSpec.toAbiSpec]
  refine reaches_elim_tpidr_discarded fun tp => ?_
  have hReach : Reaches onExit (ext.symAddr sym)
      ((ctx ∗ tpidrOwn .discarded tp) ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre (readCallConvArgs cc rb))
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp cap ∗ spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb')) :=
    Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (Entails.trans (hWp tp _) (prog_link_depth_sound_tpidr (tp := tp) hLinked maxD sym ccId _ _)))))
      (reaches_of_machCallWp hLookup hSig hsp hcap)
  refine Reaches.mono_pre (Entails.trans (sepConj_mono_right _
    (Entails.of_eq (pers_dup (tpidrOwn .discarded tp)))) (by sep_perm)) (Reaches.frame (R := tpidrOwn .discarded tp) hReach)

theorem fnSpecAt_of_wpProgCallN_tpidr (hLinked : Arm64ProgLinkedDepthTpidr onExit ctx P ext stackOf flavor)
    {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc} {sig : CallSig} {spec : V4CallSpec SepProp}
    (maxD : Nat) [∀ args, SepNoTpidr (spec.pre args)] [∀ args rets, SepNoTpidr (spec.post args rets)]
    (hLookup : ext.callConvs.lookup ccId = some cc)
    (hSig : callConvToCallSig? cc (stackOf maxD sym) flavor = some sig)
    (hWp : ∀ tp args, spec.pre args ⊢
      wpProgCallN arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o) maxD sym ccId args (spec.post args)) :
    ctx ⊢ FnSpecAt onExit (ext.symAddr sym) (V4CallSpec.toCallSpec sig spec) :=
  fnSpecAt_of_toAbiSpec hSig (abiCallOk_of_wpProgCallN_tpidr hLinked maxD hLookup hSig hWp)

/-- Single self-recursive function builder for `Arm64ProgLinkedDepth` (`NoTpidr`). -/
theorem arm64ProgLinkedDepth_single {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc} {fn : V4Fn}
    (hExt : ∀ d s cId c sig sp, ext.calls s cId sp → ext.callConvs.lookup cId = some c →
      callConvToCallSig? c (stackOf d s) flavor = some sig → ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig sp))
    (hCc : ext.callConvs.lookup ccId = some cc)
    (hLower : ∀ (d : Nat) (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd → envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : CallSig) (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c → callConvToCallSig? c (stackOf d s) flavor = some sig →
        envCtx.calls s cId sp → ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit (ext.symAddr sym) ctx envCtx cc (stackOf (d + 1) sym) flavor fn) :
    Arm64ProgLinkedDepth onExit ctx (MidProg.add MidProg.empty sym { fn, cc := ccId }) ext stackOf flavor where
  extSound d s cId c sig sp _ hCall hLk hSig := hExt d s cId c sig sp hCall hLk hSig
  fnLower d s mf c envCtx hLookup hC hSym hInd hConv hEnv := by
    by_cases hEq : s = sym
    · subst hEq; rw [MidProg.lookup_add_eq] at hLookup; cases hLookup
      rw [hCc] at hC; cases hC; exact arm64NoTpidr_to_with (hLower d envCtx hSym hInd hConv hEnv)
    · rw [MidProg.lookup_add_ne _ _ hEq, MidProg.lookup_empty] at hLookup; cases hLookup

/-- Single self-recursive function builder for `Arm64ProgLinkedDepthTpidr` (`Tpidr`). -/
theorem arm64ProgLinkedDepthTpidr_single {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc} {fn : V4Fn}
    (hExt : ∀ d s cId c sig sp, ext.calls s cId sp → ext.callConvs.lookup cId = some c →
      callConvToCallSig? c (stackOf d s) flavor = some sig → ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig sp))
    (hCc : ext.callConvs.lookup ccId = some cc)
    (hLower : ∀ (d : Nat) (ctx' : SepProp) [SepPersistent ctx'] (envCtx : Arm64EnvCtx),
      (ctx' ⊢ ctx) → envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd → envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : CallSig) (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c → callConvToCallSig? c (stackOf d s) flavor = some sig →
        envCtx.calls s cId sp → ctx' ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig sp)) →
      Arm64AbiLowerSoundTermTpidr onExit (ext.symAddr sym) ctx' envCtx cc (stackOf (d + 1) sym) flavor fn) :
    Arm64ProgLinkedDepthTpidr onExit ctx (MidProg.add MidProg.empty sym { fn, cc := ccId }) ext stackOf flavor where
  extSound d s cId c sig sp _ hCall hLk hSig := hExt d s cId c sig sp hCall hLk hSig
  fnLower d s mf c ctx' _ envCtx hCtx hLookup hC hSym hInd hConv hEnv := by
    by_cases hEq : s = sym
    · subst hEq; rw [MidProg.lookup_add_eq] at hLookup; cases hLookup
      rw [hCc] at hC; cases hC; exact arm64Tpidr_to_with (hLower d ctx' envCtx hCtx hSym hInd hConv hEnv)
    · rw [MidProg.lookup_add_ne _ _ hEq, MidProg.lookup_empty] at hLookup; cases hLookup

/-- Concrete-`AtomSep` inductive self-recursion combinator for `wpProgCallN` (preserves `⊢`). -/
theorem arm64_wpProgCallN_rec_gen {onExit : ProcessOutcome → Prop} {P : MidProg}
    {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {sym : SymId} {cc : CallConvId}
    (inv : Nat → List Val → SepProp) (post : Nat → List Val → List Val → SepProp)
    (hStep : ∀ (d : Nat) (args : List Val),
      (∀ d' args', d' < d →
        inv d' args' ⊢ wpProgCallN arm64V4Arch .erased P ext cfg (fun o _ => onExit o) d sym cc args' (post d' args')) →
      inv d args ⊢ wpProgCallN arm64V4Arch .erased P ext cfg (fun o _ => onExit o) (d + 1) sym cc args (post d args)) :
    ∀ (d : Nat) (args : List Val),
      inv d args ⊢ wpProgCallN arm64V4Arch .erased P ext cfg (fun o _ => onExit o) (d + 1) sym cc args (post d args) :=
  wpProgCallN_rec_gen (A := arm64V4Arch) (lm := .erased) inv post hStep

end DepthLinkTheorems

/-! ## 7. Complete `sret` (`x8` Out-Pointer) Combinators -/

/-- Build an AAPCS64 `sret` `V4CallSpec` (`aapcs64Sret nArgs` passes `[x0, ..., x(nArgs-1), x8]`,
    returning void `[]`), exposing `(sretPtr : BitVec 64)` and `(gprArgs : List (BitVec 64))`. -/
@[expose] def mkV4SretSpec (ccId : CallConvId) (nArgs : Nat)
    (preFn postFn : BitVec 64 → List (BitVec 64) → SepProp) : V4CallSpec SepProp :=
  mkV4GprSpec ccId (nArgs + 1) 0
    (fun xs => match xs.reverse with | sretPtr :: revArgs => preFn sretPtr revArgs.reverse | [] => ⌜False⌝)
    (fun xs _ => match xs.reverse with | sretPtr :: revArgs => postFn sretPtr revArgs.reverse | [] => ⌜False⌝)

/-- Convert any V2 `CallSpec` with `CallSig.sret nArgs` (`argLocs = .sret :: RegLoc.gprs nArgs`,
    `x8` first) into an AAPCS64 `aapcs64Sret nArgs` `V4CallSpec` (`x8` last), handling the
    `x8`-first ↔ `x8`-last rotation automatically. -/
@[expose] def V4CallSpec.ofCallSpecSret (ccId : CallConvId) (nArgs : Nat) (spec : CallSpec) :
    V4CallSpec SepProp :=
  mkV4SretSpec ccId nArgs
    (fun sretPtr xs => spec.pre (AbiVal.gpr sretPtr :: xs.map AbiVal.gpr))
    (fun sretPtr xs => spec.post (AbiVal.gpr sretPtr :: xs.map AbiVal.gpr) [])

instance sepNoTpidr_mkV4SretSpec_pre (ccId : CallConvId) (nArgs : Nat)
    (preFn postFn : BitVec 64 → List (BitVec 64) → SepProp)
    [∀ s xs, SepNoTpidr (preFn s xs)] (args : List Val) :
    SepNoTpidr ((mkV4SretSpec ccId nArgs preFn postFn).pre args) := by
  dsimp only [mkV4SretSpec]
  haveI : ∀ xs : List (BitVec 64), SepNoTpidr (match xs.reverse with | sretPtr :: revArgs => preFn sretPtr revArgs.reverse | [] => ⌜False⌝) :=
    fun xs => by cases xs.reverse <;> infer_instance
  exact sepNoTpidr_mkV4GprSpec_pre ccId (nArgs + 1) 0 _ _ args

instance sepNoTpidr_mkV4SretSpec_post (ccId : CallConvId) (nArgs : Nat)
    (preFn postFn : BitVec 64 → List (BitVec 64) → SepProp)
    [∀ s xs, SepNoTpidr (postFn s xs)] (args rets : List Val) :
    SepNoTpidr ((mkV4SretSpec ccId nArgs preFn postFn).post args rets) :=
  @sepNoTpidr_mkV4GprSpec_post ccId (nArgs + 1) 0
    (fun xs => match xs.reverse with | sretPtr :: revArgs => preFn sretPtr revArgs.reverse | [] => ⌜False⌝)
    (fun xs _ => match xs.reverse with | sretPtr :: revArgs => postFn sretPtr revArgs.reverse | [] => ⌜False⌝)
    (fun xs _ => by cases xs.reverse <;> infer_instance) args rets

instance sepNoTpidr_ofCallSpecSret_pre (ccId : CallConvId) (nArgs : Nat) (spec : CallSpec)
    [∀ xs, SepNoTpidr (spec.pre xs)] (args : List Val) :
    SepNoTpidr ((V4CallSpec.ofCallSpecSret ccId nArgs spec).pre args) :=
  sepNoTpidr_mkV4SretSpec_pre ccId nArgs _ _ args

instance sepNoTpidr_ofCallSpecSret_post (ccId : CallConvId) (nArgs : Nat) (spec : CallSpec)
    [∀ xs rs, SepNoTpidr (spec.post xs rs)] (args rets : List Val) :
    SepNoTpidr ((V4CallSpec.ofCallSpecSret ccId nArgs spec).post args rets) :=
  sepNoTpidr_mkV4SretSpec_post ccId nArgs _ _ args rets

private theorem aapcs64Sret_match_args (nArgs : Nat) (hA : nArgs ≤ 8) (rb : MachineRegs)
    (k : List (BitVec 64) → SepProp) :
    matchGprList (nArgs + 1) (readCallConvArgs (aapcs64Sret nArgs) rb) k =
      k (aapcs64GprVals nArgs rb ++ [rb.x8]) := by
  dsimp only [readCallConvArgs, aapcs64Sret, aapcs64CallConv, mkArm64CallConv, aapcs64VecLocs, List.take_zero]
  simp only [↓reduceIte, List.append_nil, List.map_append, List.map_cons, List.map_nil]
  match nArgs, hA with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => rfl

private theorem aapcs64Sret_match_rets (nArgs : Nat) (rb : MachineRegs)
    (k : List (BitVec 64) → SepProp) :
    matchGprList 0 (readCallConvRets (aapcs64Sret nArgs) rb) k = k [] := rfl

section SretCombinators
variable {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
  {flavor : AbiFlavor}

/-- Adapt any `ctx ⊢ FnSpecAt onExit entry spec` (with `CallSig.sret nArgs`) directly to
    `V4CallSpec.ofCallSpecSret` for use in `Arm64EnvCtx` / `Arm64ProgLinked`. -/
theorem fnSpecAt_ofCallSpecSret {ccId : CallConvId} {nArgs sn stackNeed : Nat} {spec : CallSpec}
    (hSigEq : spec.sig = CallSig.sret nArgs sn flavor) (hStack : sn ≤ stackNeed)
    (hFn : ctx ⊢ FnSpecAt onExit entry spec) (hA : nArgs ≤ 8 := by omega) :
    ctx ⊢ FnSpecAt onExit entry
      (V4CallSpec.toCallSpec (aapcs64SretCallSig nArgs stackNeed flavor)
        (V4CallSpec.ofCallSpecSret ccId nArgs spec)) := by
  have hAbi := abiCallOk_of_fnSpecAt hFn; rw [hSigEq] at hAbi
  refine fnSpecAt_of_toAbiSpec (callConvToCallSig?_aapcs64Sret nArgs stackNeed flavor hA) ?_
  rw [AbiCallOk.def_iff] at hAbi ⊢; intro rb cap hsp hcap
  refine Reaches.conseq (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (by
      dsimp only [V4CallSpec.toAbiSpec, V4CallSpec.ofCallSpecSret, mkV4SretSpec, mkV4GprSpec,
        CallSpec.toAbiSpec, CallSig.readArgs]
      rw [hSigEq, aapcs64Sret_match_args nArgs hA rb]
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, List.reverse_reverse, CallSig.sret, List.map_cons, RegLoc.read]
      rw [readRegLoc_gprs_eq nArgs hA rb]; exact Entails.refl _))))
    (fun pc' => sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (by
        dsimp only [V4CallSpec.toAbiSpec, V4CallSpec.ofCallSpecSret, mkV4SretSpec, mkV4GprSpec,
          CallSpec.toAbiSpec, CallSig.readArgs, CallSig.readRets]
        rw [hSigEq, aapcs64Sret_match_args nArgs hA rb, aapcs64Sret_match_rets nArgs rb']
        simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.cons_append, List.reverse_reverse, CallSig.sret, List.map_cons, List.map_nil, RegLoc.read]
        rw [readRegLoc_gprs_eq nArgs hA rb]; exact Entails.refl _)))))
    (hAbi rb cap hsp (Nat.le_trans (by dsimp only [CallSpec.toAbiSpec]; rw [hSigEq]; exact hStack) hcap))

/-- Export `ctx ⊢ FnSpecAt onExit entry spec` (with `CallSig.sret nArgs`) from an `AbiCallOk`
    proven on `V4CallSpec.ofCallSpecSret`. -/
theorem fnSpecAt_of_abiCallOk_ofCallSpecSret {ccId : CallConvId} {nArgs sn stackNeed : Nat}
    {spec : CallSpec} (hSigEq : spec.sig = CallSig.sret nArgs sn flavor) (hStack : stackNeed ≤ sn)
    (hOk : AbiCallOk onExit entry ctx
      (V4CallSpec.toAbiSpec (aapcs64Sret nArgs) stackNeed
        (V4CallSpec.ofCallSpecSret ccId nArgs spec)) flavor)
    (hA : nArgs ≤ 8 := by omega) :
    ctx ⊢ FnSpecAt onExit entry spec := by
  have hSpecAbi : AbiCallOk onExit entry ctx spec.toAbiSpec flavor := by
    rw [AbiCallOk.def_iff] at hOk ⊢; intro rb cap hsp hcap
    refine Reaches.conseq (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (by
        dsimp only [V4CallSpec.toAbiSpec, V4CallSpec.ofCallSpecSret, mkV4SretSpec, mkV4GprSpec,
          CallSpec.toAbiSpec, CallSig.readArgs]
        rw [hSigEq, aapcs64Sret_match_args nArgs hA rb]
        simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.cons_append, List.reverse_reverse, CallSig.sret, List.map_cons, RegLoc.read]
        rw [readRegLoc_gprs_eq nArgs hA rb]; exact Entails.refl _))))
      (fun pc' => sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (by
          dsimp only [V4CallSpec.toAbiSpec, V4CallSpec.ofCallSpecSret, mkV4SretSpec, mkV4GprSpec,
            CallSpec.toAbiSpec, CallSig.readArgs, CallSig.readRets]
          rw [hSigEq, aapcs64Sret_match_args nArgs hA rb, aapcs64Sret_match_rets nArgs rb']
          simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
            List.cons_append, List.reverse_reverse, CallSig.sret, List.map_cons, List.map_nil, RegLoc.read]
          rw [readRegLoc_gprs_eq nArgs hA rb]; exact Entails.refl _)))))
      (hOk rb cap hsp (Nat.le_trans hStack (by dsimp only [CallSpec.toAbiSpec] at hcap; rw [hSigEq] at hcap; exact hcap)))
  exact fnSpecAt_of_abiCallOk (by rw [hSigEq]; exact hSpecAbi)

/-- Concrete-`AtomSep` external `sret` (`aapcs64Sret nArgs`) `Op.call` stepper. -/
theorem wpProgOps_call_ext_sret {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {sym : SymId} {cc : CallConvId} {argVars : List VarId}
    {rest : List Op} {env : List Val} {k : List Val → SepProp} {nArgs : Nat}
    {preFn postFn : BitVec 64 → List (BitVec 64) → SepProp}
    {sretPtr : BitVec 64} {xs : List (BitVec 64)} {Pre F : SepProp}
    (hNone : P.fns sym = none) (hExt : ext.calls sym cc (mkV4SretSpec cc nArgs preFn postFn))
    (hArgs : envGetList env argVars = (xs ++ [sretPtr]).map (Val.int .w64))
    (hLen : xs.length = nArgs) (hPre : Pre ⊢ (preFn sretPtr xs ∗ F))
    (hCont : (postFn sretPtr xs ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext cfg ab (fun o _ => onExit o) rest env k) :
    Pre ⊢ wpOps (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext cfg ab (fun o _ => onExit o) (.call sym cc argVars :: rest) env k := by
  refine wpProgOps_call_ext_gpr0 (F := F) hNone hExt hArgs (by simp [hLen]) ?_ ?_
  · simpa [List.reverse_append, List.reverse_reverse] using hPre
  · simpa [List.reverse_append, List.reverse_reverse] using hCont

/-- Concrete-`AtomSep` `bupd`-precondition external `sret` (`aapcs64Sret nArgs`) `Op.call` stepper. -/
theorem wpProgOps_call_ext_sret_bupd {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {sym : SymId} {cc : CallConvId} {argVars : List VarId}
    {rest : List Op} {env : List Val} {k : List Val → SepProp} {nArgs : Nat}
    {preFn postFn : BitVec 64 → List (BitVec 64) → SepProp}
    {sretPtr : BitVec 64} {xs : List (BitVec 64)} {Pre F : SepProp}
    (hNone : P.fns sym = none) (hExt : ext.calls sym cc (mkV4SretSpec cc nArgs preFn postFn))
    (hArgs : envGetList env argVars = (xs ++ [sretPtr]).map (Val.int .w64))
    (hLen : xs.length = nArgs) (hPre : Pre ⊢ |==> (preFn sretPtr xs ∗ F))
    (hCont : (postFn sretPtr xs ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext cfg ab (fun o _ => onExit o) rest env k) :
    Pre ⊢ wpOps (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext cfg ab (fun o _ => onExit o) (.call sym cc argVars :: rest) env k := by
  refine wpProgOps_call_ext_gpr0_bupd (F := F) hNone hExt hArgs (by simp [hLen]) ?_ ?_
  · simpa [List.reverse_append, List.reverse_reverse] using hPre
  · simpa [List.reverse_append, List.reverse_reverse] using hCont

/-- Export an `AbiCallOk` contract for an AAPCS64 `sret` (`aapcs64Sret nArgs`) function from a
    Tier-0 `wpProgCall` proof over `(sretPtr, gprArgs)`. -/
theorem abiCallOk_of_wpProgCall_sret {P : MidProg} {ext : Arm64EnvCtx} {tp : BitVec 64}
    {stackOf : SymId → Nat} {sym : SymId} {ccId : CallConvId} {nArgs : Nat} {abiSpec : AbiSpec}
    (hLinked : Arm64ProgLinked onExit ctx P ext stackOf flavor)
    (hLookup : ext.callConvs.lookup ccId = some (aapcs64Sret nArgs))
    (hStack : stackOf sym ≤ abiSpec.stackNeed)
    (preFn postFn : BitVec 64 → List (BitVec 64) → SepProp)
    (hPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ preFn rb.x8 (aapcs64GprVals nArgs rb))
    (hPost : ∀ rb rb' : MachineRegs, postFn rb.x8 (aapcs64GprVals nArgs rb) ⊢ abiSpec.post rb rb')
    (hWp : ∀ (sretPtr : BitVec 64) (xs : List (BitVec 64)), xs.length = nArgs →
      (ctx ∗ preFn sretPtr xs) ⊢
        wpProgCall arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o) sym ccId
          ((xs ++ [sretPtr]).map (Val.int .w64))
          (fun rets => matchGprList 0 rets fun _ => postFn sretPtr xs))
    (hA : nArgs ≤ 8 := by omega) :
    AbiCallOk onExit (ext.symAddr sym) ctx abiSpec flavor := by
  let v4Spec := mkV4SretSpec ccId nArgs preFn postFn
  have hCore := abiCallOk_of_wpProgCall_ctx (spec := v4Spec) hLinked hLookup
    (callConvToCallSig?_aapcs64Sret nArgs (stackOf sym) flavor hA) fun args => by
    have hBody : ∀ xs : List (BitVec 64), xs.length = nArgs + 1 →
        (ctx ∗ (match xs.reverse with | sretPtr :: revArgs => preFn sretPtr revArgs.reverse | [] => ⌜False⌝)) ⊢
        wpProgCall arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o) sym ccId
          (xs.map (Val.int .w64))
          (fun rets => matchGprList 0 rets fun _ =>
            match xs.reverse with | sretPtr :: revArgs => postFn sretPtr revArgs.reverse | [] => ⌜False⌝) := by
      intro xs hLen
      cases hRev : xs.reverse with
      | nil =>
        have h0 : xs.length = 0 := by
          have := congrArg List.length hRev; simpa [List.length_reverse] using this
        omega
      | cons sretPtr revArgs =>
        have hXs : xs = revArgs.reverse ++ [sretPtr] := by
          have := congrArg List.reverse hRev; simpa using this
        have hRevLen : revArgs.reverse.length = nArgs := by
          have := congrArg List.length hXs
          simp only [List.length_append, List.length_singleton] at this
          omega
        simpa [hXs] using hWp sretPtr revArgs.reverse hRevLen
    simpa [v4Spec, mkV4SretSpec, mkV4GprSpec] using
      wpProgCall_unpack_gprList (nRets := 0) (nArgs + 1) args [] (fun xs hL => hBody xs (by simpa using hL))
  rw [AbiCallOk.def_iff] at hCore ⊢; intro rb cap hsp hcap
  refine Reaches.conseq (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (by
      dsimp only [V4CallSpec.toAbiSpec, v4Spec, mkV4SretSpec, mkV4GprSpec]
      rw [aapcs64Sret_match_args nArgs hA rb]
      simpa [List.reverse_append, List.reverse_reverse] using hPre rb))))
    (fun pc' => sepConj_mono_right _ (sepExists_elim fun rb' => by
      refine Entails.trans ?_ (sepExists_intro _ rb')
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
      dsimp only [V4CallSpec.toAbiSpec, v4Spec, mkV4SretSpec, mkV4GprSpec]
      rw [aapcs64Sret_match_args nArgs hA rb, aapcs64Sret_match_rets nArgs rb']
      simpa [List.reverse_append, List.reverse_reverse] using hPost rb rb'))
    (hCore rb cap hsp (Nat.le_trans hStack hcap))

/-- 1-line `AbiCallOk` → `FnSpecAt` bridge for AAPCS64 `sret` (`aapcs64Sret nArgs`) callees
    without manual `readCallConvArgs` unpacking. -/
theorem fnSpecAt_of_abiCallOk_sret {ccId : CallConvId} {nArgs stackNeed : Nat}
    {abiSpec : AbiSpec} {preFn postFn : BitVec 64 → List (BitVec 64) → SepProp}
    (hStack : abiSpec.stackNeed ≤ stackNeed)
    (hPre : ∀ rb : MachineRegs, preFn rb.x8 (aapcs64GprVals nArgs rb) ⊢ abiSpec.pre rb)
    (hPost : ∀ rb rb' : MachineRegs, abiSpec.post rb rb' ⊢ postFn rb.x8 (aapcs64GprVals nArgs rb))
    (hOk : AbiCallOk onExit entry ctx abiSpec flavor) (hA : nArgs ≤ 8 := by omega) :
    ctx ⊢ FnSpecAt onExit entry
      (V4CallSpec.toCallSpec (aapcs64SretCallSig nArgs stackNeed flavor)
        (mkV4SretSpec ccId nArgs preFn postFn)) :=
  abiCallOk_seam_fnSpecAt (callConvToCallSig?_aapcs64Sret nArgs stackNeed flavor hA) hStack
    (fun rb => by
      dsimp only [mkV4SretSpec, mkV4GprSpec]; rw [aapcs64Sret_match_args nArgs hA rb]
      simpa [List.reverse_append, List.reverse_reverse] using hPre rb)
    (fun rb rb' => by
      dsimp only [mkV4SretSpec, mkV4GprSpec]
      rw [aapcs64Sret_match_args nArgs hA rb, aapcs64Sret_match_rets nArgs rb']
      simpa [List.reverse_append, List.reverse_reverse] using hPost rb rb')
    hOk

/-! ### `x8`-First `CallSig.sret` Entrypoint & Callee Adapters (`[x8, x0, ..., x(nArgs-1)]`) -/

/-- Build an `x8`-first `sret` `V4CallSpec` (`argLocs = [x8, x0, ..., x(nArgs-1)]`, `retLocs = []`,
    matching `CallSig.sret nArgs` and `arm64-decompile`-emitted entry `*_cc` descriptors). -/
@[expose] def mkV4SretFirstSpec (ccId : CallConvId) (nArgs : Nat)
    (preFn postFn : BitVec 64 → List (BitVec 64) → SepProp) : V4CallSpec SepProp :=
  mkV4GprSpec ccId (nArgs + 1) 0
    (fun xs => match xs with | sretPtr :: gprArgs => preFn sretPtr gprArgs | [] => ⌜False⌝)
    (fun xs _ => match xs with | sretPtr :: gprArgs => postFn sretPtr gprArgs | [] => ⌜False⌝)

/-- Convert any V2 `CallSpec` with `CallSig.sret nArgs` (`x8` first) directly into an `x8`-first
    `V4CallSpec` without any argument rotation. -/
@[expose] def V4CallSpec.ofCallSpecSretFirst (ccId : CallConvId) (nArgs : Nat) (spec : CallSpec) :
    V4CallSpec SepProp :=
  mkV4SretFirstSpec ccId nArgs
    (fun sretPtr xs => spec.pre (AbiVal.gpr sretPtr :: xs.map AbiVal.gpr))
    (fun sretPtr xs => spec.post (AbiVal.gpr sretPtr :: xs.map AbiVal.gpr) [])

instance sepNoTpidr_mkV4SretFirstSpec_pre (ccId : CallConvId) (nArgs : Nat)
    (preFn postFn : BitVec 64 → List (BitVec 64) → SepProp)
    [∀ s xs, SepNoTpidr (preFn s xs)] (args : List Val) :
    SepNoTpidr ((mkV4SretFirstSpec ccId nArgs preFn postFn).pre args) := by
  dsimp only [mkV4SretFirstSpec]
  haveI : ∀ xs : List (BitVec 64), SepNoTpidr (match xs with | sretPtr :: gprArgs => preFn sretPtr gprArgs | [] => ⌜False⌝) :=
    fun xs => by cases xs <;> infer_instance
  exact sepNoTpidr_mkV4GprSpec_pre ccId (nArgs + 1) 0 _ _ args

instance sepNoTpidr_mkV4SretFirstSpec_post (ccId : CallConvId) (nArgs : Nat)
    (preFn postFn : BitVec 64 → List (BitVec 64) → SepProp)
    [∀ s xs, SepNoTpidr (postFn s xs)] (args rets : List Val) :
    SepNoTpidr ((mkV4SretFirstSpec ccId nArgs preFn postFn).post args rets) :=
  @sepNoTpidr_mkV4GprSpec_post ccId (nArgs + 1) 0
    (fun xs => match xs with | sretPtr :: gprArgs => preFn sretPtr gprArgs | [] => ⌜False⌝)
    (fun xs _ => match xs with | sretPtr :: gprArgs => postFn sretPtr gprArgs | [] => ⌜False⌝)
    (fun xs _ => by cases xs <;> infer_instance) args rets

instance sepNoTpidr_ofCallSpecSretFirst_pre (ccId : CallConvId) (nArgs : Nat) (spec : CallSpec)
    [∀ xs, SepNoTpidr (spec.pre xs)] (args : List Val) :
    SepNoTpidr ((V4CallSpec.ofCallSpecSretFirst ccId nArgs spec).pre args) :=
  sepNoTpidr_mkV4SretFirstSpec_pre ccId nArgs _ _ args

instance sepNoTpidr_ofCallSpecSretFirst_post (ccId : CallConvId) (nArgs : Nat) (spec : CallSpec)
    [∀ xs rs, SepNoTpidr (spec.post xs rs)] (args rets : List Val) :
    SepNoTpidr ((V4CallSpec.ofCallSpecSretFirst ccId nArgs spec).post args rets) :=
  sepNoTpidr_mkV4SretFirstSpec_post ccId nArgs _ _ args rets

private theorem arm64LocToRegLoc?_eq_sret {l : Arm64Loc}
    (h : arm64LocToRegLoc? l = some .sret) : l = .x ⟨8, by omega⟩ := by
  cases l <;> simp [arm64LocToRegLoc?] at h
  · rename_i r
    split at h
    · cases h
    · split at h
      · exact congrArg Arm64Loc.x (Fin.ext (by omega))
      · repeat (split at h <;> try cases h)
  · repeat (split at h <;> try cases h)

private theorem arm64LocToRegLoc?_eq_x {l : Arm64Loc} {i : Fin 8}
    (h : arm64LocToRegLoc? l = some (.x i)) : l = .x ⟨i.val, by omega⟩ := by
  cases l <;> simp [arm64LocToRegLoc?] at h
  · rename_i r
    split at h
    · simp only [Option.some.injEq, RegLoc.x.injEq] at h
      have hVal : r.val = i.val := congrArg Fin.val h
      exact congrArg Arm64Loc.x (Fin.ext hVal)
    · repeat (split at h <;> try cases h)
  · repeat (split at h <;> try cases h)

private theorem mapM_arm64LocToRegLoc?_nil {ls : List Arm64Loc}
    (h : ls.mapM arm64LocToRegLoc? = some []) : ls = [] := by
  cases ls with
  | nil => rfl
  | cons l rest =>
      simp only [List.mapM_cons] at h
      cases hl : arm64LocToRegLoc? l <;> simp [hl] at h
      cases hr : rest.mapM arm64LocToRegLoc? <;> simp [hr] at h

private theorem mapM_arm64LocToRegLoc?_cons {ls : List Arm64Loc} {r : RegLoc} {rs : List RegLoc}
    (h : ls.mapM arm64LocToRegLoc? = some (r :: rs)) :
    ∃ l rest, ls = l :: rest ∧ arm64LocToRegLoc? l = some r ∧ rest.mapM arm64LocToRegLoc? = some rs := by
  cases ls with
  | nil => simp at h
  | cons l rest =>
      simp only [List.mapM_cons] at h
      cases hl : arm64LocToRegLoc? l with
      | none => simp [hl] at h
      | some r0 =>
          cases hr : rest.mapM arm64LocToRegLoc? with
          | none => simp [hl, hr] at h
          | some rs0 =>
              simp [hl, hr] at h
              obtain ⟨rfl, rfl⟩ := h
              exact ⟨l, rest, rfl, hl, hr⟩

private theorem mapM_arm64LocToRegLoc?_gprs_inv (nArgs : Nat) (hA : nArgs ≤ 8) {ls : List Arm64Loc}
    (h : ls.mapM arm64LocToRegLoc? = some (RegLoc.gprs nArgs)) :
    ls = aapcs64GprLocs nArgs := by
  have go : ∀ (xs : List (Fin 8)) (ls : List Arm64Loc),
      ls.mapM arm64LocToRegLoc? = some (xs.map RegLoc.x) →
      ls = xs.map (fun i => Arm64Loc.x ⟨i.val, by omega⟩) := by
    intro xs
    induction xs with
    | nil => intro ls hl; exact mapM_arm64LocToRegLoc?_nil hl
    | cons x rest ih =>
        intro ls hl
        obtain ⟨l, restL, rfl, hlx, hrest⟩ := mapM_arm64LocToRegLoc?_cons hl
        rw [arm64LocToRegLoc?_eq_x hlx, ih restL hrest]; rfl
  have hEq : ls = ((List.finRange 8).take nArgs).map (fun i => Arm64Loc.x ⟨i.val, by omega⟩) :=
    go ((List.finRange 8).take nArgs) ls (by simpa [RegLoc.gprs, List.map_take] using h)
  rw [hEq]
  match nArgs, hA with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => rfl

private theorem callConv_sretFirst_locs {cc : CallConv Arm64Loc} {nArgs stackNeed : Nat}
    (hSig : callConvToCallSig? cc stackNeed flavor = some (CallSig.sret nArgs stackNeed flavor))
    (hA : nArgs ≤ 8) :
    cc.argLocs = .x ⟨8, by omega⟩ :: aapcs64GprLocs nArgs ∧ cc.retLocs = [] := by
  unfold callConvToCallSig? at hSig
  cases ha : cc.argLocs.mapM arm64LocToRegLoc? with
  | none => simp [ha, callConvToCallSigAux] at hSig
  | some argLocs =>
      cases hr : cc.retLocs.mapM arm64LocToRegLoc? with
      | none => simp [ha, hr, callConvToCallSigAux] at hSig
      | some retLocs =>
          simp only [ha, hr, callConvToCallSigAux, Option.some.injEq] at hSig
          have hArgEq : argLocs = .sret :: RegLoc.gprs nArgs := by
            have := congrArg CallSig.argLocs hSig; simpa [CallSig.sret] using this
          have hRetEq : retLocs = [] := by
            have := congrArg CallSig.retLocs hSig; simpa [CallSig.sret] using this
          rw [hArgEq] at ha; rw [hRetEq] at hr
          obtain ⟨l0, rest, hLs, hl0, hrest⟩ := mapM_arm64LocToRegLoc?_cons ha
          exact ⟨by rw [hLs, arm64LocToRegLoc?_eq_sret hl0, mapM_arm64LocToRegLoc?_gprs_inv nArgs hA hrest],
            mapM_arm64LocToRegLoc?_nil hr⟩

private theorem sretFirst_match_args {cc : CallConv Arm64Loc} {nArgs stackNeed : Nat}
    (hSig : callConvToCallSig? cc stackNeed flavor = some (CallSig.sret nArgs stackNeed flavor))
    (hA : nArgs ≤ 8) (rb : MachineRegs) (k : List (BitVec 64) → SepProp) :
    matchGprList (nArgs + 1) (readCallConvArgs cc rb) k = k (rb.x8 :: aapcs64GprVals nArgs rb) := by
  have ⟨hArgs, _⟩ := callConv_sretFirst_locs hSig hA
  dsimp only [readCallConvArgs]
  rw [hArgs, List.map_cons]
  exact matchGprList_aapcs64GprVals nArgs hA rb (fun vs => k (rb.x8 :: vs))

private theorem sretFirst_match_rets {cc : CallConv Arm64Loc} {nArgs stackNeed : Nat}
    (hSig : callConvToCallSig? cc stackNeed flavor = some (CallSig.sret nArgs stackNeed flavor))
    (hA : nArgs ≤ 8) (rb : MachineRegs) (k : List (BitVec 64) → SepProp) :
    matchGprList 0 (readCallConvRets cc rb) k = k [] := by
  have ⟨_, hRets⟩ := callConv_sretFirst_locs hSig hA
  dsimp only [readCallConvRets]; rw [hRets]; rfl

/-- Export an `AbiCallOk` contract for an `x8`-first `CallSig.sret` entrypoint (`[x8, x0, ..., x(nArgs-1)]`,
    matching `arm64-decompile`-emitted `*_cc` descriptors) from a Tier-0 `wpProgCall` proof over
    `(sretPtr, gprArgs)`. Eliminates custom `mkSretFirstSpec` boilerplate for Rust `sret` functions. -/
theorem abiCallOk_of_wpProgCall_sret_first {P : MidProg} {ext : Arm64EnvCtx} {tp : BitVec 64}
    {stackOf : SymId → Nat} {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc}
    {nArgs : Nat} {abiSpec : AbiSpec}
    (hLinked : Arm64ProgLinked onExit ctx P ext stackOf flavor)
    (hLookup : ext.callConvs.lookup ccId = some cc)
    (hStack : stackOf sym ≤ abiSpec.stackNeed)
    (preFn postFn : BitVec 64 → List (BitVec 64) → SepProp)
    (hPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ preFn rb.x8 (aapcs64GprVals nArgs rb))
    (hPost : ∀ rb rb' : MachineRegs, postFn rb.x8 (aapcs64GprVals nArgs rb) ⊢ abiSpec.post rb rb')
    (hWp : ∀ (sretPtr : BitVec 64) (xs : List (BitVec 64)), xs.length = nArgs →
      (ctx ∗ preFn sretPtr xs) ⊢
        wpProgCall arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o) sym ccId
          ((sretPtr :: xs).map (Val.int .w64))
          (fun rets => matchGprList 0 rets fun _ => postFn sretPtr xs))
    (hSig : callConvToCallSig? cc (stackOf sym) flavor = some (CallSig.sret nArgs (stackOf sym) flavor) := by rfl)
    (hA : nArgs ≤ 8 := by omega) :
    AbiCallOk onExit (ext.symAddr sym) ctx abiSpec flavor := by
  let v4Spec := mkV4SretFirstSpec ccId nArgs preFn postFn
  have hCore := abiCallOk_of_wpProgCall_ctx (spec := v4Spec) hLinked hLookup hSig fun args => by
    have hBody : ∀ xs : List (BitVec 64), xs.length = nArgs + 1 →
        (ctx ∗ (match xs with | sretPtr :: gprArgs => preFn sretPtr gprArgs | [] => ⌜False⌝)) ⊢
        wpProgCall arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o) sym ccId
          (xs.map (Val.int .w64))
          (fun rets => matchGprList 0 rets fun _ =>
            match xs with | sretPtr :: gprArgs => postFn sretPtr gprArgs | [] => ⌜False⌝) := by
      intro xs hLen
      cases xs with
      | nil => simp at hLen
      | cons sretPtr gprArgs =>
          exact hWp sretPtr gprArgs (by simpa using hLen)
    simpa [v4Spec, mkV4SretFirstSpec, mkV4GprSpec] using
      wpProgCall_unpack_gprList (nRets := 0) (nArgs + 1) args [] (fun xs hL => hBody xs (by simpa using hL))
  rw [AbiCallOk.def_iff] at hCore ⊢; intro rb cap hsp hcap
  refine Reaches.conseq (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (by
      dsimp only [V4CallSpec.toAbiSpec, v4Spec, mkV4SretFirstSpec, mkV4GprSpec]
      rw [sretFirst_match_args hSig hA rb]
      exact hPre rb))))
    (fun pc' => sepConj_mono_right _ (sepExists_elim fun rb' => by
      refine Entails.trans ?_ (sepExists_intro _ rb')
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
      dsimp only [V4CallSpec.toAbiSpec, v4Spec, mkV4SretFirstSpec, mkV4GprSpec]
      rw [sretFirst_match_args hSig hA rb, sretFirst_match_rets hSig hA rb']
      exact hPost rb rb'))
    (hCore rb cap hsp (Nat.le_trans hStack hcap))

/-- `Tpidr` variant of `abiCallOk_of_wpProgCall_sret_first` for `x8`-first `CallSig.sret` entrypoints. -/
theorem abiCallOk_of_wpProgCall_sret_first_tpidr {P : MidProg} {ext : Arm64EnvCtx}
    {stackOf : SymId → Nat} {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc}
    {nArgs : Nat} {abiSpec : AbiSpec}
    (hLinked : Arm64ProgLinkedTpidr onExit ctx P ext stackOf flavor)
    (hLookup : ext.callConvs.lookup ccId = some cc)
    (hStack : stackOf sym ≤ abiSpec.stackNeed)
    (preFn postFn : BitVec 64 → List (BitVec 64) → SepProp)
    [∀ s xs, SepNoTpidr (preFn s xs)] [∀ s xs, SepNoTpidr (postFn s xs)]
    (hPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ preFn rb.x8 (aapcs64GprVals nArgs rb))
    (hPost : ∀ rb rb' : MachineRegs, postFn rb.x8 (aapcs64GprVals nArgs rb) ⊢ abiSpec.post rb rb')
    (hWp : ∀ (tp sretPtr : BitVec 64) (xs : List (BitVec 64)), xs.length = nArgs →
      (ctx ∗ preFn sretPtr xs) ⊢
        wpProgCall arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o) sym ccId
          ((sretPtr :: xs).map (Val.int .w64))
          (fun rets => matchGprList 0 rets fun _ => postFn sretPtr xs))
    (hSig : callConvToCallSig? cc (stackOf sym) flavor = some (CallSig.sret nArgs (stackOf sym) flavor) := by rfl)
    (hA : nArgs ≤ 8 := by omega) :
    AbiCallOk onExit (ext.symAddr sym) ctx abiSpec flavor := by
  let v4Spec := mkV4SretFirstSpec ccId nArgs preFn postFn
  have hCore := abiCallOk_of_wpProgCall_tpidr_ctx (spec := v4Spec) hLinked hLookup hSig fun tp args => by
    have hBody : ∀ xs : List (BitVec 64), xs.length = nArgs + 1 →
        (ctx ∗ (match xs with | sretPtr :: gprArgs => preFn sretPtr gprArgs | [] => ⌜False⌝)) ⊢
        wpProgCall arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o) sym ccId
          (xs.map (Val.int .w64))
          (fun rets => matchGprList 0 rets fun _ =>
            match xs with | sretPtr :: gprArgs => postFn sretPtr gprArgs | [] => ⌜False⌝) := by
      intro xs hLen
      cases xs with
      | nil => simp at hLen
      | cons sretPtr gprArgs =>
          exact hWp tp sretPtr gprArgs (by simpa using hLen)
    simpa [v4Spec, mkV4SretFirstSpec, mkV4GprSpec] using
      wpProgCall_unpack_gprList (nRets := 0) (nArgs + 1) args [] (fun xs hL => hBody xs (by simpa using hL))
  rw [AbiCallOk.def_iff] at hCore ⊢; intro rb cap hsp hcap
  refine Reaches.conseq (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (by
      dsimp only [V4CallSpec.toAbiSpec, v4Spec, mkV4SretFirstSpec, mkV4GprSpec]
      rw [sretFirst_match_args hSig hA rb]
      exact hPre rb))))
    (fun pc' => sepConj_mono_right _ (sepExists_elim fun rb' => by
      refine Entails.trans ?_ (sepExists_intro _ rb')
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
      dsimp only [V4CallSpec.toAbiSpec, v4Spec, mkV4SretFirstSpec, mkV4GprSpec]
      rw [sretFirst_match_args hSig hA rb, sretFirst_match_rets hSig hA rb']
      exact hPost rb rb'))
    (hCore rb cap hsp (Nat.le_trans hStack hcap))

/-- Export a V2 `FnSpecAt onExit (ext.symAddr sym) spec` directly for any `CallSpec` with
    `spec.sig = CallSig.sret nArgs sn flavor` from an `x8`-first Tier-0 `wpProgCall` proof. -/
theorem fnSpecAt_of_wpProgCall_sret_first {P : MidProg} {ext : Arm64EnvCtx} {tp : BitVec 64}
    {stackOf : SymId → Nat} {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc}
    {nArgs sn : Nat} {spec : CallSpec}
    (hLinked : Arm64ProgLinked onExit ctx P ext stackOf flavor)
    (hLookup : ext.callConvs.lookup ccId = some cc)
    (hSigSpec : spec.sig = CallSig.sret nArgs sn flavor)
    (hStack : stackOf sym ≤ sn)
    (hWp : ∀ (sretPtr : BitVec 64) (xs : List (BitVec 64)), xs.length = nArgs →
      (ctx ∗ spec.pre (AbiVal.gpr sretPtr :: xs.map AbiVal.gpr)) ⊢
        wpProgCall arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o) sym ccId
          ((sretPtr :: xs).map (Val.int .w64))
          (fun rets => matchGprList 0 rets fun _ =>
            spec.post (AbiVal.gpr sretPtr :: xs.map AbiVal.gpr) []))
    (hSig : callConvToCallSig? cc (stackOf sym) flavor = some (CallSig.sret nArgs (stackOf sym) flavor) := by rfl)
    (hA : nArgs ≤ 8 := by omega) :
    ctx ⊢ FnSpecAt onExit (ext.symAddr sym) spec := by
  have hSpecAbi : AbiCallOk onExit (ext.symAddr sym) ctx spec.toAbiSpec flavor :=
    abiCallOk_of_wpProgCall_sret_first hLinked hLookup
      (by dsimp only [CallSpec.toAbiSpec]; rw [hSigSpec]; exact hStack)
      (fun sretPtr xs => spec.pre (AbiVal.gpr sretPtr :: xs.map AbiVal.gpr))
      (fun sretPtr xs => spec.post (AbiVal.gpr sretPtr :: xs.map AbiVal.gpr) [])
      (fun rb => by
        dsimp only [CallSpec.toAbiSpec, CallSig.readArgs]; rw [hSigSpec]
        simp only [CallSig.sret, List.map_cons, RegLoc.read]
        rw [readRegLoc_gprs_eq nArgs hA rb]; exact Entails.refl _)
      (fun rb rb' => by
        dsimp only [CallSpec.toAbiSpec, CallSig.readArgs, CallSig.readRets]; rw [hSigSpec]
        simp only [CallSig.sret, List.map_cons, List.map_nil, RegLoc.read]
        rw [readRegLoc_gprs_eq nArgs hA rb]; exact Entails.refl _)
      hWp hSig hA
  exact fnSpecAt_of_abiCallOk (by rw [hSigSpec]; exact hSpecAbi)

/-- Adapt any `ctx ⊢ FnSpecAt onExit entry spec` (`CallSig.sret nArgs`) directly to an `x8`-first
    `V4CallSpec.ofCallSpecSretFirst` for use in `Arm64EnvCtx` / `Arm64ProgLinked`. -/
theorem fnSpecAt_ofCallSpecSretFirst {ccId : CallConvId} {cc : CallConv Arm64Loc}
    {nArgs sn stackNeed : Nat} {spec : CallSpec}
    (hSigEq : spec.sig = CallSig.sret nArgs sn flavor) (hStack : sn ≤ stackNeed)
    (hFn : ctx ⊢ FnSpecAt onExit entry spec)
    (hSig : callConvToCallSig? cc stackNeed flavor = some (CallSig.sret nArgs stackNeed flavor) := by rfl)
    (hA : nArgs ≤ 8 := by omega) :
    ctx ⊢ FnSpecAt onExit entry
      (V4CallSpec.toCallSpec (CallSig.sret nArgs stackNeed flavor)
        (V4CallSpec.ofCallSpecSretFirst ccId nArgs spec)) := by
  have hAbi := abiCallOk_of_fnSpecAt hFn; rw [hSigEq] at hAbi
  refine fnSpecAt_of_toAbiSpec hSig ?_
  rw [AbiCallOk.def_iff] at hAbi ⊢; intro rb cap hsp hcap
  refine Reaches.conseq (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (by
      dsimp only [V4CallSpec.toAbiSpec, V4CallSpec.ofCallSpecSretFirst, mkV4SretFirstSpec, mkV4GprSpec,
        CallSpec.toAbiSpec, CallSig.readArgs]
      rw [hSigEq, sretFirst_match_args hSig hA rb]
      simp only [CallSig.sret, List.map_cons, RegLoc.read]
      rw [readRegLoc_gprs_eq nArgs hA rb]; exact Entails.refl _))))
    (fun pc' => sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (by
        dsimp only [V4CallSpec.toAbiSpec, V4CallSpec.ofCallSpecSretFirst, mkV4SretFirstSpec, mkV4GprSpec,
          CallSpec.toAbiSpec, CallSig.readArgs, CallSig.readRets]
        rw [hSigEq, sretFirst_match_args hSig hA rb, sretFirst_match_rets hSig hA rb']
        simp only [CallSig.sret, List.map_cons, List.map_nil, RegLoc.read]
        rw [readRegLoc_gprs_eq nArgs hA rb]; exact Entails.refl _)))))
    (hAbi rb cap hsp (Nat.le_trans (by dsimp only [CallSpec.toAbiSpec]; rw [hSigEq]; exact hStack) hcap))

end SretCombinators

/-! ## 8. Multi-Entrypoint `Arm64EnvCtx` / `Arm64ExtSound` / `Arm64ProgLinked` & `AbiCallOk` Builders -/

/-- External-call soundness obligation for `ext : Arm64EnvCtx` against `ctx` and `stackOf`. -/
@[expose] def Arm64ExtSound (onExit : ProcessOutcome → Prop) (ctx : SepProp)
    (ext : Arm64EnvCtx) (stackOf : SymId → Nat) (flavor : AbiFlavor := .sysv) : Prop :=
  ∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : CallSig) (sp : V4CallSpec SepProp),
    ext.calls s cId sp → ext.callConvs.lookup cId = some c →
    callConvToCallSig? c (stackOf s) flavor = some sig →
    ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig sp)

section MultiEntrypointBuilders
variable {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
  {flavor : AbiFlavor}

omit [SepPersistent ctx] in
/-- Base case: `Arm64EnvCtx.empty` has no external calls, so `Arm64ExtSound` is trivial. -/
theorem arm64ExtSound_empty (symAddr : SymId → BitVec 64) (callConvs : CallConvTable Arm64Loc)
    (stackOf : SymId → Nat) :
    Arm64ExtSound onExit ctx (Arm64EnvCtx.empty symAddr callConvs) stackOf flavor :=
  fun _ _ _ _ _ h => False.elim h

omit [SepPersistent ctx] in
/-- Extend an `Arm64ExtSound` proof by one external callee `(sym, ccId, spec)`. -/
theorem arm64ExtSound_withCall {ext : Arm64EnvCtx} {stackOf : SymId → Nat}
    {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc} {sig : CallSig}
    {spec : V4CallSpec SepProp}
    (hPrev : Arm64ExtSound onExit ctx ext stackOf flavor)
    (hCc : ext.callConvs.lookup ccId = some cc)
    (hSig : callConvToCallSig? cc (stackOf sym) flavor = some sig)
    (hFn : ctx ⊢ FnSpecAt onExit (ext.symAddr sym) (V4CallSpec.toCallSpec sig spec)) :
    Arm64ExtSound onExit ctx (ext.withCall sym ccId spec) stackOf flavor := by
  intro s cId c sig' sp hCall hLk hSig'
  rcases hCall with ⟨rfl, rfl, rfl⟩ | hOld
  · change ext.callConvs.lookup cId = some c at hLk
    rw [hCc] at hLk; cases hLk
    rw [hSig] at hSig'; cases hSig'
    exact hFn
  · exact hPrev s cId c sig' sp hOld hLk hSig'

/-- Extend an `Arm64ExtSound` proof directly from a V2 `CallSpec` (`CallSig.c nArgs nRets`). -/
theorem arm64ExtSound_withCall_callSpec {ext : Arm64EnvCtx} {stackOf : SymId → Nat}
    {sym : SymId} {ccId : CallConvId} {nArgs nRets sn : Nat} {spec : CallSpec}
    (hPrev : Arm64ExtSound onExit ctx ext stackOf flavor)
    (hCc : ext.callConvs.lookup ccId = some (aapcs64CallConv nArgs nRets 0 0 false))
    (hSigEq : spec.sig = CallSig.c nArgs nRets sn flavor)
    (hStack : sn ≤ stackOf sym)
    (hFn : ctx ⊢ FnSpecAt onExit (ext.symAddr sym) spec)
    (hA : nArgs ≤ 8 := by omega) (hR : nRets ≤ 8 := by omega) :
    Arm64ExtSound onExit ctx (ext.withCall sym ccId (V4CallSpec.ofCallSpecExact ccId nArgs nRets spec)) stackOf flavor :=
  arm64ExtSound_withCall hPrev hCc (callConvToCallSig?_aapcs64C nArgs nRets (stackOf sym) flavor hA hR)
    (fnSpecAt_ofCallSpecExact hSigEq hStack hFn hA hR)

/-- Extend an `Arm64ExtSound` proof directly from a V2 `sret` `CallSpec` (`CallSig.sret nArgs`). -/
theorem arm64ExtSound_withCall_sret {ext : Arm64EnvCtx} {stackOf : SymId → Nat}
    {sym : SymId} {ccId : CallConvId} {nArgs sn : Nat} {spec : CallSpec}
    (hPrev : Arm64ExtSound onExit ctx ext stackOf flavor)
    (hCc : ext.callConvs.lookup ccId = some (aapcs64Sret nArgs))
    (hSigEq : spec.sig = CallSig.sret nArgs sn flavor)
    (hStack : sn ≤ stackOf sym)
    (hFn : ctx ⊢ FnSpecAt onExit (ext.symAddr sym) spec)
    (hA : nArgs ≤ 8 := by omega) :
    Arm64ExtSound onExit ctx (ext.withCall sym ccId (V4CallSpec.ofCallSpecSret ccId nArgs spec)) stackOf flavor :=
  arm64ExtSound_withCall hPrev hCc (callConvToCallSig?_aapcs64Sret nArgs (stackOf sym) flavor hA)
    (fnSpecAt_ofCallSpecSret hSigEq hStack hFn hA)

/-- Extend an `Arm64ExtSound` proof directly from a V2 `sret` `CallSpec` (`CallSig.sret nArgs`)
    registered under an `x8`-first `CallConv`. -/
theorem arm64ExtSound_withCall_sret_first {ext : Arm64EnvCtx} {stackOf : SymId → Nat}
    {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc} {nArgs sn : Nat} {spec : CallSpec}
    (hPrev : Arm64ExtSound onExit ctx ext stackOf flavor)
    (hCc : ext.callConvs.lookup ccId = some cc)
    (hSigEq : spec.sig = CallSig.sret nArgs sn flavor)
    (hStack : sn ≤ stackOf sym)
    (hFn : ctx ⊢ FnSpecAt onExit (ext.symAddr sym) spec)
    (hSig : callConvToCallSig? cc (stackOf sym) flavor = some (CallSig.sret nArgs (stackOf sym) flavor) := by rfl)
    (hA : nArgs ≤ 8 := by omega) :
    Arm64ExtSound onExit ctx (ext.withCall sym ccId (V4CallSpec.ofCallSpecSretFirst ccId nArgs spec)) stackOf flavor :=
  arm64ExtSound_withCall hPrev hCc hSig (fnSpecAt_ofCallSpecSretFirst hSigEq hStack hFn hSig hA)

/-- 1-line `AbiCallOk` → `FnSpecAt` bridge for GPR C functions without manual `readCallConvArgs`
    / `injection` unpacking. -/
theorem fnSpecAt_of_abiCallOk_gpr {entry : BitVec 64} {ccId : CallConvId} {nArgs nRets stackNeed : Nat}
    {abiSpec : AbiSpec} {preFn : List (BitVec 64) → SepProp}
    {postFn : List (BitVec 64) → List (BitVec 64) → SepProp}
    (hStack : abiSpec.stackNeed ≤ stackNeed)
    (hPre : ∀ rb : MachineRegs, preFn (aapcs64GprVals nArgs rb) ⊢ abiSpec.pre rb)
    (hPost : ∀ rb rb' : MachineRegs, abiSpec.post rb rb' ⊢ postFn (aapcs64GprVals nArgs rb) (aapcs64GprVals nRets rb'))
    (hOk : AbiCallOk onExit entry ctx abiSpec flavor)
    (hA : nArgs ≤ 8 := by omega) (hR : nRets ≤ 8 := by omega) :
    ctx ⊢ FnSpecAt onExit entry
      (V4CallSpec.toCallSpec (CallSig.c nArgs nRets stackNeed flavor)
        (mkV4GprSpec ccId nArgs nRets preFn postFn)) :=
  abiCallOk_seam_fnSpecAt (callConvToCallSig?_aapcs64C nArgs nRets stackNeed flavor hA hR) hStack
    (fun rb => by dsimp only [mkV4GprSpec]; rw [aapcs64_match_args nArgs nRets hA rb]; exact hPre rb)
    (fun rb rb' => by
      dsimp only [mkV4GprSpec]; rw [aapcs64_match_args nArgs nRets hA rb, aapcs64_match_rets nArgs nRets hR rb']
      exact hPost rb rb')
    hOk

/-- Extend an `Arm64ExtSound` proof directly from a legacy V1/V2 `AbiCallOk` theorem (zero manual
    `readCallConvArgs` list projections). -/
theorem arm64ExtSound_withCall_abiCallOk_gpr {ext : Arm64EnvCtx} {stackOf : SymId → Nat}
    {sym : SymId} {ccId : CallConvId} {nArgs nRets : Nat} {abiSpec : AbiSpec}
    {preFn : List (BitVec 64) → SepProp} {postFn : List (BitVec 64) → List (BitVec 64) → SepProp}
    (hPrev : Arm64ExtSound onExit ctx ext stackOf flavor)
    (hCc : ext.callConvs.lookup ccId = some (aapcs64CallConv nArgs nRets 0 0 false))
    (hStack : abiSpec.stackNeed ≤ stackOf sym)
    (hPre : ∀ rb : MachineRegs, preFn (aapcs64GprVals nArgs rb) ⊢ abiSpec.pre rb)
    (hPost : ∀ rb rb' : MachineRegs, abiSpec.post rb rb' ⊢ postFn (aapcs64GprVals nArgs rb) (aapcs64GprVals nRets rb'))
    (hOk : AbiCallOk onExit (ext.symAddr sym) ctx abiSpec flavor)
    (hA : nArgs ≤ 8 := by omega) (hR : nRets ≤ 8 := by omega) :
    Arm64ExtSound onExit ctx (ext.withCall sym ccId (mkV4GprSpec ccId nArgs nRets preFn postFn)) stackOf flavor :=
  arm64ExtSound_withCall hPrev hCc (callConvToCallSig?_aapcs64C nArgs nRets (stackOf sym) flavor hA hR)
    (fnSpecAt_of_abiCallOk_gpr hStack hPre hPost hOk hA hR)

omit [SepPersistent ctx] in
/-- Extend an `Arm64ExtSound` proof by a parametric family of external callee contracts. -/
theorem arm64ExtSound_withCallFam {α : Type _} {ext : Arm64EnvCtx} {stackOf : SymId → Nat}
    {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc} {sig : CallSig}
    {specFam : α → V4CallSpec SepProp}
    (hPrev : Arm64ExtSound onExit ctx ext stackOf flavor)
    (hCc : ext.callConvs.lookup ccId = some cc)
    (hSig : callConvToCallSig? cc (stackOf sym) flavor = some sig)
    (hFn : ∀ x : α, ctx ⊢ FnSpecAt onExit (ext.symAddr sym) (V4CallSpec.toCallSpec sig (specFam x))) :
    Arm64ExtSound onExit ctx (ext.withCallFam sym ccId specFam) stackOf flavor := by
  intro s cId c sig' sp hCall hLk hSig'
  rcases hCall with ⟨rfl, rfl, x, rfl⟩ | hOld
  · change ext.callConvs.lookup cId = some c at hLk
    rw [hCc] at hLk; cases hLk
    rw [hSig] at hSig'; cases hSig'
    exact hFn x
  · exact hPrev s cId c sig' sp hOld hLk hSig'

/-- Extend an `Arm64ExtSound` proof by a parametric family of GPR `AbiCallOk` external callees. -/
theorem arm64ExtSound_withCallFam_abiCallOk_gpr {α : Type _} {ext : Arm64EnvCtx}
    {stackOf : SymId → Nat} {sym : SymId} {ccId : CallConvId} {nArgs nRets : Nat}
    {abiSpec : α → AbiSpec} {preFn : α → List (BitVec 64) → SepProp}
    {postFn : α → List (BitVec 64) → List (BitVec 64) → SepProp}
    (hPrev : Arm64ExtSound onExit ctx ext stackOf flavor)
    (hCc : ext.callConvs.lookup ccId = some (aapcs64CallConv nArgs nRets 0 0 false))
    (hStack : ∀ x, (abiSpec x).stackNeed ≤ stackOf sym)
    (hPre : ∀ x (rb : MachineRegs), preFn x (aapcs64GprVals nArgs rb) ⊢ (abiSpec x).pre rb)
    (hPost : ∀ x (rb rb' : MachineRegs),
      (abiSpec x).post rb rb' ⊢ postFn x (aapcs64GprVals nArgs rb) (aapcs64GprVals nRets rb'))
    (hOk : ∀ x, AbiCallOk onExit (ext.symAddr sym) ctx (abiSpec x) flavor)
    (hA : nArgs ≤ 8 := by omega) (hR : nRets ≤ 8 := by omega) :
    Arm64ExtSound onExit ctx
      (ext.withCallFam sym ccId (fun x => mkV4GprSpec ccId nArgs nRets (preFn x) (postFn x)))
      stackOf flavor :=
  arm64ExtSound_withCallFam hPrev hCc (callConvToCallSig?_aapcs64C nArgs nRets (stackOf sym) flavor hA hR)
    fun x => fnSpecAt_of_abiCallOk_gpr (hStack x) (hPre x) (hPost x) (hOk x) hA hR

/-- Extend an `Arm64ExtSound` proof by a parametric family of AAPCS64 `sret` `AbiCallOk` callees. -/
theorem arm64ExtSound_withCallFam_sret {α : Type _} {ext : Arm64EnvCtx}
    {stackOf : SymId → Nat} {sym : SymId} {ccId : CallConvId} {nArgs : Nat}
    {abiSpec : α → AbiSpec} {preFn postFn : α → BitVec 64 → List (BitVec 64) → SepProp}
    (hPrev : Arm64ExtSound onExit ctx ext stackOf flavor)
    (hCc : ext.callConvs.lookup ccId = some (aapcs64Sret nArgs))
    (hStack : ∀ x, (abiSpec x).stackNeed ≤ stackOf sym)
    (hPre : ∀ x (rb : MachineRegs), preFn x rb.x8 (aapcs64GprVals nArgs rb) ⊢ (abiSpec x).pre rb)
    (hPost : ∀ x (rb rb' : MachineRegs),
      (abiSpec x).post rb rb' ⊢ postFn x rb.x8 (aapcs64GprVals nArgs rb))
    (hOk : ∀ x, AbiCallOk onExit (ext.symAddr sym) ctx (abiSpec x) flavor)
    (hA : nArgs ≤ 8 := by omega) :
    Arm64ExtSound onExit ctx
      (ext.withCallFam sym ccId (fun x => mkV4SretSpec ccId nArgs (preFn x) (postFn x)))
      stackOf flavor :=
  arm64ExtSound_withCallFam hPrev hCc (callConvToCallSig?_aapcs64Sret nArgs (stackOf sym) flavor hA)
    fun x => fnSpecAt_of_abiCallOk_sret (hStack x) (hPre x) (hPost x) (hOk x) hA

/-- Extend an `Arm64ExtSound` proof by a parametric family of V2 `CallSpec` callees
    (`CallSig.c nArgs nRets`, e.g., parametric `memcpy`/`realloc` contracts). -/
theorem arm64ExtSound_withCallFam_callSpec {α : Type _} {ext : Arm64EnvCtx}
    {stackOf : SymId → Nat} {sym : SymId} {ccId : CallConvId} {nArgs nRets : Nat}
    {sn : α → Nat} {specFam : α → CallSpec}
    (hPrev : Arm64ExtSound onExit ctx ext stackOf flavor)
    (hCc : ext.callConvs.lookup ccId = some (aapcs64CallConv nArgs nRets 0 0 false))
    (hSigEq : ∀ x, (specFam x).sig = CallSig.c nArgs nRets (sn x) flavor)
    (hStack : ∀ x, sn x ≤ stackOf sym)
    (hFn : ∀ x, ctx ⊢ FnSpecAt onExit (ext.symAddr sym) (specFam x))
    (hA : nArgs ≤ 8 := by omega) (hR : nRets ≤ 8 := by omega) :
    Arm64ExtSound onExit ctx
      (ext.withCallFam sym ccId (fun x => V4CallSpec.ofCallSpecExact ccId nArgs nRets (specFam x)))
      stackOf flavor :=
  arm64ExtSound_withCallFam hPrev hCc (callConvToCallSig?_aapcs64C nArgs nRets (stackOf sym) flavor hA hR)
    fun x => fnSpecAt_ofCallSpecExact (hSigEq x) (hStack x) (hFn x) hA hR

/-- Extend an `Arm64ExtSound` proof by a parametric family of V2 `sret` `CallSpec` callees
    (`CallSig.sret nArgs`). -/
theorem arm64ExtSound_withCallFam_callSpec_sret {α : Type _} {ext : Arm64EnvCtx}
    {stackOf : SymId → Nat} {sym : SymId} {ccId : CallConvId} {nArgs : Nat}
    {sn : α → Nat} {specFam : α → CallSpec}
    (hPrev : Arm64ExtSound onExit ctx ext stackOf flavor)
    (hCc : ext.callConvs.lookup ccId = some (aapcs64Sret nArgs))
    (hSigEq : ∀ x, (specFam x).sig = CallSig.sret nArgs (sn x) flavor)
    (hStack : ∀ x, sn x ≤ stackOf sym)
    (hFn : ∀ x, ctx ⊢ FnSpecAt onExit (ext.symAddr sym) (specFam x))
    (hA : nArgs ≤ 8 := by omega) :
    Arm64ExtSound onExit ctx
      (ext.withCallFam sym ccId (fun x => V4CallSpec.ofCallSpecSret ccId nArgs (specFam x)))
      stackOf flavor :=
  arm64ExtSound_withCallFam hPrev hCc (callConvToCallSig?_aapcs64Sret nArgs (stackOf sym) flavor hA)
    fun x => fnSpecAt_ofCallSpecSret (hSigEq x) (hStack x) (hFn x) hA

/-- Empty `MidProg` linking base case (`NoTpidr`). -/
theorem arm64ProgLinked_empty {ext : Arm64EnvCtx} {stackOf : SymId → Nat}
    (hExt : Arm64ExtSound onExit ctx ext stackOf flavor) :
    Arm64ProgLinked onExit ctx MidProg.empty ext stackOf flavor where
  extSound s cId c sig sp _ hCall hLk hSig := hExt s cId c sig sp hCall hLk hSig
  fnLower _ _ _ _ hLk := by rw [MidProg.lookup_empty] at hLk; cases hLk

/-- Incrementally add one internal function to `Arm64ProgLinked` (no manual `by_cases` dispatcher). -/
theorem arm64ProgLinked_add {P : MidProg} {ext : Arm64EnvCtx} {stackOf : SymId → Nat}
    {sym : SymId} {mf : MidFn} {cc : CallConv Arm64Loc}
    (hPrev : Arm64ProgLinked onExit ctx P ext stackOf flavor)
    (hCc : ext.callConvs.lookup mf.cc = some cc)
    (hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd → envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : CallSig) (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c → callConvToCallSig? c (stackOf s) flavor = some sig →
        envCtx.calls s cId sp → ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig sp)) →
      Arm64AbiLowerSoundTermNoTpidrWith onExit (ext.symAddr sym) ctx envCtx cc (stackOf sym) flavor mf.abPred mf.fn) :
    Arm64ProgLinked onExit ctx (MidProg.add P sym mf) ext stackOf flavor where
  extSound s cId c sig sp hNone hCall hLk hSig := by
    by_cases hEq : s = sym
    · subst hEq; rw [MidProg.lookup_add_eq] at hNone; cases hNone
    · rw [MidProg.lookup_add_ne _ _ hEq] at hNone
      exact hPrev.extSound s cId c sig sp hNone hCall hLk hSig
  fnLower s mf' c envCtx hLookup hC hSym hInd hConv hEnv := by
    by_cases hEq : s = sym
    · subst hEq; rw [MidProg.lookup_add_eq] at hLookup; cases hLookup
      rw [hCc] at hC; cases hC; exact hLower envCtx hSym hInd hConv hEnv
    · rw [MidProg.lookup_add_ne _ _ hEq] at hLookup
      exact hPrev.fnLower s mf' c envCtx hLookup hC hSym hInd hConv hEnv

/-- Dot-notation alias for `arm64ProgLinked_add`. -/
theorem Arm64ProgLinked.add {P : MidProg} {ext : Arm64EnvCtx} {stackOf : SymId → Nat}
    {sym : SymId} {mf : MidFn} {cc : CallConv Arm64Loc}
    (hPrev : Arm64ProgLinked onExit ctx P ext stackOf flavor)
    (hCc : ext.callConvs.lookup mf.cc = some cc)
    (hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd → envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : CallSig) (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c → callConvToCallSig? c (stackOf s) flavor = some sig →
        envCtx.calls s cId sp → ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig sp)) →
      Arm64AbiLowerSoundTermNoTpidrWith onExit (ext.symAddr sym) ctx envCtx cc (stackOf sym) flavor mf.abPred mf.fn) :
    Arm64ProgLinked onExit ctx (MidProg.add P sym mf) ext stackOf flavor :=
  arm64ProgLinked_add hPrev hCc hLower

/-- Empty `MidProg` linking base case (`Tpidr`). -/
theorem arm64ProgLinkedTpidr_empty {ext : Arm64EnvCtx} {stackOf : SymId → Nat}
    (hExt : Arm64ExtSound onExit ctx ext stackOf flavor) :
    Arm64ProgLinkedTpidr onExit ctx MidProg.empty ext stackOf flavor where
  extSound s cId c sig sp _ hCall hLk hSig := hExt s cId c sig sp hCall hLk hSig
  fnLower _ _ _ _ _ _ _ hLk := by rw [MidProg.lookup_empty] at hLk; cases hLk

/-- Incrementally add one internal function to `Arm64ProgLinkedTpidr`. -/
theorem arm64ProgLinkedTpidr_add {P : MidProg} {ext : Arm64EnvCtx} {stackOf : SymId → Nat}
    {sym : SymId} {mf : MidFn} {cc : CallConv Arm64Loc}
    (hPrev : Arm64ProgLinkedTpidr onExit ctx P ext stackOf flavor)
    (hCc : ext.callConvs.lookup mf.cc = some cc)
    (hLower : ∀ (ctx' : SepProp) [SepPersistent ctx'] (envCtx : Arm64EnvCtx),
      (ctx' ⊢ ctx) → envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd → envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : CallSig) (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c → callConvToCallSig? c (stackOf s) flavor = some sig →
        envCtx.calls s cId sp → ctx' ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig sp)) →
      Arm64AbiLowerSoundTermTpidrWith onExit (ext.symAddr sym) ctx' envCtx cc (stackOf sym) flavor mf.abPred mf.fn) :
    Arm64ProgLinkedTpidr onExit ctx (MidProg.add P sym mf) ext stackOf flavor where
  extSound s cId c sig sp hNone hCall hLk hSig := by
    by_cases hEq : s = sym
    · subst hEq; rw [MidProg.lookup_add_eq] at hNone; cases hNone
    · rw [MidProg.lookup_add_ne _ _ hEq] at hNone
      exact hPrev.extSound s cId c sig sp hNone hCall hLk hSig
  fnLower s mf' c ctx' _ envCtx hCtx hLookup hC hSym hInd hConv hEnv := by
    by_cases hEq : s = sym
    · subst hEq; rw [MidProg.lookup_add_eq] at hLookup; cases hLookup
      rw [hCc] at hC; cases hC; exact hLower ctx' envCtx hCtx hSym hInd hConv hEnv
    · rw [MidProg.lookup_add_ne _ _ hEq] at hLookup
      exact hPrev.fnLower s mf' c ctx' envCtx hCtx hLookup hC hSym hInd hConv hEnv

/-- Dot-notation alias for `arm64ProgLinkedTpidr_add`. -/
theorem Arm64ProgLinkedTpidr.add {P : MidProg} {ext : Arm64EnvCtx} {stackOf : SymId → Nat}
    {sym : SymId} {mf : MidFn} {cc : CallConv Arm64Loc}
    (hPrev : Arm64ProgLinkedTpidr onExit ctx P ext stackOf flavor)
    (hCc : ext.callConvs.lookup mf.cc = some cc)
    (hLower : ∀ (ctx' : SepProp) [SepPersistent ctx'] (envCtx : Arm64EnvCtx),
      (ctx' ⊢ ctx) → envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd → envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : CallSig) (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c → callConvToCallSig? c (stackOf s) flavor = some sig →
        envCtx.calls s cId sp → ctx' ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig sp)) →
      Arm64AbiLowerSoundTermTpidrWith onExit (ext.symAddr sym) ctx' envCtx cc (stackOf sym) flavor mf.abPred mf.fn) :
    Arm64ProgLinkedTpidr onExit ctx (MidProg.add P sym mf) ext stackOf flavor :=
  arm64ProgLinkedTpidr_add hPrev hCc hLower

/-- 1-line single-function Tier-1 (`BufReaches`, `NoTpidr`) export directly to any target V2 `CallSpec`. -/
theorem fnSpecAt_of_callSpec_funcIR_buf_noTpidr {entry : BitVec 64} {envCtx : Arm64EnvCtx} {ccId : CallConvId}
    {nArgs nRets sn stackNeed : Nat} {fn : V4Fn} {plan : Mem2RegPlan} {spec : CallSpec}
    (hValid : checkMem2Reg fn plan = true) (hNil : plan.kept = [])
    (hSigEq : spec.sig = CallSig.c nArgs nRets sn flavor) (hStack : stackNeed ≤ sn)
    (hLower : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx (aapcs64CallConv nArgs nRets 0 0 false) stackNeed flavor fn)
    (hProof : ∀ args ab, (V4CallSpec.ofCallSpecExact ccId nArgs nRets spec).pre args ⊢
      BufWitness (promoteFn fn plan) envCtx.symAddr ab 0#64 fn.entry args (initRegs plan)
        ((V4CallSpec.ofCallSpecExact ccId nArgs nRets spec).post args))
    (hA : nArgs ≤ 8 := by omega) (hR : nRets ≤ 8 := by omega) :
    ctx ⊢ FnSpecAt onExit entry spec :=
  fnSpecAt_of_abiCallOk_ofCallSpecExact hSigEq hStack
    (abiCallOk_of_funcIR_buf_noTpidr hValid hNil hLower (V4CallSpec.ofCallSpecExact ccId nArgs nRets spec) hProof) hA hR

omit [SepPersistent ctx] in
/-- 1-line Tier-1 (`BufReaches`, `NoTpidr`) export directly to an `AbiSpec` using GPR lists
    (eliminating manual `readCallConvArgs` / `injection` unpacking).

    Note: when `hLower` uses a generated `*_cc` definition (whose record literal does not invert
    `aapcs64CallConv ?nArgs ?nRets`), either pass `(nArgs := k) (nRets := r)` explicitly or use
    `abiCallOk_of_funcIR_buf_noTpidr_gpr_cc`, which infers both arities directly from `cc`. -/
theorem abiCallOk_of_funcIR_buf_noTpidr_gpr {entry : BitVec 64} {envCtx : Arm64EnvCtx}
    {nArgs nRets stackNeed : Nat} {fn : V4Fn} {plan : Mem2RegPlan} {abiSpec : AbiSpec}
    (hValid : checkMem2Reg fn plan = true) (hNil : plan.kept = [])
    (hStack : stackNeed ≤ abiSpec.stackNeed)
    (hLower : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx (aapcs64CallConv nArgs nRets 0 0 false) stackNeed flavor fn)
    (preFn : List (BitVec 64) → SepProp) (postFn : List (BitVec 64) → List (BitVec 64) → SepProp)
    (hPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ preFn (aapcs64GprVals nArgs rb))
    (hPost : ∀ rb rb' : MachineRegs, postFn (aapcs64GprVals nArgs rb) (aapcs64GprVals nRets rb') ⊢ abiSpec.post rb rb')
    (hProof : ∀ (xs : List (BitVec 64)) (ab : AllocaId → BitVec 64), xs.length = nArgs →
      preFn xs ⊢ BufWitness (promoteFn fn plan) envCtx.symAddr ab 0#64 fn.entry (xs.map (Val.int .w64))
        (initRegs plan) (fun rets => matchGprList nRets rets (postFn xs)))
    (hA : nArgs ≤ 8 := by omega) (hR : nRets ≤ 8 := by omega) :
    AbiCallOk onExit entry ctx abiSpec flavor := by
  let v4Spec := mkV4GprSpec 0 nArgs nRets preFn postFn
  refine abiCallOk_of_funcIR_buf_noTpidr_conseq hValid hNil hStack hLower v4Spec
    (fun rb => by dsimp only [v4Spec, mkV4GprSpec]; rw [aapcs64_match_args nArgs nRets hA rb]; exact hPre rb)
    (fun rb rb' => by
      dsimp only [v4Spec, mkV4GprSpec]; rw [aapcs64_match_args nArgs nRets hA rb, aapcs64_match_rets nArgs nRets hR rb']
      exact hPost rb rb')
    (fun args ab => ?_)
  have hUnpack : ∀ (n : Nat) (vs : List Val) (acc : List (BitVec 64)),
      (∀ xs : List (BitVec 64), xs.length = acc.length + n →
        preFn xs ⊢ BufWitness (promoteFn fn plan) envCtx.symAddr ab 0#64 fn.entry (xs.map (Val.int .w64))
          (initRegs plan) (fun rets => matchGprList nRets rets (postFn xs))) →
      matchGprList n vs (fun rest => preFn (acc ++ rest)) ⊢
        BufWitness (promoteFn fn plan) envCtx.symAddr ab 0#64 fn.entry (acc.map (Val.int .w64) ++ vs)
          (initRegs plan) (fun rets => matchGprList n vs (fun rest => matchGprList nRets rets (postFn (acc ++ rest)))) := by
    intro n; induction n with
    | zero => intro vs acc hB; cases vs with
      | nil => simp only [matchGprList, List.append_nil]; exact hB acc (by omega)
      | cons _ _ => exact pure_elim False.elim
    | succ n ih => intro vs acc hB; cases vs with
      | nil => exact pure_elim False.elim
      | cons v tl => cases v with
        | int w x =>
            cases w <;> try exact pure_elim False.elim
            dsimp only [matchGprList]
            rw [show acc.map (Val.int .w64) ++ (.int .w64 x :: tl) = (acc ++ [x]).map (Val.int .w64) ++ tl by simp]
            have h1 : (fun rest => preFn (acc ++ x :: rest)) = (fun rest => preFn ((acc ++ [x]) ++ rest)) := by funext _; simp
            have h2 : (fun rets => matchGprList n tl (fun rest => matchGprList nRets rets (postFn (acc ++ x :: rest)))) =
                (fun rets => matchGprList n tl (fun rest => matchGprList nRets rets (postFn ((acc ++ [x]) ++ rest)))) := by
              funext _; congr 1; funext _; simp
            rw [h1, h2]; exact ih tl (acc ++ [x]) (fun xs hL => hB xs (by simp at hL ⊢; omega))
        | v128 _ | bool _ => exact pure_elim False.elim
  simpa [v4Spec, mkV4GprSpec] using hUnpack nArgs args [] (fun xs hL => hProof xs ab (by simpa using hL))

omit [SepPersistent ctx] in
/-- Variant of `abiCallOk_of_funcIR_buf_noTpidr_gpr` that infers `(nArgs, nRets)` directly from
    `cc.argLocs.length` / `cc.retLocs.length` (e.g. generated `*_cc` definitions) without requiring
    explicit `(nArgs := ...) (nRets := ...)` annotations. -/
theorem abiCallOk_of_funcIR_buf_noTpidr_gpr_cc {entry : BitVec 64} {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {fn : V4Fn} {plan : Mem2RegPlan} {abiSpec : AbiSpec}
    (hValid : checkMem2Reg fn plan = true) (hNil : plan.kept = [])
    (hStack : stackNeed ≤ abiSpec.stackNeed)
    (hLower : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (preFn : List (BitVec 64) → SepProp) (postFn : List (BitVec 64) → List (BitVec 64) → SepProp)
    (hPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ preFn (aapcs64GprVals cc.argLocs.length rb))
    (hPost : ∀ rb rb' : MachineRegs,
      postFn (aapcs64GprVals cc.argLocs.length rb) (aapcs64GprVals cc.retLocs.length rb') ⊢ abiSpec.post rb rb')
    (hProof : ∀ (xs : List (BitVec 64)) (ab : AllocaId → BitVec 64), xs.length = cc.argLocs.length →
      preFn xs ⊢ BufWitness (promoteFn fn plan) envCtx.symAddr ab 0#64 fn.entry (xs.map (Val.int .w64))
        (initRegs plan) (fun rets => matchGprList cc.retLocs.length rets (postFn xs)))
    (hCc : cc = aapcs64CallConv cc.argLocs.length cc.retLocs.length 0 0 false := by rfl)
    (hA : cc.argLocs.length ≤ 8 := by decide) (hR : cc.retLocs.length ≤ 8 := by decide) :
    AbiCallOk onExit entry ctx abiSpec flavor := by
  rw [hCc] at hLower
  exact abiCallOk_of_funcIR_buf_noTpidr_gpr hValid hNil hStack hLower preFn postFn hPre hPost hProof hA hR

/-- 1-line single-function Tier-0 (`MidProg`, `NoTpidr`) export directly to any target V2 `CallSpec`. -/
theorem fnSpecAt_of_callSpec_singleMidFn_noTpidr {ext : Arm64EnvCtx} {stackOf : SymId → Nat}
    {sym : SymId} {ccId : CallConvId} {nArgs nRets sn : Nat} {fn : V4Fn} {spec : CallSpec}
    (hExt : Arm64ExtSound onExit ctx ext stackOf flavor)
    (hLookup : ext.callConvs.lookup ccId = some (aapcs64CallConv nArgs nRets 0 0 false))
    (hSigEq : spec.sig = CallSig.c nArgs nRets sn flavor) (hStack : stackOf sym ≤ sn)
    (hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd → envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig) (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c → callConvToCallSig? c (stackOf s) flavor = some sig' →
        envCtx.calls s cId sp → ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit (ext.symAddr sym) ctx envCtx
        (aapcs64CallConv nArgs nRets 0 0 false) (stackOf sym) flavor fn)
    (hWp : ∀ args, (V4CallSpec.ofCallSpecExact ccId nArgs nRets spec).pre args ⊢
      wpProgCall arm64V4Arch .erased (MidProg.add MidProg.empty sym { fn, cc := ccId }) ext
        { tlsBase := 0#64 } (fun o _ => onExit o) sym ccId args
        ((V4CallSpec.ofCallSpecExact ccId nArgs nRets spec).post args))
    (hA : nArgs ≤ 8 := by omega) (hR : nRets ≤ 8 := by omega) :
    ctx ⊢ FnSpecAt onExit (ext.symAddr sym) spec :=
  fnSpecAt_of_abiCallOk_ofCallSpecExact hSigEq hStack
    (abiCallOk_of_singleMidFn_noTpidr hExt hLookup
      (callConvToCallSig?_aapcs64C nArgs nRets (stackOf sym) flavor hA hR) hLower hWp) hA hR

/-- 1-line single-function Tier-0 (`MidProg`, `Tpidr`) export directly to any target V2 `CallSpec`. -/
theorem fnSpecAt_of_callSpec_singleMidFn_tpidr {ext : Arm64EnvCtx} {stackOf : SymId → Nat}
    {sym : SymId} {ccId : CallConvId} {nArgs nRets sn : Nat} {fn : V4Fn} {spec : CallSpec}
    [∀ xs, SepNoTpidr (spec.pre xs)] [∀ xs rs, SepNoTpidr (spec.post xs rs)]
    (hExt : Arm64ExtSound onExit ctx ext stackOf flavor)
    (hLookup : ext.callConvs.lookup ccId = some (aapcs64CallConv nArgs nRets 0 0 false))
    (hSigEq : spec.sig = CallSig.c nArgs nRets sn flavor) (hStack : stackOf sym ≤ sn)
    (hLower : ∀ (ctx' : SepProp) [SepPersistent ctx'] (envCtx : Arm64EnvCtx),
      (ctx' ⊢ ctx) → envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd → envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig) (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c → callConvToCallSig? c (stackOf s) flavor = some sig' →
        envCtx.calls s cId sp → ctx' ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermTpidr onExit (ext.symAddr sym) ctx' envCtx
        (aapcs64CallConv nArgs nRets 0 0 false) (stackOf sym) flavor fn)
    (hWp : ∀ tp args, (V4CallSpec.ofCallSpecExact ccId nArgs nRets spec).pre args ⊢
      wpProgCall arm64V4Arch .erased (MidProg.add MidProg.empty sym { fn, cc := ccId }) ext
        { tlsBase := tp } (fun o _ => onExit o) sym ccId args
        ((V4CallSpec.ofCallSpecExact ccId nArgs nRets spec).post args))
    (hA : nArgs ≤ 8 := by omega) (hR : nRets ≤ 8 := by omega) :
    ctx ⊢ FnSpecAt onExit (ext.symAddr sym) spec :=
  fnSpecAt_of_abiCallOk_ofCallSpecExact hSigEq hStack
    (abiCallOk_of_singleMidFn_tpidr hExt hLookup
      (callConvToCallSig?_aapcs64C nArgs nRets (stackOf sym) flavor hA hR) hLower hWp) hA hR

end MultiEntrypointBuilders

/-! ## Concrete `AtomSep.IPM` Modal Instances for AArch64 `MidProg` Goals -/

/-- Concrete `SepProp` `ElimBupd` instance for `wpProgCall arm64V4Arch` (for `ipm update`). -/
instance instElimBupdArm64WpProgCall (lm : LeakModel) (P : MidProg)
    (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (sym : SymId) (cc : CallConvId) (args : List Val) (k : List Val → SepProp) :
    AtomSep.IPM.ElimBupd (wpProgCall arm64V4Arch lm P ext cfg onExit sym cc args k) :=
  instElimBupdWpProgCall arm64V4Arch lm P ext cfg onExit sym cc args k

/-- Concrete `SepProp` `ElimUninit` instance for `wpProgCall arm64V4Arch` (for `ipm update` on `ptsToUninit`). -/
instance instElimUninitArm64WpProgCall (lm : LeakModel) (P : MidProg)
    (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (sym : SymId) (cc : CallConvId) (args : List Val) (k : List Val → SepProp) :
    AtomSep.IPM.ElimUninit (wpProgCall arm64V4Arch lm P ext cfg onExit sym cc args k) :=
  instElimUninitWpProgCall arm64V4Arch lm P ext cfg onExit sym cc args k

/-- Concrete `SepProp` `ElimBupd` instance for `wpProgCallN arm64V4Arch`. -/
instance instElimBupdArm64WpProgCallN (lm : LeakModel) (P : MidProg)
    (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (d : Nat) (sym : SymId) (cc : CallConvId) (args : List Val) (k : List Val → SepProp) :
    AtomSep.IPM.ElimBupd (wpProgCallN arm64V4Arch lm P ext cfg onExit d sym cc args k) :=
  instElimBupdWpProgCallN arm64V4Arch lm P ext cfg onExit d sym cc args k

/-- Concrete `SepProp` `ElimUninit` instance for `wpProgCallN arm64V4Arch`. -/
instance instElimUninitArm64WpProgCallN (lm : LeakModel) (P : MidProg)
    (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (d : Nat) (sym : SymId) (cc : CallConvId) (args : List Val) (k : List Val → SepProp) :
    AtomSep.IPM.ElimUninit (wpProgCallN arm64V4Arch lm P ext cfg onExit d sym cc args k) :=
  instElimUninitWpProgCallN arm64V4Arch lm P ext cfg onExit d sym cc args k

/-- Concrete `SepProp` `ElimBupd` instance for `wpOps` `.call` under `progArch arm64V4Arch`. -/
instance instElimBupdArm64WpOpsProgCall (P : MidProg) (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (sym : SymId) (cc : CallConvId) (argVars : List VarId) (rest : List Op)
    (env : List Val) (k : List Val → SepProp) :
    AtomSep.IPM.ElimBupd
      (wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
        (.call sym cc argVars :: rest) env k) :=
  instElimBupdWpOpsProgCall arm64V4Arch P ext cfg ab onExit sym cc argVars rest env k

/-- Concrete `SepProp` `ElimUninit` instance for `wpOps` `.call` under `progArch arm64V4Arch`. -/
instance instElimUninitArm64WpOpsProgCall (P : MidProg) (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (sym : SymId) (cc : CallConvId) (argVars : List VarId) (rest : List Op)
    (env : List Val) (k : List Val → SepProp) :
    AtomSep.IPM.ElimUninit
      (wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
        (.call sym cc argVars :: rest) env k) :=
  instElimUninitWpOpsProgCall arm64V4Arch P ext cfg ab onExit sym cc argVars rest env k

/-- Concrete `SepProp` `ElimBupd` instance for `wpOps` `.load` under `arm64V4Arch`. -/
instance instElimBupdArm64WpOpsLoad (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (w : MemW) (addrVar : VarId) (rest : List Op) (env : List Val) (k : List Val → SepProp) :
    AtomSep.IPM.ElimBupd
      (wpOps arm64V4Arch .erased ext cfg ab onExit (.load w addrVar :: rest) env k) :=
  instElimBupdWpOpsLoad arm64V4Arch ext cfg ab onExit w addrVar rest env k

/-- Concrete `SepProp` `ElimUninit` instance for `wpOps` `.load` under `arm64V4Arch`. -/
instance instElimUninitArm64WpOpsLoad (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (w : MemW) (addrVar : VarId) (rest : List Op) (env : List Val) (k : List Val → SepProp) :
    AtomSep.IPM.ElimUninit
      (wpOps arm64V4Arch .erased ext cfg ab onExit (.load w addrVar :: rest) env k) :=
  instElimUninitWpOpsLoad arm64V4Arch ext cfg ab onExit w addrVar rest env k

/-- Concrete `SepProp` `ElimBupd` instance for `wpOps` `.load` under `midArch arm64V4Arch`. -/
instance instElimBupdArm64MidWpOpsLoad (ch : CallHandler SepProp) (ext : Arm64EnvCtx)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (w : MemW) (addrVar : VarId) (rest : List Op) (env : List Val) (k : List Val → SepProp) :
    AtomSep.IPM.ElimBupd
      (wpOps (midArch arm64V4Arch ch) .erased ext cfg ab onExit (.load w addrVar :: rest) env k) :=
  instElimBupdWpOpsLoad (midArch arm64V4Arch ch) ext cfg ab onExit w addrVar rest env k

/-- Concrete `SepProp` `ElimUninit` instance for `wpOps` `.load` under `midArch arm64V4Arch`. -/
instance instElimUninitArm64MidWpOpsLoad (ch : CallHandler SepProp) (ext : Arm64EnvCtx)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (w : MemW) (addrVar : VarId) (rest : List Op) (env : List Val) (k : List Val → SepProp) :
    AtomSep.IPM.ElimUninit
      (wpOps (midArch arm64V4Arch ch) .erased ext cfg ab onExit (.load w addrVar :: rest) env k) :=
  instElimUninitWpOpsLoad (midArch arm64V4Arch ch) ext cfg ab onExit w addrVar rest env k

/-- Concrete `SepProp` `ElimBupd` instance for `wpOps` `.load` under `progArch arm64V4Arch`. -/
instance instElimBupdArm64ProgWpOpsLoad (P : MidProg) (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (w : MemW) (addrVar : VarId) (rest : List Op) (env : List Val) (k : List Val → SepProp) :
    AtomSep.IPM.ElimBupd
      (wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
        (.load w addrVar :: rest) env k) :=
  instElimBupdWpOpsLoad (progArch arm64V4Arch .erased P ext cfg onExit) ext cfg ab onExit w addrVar rest env k

/-- Concrete `SepProp` `ElimUninit` instance for `wpOps` `.load` under `progArch arm64V4Arch`. -/
instance instElimUninitArm64ProgWpOpsLoad (P : MidProg) (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (w : MemW) (addrVar : VarId) (rest : List Op) (env : List Val) (k : List Val → SepProp) :
    AtomSep.IPM.ElimUninit
      (wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
        (.load w addrVar :: rest) env k) :=
  instElimUninitWpOpsLoad (progArch arm64V4Arch .erased P ext cfg onExit) ext cfg ab onExit w addrVar rest env k

/-- Concrete `SepProp` `ElimBupd` instance for `wpOps` `.pure` under `arm64V4Arch`. -/
instance instElimBupdArm64BaseWpOpsPure (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (pop : CorePureOp) (argVars : List VarId) (rest : List Op) (env : List Val)
    (k : List Val → SepProp)
    [hRest : AtomSep.IPM.ElimBupd
      (wpOps arm64V4Arch .erased ext cfg ab onExit rest
        (evalCorePureOp (arm64V4Arch.symAddr ext) ab (arm64V4Arch.tlsBase cfg) pop
          (envGetList env argVars) :: env) k)] :
    AtomSep.IPM.ElimBupd
      (wpOps arm64V4Arch .erased ext cfg ab onExit (.pure pop argVars :: rest) env k) :=
  @instElimBupdWpOpsPure SepProp arm64V4Arch ext cfg ab onExit pop argVars rest env k hRest

/-- Concrete `SepProp` `ElimUninit` instance for `wpOps` `.pure` under `arm64V4Arch`. -/
instance instElimUninitArm64WpOpsPure (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (pop : CorePureOp) (argVars : List VarId) (rest : List Op) (env : List Val)
    (k : List Val → SepProp)
    [hRest : AtomSep.IPM.ElimUninit
      (wpOps arm64V4Arch .erased ext cfg ab onExit rest
        (evalCorePureOp (arm64V4Arch.symAddr ext) ab (arm64V4Arch.tlsBase cfg) pop
          (envGetList env argVars) :: env) k)] :
    AtomSep.IPM.ElimUninit
      (wpOps arm64V4Arch .erased ext cfg ab onExit (.pure pop argVars :: rest) env k) :=
  @instElimUninitWpOpsPure SepProp arm64V4Arch ext cfg ab onExit pop argVars rest env k hRest

/-- Concrete `SepProp` `ElimBupd` instance for `wpOps` `.pure` under `midArch arm64V4Arch`. -/
instance instElimBupdArm64MidWpOpsPure (ch : CallHandler SepProp) (ext : Arm64EnvCtx)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (pop : CorePureOp) (argVars : List VarId) (rest : List Op) (env : List Val)
    (k : List Val → SepProp)
    [hRest : AtomSep.IPM.ElimBupd
      (wpOps (midArch arm64V4Arch ch) .erased ext cfg ab onExit rest
        (evalCorePureOp ((midArch arm64V4Arch ch).symAddr ext) ab ((midArch arm64V4Arch ch).tlsBase cfg)
          pop (envGetList env argVars) :: env) k)] :
    AtomSep.IPM.ElimBupd
      (wpOps (midArch arm64V4Arch ch) .erased ext cfg ab onExit (.pure pop argVars :: rest) env k) :=
  @instElimBupdWpOpsPure SepProp (midArch arm64V4Arch ch) ext cfg ab onExit pop argVars rest env k hRest

/-- Concrete `SepProp` `ElimUninit` instance for `wpOps` `.pure` under `midArch arm64V4Arch`. -/
instance instElimUninitArm64MidWpOpsPure (ch : CallHandler SepProp) (ext : Arm64EnvCtx)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (pop : CorePureOp) (argVars : List VarId) (rest : List Op) (env : List Val)
    (k : List Val → SepProp)
    [hRest : AtomSep.IPM.ElimUninit
      (wpOps (midArch arm64V4Arch ch) .erased ext cfg ab onExit rest
        (evalCorePureOp ((midArch arm64V4Arch ch).symAddr ext) ab ((midArch arm64V4Arch ch).tlsBase cfg)
          pop (envGetList env argVars) :: env) k)] :
    AtomSep.IPM.ElimUninit
      (wpOps (midArch arm64V4Arch ch) .erased ext cfg ab onExit (.pure pop argVars :: rest) env k) :=
  @instElimUninitWpOpsPure SepProp (midArch arm64V4Arch ch) ext cfg ab onExit pop argVars rest env k hRest

/-- Concrete `SepProp` `ElimBupd` instance for `wpOps` `.undef` under `arm64V4Arch`. -/
instance instElimBupdArm64WpOpsUndef (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (ty : Ty) (rest : List Op) (env : List Val) (k : List Val → SepProp)
    [hRest : ∀ v : Val, AtomSep.IPM.ElimBupd
      (wpOps arm64V4Arch .erased ext cfg ab onExit rest (v :: env) k)] :
    AtomSep.IPM.ElimBupd
      (wpOps arm64V4Arch .erased ext cfg ab onExit (.undef ty :: rest) env k) :=
  @instElimBupdWpOpsUndef SepProp arm64V4Arch ext cfg ab onExit ty rest env k hRest

/-- Concrete `SepProp` `ElimUninit` instance for `wpOps` `.undef` under `arm64V4Arch`. -/
instance instElimUninitArm64WpOpsUndef (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (ty : Ty) (rest : List Op) (env : List Val) (k : List Val → SepProp)
    [hRest : ∀ v : Val, AtomSep.IPM.ElimUninit
      (wpOps arm64V4Arch .erased ext cfg ab onExit rest (v :: env) k)] :
    AtomSep.IPM.ElimUninit
      (wpOps arm64V4Arch .erased ext cfg ab onExit (.undef ty :: rest) env k) :=
  @instElimUninitWpOpsUndef SepProp arm64V4Arch ext cfg ab onExit ty rest env k hRest

/-- Concrete `SepProp` `ElimBupd` instance for `wpOps` `.undef` under `midArch arm64V4Arch`. -/
instance instElimBupdArm64MidWpOpsUndef (ch : CallHandler SepProp) (ext : Arm64EnvCtx)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (ty : Ty) (rest : List Op) (env : List Val) (k : List Val → SepProp)
    [hRest : ∀ v : Val, AtomSep.IPM.ElimBupd
      (wpOps (midArch arm64V4Arch ch) .erased ext cfg ab onExit rest (v :: env) k)] :
    AtomSep.IPM.ElimBupd
      (wpOps (midArch arm64V4Arch ch) .erased ext cfg ab onExit (.undef ty :: rest) env k) :=
  @instElimBupdWpOpsUndef SepProp (midArch arm64V4Arch ch) ext cfg ab onExit ty rest env k hRest

/-- Concrete `SepProp` `ElimUninit` instance for `wpOps` `.undef` under `midArch arm64V4Arch`. -/
instance instElimUninitArm64MidWpOpsUndef (ch : CallHandler SepProp) (ext : Arm64EnvCtx)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (ty : Ty) (rest : List Op) (env : List Val) (k : List Val → SepProp)
    [hRest : ∀ v : Val, AtomSep.IPM.ElimUninit
      (wpOps (midArch arm64V4Arch ch) .erased ext cfg ab onExit rest (v :: env) k)] :
    AtomSep.IPM.ElimUninit
      (wpOps (midArch arm64V4Arch ch) .erased ext cfg ab onExit (.undef ty :: rest) env k) :=
  @instElimUninitWpOpsUndef SepProp (midArch arm64V4Arch ch) ext cfg ab onExit ty rest env k hRest

/-- Concrete `SepProp` `ElimBupd` instance for `wpOps` `[]` under `progArch arm64V4Arch`. -/
instance instElimBupdArm64WpOpsNil (P : MidProg) (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (env : List Val) (k : List Val → SepProp)
    [hK : AtomSep.IPM.ElimBupd (k env)] :
    AtomSep.IPM.ElimBupd
      (wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit [] env k) :=
  ⟨by dsimp only [wpOps]; exact hK.elim_bupd⟩

/-- Concrete `SepProp` `ElimBupd` instance for `wpOps` `.store` under `progArch arm64V4Arch`. -/
instance instElimBupdArm64WpOpsStore (P : MidProg) (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (w : MemW) (addrVar valVar : VarId) (rest : List Op) (env : List Val)
    (k : List Val → SepProp) :
    AtomSep.IPM.ElimBupd
      (wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
        (.store w addrVar valVar :: rest) env k) :=
  instElimBupdWpOpsStore (progArch arm64V4Arch .erased P ext cfg onExit) ext cfg ab onExit w addrVar valVar rest env k

/-- Concrete `SepProp` `ElimBupd` instance for `wpOps` `.pure` under `progArch arm64V4Arch`. -/
instance instElimBupdArm64WpOpsPure (P : MidProg) (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (pop : CorePureOp) (argVars : List VarId) (rest : List Op) (env : List Val)
    (k : List Val → SepProp)
    [hRest : AtomSep.IPM.ElimBupd
      (wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit rest
        (evalCorePureOp (arm64V4Arch.symAddr ext) ab (arm64V4Arch.tlsBase cfg) pop (envGetList env argVars) :: env) k)] :
    AtomSep.IPM.ElimBupd
      (wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
        (.pure pop argVars :: rest) env k) :=
  @instElimBupdWpOpsPure SepProp (progArch arm64V4Arch .erased P ext cfg onExit) ext cfg ab onExit
    pop argVars rest env k hRest

/-- Concrete `SepProp` `ElimBupd` instance for `wpTerm` `.tailCall` under `progArch arm64V4Arch`. -/
instance instElimBupdArm64WpTermProgTailCall (P : MidProg) (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (blkId : BlockId) (jump : BlockId → List Val → SepProp)
    (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (sym : SymId) (cc : CallConvId) (argVars : List VarId) (env : List Val) :
    AtomSep.IPM.ElimBupd
      (wpTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext blkId jump post tailPost
        (.tailCall sym cc argVars) env) :=
  instElimBupdWpTermProgTailCall arm64V4Arch P ext cfg blkId onExit jump post tailPost sym cc argVars env

/-- Concrete `SepProp` `ElimBupd` instance for `wpTerm` `.ret` under `progArch arm64V4Arch`. -/
instance instElimBupdArm64WpTermRet (P : MidProg) (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (blkId : BlockId) (jump : BlockId → List Val → SepProp)
    (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (retVars : List VarId) (env : List Val)
    [hPost : AtomSep.IPM.ElimBupd (post (envGetList env retVars))] :
    AtomSep.IPM.ElimBupd
      (wpTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext blkId jump post tailPost
        (.ret retVars) env) :=
  @instElimBupdWpTermRet SepProp (progArch arm64V4Arch .erased P ext cfg onExit) ext blkId jump post tailPost retVars env hPost

/-- Concrete `SepProp` `ElimBupd` instance for `wpBlockTerm` under `progArch arm64V4Arch`
    when `blockAbsorbsBupd fn 16 blkId false = true` (reaches `.store`/`.call`/`.tailCall`). -/
instance instElimBupdArm64WpBlockTermProg (P : MidProg) (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (fn : V4Fn) (ab : AllocaId → BitVec 64) (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (blkId : BlockId) (args : List Val) [hAbs : BlockAbsorbsBupd fn blkId false] :
    AtomSep.IPM.ElimBupd
      (wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg fn ab post tailPost onExit blkId args) :=
  instElimBupdWpBlockTermProg arm64V4Arch P ext cfg fn ab post tailPost onExit blkId args

/-- Concrete `SepProp` `ElimBupd` instance for `wpBlockTerm` under `progArch arm64V4Arch`
    when `blockAbsorbsBupd fn 16 blkId true = true` and `post` absorbs `|==>`. -/
instance instElimBupdArm64WpBlockTermProgPost (P : MidProg) (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (fn : V4Fn) (ab : AllocaId → BitVec 64) (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (blkId : BlockId) (args : List Val)
    [hPost : ∀ vs, AtomSep.IPM.ElimBupd (post vs)] [hAbs : BlockAbsorbsBupd fn blkId true] :
    AtomSep.IPM.ElimBupd
      (wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg fn ab post tailPost onExit blkId args) :=
  @instElimBupdWpBlockTermProgPost SepProp arm64V4Arch P ext cfg fn ab post tailPost onExit blkId args _ hPost hAbs

/-- Concrete `SepProp` `ElimBupd` instance for depth-indexed `progArchN` `wpBlockTerm`. -/
instance instElimBupdArm64WpBlockTermProgN (P : MidProg) (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (fn : V4Fn) (ab : AllocaId → BitVec 64) (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (d : Nat) (blkId : BlockId) (args : List Val) [hAbs : BlockAbsorbsBupd fn blkId false] :
    AtomSep.IPM.ElimBupd
      (wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg fn ab post tailPost onExit blkId args) :=
  instElimBupdWpBlockTermProgN arm64V4Arch P ext cfg fn ab post tailPost onExit d blkId args

/-- Concrete `SepProp` `ElimBupd` instance for depth-indexed `progArchN` `wpBlockTerm` via `post`. -/
instance instElimBupdArm64WpBlockTermProgNPost (P : MidProg) (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (fn : V4Fn) (ab : AllocaId → BitVec 64) (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (d : Nat) (blkId : BlockId) (args : List Val)
    [hPost : ∀ vs, AtomSep.IPM.ElimBupd (post vs)] [hAbs : BlockAbsorbsBupd fn blkId true] :
    AtomSep.IPM.ElimBupd
      (wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg fn ab post tailPost onExit blkId args) :=
  @instElimBupdWpBlockTermProgNPost SepProp arm64V4Arch P ext cfg fn ab post tailPost onExit d blkId args _ hPost hAbs

/-! ## Concrete `SepProp` Helpers & `LinkPlacement.resolveTarget` Simp Lemmas -/

/-- Concrete `SepProp` `bupd_pair` (using `∗` / `⊢` / `|==>`, zero `IpmLogic.sepConj` leakage). -/
protected theorem bupd_pair {P1 Q1 P2 Q2 : SepProp}
    (h1 : P1 ⊢ |==> Q1) (h2 : P2 ⊢ |==> Q2) :
    (P1 ∗ P2) ⊢ |==> (Q1 ∗ Q2) :=
  AtomSep.bupd_pair h1 h2

/-- Concrete `SepProp` `bupd_sep_pair` (zero `IpmLogic.sepConj` leakage). -/
protected theorem bupd_sep_pair {P1 Q1 P2 Q2 : SepProp}
    (h1 : P1 ⊢ |==> Q1) (h2 : P2 ⊢ |==> Q2) :
    (P1 ∗ P2) ⊢ |==> (Q1 ∗ Q2) :=
  AtomSep.bupd_sep_pair h1 h2

/-- Concrete `SepProp` `ptsToU64_to_uninit` (zero `IpmLogic.ptsTo` leakage). -/
protected theorem ptsToU64_to_uninit (addr : BitVec 64) (v : BitVec 64) :
    ptsToU64 addr .full v ⊢ |==> ptsToUninit addr 8 :=
  AtomSep.ptsToU64_to_uninit addr v

/-- Concrete `SepProp` `ptsToU32_to_uninit` (zero `IpmLogic.ptsTo` leakage). -/
protected theorem ptsToU32_to_uninit (addr : BitVec 64) (v : BitVec 32) :
    ptsToU32 addr .full v ⊢ |==> ptsToUninit addr 4 :=
  AtomSep.ptsToU32_to_uninit addr v

@[simp] theorem _root_.AtomSep.ObjLink.LinkPlacement.targetBase_sym
    (pl : LinkPlacement) (name : String) (weak : Bool) :
    pl.targetBase (.sym name weak) = pl.symAddr name := rfl

@[simp] theorem _root_.AtomSep.ObjLink.LinkPlacement.resolveTarget_atom_zero
    (pl : LinkPlacement) (id : AtomId) :
    pl.resolveTarget (.atom id 0) 0 = pl.atomAddr id := by
  simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase]

@[simp] theorem _root_.AtomSep.ObjLink.LinkPlacement.resolveTarget_sym_zero
    (pl : LinkPlacement) (name : String) (weak : Bool) :
    pl.resolveTarget (.sym name weak) 0 = pl.symAddr name := by
  simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase]

/-! ## Dot-Notation `FnSpecAt.ofAbiCallOk[_sret|_sret_first]` & One-Shot Wrapper Combinator -/

/-- Dot-notation `AbiCallOk` → `FnSpecAt` bridge for GPR C functions (`mkV4GprSpec`). -/
theorem _root_.AtomSep.ABI.V2.FnSpecAt.ofAbiCallOk {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    {ccId : CallConvId} {nArgs nRets stackNeed : Nat} {abiSpec : AbiSpec}
    {preFn : List (BitVec 64) → SepProp}
    {postFn : List (BitVec 64) → List (BitVec 64) → SepProp}
    (hStack : abiSpec.stackNeed ≤ stackNeed)
    (hPre : ∀ rb : MachineRegs, preFn (aapcs64GprVals nArgs rb) ⊢ abiSpec.pre rb)
    (hPost : ∀ rb rb' : MachineRegs, abiSpec.post rb rb' ⊢ postFn (aapcs64GprVals nArgs rb) (aapcs64GprVals nRets rb'))
    (hOk : AbiCallOk onExit entry ctx abiSpec flavor)
    (hA : nArgs ≤ 8 := by omega) (hR : nRets ≤ 8 := by omega) :
    ctx ⊢ FnSpecAt onExit entry
      (V4CallSpec.toCallSpec (CallSig.c nArgs nRets stackNeed flavor)
        (mkV4GprSpec ccId nArgs nRets preFn postFn)) :=
  fnSpecAt_of_abiCallOk_gpr hStack hPre hPost hOk hA hR

/-- Dot-notation `AbiCallOk` → `FnSpecAt` bridge for `aapcs64Sret` (`x8` last) callees. -/
theorem _root_.AtomSep.ABI.V2.FnSpecAt.ofAbiCallOk_sret {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    {ccId : CallConvId} {nArgs stackNeed : Nat} {abiSpec : AbiSpec}
    {preFn postFn : BitVec 64 → List (BitVec 64) → SepProp}
    (hStack : abiSpec.stackNeed ≤ stackNeed)
    (hPre : ∀ rb : MachineRegs, preFn rb.x8 (aapcs64GprVals nArgs rb) ⊢ abiSpec.pre rb)
    (hPost : ∀ rb rb' : MachineRegs, abiSpec.post rb rb' ⊢ postFn rb.x8 (aapcs64GprVals nArgs rb))
    (hOk : AbiCallOk onExit entry ctx abiSpec flavor) (hA : nArgs ≤ 8 := by omega) :
    ctx ⊢ FnSpecAt onExit entry
      (V4CallSpec.toCallSpec (aapcs64SretCallSig nArgs stackNeed flavor)
        (mkV4SretSpec ccId nArgs preFn postFn)) :=
  fnSpecAt_of_abiCallOk_sret hStack hPre hPost hOk hA

/-- Dot-notation `AbiCallOk` → `FnSpecAt` bridge for `x8`-first `CallSig.sret` callees. -/
theorem _root_.AtomSep.ABI.V2.FnSpecAt.ofAbiCallOk_sret_first {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    {ccId : CallConvId} {cc : CallConv Arm64Loc} {nArgs stackNeed : Nat} {abiSpec : AbiSpec}
    {preFn postFn : BitVec 64 → List (BitVec 64) → SepProp}
    (hStack : abiSpec.stackNeed ≤ stackNeed)
    (hPre : ∀ rb : MachineRegs, preFn rb.x8 (aapcs64GprVals nArgs rb) ⊢ abiSpec.pre rb)
    (hPost : ∀ rb rb' : MachineRegs, abiSpec.post rb rb' ⊢ postFn rb.x8 (aapcs64GprVals nArgs rb))
    (hOk : AbiCallOk onExit entry ctx abiSpec flavor)
    (hSig : callConvToCallSig? cc stackNeed flavor = some (CallSig.sret nArgs stackNeed flavor) := by rfl)
    (hA : nArgs ≤ 8 := by omega) :
    ctx ⊢ FnSpecAt onExit entry
      (V4CallSpec.toCallSpec (CallSig.sret nArgs stackNeed flavor)
        (mkV4SretFirstSpec ccId nArgs preFn postFn)) :=
  abiCallOk_seam_fnSpecAt hSig hStack
    (fun rb => by
      dsimp only [mkV4SretFirstSpec, mkV4GprSpec]
      rw [sretFirst_match_args hSig hA rb]
      exact hPre rb)
    (fun rb rb' => by
      dsimp only [mkV4SretFirstSpec, mkV4GprSpec]
      rw [sretFirst_match_args hSig hA rb, sretFirst_match_rets hSig hA rb']
      exact hPost rb rb')
    hOk

/-- Bundled external callee entry for one-shot single-function wrapper linking
    (`abiCallOk_of_midFn_ext` / `fnSpecAt_of_midFn_ext`). Carries `(sym, ccId, addr, stackNeed,
    spec, cc, sig)` together with its machine soundness proof so wrapper proofs need zero
    per-function `*SymAddr`, `*StackOf`, `*Ext`, `Arm64ExtSound`, or `Arm64ProgLinked` boilerplate. -/
structure Arm64ExtCallee (onExit : ProcessOutcome → Prop) (ctx : SepProp)
    (ccTable : CallConvTable Arm64Loc) (flavor : AbiFlavor := .sysv) where
  sym : SymId
  ccId : CallConvId
  addr : BitVec 64
  stackNeed : Nat
  spec : V4CallSpec SepProp
  cc : CallConv Arm64Loc
  sig : CallSig
  hCc : ccTable.lookup ccId = some cc
  hSig : callConvToCallSig? cc stackNeed flavor = some sig
  sound : ctx ⊢ FnSpecAt onExit addr (V4CallSpec.toCallSpec sig spec)

section MidFnExtCombinator
variable {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
  {ccTable : CallConvTable Arm64Loc} {flavor : AbiFlavor}

/-- Construct an `Arm64ExtCallee` directly from a GPR C `AbiCallOk` theorem. -/
@[expose] def Arm64ExtCallee.ofAbiCallOk (sym : SymId) (ccId : CallConvId) (nArgs nRets : Nat)
    (addr : BitVec 64) {abiSpec : AbiSpec}
    (preFn : List (BitVec 64) → SepProp)
    (postFn : List (BitVec 64) → List (BitVec 64) → SepProp)
    (hPre : ∀ rb : MachineRegs, preFn (aapcs64GprVals nArgs rb) ⊢ abiSpec.pre rb)
    (hPost : ∀ rb rb' : MachineRegs, abiSpec.post rb rb' ⊢ postFn (aapcs64GprVals nArgs rb) (aapcs64GprVals nRets rb'))
    (hOk : AbiCallOk onExit addr ctx abiSpec flavor)
    (hCc : ccTable.lookup ccId = some (aapcs64CallConv nArgs nRets 0 0 false) := by decide)
    (hA : nArgs ≤ 8 := by omega) (hR : nRets ≤ 8 := by omega) :
    Arm64ExtCallee onExit ctx ccTable flavor where
  sym := sym
  ccId := ccId
  addr := addr
  stackNeed := abiSpec.stackNeed
  spec := mkV4GprSpec ccId nArgs nRets preFn postFn
  cc := aapcs64CallConv nArgs nRets 0 0 false
  sig := CallSig.c nArgs nRets abiSpec.stackNeed flavor
  hCc := hCc
  hSig := callConvToCallSig?_aapcs64C nArgs nRets abiSpec.stackNeed flavor hA hR
  sound := FnSpecAt.ofAbiCallOk (Nat.le_refl _) hPre hPost hOk hA hR

/-- Construct an `Arm64ExtCallee` directly from an `aapcs64Sret` (`x8` last) `AbiCallOk` theorem. -/
@[expose] def Arm64ExtCallee.ofAbiCallOkSret (sym : SymId) (ccId : CallConvId) (nArgs : Nat)
    (addr : BitVec 64) {abiSpec : AbiSpec}
    (preFn postFn : BitVec 64 → List (BitVec 64) → SepProp)
    (hPre : ∀ rb : MachineRegs, preFn rb.x8 (aapcs64GprVals nArgs rb) ⊢ abiSpec.pre rb)
    (hPost : ∀ rb rb' : MachineRegs, abiSpec.post rb rb' ⊢ postFn rb.x8 (aapcs64GprVals nArgs rb))
    (hOk : AbiCallOk onExit addr ctx abiSpec flavor)
    (hCc : ccTable.lookup ccId = some (aapcs64Sret nArgs) := by decide)
    (hA : nArgs ≤ 8 := by omega) :
    Arm64ExtCallee onExit ctx ccTable flavor where
  sym := sym
  ccId := ccId
  addr := addr
  stackNeed := abiSpec.stackNeed
  spec := mkV4SretSpec ccId nArgs preFn postFn
  cc := aapcs64Sret nArgs
  sig := aapcs64SretCallSig nArgs abiSpec.stackNeed flavor
  hCc := hCc
  hSig := callConvToCallSig?_aapcs64Sret nArgs abiSpec.stackNeed flavor hA
  sound := FnSpecAt.ofAbiCallOk_sret (Nat.le_refl _) hPre hPost hOk hA

/-- Construct an `Arm64ExtCallee` directly from an `x8`-first `CallSig.sret` `AbiCallOk` theorem. -/
@[expose] def Arm64ExtCallee.ofAbiCallOkSretFirst (sym : SymId) (ccId : CallConvId) (nArgs : Nat)
    (addr : BitVec 64) {cc : CallConv Arm64Loc} {abiSpec : AbiSpec}
    (preFn postFn : BitVec 64 → List (BitVec 64) → SepProp)
    (hPre : ∀ rb : MachineRegs, preFn rb.x8 (aapcs64GprVals nArgs rb) ⊢ abiSpec.pre rb)
    (hPost : ∀ rb rb' : MachineRegs, abiSpec.post rb rb' ⊢ postFn rb.x8 (aapcs64GprVals nArgs rb))
    (hOk : AbiCallOk onExit addr ctx abiSpec flavor)
    (hCc : ccTable.lookup ccId = some cc := by decide)
    (hSig : callConvToCallSig? cc abiSpec.stackNeed flavor = some (CallSig.sret nArgs abiSpec.stackNeed flavor) := by rfl)
    (hA : nArgs ≤ 8 := by omega) :
    Arm64ExtCallee onExit ctx ccTable flavor where
  sym := sym
  ccId := ccId
  addr := addr
  stackNeed := abiSpec.stackNeed
  spec := mkV4SretFirstSpec ccId nArgs preFn postFn
  cc := cc
  sig := CallSig.sret nArgs abiSpec.stackNeed flavor
  hCc := hCc
  hSig := hSig
  sound := FnSpecAt.ofAbiCallOk_sret_first (Nat.le_refl _) hPre hPost hOk hSig hA

/-- Construct an `Arm64ExtCallee` directly from a V2 `CallSpec` C `FnSpecAt` theorem. -/
@[expose] def Arm64ExtCallee.ofCallSpec (sym : SymId) (ccId : CallConvId) (nArgs nRets sn : Nat)
    (addr : BitVec 64) (cs : CallSpec)
    (hSigEq : cs.sig = CallSig.c nArgs nRets sn flavor)
    (hFn : ctx ⊢ FnSpecAt onExit addr cs)
    (hCc : ccTable.lookup ccId = some (aapcs64CallConv nArgs nRets 0 0 false) := by decide)
    (hA : nArgs ≤ 8 := by omega) (hR : nRets ≤ 8 := by omega) :
    Arm64ExtCallee onExit ctx ccTable flavor where
  sym := sym
  ccId := ccId
  addr := addr
  stackNeed := sn
  spec := V4CallSpec.ofCallSpecExact ccId nArgs nRets cs
  cc := aapcs64CallConv nArgs nRets 0 0 false
  sig := CallSig.c nArgs nRets sn flavor
  hCc := hCc
  hSig := callConvToCallSig?_aapcs64C nArgs nRets sn flavor hA hR
  sound := fnSpecAt_ofCallSpecExact hSigEq (Nat.le_refl sn) hFn hA hR

/-- Construct an `Arm64ExtCallee` directly from a V2 `CallSpec` `sret` (`aapcs64Sret`) `FnSpecAt`. -/
@[expose] def Arm64ExtCallee.ofCallSpecSret (sym : SymId) (ccId : CallConvId) (nArgs sn : Nat)
    (addr : BitVec 64) (cs : CallSpec)
    (hSigEq : cs.sig = CallSig.sret nArgs sn flavor)
    (hFn : ctx ⊢ FnSpecAt onExit addr cs)
    (hCc : ccTable.lookup ccId = some (aapcs64Sret nArgs) := by decide)
    (hA : nArgs ≤ 8 := by omega) :
    Arm64ExtCallee onExit ctx ccTable flavor where
  sym := sym
  ccId := ccId
  addr := addr
  stackNeed := sn
  spec := V4CallSpec.ofCallSpecSret ccId nArgs cs
  cc := aapcs64Sret nArgs
  sig := aapcs64SretCallSig nArgs sn flavor
  hCc := hCc
  hSig := callConvToCallSig?_aapcs64Sret nArgs sn flavor hA
  sound := fnSpecAt_ofCallSpecSret hSigEq (Nat.le_refl sn) hFn hA

/-- Derived `SymId → BitVec 64` address map for `(entrySym, entryAddr)` plus bundled `callees`. -/
@[expose] def Arm64ExtCallee.symAddrOf (entrySym : SymId) (entryAddr : BitVec 64)
    (callees : List (Arm64ExtCallee onExit ctx ccTable flavor))
    (extraSymAddr : SymId → BitVec 64 := fun _ => 0#64) : SymId → BitVec 64 :=
  callees.foldr (fun c f s => if s == c.sym then c.addr else f s)
    (fun s => if s == entrySym then entryAddr else extraSymAddr s)

/-- Derived `SymId → Nat` stack-need map for `(entrySym, entryStack)` plus bundled `callees`. -/
@[expose] def Arm64ExtCallee.stackOf (entrySym : SymId) (entryStack : Nat)
    (callees : List (Arm64ExtCallee onExit ctx ccTable flavor)) : SymId → Nat :=
  callees.foldr (fun c f s => if s == c.sym then c.stackNeed else f s)
    (fun s => if s == entrySym then entryStack else 0)

/-- Maximum `stackNeed` across `callees` (0 when `callees = []`). -/
@[expose] def Arm64ExtCallee.maxCalleeStack
    (callees : List (Arm64ExtCallee onExit ctx ccTable flavor)) : Nat :=
  callees.foldr (fun c acc => Nat.max c.stackNeed acc) 0

/-- Derived `Arm64EnvCtx` folding `Arm64EnvCtx.withCall` over `callees` (auto-resolved by `prog_ext_call!`). -/
@[expose] def Arm64ExtCallee.envCtxOf (entrySym : SymId) (entryAddr : BitVec 64)
    (callees : List (Arm64ExtCallee onExit ctx ccTable flavor))
    (extraSymAddr : SymId → BitVec 64 := fun _ => 0#64) : Arm64EnvCtx :=
  callees.foldr (fun c env => env.withCall c.sym c.ccId c.spec)
    (Arm64EnvCtx.empty (Arm64ExtCallee.symAddrOf entrySym entryAddr callees extraSymAddr) ccTable)

/-- Single-function `MidProg` containing `(entrySym, fn, entryCcId, abPred)`. -/
@[expose] def Arm64ExtCallee.progOf (entrySym : SymId) (entryCcId : CallConvId) (fn : V4Fn)
    (abPred : (AllocaId → BitVec 64) → Prop := fun _ => True) : MidProg :=
  MidProg.add MidProg.empty entrySym { fn := fn, cc := entryCcId, abPred := abPred }

omit [SepPersistent ctx] in
private theorem symAddrOf_mem_of_nodup {entrySym : SymId} {entryAddr : BitVec 64}
    {extraSymAddr : SymId → BitVec 64}
    (callees : List (Arm64ExtCallee onExit ctx ccTable flavor))
    (hNodup : (callees.map (·.sym)).Nodup) :
    ∀ c ∈ callees, Arm64ExtCallee.symAddrOf entrySym entryAddr callees extraSymAddr c.sym = c.addr := by
  induction callees with
  | nil => intro c hc; cases hc
  | cons hd tl ih =>
      simp only [List.map_cons, List.nodup_cons] at hNodup
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hMem
      · simp [Arm64ExtCallee.symAddrOf]
      · have hNe : c.sym ≠ hd.sym := fun hEq => hNodup.1 (hEq ▸ List.mem_map_of_mem hMem)
        simp only [Arm64ExtCallee.symAddrOf, List.foldr_cons, beq_eq_false_iff_ne.mpr hNe,
          Bool.false_eq_true, ↓reduceIte]
        exact ih hNodup.2 c hMem

omit [SepPersistent ctx] in
private theorem symAddrOf_entry_of_not_mem {entrySym : SymId} {entryAddr : BitVec 64}
    {extraSymAddr : SymId → BitVec 64}
    (callees : List (Arm64ExtCallee onExit ctx ccTable flavor))
    (hNotMem : entrySym ∉ callees.map (·.sym)) :
    Arm64ExtCallee.symAddrOf entrySym entryAddr callees extraSymAddr entrySym = entryAddr := by
  induction callees with
  | nil => simp [Arm64ExtCallee.symAddrOf]
  | cons hd tl ih =>
      simp only [List.map_cons, List.mem_cons, not_or] at hNotMem
      simp only [Arm64ExtCallee.symAddrOf, List.foldr_cons, beq_eq_false_iff_ne.mpr hNotMem.1,
        Bool.false_eq_true, ↓reduceIte]
      exact ih hNotMem.2

omit [SepPersistent ctx] in
private theorem stackOf_mem_of_nodup {entrySym : SymId} {entryStack : Nat}
    (callees : List (Arm64ExtCallee onExit ctx ccTable flavor))
    (hNodup : (callees.map (·.sym)).Nodup) :
    ∀ c ∈ callees, Arm64ExtCallee.stackOf entrySym entryStack callees c.sym = c.stackNeed := by
  induction callees with
  | nil => intro c hc; cases hc
  | cons hd tl ih =>
      simp only [List.map_cons, List.nodup_cons] at hNodup
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hMem
      · simp [Arm64ExtCallee.stackOf]
      · have hNe : c.sym ≠ hd.sym := fun hEq => hNodup.1 (hEq ▸ List.mem_map_of_mem hMem)
        simp only [Arm64ExtCallee.stackOf, List.foldr_cons, beq_eq_false_iff_ne.mpr hNe,
          Bool.false_eq_true, ↓reduceIte]
        exact ih hNodup.2 c hMem

omit [SepPersistent ctx] in
private theorem stackOf_entry_of_not_mem {entrySym : SymId} {entryStack : Nat}
    (callees : List (Arm64ExtCallee onExit ctx ccTable flavor))
    (hNotMem : entrySym ∉ callees.map (·.sym)) :
    Arm64ExtCallee.stackOf entrySym entryStack callees entrySym = entryStack := by
  induction callees with
  | nil => simp [Arm64ExtCallee.stackOf]
  | cons hd tl ih =>
      simp only [List.map_cons, List.mem_cons, not_or] at hNotMem
      simp only [Arm64ExtCallee.stackOf, List.foldr_cons, beq_eq_false_iff_ne.mpr hNotMem.1,
        Bool.false_eq_true, ↓reduceIte]
      exact ih hNotMem.2

omit [SepPersistent ctx] in
private theorem foldr_withCall_fields (base : Arm64EnvCtx)
    (cs : List (Arm64ExtCallee onExit ctx ccTable flavor)) :
    (cs.foldr (fun c env => env.withCall c.sym c.ccId c.spec) base).symAddr = base.symAddr ∧
    (cs.foldr (fun c env => env.withCall c.sym c.ccId c.spec) base).callConvs = base.callConvs ∧
    (cs.foldr (fun c env => env.withCall c.sym c.ccId c.spec) base).callsInd = base.callsInd := by
  induction cs with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons _ _ ih => exact ih

omit [SepPersistent ctx] in
@[simp] theorem Arm64ExtCallee.envCtxOf_symAddr (entrySym : SymId) (entryAddr : BitVec 64)
    (callees : List (Arm64ExtCallee onExit ctx ccTable flavor))
    (extraSymAddr : SymId → BitVec 64) :
    (Arm64ExtCallee.envCtxOf entrySym entryAddr callees extraSymAddr).symAddr =
      Arm64ExtCallee.symAddrOf entrySym entryAddr callees extraSymAddr :=
  (foldr_withCall_fields _ callees).1

omit [SepPersistent ctx] in
@[simp] theorem Arm64ExtCallee.envCtxOf_callConvs (entrySym : SymId) (entryAddr : BitVec 64)
    (callees : List (Arm64ExtCallee onExit ctx ccTable flavor))
    (extraSymAddr : SymId → BitVec 64) :
    (Arm64ExtCallee.envCtxOf entrySym entryAddr callees extraSymAddr).callConvs = ccTable :=
  (foldr_withCall_fields _ callees).2.1

omit [SepPersistent ctx] in
@[simp] theorem Arm64ExtCallee.envCtxOf_callsInd (entrySym : SymId) (entryAddr : BitVec 64)
    (callees : List (Arm64ExtCallee onExit ctx ccTable flavor))
    (extraSymAddr : SymId → BitVec 64) :
    (Arm64ExtCallee.envCtxOf entrySym entryAddr callees extraSymAddr).callsInd =
      (fun _ _ _ => False) :=
  (foldr_withCall_fields _ callees).2.2

omit [SepPersistent ctx] in
/-- Automatic `Arm64ExtSound` proof for `Arm64ExtCallee.envCtxOf` whenever callee `sym` IDs are distinct. -/
theorem Arm64ExtCallee.extSound (entrySym : SymId) (entryAddr : BitVec 64) (entryStack : Nat)
    (callees : List (Arm64ExtCallee onExit ctx ccTable flavor))
    (extraSymAddr : SymId → BitVec 64 := fun _ => 0#64)
    (hNodup : (callees.map (·.sym)).Nodup := by decide) :
    Arm64ExtSound onExit ctx
      (Arm64ExtCallee.envCtxOf entrySym entryAddr callees extraSymAddr)
      (Arm64ExtCallee.stackOf entrySym entryStack callees) flavor := by
  have hSym := symAddrOf_mem_of_nodup (entrySym := entrySym) (entryAddr := entryAddr)
    (extraSymAddr := extraSymAddr) callees hNodup
  have hStk := stackOf_mem_of_nodup (entrySym := entrySym) (entryStack := entryStack)
    callees hNodup
  let sa := Arm64ExtCallee.symAddrOf entrySym entryAddr callees extraSymAddr
  let st := Arm64ExtCallee.stackOf entrySym entryStack callees
  have hFold : ∀ (cs : List (Arm64ExtCallee onExit ctx ccTable flavor)),
      (∀ c ∈ cs, sa c.sym = c.addr ∧ st c.sym = c.stackNeed) →
      Arm64ExtSound onExit ctx
        (cs.foldr (fun c env => env.withCall c.sym c.ccId c.spec) (Arm64EnvCtx.empty sa ccTable))
        st flavor := by
    intro cs hCompat
    induction cs with
    | nil => exact arm64ExtSound_empty sa ccTable st
    | cons hd tl ih =>
        have hPrev := ih fun c hc => hCompat c (List.mem_cons_of_mem hd hc)
        have ⟨hA, hS⟩ := hCompat hd (List.mem_cons_self ..)
        have ⟨hPrevSa, hPrevCc, _⟩ := foldr_withCall_fields (Arm64EnvCtx.empty sa ccTable) tl
        refine arm64ExtSound_withCall (cc := hd.cc) (sig := hd.sig) hPrev ?_ ?_ ?_
        · rw [hPrevCc]; exact hd.hCc
        · rw [hS]; exact hd.hSig
        · rw [hPrevSa]; dsimp only [Arm64EnvCtx.empty]; rw [hA]; exact hd.sound
  exact hFold callees fun c hc => ⟨hSym c hc, hStk c hc⟩

omit [SepPersistent ctx] in
/-- 1-line bridge from `Arm64ProgLinked`'s `hEnvCalls` to `*_lowerSoundWith`'s `hCalls` hypothesis. -/
theorem Arm64ExtCallee.lowerCallsBridge {pl : LinkPlacement}
    {envCtx : Arm64EnvCtx} {symAddr : SymId → BitVec 64} {stackOf : SymId → Nat}
    {calleesDesc : List Arm64AtomCalleeDesc}
    (hEnvCalls : ∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : CallSig)
        (sp : V4CallSpec SepProp),
      ccTable.lookup cId = some c → callConvToCallSig? c (stackOf s) flavor = some sig →
      envCtx.calls s cId sp → ctx ⊢ FnSpecAt onExit (symAddr s) (V4CallSpec.toCallSpec sig sp))
    (hTarget : ∀ desc ∈ calleesDesc,
      desc.flavor = flavor ∧
      pl.isUndefWeakTarget desc.target = false ∧
      pl.resolveTarget desc.target desc.addend = symAddr desc.sym) :
    ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ calleesDesc →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (stackOf desc.sym) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec) := by
  intro desc calleeCc sig spec hMem hLk hSig hCall
  obtain ⟨hFl, hWeak, hAddr⟩ := hTarget desc hMem
  rw [hFl] at hSig
  refine ⟨hWeak, ?_⟩
  rw [hAddr]
  exact hEnvCalls desc.sym desc.ccId calleeCc sig spec hLk hSig hCall

/-- Helper building `Arm64ProgLinked` for a single `MidFn` + bundled `Arm64ExtCallee` list
    (preserving `abPred` from `*_lowerSoundWith`, zero `.forget` needed). -/
theorem arm64ProgLinked_midFn_ext {entrySym : SymId} {entryCcId : CallConvId}
    {entryAddr : BitVec 64} {entryStack : Nat} {cc : CallConv Arm64Loc} {fn : V4Fn}
    {abPred : (AllocaId → BitVec 64) → Prop}
    {callees : List (Arm64ExtCallee onExit ctx ccTable flavor)}
    {extraSymAddr : SymId → BitVec 64}
    (hEntryCc : ccTable.lookup entryCcId = some cc)
    (hNodup : (callees.map (·.sym)).Nodup := by decide)
    (hSelfNotIn : entrySym ∉ callees.map (·.sym) := by decide)
    (hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = Arm64ExtCallee.symAddrOf entrySym entryAddr callees extraSymAddr →
      envCtx.callsInd = (fun _ _ _ => False) →
      envCtx.callConvs = ccTable →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : CallSig) (sp : V4CallSpec SepProp),
        ccTable.lookup cId = some c →
        callConvToCallSig? c (Arm64ExtCallee.stackOf entrySym entryStack callees s) flavor = some sig →
        envCtx.calls s cId sp →
        ctx ⊢ FnSpecAt onExit
          (Arm64ExtCallee.symAddrOf entrySym entryAddr callees extraSymAddr s)
          (V4CallSpec.toCallSpec sig sp)) →
      Arm64AbiLowerSoundTermNoTpidrWith onExit entryAddr ctx envCtx cc entryStack flavor abPred fn) :
    Arm64ProgLinked onExit ctx
      (Arm64ExtCallee.progOf entrySym entryCcId fn abPred)
      (Arm64ExtCallee.envCtxOf entrySym entryAddr callees extraSymAddr)
      (Arm64ExtCallee.stackOf entrySym entryStack callees) flavor where
  extSound s cId c sig sp _ hCall hLk hSig :=
    Arm64ExtCallee.extSound entrySym entryAddr entryStack callees extraSymAddr hNodup s cId c sig sp hCall hLk hSig
  fnLower s mf c envCtx hLookup hC hSym hInd hConv hEnv := by
    have hExtSa := Arm64ExtCallee.envCtxOf_symAddr entrySym entryAddr callees extraSymAddr
    have hExtCc := Arm64ExtCallee.envCtxOf_callConvs entrySym entryAddr callees extraSymAddr
    have hExtInd := Arm64ExtCallee.envCtxOf_callsInd entrySym entryAddr callees extraSymAddr
    by_cases hEq : s = entrySym
    · subst hEq
      unfold Arm64ExtCallee.progOf at hLookup
      rw [MidProg.lookup_add_eq] at hLookup; cases hLookup
      rw [hExtCc, hEntryCc] at hC; cases hC
      rw [hExtSa, symAddrOf_entry_of_not_mem callees hSelfNotIn,
          stackOf_entry_of_not_mem callees hSelfNotIn]
      exact hLower envCtx (hSym.trans hExtSa) (hInd.trans hExtInd) (hConv.trans hExtCc)
        (fun s' cId' c' sig' sp' hLk' hSig' hCall' => by
          have := hEnv s' cId' c' sig' sp' (by rw [hExtCc]; exact hLk') hSig' hCall'
          rwa [hExtSa] at this)
    · unfold Arm64ExtCallee.progOf at hLookup
      rw [MidProg.lookup_add_ne _ _ hEq, MidProg.lookup_empty] at hLookup; cases hLookup

/-- `TpidrWith` sibling of `arm64ProgLinked_midFn_ext`. -/
theorem arm64ProgLinkedTpidr_midFn_ext {entrySym : SymId} {entryCcId : CallConvId}
    {entryAddr : BitVec 64} {entryStack : Nat} {cc : CallConv Arm64Loc} {fn : V4Fn}
    {abPred : (AllocaId → BitVec 64) → Prop}
    {callees : List (Arm64ExtCallee onExit ctx ccTable flavor)}
    {extraSymAddr : SymId → BitVec 64}
    (hEntryCc : ccTable.lookup entryCcId = some cc)
    (hNodup : (callees.map (·.sym)).Nodup := by decide)
    (hSelfNotIn : entrySym ∉ callees.map (·.sym) := by decide)
    (hLower : ∀ (ctx' : SepProp) [SepPersistent ctx'] (envCtx : Arm64EnvCtx),
      (ctx' ⊢ ctx) →
      envCtx.symAddr = Arm64ExtCallee.symAddrOf entrySym entryAddr callees extraSymAddr →
      envCtx.callsInd = (fun _ _ _ => False) →
      envCtx.callConvs = ccTable →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : CallSig) (sp : V4CallSpec SepProp),
        ccTable.lookup cId = some c →
        callConvToCallSig? c (Arm64ExtCallee.stackOf entrySym entryStack callees s) flavor = some sig →
        envCtx.calls s cId sp →
        ctx' ⊢ FnSpecAt onExit
          (Arm64ExtCallee.symAddrOf entrySym entryAddr callees extraSymAddr s)
          (V4CallSpec.toCallSpec sig sp)) →
      Arm64AbiLowerSoundTermTpidrWith onExit entryAddr ctx' envCtx cc entryStack flavor abPred fn) :
    Arm64ProgLinkedTpidr onExit ctx
      (Arm64ExtCallee.progOf entrySym entryCcId fn abPred)
      (Arm64ExtCallee.envCtxOf entrySym entryAddr callees extraSymAddr)
      (Arm64ExtCallee.stackOf entrySym entryStack callees) flavor where
  extSound s cId c sig sp _ hCall hLk hSig :=
    Arm64ExtCallee.extSound entrySym entryAddr entryStack callees extraSymAddr hNodup s cId c sig sp hCall hLk hSig
  fnLower s mf c ctx' _ envCtx hCtx hLookup hC hSym hInd hConv hEnv := by
    have hExtSa := Arm64ExtCallee.envCtxOf_symAddr entrySym entryAddr callees extraSymAddr
    have hExtCc := Arm64ExtCallee.envCtxOf_callConvs entrySym entryAddr callees extraSymAddr
    have hExtInd := Arm64ExtCallee.envCtxOf_callsInd entrySym entryAddr callees extraSymAddr
    by_cases hEq : s = entrySym
    · subst hEq
      unfold Arm64ExtCallee.progOf at hLookup
      rw [MidProg.lookup_add_eq] at hLookup; cases hLookup
      rw [hExtCc, hEntryCc] at hC; cases hC
      rw [hExtSa, symAddrOf_entry_of_not_mem callees hSelfNotIn,
          stackOf_entry_of_not_mem callees hSelfNotIn]
      exact hLower ctx' envCtx hCtx (hSym.trans hExtSa) (hInd.trans hExtInd) (hConv.trans hExtCc)
        (fun s' cId' c' sig' sp' hLk' hSig' hCall' => by
          have := hEnv s' cId' c' sig' sp' (by rw [hExtCc]; exact hLk') hSig' hCall'
          rwa [hExtSa] at this)
    · unfold Arm64ExtCallee.progOf at hLookup
      rw [MidProg.lookup_add_ne _ _ hEq, MidProg.lookup_empty] at hLookup; cases hLookup

/-- **One-shot single-function wrapper linking combinator** (`NoTpidrWith`, GPR C ABI).
    Replaces per-wrapper `*SymAddr`, `*StackOf`, `*V4Spec`, `*Ext`, `*Prog`, `Arm64ExtSound`,
    `Arm64ProgLinked`, and `AbiCallOk.conseq` boilerplate with a single call taking `fn`,
    `callees : List (Arm64ExtCallee ...)`, `hLower`, and the `wpProgCall` body proof. -/
theorem abiCallOk_of_midFn_ext
    (sym : SymId) (ccId : CallConvId) (nArgs nRets : Nat)
    {entryAddr : BitVec 64} {abiSpec : AbiSpec} {abPred : (AllocaId → BitVec 64) → Prop}
    (fn : V4Fn) (callees : List (Arm64ExtCallee onExit ctx ccTable flavor))
    (entryStack : Nat)
    (preFn : List (BitVec 64) → SepProp) (postFn : List (BitVec 64) → List (BitVec 64) → SepProp)
    (hPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ preFn (aapcs64GprVals nArgs rb))
    (hPost : ∀ rb rb' : MachineRegs, postFn (aapcs64GprVals nArgs rb) (aapcs64GprVals nRets rb') ⊢ abiSpec.post rb rb')
    (hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = Arm64ExtCallee.symAddrOf sym entryAddr callees →
      envCtx.callsInd = (fun _ _ _ => False) →
      envCtx.callConvs = ccTable →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : CallSig) (sp : V4CallSpec SepProp),
        ccTable.lookup cId = some c →
        callConvToCallSig? c (Arm64ExtCallee.stackOf sym entryStack callees s) flavor = some sig →
        envCtx.calls s cId sp →
        ctx ⊢ FnSpecAt onExit
          ((Arm64ExtCallee.symAddrOf sym entryAddr callees) s)
          (V4CallSpec.toCallSpec sig sp)) →
      Arm64AbiLowerSoundTermNoTpidrWith onExit entryAddr ctx envCtx
        (aapcs64CallConv nArgs nRets 0 0 false) entryStack flavor abPred fn)
    (hWp : ∀ xs : List (BitVec 64), xs.length = nArgs → (ctx ∗ preFn xs) ⊢
      wpProgCall arm64V4Arch .erased
        (Arm64ExtCallee.progOf sym ccId fn abPred)
        (Arm64ExtCallee.envCtxOf sym entryAddr callees)
        { tlsBase := 0#64 } (fun o _ => onExit o) sym ccId
        (xs.map (Val.int .w64)) (fun rets => matchGprList nRets rets (postFn xs)))
    (hEntryCc : ccTable.lookup ccId = some (aapcs64CallConv nArgs nRets 0 0 false) := by decide)
    (hStack : entryStack ≤ abiSpec.stackNeed := by first | exact Nat.le_refl _ | omega)
    (hNodup : (callees.map (·.sym)).Nodup := by
      dsimp only [List.map, Arm64ExtCallee.ofAbiCallOk, Arm64ExtCallee.ofAbiCallOkSret,
        Arm64ExtCallee.ofAbiCallOkSretFirst, Arm64ExtCallee.ofCallSpec, Arm64ExtCallee.ofCallSpecSret]
      decide)
    (hSelfNotIn : sym ∉ callees.map (·.sym) := by
      dsimp only [List.map, Arm64ExtCallee.ofAbiCallOk, Arm64ExtCallee.ofAbiCallOkSret,
        Arm64ExtCallee.ofAbiCallOkSretFirst, Arm64ExtCallee.ofCallSpec, Arm64ExtCallee.ofCallSpecSret]
      decide)
    (hA : nArgs ≤ 8 := by omega) (hR : nRets ≤ 8 := by omega) :
    AbiCallOk onExit entryAddr ctx abiSpec flavor := by
  have hLinked := arm64ProgLinked_midFn_ext (extraSymAddr := fun _ => 0#64) hEntryCc hNodup hSelfNotIn hLower
  have hRes := abiCallOk_of_wpProgCall_gpr hLinked
    (by rw [Arm64ExtCallee.envCtxOf_callConvs]; exact hEntryCc)
    (by rw [stackOf_entry_of_not_mem callees hSelfNotIn]; exact hStack)
    preFn postFn hPre hPost hWp hA hR
  simpa [Arm64ExtCallee.envCtxOf_symAddr, symAddrOf_entry_of_not_mem callees hSelfNotIn] using hRes

/-- **One-shot single-function wrapper linking combinator** (`TpidrWith`, GPR C ABI). -/
theorem abiCallOk_of_midFn_ext_tpidr
    (sym : SymId) (ccId : CallConvId) (nArgs nRets : Nat)
    {entryAddr : BitVec 64} {abiSpec : AbiSpec} {abPred : (AllocaId → BitVec 64) → Prop}
    (fn : V4Fn) (callees : List (Arm64ExtCallee onExit ctx ccTable flavor))
    (entryStack : Nat)
    (preFn : List (BitVec 64) → SepProp) (postFn : List (BitVec 64) → List (BitVec 64) → SepProp)
    [∀ xs, SepNoTpidr (preFn xs)] [∀ xs rs, SepNoTpidr (postFn xs rs)]
    (hPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ preFn (aapcs64GprVals nArgs rb))
    (hPost : ∀ rb rb' : MachineRegs, postFn (aapcs64GprVals nArgs rb) (aapcs64GprVals nRets rb') ⊢ abiSpec.post rb rb')
    (hLower : ∀ (ctx' : SepProp) [SepPersistent ctx'] (envCtx : Arm64EnvCtx),
      (ctx' ⊢ ctx) →
      envCtx.symAddr = Arm64ExtCallee.symAddrOf sym entryAddr callees →
      envCtx.callsInd = (fun _ _ _ => False) →
      envCtx.callConvs = ccTable →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : CallSig) (sp : V4CallSpec SepProp),
        ccTable.lookup cId = some c →
        callConvToCallSig? c (Arm64ExtCallee.stackOf sym entryStack callees s) flavor = some sig →
        envCtx.calls s cId sp →
        ctx' ⊢ FnSpecAt onExit
          ((Arm64ExtCallee.symAddrOf sym entryAddr callees) s)
          (V4CallSpec.toCallSpec sig sp)) →
      Arm64AbiLowerSoundTermTpidrWith onExit entryAddr ctx' envCtx
        (aapcs64CallConv nArgs nRets 0 0 false) entryStack flavor abPred fn)
    (hWp : ∀ (tp : BitVec 64) (xs : List (BitVec 64)), xs.length = nArgs → (ctx ∗ preFn xs) ⊢
      wpProgCall arm64V4Arch .erased
        (Arm64ExtCallee.progOf sym ccId fn abPred)
        (Arm64ExtCallee.envCtxOf sym entryAddr callees)
        { tlsBase := tp } (fun o _ => onExit o) sym ccId
        (xs.map (Val.int .w64)) (fun rets => matchGprList nRets rets (postFn xs)))
    (hEntryCc : ccTable.lookup ccId = some (aapcs64CallConv nArgs nRets 0 0 false) := by decide)
    (hStack : entryStack ≤ abiSpec.stackNeed := by first | exact Nat.le_refl _ | omega)
    (hNodup : (callees.map (·.sym)).Nodup := by
      dsimp only [List.map, Arm64ExtCallee.ofAbiCallOk, Arm64ExtCallee.ofAbiCallOkSret,
        Arm64ExtCallee.ofAbiCallOkSretFirst, Arm64ExtCallee.ofCallSpec, Arm64ExtCallee.ofCallSpecSret]
      decide)
    (hSelfNotIn : sym ∉ callees.map (·.sym) := by
      dsimp only [List.map, Arm64ExtCallee.ofAbiCallOk, Arm64ExtCallee.ofAbiCallOkSret,
        Arm64ExtCallee.ofAbiCallOkSretFirst, Arm64ExtCallee.ofCallSpec, Arm64ExtCallee.ofCallSpecSret]
      decide)
    (hA : nArgs ≤ 8 := by omega) (hR : nRets ≤ 8 := by omega) :
    AbiCallOk onExit entryAddr ctx abiSpec flavor := by
  have hLinked := arm64ProgLinkedTpidr_midFn_ext (extraSymAddr := fun _ => 0#64) hEntryCc hNodup hSelfNotIn hLower
  let v4Spec := mkV4GprSpec ccId nArgs nRets preFn postFn
  haveI : ∀ args, SepNoTpidr (v4Spec.pre args) := fun args => by
    dsimp only [v4Spec, mkV4GprSpec]; infer_instance
  haveI : ∀ args rets, SepNoTpidr (v4Spec.post args rets) := fun args rets => by
    dsimp only [v4Spec, mkV4GprSpec]; infer_instance
  have hCore := abiCallOk_of_wpProgCall_tpidr_ctx (spec := v4Spec) hLinked
    (by rw [Arm64ExtCallee.envCtxOf_callConvs]; exact hEntryCc)
    (callConvToCallSig?_aapcs64C nArgs nRets
      (Arm64ExtCallee.stackOf sym entryStack callees sym) flavor hA hR)
    fun tp args => by
      simpa [v4Spec, mkV4GprSpec] using
        wpProgCall_unpack_gprList nArgs args [] (fun xs hLen => hWp tp xs (by simpa using hLen))
  have hCore' : AbiCallOk onExit entryAddr ctx
      (V4CallSpec.toAbiSpec (aapcs64CallConv nArgs nRets 0 0 false) entryStack v4Spec) flavor := by
    simpa [Arm64ExtCallee.envCtxOf_symAddr, symAddrOf_entry_of_not_mem callees hSelfNotIn,
      stackOf_entry_of_not_mem callees hSelfNotIn] using hCore
  rw [AbiCallOk.def_iff] at hCore' ⊢; intro rb cap hsp hcap
  refine Reaches.conseq (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (by
      dsimp only [V4CallSpec.toAbiSpec, v4Spec, mkV4GprSpec]; rw [aapcs64_match_args nArgs nRets hA rb]; exact hPre rb))))
    (fun pc' => sepConj_mono_right _ (sepExists_elim fun rb' => by
      refine Entails.trans ?_ (sepExists_intro _ rb')
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
      dsimp only [V4CallSpec.toAbiSpec, v4Spec, mkV4GprSpec]
      rw [aapcs64_match_args nArgs nRets hA rb, aapcs64_match_rets nArgs nRets hR rb']; exact hPost rb rb'))
    (hCore' rb cap hsp (Nat.le_trans hStack hcap))

/-- **One-shot single-function wrapper linking combinator** (`NoTpidrWith`, `aapcs64Sret` `x8`-last ABI). -/
theorem abiCallOk_of_midFn_ext_sret
    (sym : SymId) (ccId : CallConvId) (nArgs : Nat)
    {entryAddr : BitVec 64} {abiSpec : AbiSpec} {abPred : (AllocaId → BitVec 64) → Prop}
    (fn : V4Fn) (callees : List (Arm64ExtCallee onExit ctx ccTable flavor))
    (entryStack : Nat)
    (preFn postFn : BitVec 64 → List (BitVec 64) → SepProp)
    (hPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ preFn rb.x8 (aapcs64GprVals nArgs rb))
    (hPost : ∀ rb rb' : MachineRegs, postFn rb.x8 (aapcs64GprVals nArgs rb) ⊢ abiSpec.post rb rb')
    (hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = Arm64ExtCallee.symAddrOf sym entryAddr callees →
      envCtx.callsInd = (fun _ _ _ => False) →
      envCtx.callConvs = ccTable →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : CallSig) (sp : V4CallSpec SepProp),
        ccTable.lookup cId = some c →
        callConvToCallSig? c (Arm64ExtCallee.stackOf sym entryStack callees s) flavor = some sig →
        envCtx.calls s cId sp →
        ctx ⊢ FnSpecAt onExit
          ((Arm64ExtCallee.symAddrOf sym entryAddr callees) s)
          (V4CallSpec.toCallSpec sig sp)) →
      Arm64AbiLowerSoundTermNoTpidrWith onExit entryAddr ctx envCtx
        (aapcs64Sret nArgs) entryStack flavor abPred fn)
    (hWp : ∀ (sretPtr : BitVec 64) (xs : List (BitVec 64)), xs.length = nArgs →
      (ctx ∗ preFn sretPtr xs) ⊢
        wpProgCall arm64V4Arch .erased
          (Arm64ExtCallee.progOf sym ccId fn abPred)
          (Arm64ExtCallee.envCtxOf sym entryAddr callees)
          { tlsBase := 0#64 } (fun o _ => onExit o) sym ccId
          ((xs ++ [sretPtr]).map (Val.int .w64))
          (fun rets => matchGprList 0 rets fun _ => postFn sretPtr xs))
    (hEntryCc : ccTable.lookup ccId = some (aapcs64Sret nArgs) := by decide)
    (hStack : entryStack ≤ abiSpec.stackNeed := by first | exact Nat.le_refl _ | omega)
    (hNodup : (callees.map (·.sym)).Nodup := by
      dsimp only [List.map, Arm64ExtCallee.ofAbiCallOk, Arm64ExtCallee.ofAbiCallOkSret,
        Arm64ExtCallee.ofAbiCallOkSretFirst, Arm64ExtCallee.ofCallSpec, Arm64ExtCallee.ofCallSpecSret]
      decide)
    (hSelfNotIn : sym ∉ callees.map (·.sym) := by
      dsimp only [List.map, Arm64ExtCallee.ofAbiCallOk, Arm64ExtCallee.ofAbiCallOkSret,
        Arm64ExtCallee.ofAbiCallOkSretFirst, Arm64ExtCallee.ofCallSpec, Arm64ExtCallee.ofCallSpecSret]
      decide)
    (hA : nArgs ≤ 8 := by omega) :
    AbiCallOk onExit entryAddr ctx abiSpec flavor := by
  have hLinked := arm64ProgLinked_midFn_ext (extraSymAddr := fun _ => 0#64) hEntryCc hNodup hSelfNotIn hLower
  have hRes := abiCallOk_of_wpProgCall_sret hLinked
    (by rw [Arm64ExtCallee.envCtxOf_callConvs]; exact hEntryCc)
    (by rw [stackOf_entry_of_not_mem callees hSelfNotIn]; exact hStack)
    preFn postFn hPre hPost hWp hA
  simpa [Arm64ExtCallee.envCtxOf_symAddr, symAddrOf_entry_of_not_mem callees hSelfNotIn] using hRes

/-- **One-shot single-function wrapper linking combinator** (`NoTpidrWith`, `x8`-first `CallSig.sret` ABI). -/
theorem abiCallOk_of_midFn_ext_sret_first
    (sym : SymId) (ccId : CallConvId) (nArgs : Nat)
    {cc : CallConv Arm64Loc} {entryAddr : BitVec 64} {abiSpec : AbiSpec}
    {abPred : (AllocaId → BitVec 64) → Prop}
    (fn : V4Fn) (callees : List (Arm64ExtCallee onExit ctx ccTable flavor))
    (entryStack : Nat)
    (preFn postFn : BitVec 64 → List (BitVec 64) → SepProp)
    (hPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ preFn rb.x8 (aapcs64GprVals nArgs rb))
    (hPost : ∀ rb rb' : MachineRegs, postFn rb.x8 (aapcs64GprVals nArgs rb) ⊢ abiSpec.post rb rb')
    (hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = Arm64ExtCallee.symAddrOf sym entryAddr callees →
      envCtx.callsInd = (fun _ _ _ => False) →
      envCtx.callConvs = ccTable →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : CallSig) (sp : V4CallSpec SepProp),
        ccTable.lookup cId = some c →
        callConvToCallSig? c (Arm64ExtCallee.stackOf sym entryStack callees s) flavor = some sig →
        envCtx.calls s cId sp →
        ctx ⊢ FnSpecAt onExit
          ((Arm64ExtCallee.symAddrOf sym entryAddr callees) s)
          (V4CallSpec.toCallSpec sig sp)) →
      Arm64AbiLowerSoundTermNoTpidrWith onExit entryAddr ctx envCtx cc entryStack flavor abPred fn)
    (hWp : ∀ (sretPtr : BitVec 64) (xs : List (BitVec 64)), xs.length = nArgs →
      (ctx ∗ preFn sretPtr xs) ⊢
        wpProgCall arm64V4Arch .erased
          (Arm64ExtCallee.progOf sym ccId fn abPred)
          (Arm64ExtCallee.envCtxOf sym entryAddr callees)
          { tlsBase := 0#64 } (fun o _ => onExit o) sym ccId
          ((sretPtr :: xs).map (Val.int .w64))
          (fun rets => matchGprList 0 rets fun _ => postFn sretPtr xs))
    (hEntryCc : ccTable.lookup ccId = some cc := by decide)
    (hSig : callConvToCallSig? cc entryStack flavor = some (CallSig.sret nArgs entryStack flavor) := by rfl)
    (hStack : entryStack ≤ abiSpec.stackNeed := by first | exact Nat.le_refl _ | omega)
    (hNodup : (callees.map (·.sym)).Nodup := by
      dsimp only [List.map, Arm64ExtCallee.ofAbiCallOk, Arm64ExtCallee.ofAbiCallOkSret,
        Arm64ExtCallee.ofAbiCallOkSretFirst, Arm64ExtCallee.ofCallSpec, Arm64ExtCallee.ofCallSpecSret]
      decide)
    (hSelfNotIn : sym ∉ callees.map (·.sym) := by
      dsimp only [List.map, Arm64ExtCallee.ofAbiCallOk, Arm64ExtCallee.ofAbiCallOkSret,
        Arm64ExtCallee.ofAbiCallOkSretFirst, Arm64ExtCallee.ofCallSpec, Arm64ExtCallee.ofCallSpecSret]
      decide)
    (hA : nArgs ≤ 8 := by omega) :
    AbiCallOk onExit entryAddr ctx abiSpec flavor := by
  have hLinked := arm64ProgLinked_midFn_ext (extraSymAddr := fun _ => 0#64) hEntryCc hNodup hSelfNotIn hLower
  have hStEq := stackOf_entry_of_not_mem (entrySym := sym) (entryStack := entryStack) callees hSelfNotIn
  have hRes := abiCallOk_of_wpProgCall_sret_first hLinked
    (by rw [Arm64ExtCallee.envCtxOf_callConvs]; exact hEntryCc)
    (by rw [hStEq]; exact hStack)
    preFn postFn hPre hPost hWp (by rw [hStEq]; exact hSig) hA
  simpa [Arm64ExtCallee.envCtxOf_symAddr, symAddrOf_entry_of_not_mem callees hSelfNotIn] using hRes

/-- **One-shot single-function wrapper linking combinator** (`TpidrWith`, `x8`-first `CallSig.sret` ABI). -/
theorem abiCallOk_of_midFn_ext_sret_first_tpidr
    (sym : SymId) (ccId : CallConvId) (nArgs : Nat)
    {cc : CallConv Arm64Loc} {entryAddr : BitVec 64} {abiSpec : AbiSpec}
    {abPred : (AllocaId → BitVec 64) → Prop}
    (fn : V4Fn) (callees : List (Arm64ExtCallee onExit ctx ccTable flavor))
    (entryStack : Nat)
    (preFn postFn : BitVec 64 → List (BitVec 64) → SepProp)
    [∀ p xs, SepNoTpidr (preFn p xs)] [∀ p xs, SepNoTpidr (postFn p xs)]
    (hPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ preFn rb.x8 (aapcs64GprVals nArgs rb))
    (hPost : ∀ rb rb' : MachineRegs, postFn rb.x8 (aapcs64GprVals nArgs rb) ⊢ abiSpec.post rb rb')
    (hLower : ∀ (ctx' : SepProp) [SepPersistent ctx'] (envCtx : Arm64EnvCtx),
      (ctx' ⊢ ctx) →
      envCtx.symAddr = Arm64ExtCallee.symAddrOf sym entryAddr callees →
      envCtx.callsInd = (fun _ _ _ => False) →
      envCtx.callConvs = ccTable →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : CallSig) (sp : V4CallSpec SepProp),
        ccTable.lookup cId = some c →
        callConvToCallSig? c (Arm64ExtCallee.stackOf sym entryStack callees s) flavor = some sig →
        envCtx.calls s cId sp →
        ctx' ⊢ FnSpecAt onExit
          ((Arm64ExtCallee.symAddrOf sym entryAddr callees) s)
          (V4CallSpec.toCallSpec sig sp)) →
      Arm64AbiLowerSoundTermTpidrWith onExit entryAddr ctx' envCtx cc entryStack flavor abPred fn)
    (hWp : ∀ (tp sretPtr : BitVec 64) (xs : List (BitVec 64)), xs.length = nArgs →
      (ctx ∗ preFn sretPtr xs) ⊢
        wpProgCall arm64V4Arch .erased
          (Arm64ExtCallee.progOf sym ccId fn abPred)
          (Arm64ExtCallee.envCtxOf sym entryAddr callees)
          { tlsBase := tp } (fun o _ => onExit o) sym ccId
          ((sretPtr :: xs).map (Val.int .w64))
          (fun rets => matchGprList 0 rets fun _ => postFn sretPtr xs))
    (hEntryCc : ccTable.lookup ccId = some cc := by decide)
    (hSig : callConvToCallSig? cc entryStack flavor = some (CallSig.sret nArgs entryStack flavor) := by rfl)
    (hStack : entryStack ≤ abiSpec.stackNeed := by first | exact Nat.le_refl _ | omega)
    (hNodup : (callees.map (·.sym)).Nodup := by
      dsimp only [List.map, Arm64ExtCallee.ofAbiCallOk, Arm64ExtCallee.ofAbiCallOkSret,
        Arm64ExtCallee.ofAbiCallOkSretFirst, Arm64ExtCallee.ofCallSpec, Arm64ExtCallee.ofCallSpecSret]
      decide)
    (hSelfNotIn : sym ∉ callees.map (·.sym) := by
      dsimp only [List.map, Arm64ExtCallee.ofAbiCallOk, Arm64ExtCallee.ofAbiCallOkSret,
        Arm64ExtCallee.ofAbiCallOkSretFirst, Arm64ExtCallee.ofCallSpec, Arm64ExtCallee.ofCallSpecSret]
      decide)
    (hA : nArgs ≤ 8 := by omega) :
    AbiCallOk onExit entryAddr ctx abiSpec flavor := by
  have hLinked := arm64ProgLinkedTpidr_midFn_ext (extraSymAddr := fun _ => 0#64) hEntryCc hNodup hSelfNotIn hLower
  have hStEq := stackOf_entry_of_not_mem (entrySym := sym) (entryStack := entryStack) callees hSelfNotIn
  have hRes := abiCallOk_of_wpProgCall_sret_first_tpidr hLinked
    (by rw [Arm64ExtCallee.envCtxOf_callConvs]; exact hEntryCc)
    (by rw [hStEq]; exact hStack)
    preFn postFn hPre hPost hWp (by rw [hStEq]; exact hSig) hA
  simpa [Arm64ExtCallee.envCtxOf_symAddr, symAddrOf_entry_of_not_mem callees hSelfNotIn] using hRes

/-- **One-shot single-function wrapper linking combinator** (`NoTpidrWith`, arbitrary `CallConv` / `V4CallSpec` + custom `extraSymAddr`). -/
theorem abiCallOk_of_midFn_ext_raw
    (sym : SymId) (ccId : CallConvId) {cc : CallConv Arm64Loc} {sig : CallSig}
    {entryAddr : BitVec 64} {spec : V4CallSpec SepProp} {abPred : (AllocaId → BitVec 64) → Prop}
    (fn : V4Fn) (callees : List (Arm64ExtCallee onExit ctx ccTable flavor))
    (entryStack : Nat)
    (extraSymAddr : SymId → BitVec 64)
    (hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = Arm64ExtCallee.symAddrOf sym entryAddr callees extraSymAddr →
      envCtx.callsInd = (fun _ _ _ => False) →
      envCtx.callConvs = ccTable →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig) (sp : V4CallSpec SepProp),
        ccTable.lookup cId = some c →
        callConvToCallSig? c (Arm64ExtCallee.stackOf sym entryStack callees s) flavor = some sig' →
        envCtx.calls s cId sp →
        ctx ⊢ FnSpecAt onExit
          (Arm64ExtCallee.symAddrOf sym entryAddr callees extraSymAddr s)
          (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermNoTpidrWith onExit entryAddr ctx envCtx cc entryStack flavor abPred fn)
    (hWp : ∀ args, (ctx ∗ spec.pre args) ⊢
      wpProgCall arm64V4Arch .erased
        (Arm64ExtCallee.progOf sym ccId fn abPred)
        (Arm64ExtCallee.envCtxOf sym entryAddr callees extraSymAddr)
        { tlsBase := 0#64 } (fun o _ => onExit o) sym ccId args (spec.post args))
    (hEntryCc : ccTable.lookup ccId = some cc := by decide)
    (hSig : callConvToCallSig? cc entryStack flavor = some sig := by rfl)
    (hNodup : (callees.map (·.sym)).Nodup := by
      dsimp only [List.map, Arm64ExtCallee.ofAbiCallOk, Arm64ExtCallee.ofAbiCallOkSret,
        Arm64ExtCallee.ofAbiCallOkSretFirst, Arm64ExtCallee.ofCallSpec, Arm64ExtCallee.ofCallSpecSret]
      decide)
    (hSelfNotIn : sym ∉ callees.map (·.sym) := by
      dsimp only [List.map, Arm64ExtCallee.ofAbiCallOk, Arm64ExtCallee.ofAbiCallOkSret,
        Arm64ExtCallee.ofAbiCallOkSretFirst, Arm64ExtCallee.ofCallSpec, Arm64ExtCallee.ofCallSpecSret]
      decide) :
    AbiCallOk onExit entryAddr ctx (V4CallSpec.toAbiSpec cc entryStack spec) flavor := by
  have hLinked := arm64ProgLinked_midFn_ext hEntryCc hNodup hSelfNotIn hLower
  have hStEq := stackOf_entry_of_not_mem (entrySym := sym) (entryStack := entryStack) callees hSelfNotIn
  have hRes := abiCallOk_of_wpProgCall_ctx (tp := 0#64) hLinked
    (by rw [Arm64ExtCallee.envCtxOf_callConvs]; exact hEntryCc)
    (by rw [hStEq]; exact hSig) hWp
  simpa [Arm64ExtCallee.envCtxOf_symAddr, symAddrOf_entry_of_not_mem callees hSelfNotIn, hStEq] using hRes

/-- **One-shot single-function `FnSpecAt` export combinator** (`NoTpidrWith`, V2 `CallSpec` C ABI). -/
theorem fnSpecAt_of_midFn_ext
    (sym : SymId) (ccId : CallConvId) (nArgs nRets sn : Nat)
    {entryAddr : BitVec 64} {spec : CallSpec} {abPred : (AllocaId → BitVec 64) → Prop}
    (fn : V4Fn) (callees : List (Arm64ExtCallee onExit ctx ccTable flavor))
    (entryStack : Nat)
    (hSigEq : spec.sig = CallSig.c nArgs nRets sn flavor)
    (hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = Arm64ExtCallee.symAddrOf sym entryAddr callees →
      envCtx.callsInd = (fun _ _ _ => False) →
      envCtx.callConvs = ccTable →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig) (sp : V4CallSpec SepProp),
        ccTable.lookup cId = some c →
        callConvToCallSig? c (Arm64ExtCallee.stackOf sym entryStack callees s) flavor = some sig' →
        envCtx.calls s cId sp →
        ctx ⊢ FnSpecAt onExit
          ((Arm64ExtCallee.symAddrOf sym entryAddr callees) s)
          (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermNoTpidrWith onExit entryAddr ctx envCtx
        (aapcs64CallConv nArgs nRets 0 0 false) entryStack flavor abPred fn)
    (hWp : ∀ args, (ctx ∗ (V4CallSpec.ofCallSpecExact ccId nArgs nRets spec).pre args) ⊢
      wpProgCall arm64V4Arch .erased
        (Arm64ExtCallee.progOf sym ccId fn abPred)
        (Arm64ExtCallee.envCtxOf sym entryAddr callees)
        { tlsBase := 0#64 } (fun o _ => onExit o) sym ccId args
        ((V4CallSpec.ofCallSpecExact ccId nArgs nRets spec).post args))
    (hEntryCc : ccTable.lookup ccId = some (aapcs64CallConv nArgs nRets 0 0 false) := by decide)
    (hStack : entryStack ≤ sn := by omega)
    (hNodup : (callees.map (·.sym)).Nodup := by
      dsimp only [List.map, Arm64ExtCallee.ofAbiCallOk, Arm64ExtCallee.ofAbiCallOkSret,
        Arm64ExtCallee.ofAbiCallOkSretFirst, Arm64ExtCallee.ofCallSpec, Arm64ExtCallee.ofCallSpecSret]
      decide)
    (hSelfNotIn : sym ∉ callees.map (·.sym) := by
      dsimp only [List.map, Arm64ExtCallee.ofAbiCallOk, Arm64ExtCallee.ofAbiCallOkSret,
        Arm64ExtCallee.ofAbiCallOkSretFirst, Arm64ExtCallee.ofCallSpec, Arm64ExtCallee.ofCallSpecSret]
      decide)
    (hA : nArgs ≤ 8 := by omega) (hR : nRets ≤ 8 := by omega) :
    ctx ⊢ FnSpecAt onExit entryAddr spec :=
  fnSpecAt_of_abiCallOk_ofCallSpecExact hSigEq hStack
    (abiCallOk_of_midFn_ext_raw sym ccId fn callees entryStack (fun _ => 0#64)
      hLower hWp hEntryCc
      (callConvToCallSig?_aapcs64C nArgs nRets entryStack flavor hA hR) hNodup hSelfNotIn) hA hR

end MidFnExtCombinator

/-- Concrete `SepProp` `ElimBupd` instance for `wpOps` `.callInd` under `arm64V4Arch`. -/
instance instElimBupdArm64WpOpsCallInd (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (target : VarId) (cc : CallConvId) (argVars : List VarId) (rest : List Op)
    (env : List Val) (k : List Val → SepProp) :
    AtomSep.IPM.ElimBupd
      (wpOps arm64V4Arch .erased ext cfg ab onExit
        (.callInd target cc argVars :: rest) env k) :=
  instElimBupdWpOpsCallInd arm64V4Arch ext cfg ab onExit target cc argVars rest env k

/-- Concrete `SepProp` `ElimBupd` instance for `wpOps` `.callInd` under `progArch arm64V4Arch`. -/
instance instElimBupdArm64WpOpsProgCallInd (P : MidProg) (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (target : VarId) (cc : CallConvId) (argVars : List VarId) (rest : List Op)
    (env : List Val) (k : List Val → SepProp) :
    AtomSep.IPM.ElimBupd
      (wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
        (.callInd target cc argVars :: rest) env k) :=
  instElimBupdWpOpsCallInd (progArch arm64V4Arch .erased P ext cfg onExit) ext cfg ab onExit
    target cc argVars rest env k

/-- Concrete `SepProp` `ElimBupd` instance for `wpOps` `.callInd` under `progArchN arm64V4Arch`. -/
instance instElimBupdArm64WpOpsProgNCallInd (P : MidProg) (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (d : Nat) (target : VarId) (cc : CallConvId) (argVars : List VarId) (rest : List Op)
    (env : List Val) (k : List Val → SepProp) :
    AtomSep.IPM.ElimBupd
      (wpOps (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg ab onExit
        (.callInd target cc argVars :: rest) env k) :=
  instElimBupdWpOpsCallInd (progArchN arm64V4Arch .erased P ext cfg onExit d) ext cfg ab onExit
    target cc argVars rest env k

/-- Concrete `SepProp` `ElimBupd` instance for `wpTerm` `.tailCallInd` under `arm64V4Arch`. -/
instance instElimBupdArm64WpTermTailCallInd (ext : Arm64EnvCtx) (blkId : BlockId)
    (jump : BlockId → List Val → SepProp) (post tailPost : List Val → SepProp)
    (target : VarId) (cc : CallConvId) (argVars : List VarId) (env : List Val) :
    AtomSep.IPM.ElimBupd
      (wpTerm arm64V4Arch .erased ext blkId jump post tailPost
        (.tailCallInd target cc argVars) env) :=
  instElimBupdWpTermTailCallInd arm64V4Arch ext blkId jump post tailPost target cc argVars env

/-- Concrete `SepProp` `ElimBupd` instance for `wpTerm` `.tailCallInd` under `progArch arm64V4Arch`. -/
instance instElimBupdArm64WpTermProgTailCallInd (P : MidProg) (ext : Arm64EnvCtx)
    (cfg : Arm64CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (blkId : BlockId) (jump : BlockId → List Val → SepProp) (post tailPost : List Val → SepProp)
    (target : VarId) (cc : CallConvId) (argVars : List VarId) (env : List Val) :
    AtomSep.IPM.ElimBupd
      (wpTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext blkId jump post tailPost
        (.tailCallInd target cc argVars) env) :=
  instElimBupdWpTermTailCallInd (progArch arm64V4Arch .erased P ext cfg onExit) ext blkId jump
    post tailPost target cc argVars env

/-- Concrete `SepProp` `ElimBupd` instance for `wpTerm` `.tailCallInd` under `progArchN arm64V4Arch`. -/
instance instElimBupdArm64WpTermProgNTailCallInd (P : MidProg) (ext : Arm64EnvCtx)
    (cfg : Arm64CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (d : Nat) (blkId : BlockId) (jump : BlockId → List Val → SepProp)
    (post tailPost : List Val → SepProp)
    (target : VarId) (cc : CallConvId) (argVars : List VarId) (env : List Val) :
    AtomSep.IPM.ElimBupd
      (wpTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext blkId jump post tailPost
        (.tailCallInd target cc argVars) env) :=
  instElimBupdWpTermTailCallInd (progArchN arm64V4Arch .erased P ext cfg onExit d) ext blkId jump
    post tailPost target cc argVars env

/-! ## 10. Outgoing Stack Arguments at `[callerSp .. callerSp + K)` (`WithSp` Bridges) -/

/-- Exact-GPR V2 `CallSpec` adapter for a callee with signature `(CallSig.c nArgs nRets sn flavor).withSp`
    reading outgoing stack arguments at `[callerSp .. callerSp + K)`. -/
@[expose] def V4CallSpec.ofCallSpecExactWithSp (ccId : CallConvId) (nArgs nRets : Nat)
    (callerSp : BitVec 64) (spec : CallSpec) : V4CallSpec SepProp :=
  mkV4GprSpec ccId nArgs nRets
    (fun xs => spec.pre (xs.map AbiVal.gpr ++ [.gpr callerSp]))
    (fun xs rs => spec.post (xs.map AbiVal.gpr ++ [.gpr callerSp]) (rs.map AbiVal.gpr))

/-- Exact `sret` (`aapcs64Sret`, `x8`-last) adapter for a callee with signature
    `(CallSig.sret nArgs sn flavor).withSp` (`x8`-first, `sp`-last) reading outgoing stack
    arguments at `[callerSp .. callerSp + K)`. -/
@[expose] def V4CallSpec.ofCallSpecSretWithSp (ccId : CallConvId) (nArgs : Nat)
    (callerSp : BitVec 64) (spec : CallSpec) : V4CallSpec SepProp :=
  mkV4SretSpec ccId nArgs
    (fun sretPtr xs => spec.pre (AbiVal.gpr sretPtr :: xs.map AbiVal.gpr ++ [.gpr callerSp]))
    (fun sretPtr xs => spec.post (AbiVal.gpr sretPtr :: xs.map AbiVal.gpr ++ [.gpr callerSp]) [])

/-- Exact `sret` (`x8`-first `[x8, x0, ..., x(nArgs-1)]`) adapter for a callee with signature
    `(CallSig.sret nArgs sn flavor).withSp` reading outgoing stack arguments at
    `[callerSp .. callerSp + K)`. -/
@[expose] def V4CallSpec.ofCallSpecSretFirstWithSp (ccId : CallConvId) (nArgs : Nat)
    (callerSp : BitVec 64) (spec : CallSpec) : V4CallSpec SepProp :=
  mkV4SretFirstSpec ccId nArgs
    (fun sretPtr xs => spec.pre (AbiVal.gpr sretPtr :: xs.map AbiVal.gpr ++ [.gpr callerSp]))
    (fun sretPtr xs => spec.post (AbiVal.gpr sretPtr :: xs.map AbiVal.gpr ++ [.gpr callerSp]) [])

section OutgoingStackArgsBridges
variable {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
  {flavor : AbiFlavor}

/-- Lift a V1 `AbiCallOk` (whose `abiSpec.pre rb` / `abiSpec.post rb rb'` read outgoing stack
    arguments at `[rb.sp .. rb.sp + K)`) into a persistent `FnSpecAt` with signature
    `(CallSig.c nArgs nRets stackNeed flavor).withSp`. -/
theorem FnSpecAt.ofAbiCallOk_withSp {nArgs nRets stackNeed : Nat} {abiSpec : AbiSpec}
    (hStack : abiSpec.stackNeed ≤ stackNeed)
    (preFn : List (BitVec 64) → BitVec 64 → SepProp)
    (postFn : List (BitVec 64) → BitVec 64 → List (BitVec 64) → SepProp)
    (hPre : ∀ rb : MachineRegs, preFn (aapcs64GprVals nArgs rb) rb.sp ⊢ abiSpec.pre rb)
    (hPost : ∀ rb rb' : MachineRegs,
      abiSpec.post rb rb' ⊢ postFn (aapcs64GprVals nArgs rb) rb.sp (aapcs64GprVals nRets rb'))
    (hOk : AbiCallOk onExit entry ctx abiSpec flavor)
    (hA : nArgs ≤ 8 := by omega) (hR : nRets ≤ 8 := by omega) :
    ctx ⊢ FnSpecAt onExit entry
      { sig := (CallSig.c nArgs nRets stackNeed flavor).withSp
        pre := fun args =>
          preFn ((args.take nArgs).map AbiVal.as64) (CallSpec.a64 args nArgs)
        post := fun args rets =>
          postFn ((args.take nArgs).map AbiVal.as64) (CallSpec.a64 args nArgs)
            (rets.map AbiVal.as64) } := by
  have hLenA : (RegLoc.gprs nArgs).length = nArgs := by simp [RegLoc.gprs, Nat.min_eq_left hA]
  apply fnSpecAt_of_abiCallOk
  rw [AbiCallOk.def_iff] at hOk ⊢
  intro rb cap hsp hcap
  dsimp only [CallSpec.toAbiSpec, CallSig.withSp_stackNeed, CallSig.withSp_flavor,
    CallSig.withSp_readRets] at hcap ⊢
  have hTake : ((CallSig.c nArgs nRets stackNeed flavor).withSp.readArgs rb).take nArgs =
      (aapcs64GprVals nArgs rb).map AbiVal.gpr := by
    rw [CallSig.withSp_readArgs, CallSig.readArgs, CallSig.c, readRegLoc_gprs_eq nArgs hA rb]
    have hL : ((aapcs64GprVals nArgs rb).map AbiVal.gpr).length = nArgs := by
      rw [← readRegLoc_gprs_eq nArgs hA rb, List.length_map, hLenA]
    simp [hL]
  have hSpVal : CallSpec.a64 ((CallSig.c nArgs nRets stackNeed flavor).withSp.readArgs rb) nArgs = rb.sp := by
    rw [CallSig.withSp_readArgs, CallSig.readArgs, CallSig.c, readRegLoc_gprs_eq nArgs hA rb]
    have hL : ((aapcs64GprVals nArgs rb).map AbiVal.gpr).length = nArgs := by
      rw [← readRegLoc_gprs_eq nArgs hA rb, List.length_map, hLenA]
    simpa [hL] using CallSpec.a64_append_gpr ((aapcs64GprVals nArgs rb).map AbiVal.gpr) rb.sp
  have hRetsEq : ∀ rb', (CallSig.c nArgs nRets stackNeed flavor).readRets rb' =
      (aapcs64GprVals nRets rb').map AbiVal.gpr := fun rb' => readRegLoc_gprs_eq nRets hR rb'
  rw [hTake, hSpVal, List.map_map]
  simp only [Function.comp_def, AbiVal.as64, List.map_id']
  refine Reaches.conseq
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hPre rb))))
    (fun pc' => sepConj_mono_right _ (sepExists_mono fun rb' =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (by
        rw [hRetsEq rb', List.map_map]
        simp only [Function.comp_def, AbiVal.as64, List.map_id']
        exact hPost rb rb')))))
    (hOk rb cap hsp (Nat.le_trans hStack hcap))

/-- Lift a V1 `AbiCallOk` (whose `abiSpec.pre rb` / `abiSpec.post rb rb'` read `rb.x8`,
    `rb.x0..rb.x(nArgs-1)`, and outgoing stack arguments at `[rb.sp .. rb.sp + K)`) into a
    persistent `FnSpecAt` with signature `(CallSig.sret nArgs stackNeed flavor).withSp`. -/
theorem FnSpecAt.ofAbiCallOk_sret_withSp {nArgs stackNeed : Nat} {abiSpec : AbiSpec}
    (hStack : abiSpec.stackNeed ≤ stackNeed)
    (preFn postFn : BitVec 64 → List (BitVec 64) → BitVec 64 → SepProp)
    (hPre : ∀ rb : MachineRegs, preFn rb.x8 (aapcs64GprVals nArgs rb) rb.sp ⊢ abiSpec.pre rb)
    (hPost : ∀ rb rb' : MachineRegs,
      abiSpec.post rb rb' ⊢ postFn rb.x8 (aapcs64GprVals nArgs rb) rb.sp)
    (hOk : AbiCallOk onExit entry ctx abiSpec flavor)
    (hA : nArgs ≤ 8 := by omega) :
    ctx ⊢ FnSpecAt onExit entry
      { sig := (CallSig.sret nArgs stackNeed flavor).withSp
        pre := fun args =>
          preFn (CallSpec.a64 args 0) ((args.drop 1 |>.take nArgs).map AbiVal.as64)
            (CallSpec.a64 args (nArgs + 1))
        post := fun args _ =>
          postFn (CallSpec.a64 args 0) ((args.drop 1 |>.take nArgs).map AbiVal.as64)
            (CallSpec.a64 args (nArgs + 1)) } := by
  have hLenA : (RegLoc.gprs nArgs).length = nArgs := by simp [RegLoc.gprs, Nat.min_eq_left hA]
  have hLenSret : (CallSig.sret nArgs stackNeed flavor).argLocs.length = nArgs + 1 := by
    simp [CallSig.sret, hLenA]
  apply fnSpecAt_of_abiCallOk
  rw [AbiCallOk.def_iff] at hOk ⊢
  intro rb cap hsp hcap
  dsimp only [CallSpec.toAbiSpec, CallSig.withSp_stackNeed, CallSig.withSp_flavor,
    CallSig.withSp_readRets] at hcap ⊢
  have hArgs : (CallSig.sret nArgs stackNeed flavor).withSp.readArgs rb =
      AbiVal.gpr rb.x8 :: (aapcs64GprVals nArgs rb).map AbiVal.gpr ++ [AbiVal.gpr rb.sp] := by
    rw [CallSig.withSp_readArgs]
    simp only [CallSig.readArgs, CallSig.sret, List.map_cons, RegLoc.read]
    rw [readRegLoc_gprs_eq nArgs hA rb, List.cons_append]
  have hA0 : CallSpec.a64 ((CallSig.sret nArgs stackNeed flavor).withSp.readArgs rb) 0 = rb.x8 := by
    rw [hArgs]; rfl
  have hGprs : (((CallSig.sret nArgs stackNeed flavor).withSp.readArgs rb).drop 1 |>.take nArgs).map AbiVal.as64 =
      aapcs64GprVals nArgs rb := by
    rw [hArgs]
    have hL : ((aapcs64GprVals nArgs rb).map AbiVal.gpr).length = nArgs := by
      rw [← readRegLoc_gprs_eq nArgs hA rb, List.length_map, hLenA]
    change (((aapcs64GprVals nArgs rb).map AbiVal.gpr ++ [AbiVal.gpr rb.sp]).take nArgs).map AbiVal.as64 = _
    have hTk : ((aapcs64GprVals nArgs rb).map AbiVal.gpr ++ [AbiVal.gpr rb.sp]).take nArgs =
        (aapcs64GprVals nArgs rb).map AbiVal.gpr := by
      simp [hL]
    rw [hTk, List.map_map]
    simp only [Function.comp_def, AbiVal.as64, List.map_id']
  have hSpVal : CallSpec.a64 ((CallSig.sret nArgs stackNeed flavor).withSp.readArgs rb) (nArgs + 1) = rb.sp := by
    rw [← hLenSret]
    exact CallSig.withSp_readArgs_a64_sp (CallSig.sret nArgs stackNeed flavor) rb
  rw [hA0, hGprs, hSpVal]
  refine Reaches.conseq
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hPre rb))))
    (fun pc' => sepConj_mono_right _ (sepExists_mono fun rb' =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hPost rb rb')))))
    (hOk rb cap hsp (Nat.le_trans hStack hcap))

/-- Adapt any `ctx ⊢ FnSpecAt onExit entry spec` with `(CallSig.c nArgs nRets sn flavor).withSp`
    to `V4CallSpec.toCallSpecAtSp (CallSig.c nArgs nRets stackNeed flavor) callerSp
      (V4CallSpec.ofCallSpecExactWithSp ccId nArgs nRets callerSp spec)`. -/
theorem fnSpecAt_toCallSpecAtSp_ofCallSpecExactWithSp
    {ccId : CallConvId} {nArgs nRets sn stackNeed : Nat} {callerSp : BitVec 64} {spec : CallSpec}
    (hSigEq : spec.sig = (CallSig.c nArgs nRets sn flavor).withSp) (hStack : sn ≤ stackNeed)
    (hFn : ctx ⊢ FnSpecAt onExit entry spec)
    (hA : nArgs ≤ 8 := by omega) (hR : nRets ≤ 8 := by omega) :
    ctx ⊢ FnSpecAt onExit entry
      (V4CallSpec.toCallSpecAtSp (CallSig.c nArgs nRets stackNeed flavor) callerSp
        (V4CallSpec.ofCallSpecExactWithSp ccId nArgs nRets callerSp spec)) := by
  have hAbi := abiCallOk_of_fnSpecAt hFn; rw [hSigEq] at hAbi
  refine fnSpecAt_toCallSpecAtSp_of_abiCallOk
    (callConvToCallSig?_aapcs64C nArgs nRets stackNeed flavor hA hR)
    (by dsimp only [CallSpec.toAbiSpec]; rw [hSigEq]; exact hStack) hAbi
    (fun rb hSp => by
      dsimp only [V4CallSpec.ofCallSpecExactWithSp, mkV4GprSpec, CallSpec.toAbiSpec]
      rw [hSigEq, CallSig.withSp_readArgs, hSp, aapcs64_match_args nArgs nRets hA rb]
      simp only [CallSig.readArgs, CallSig.c, readRegLoc_gprs_eq nArgs hA rb]
      exact Entails.rfl)
    (fun rb rb' hSp _ => by
      dsimp only [V4CallSpec.ofCallSpecExactWithSp, mkV4GprSpec, CallSpec.toAbiSpec]
      rw [hSigEq, CallSig.withSp_readArgs, CallSig.withSp_readRets, hSp,
        aapcs64_match_args nArgs nRets hA rb, aapcs64_match_rets nArgs nRets hR rb']
      simp only [CallSig.readArgs, CallSig.readRets, CallSig.c,
        readRegLoc_gprs_eq nArgs hA rb, readRegLoc_gprs_eq nRets hR rb']
      exact Entails.rfl)

/-- Adapt any `ctx ⊢ FnSpecAt onExit entry spec` with `(CallSig.sret nArgs sn flavor).withSp`
    (`x8`-first, `sp`-last) to `aapcs64Sret nArgs` (`x8`-last) at `callerSp`. -/
theorem fnSpecAt_toCallSpecAtSp_ofCallSpecSretWithSp
    {ccId : CallConvId} {nArgs sn stackNeed : Nat} {callerSp : BitVec 64} {spec : CallSpec}
    (hSigEq : spec.sig = (CallSig.sret nArgs sn flavor).withSp) (hStack : sn ≤ stackNeed)
    (hFn : ctx ⊢ FnSpecAt onExit entry spec) (hA : nArgs ≤ 8 := by omega) :
    ctx ⊢ FnSpecAt onExit entry
      (V4CallSpec.toCallSpecAtSp (aapcs64SretCallSig nArgs stackNeed flavor) callerSp
        (V4CallSpec.ofCallSpecSretWithSp ccId nArgs callerSp spec)) := by
  have hAbi := abiCallOk_of_fnSpecAt hFn; rw [hSigEq] at hAbi
  refine fnSpecAt_toCallSpecAtSp_of_abiCallOk
    (callConvToCallSig?_aapcs64Sret nArgs stackNeed flavor hA)
    (by dsimp only [CallSpec.toAbiSpec]; rw [hSigEq]; exact hStack) hAbi
    (fun rb hSp => by
      dsimp only [V4CallSpec.ofCallSpecSretWithSp, mkV4SretSpec, mkV4GprSpec, CallSpec.toAbiSpec]
      rw [hSigEq, CallSig.withSp_readArgs, hSp, aapcs64Sret_match_args nArgs hA rb]
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, List.reverse_reverse, CallSig.readArgs, CallSig.sret,
        List.map_cons, RegLoc.read, readRegLoc_gprs_eq nArgs hA rb]
      exact Entails.rfl)
    (fun rb rb' hSp _ => by
      dsimp only [V4CallSpec.ofCallSpecSretWithSp, mkV4SretSpec, mkV4GprSpec, CallSpec.toAbiSpec]
      rw [hSigEq, CallSig.withSp_readArgs, CallSig.withSp_readRets, hSp,
        aapcs64Sret_match_args nArgs hA rb, aapcs64Sret_match_rets nArgs rb']
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, List.reverse_reverse, CallSig.readArgs, CallSig.readRets, CallSig.sret,
        List.map_cons, List.map_nil, RegLoc.read, readRegLoc_gprs_eq nArgs hA rb]
      exact Entails.rfl)

/-- Adapt any `ctx ⊢ FnSpecAt onExit entry spec` with `(CallSig.sret nArgs sn flavor).withSp`
    to an `x8`-first `CallConv` at `callerSp`. -/
theorem fnSpecAt_toCallSpecAtSp_ofCallSpecSretFirstWithSp
    {ccId : CallConvId} {cc : CallConv Arm64Loc} {nArgs sn stackNeed : Nat}
    {callerSp : BitVec 64} {spec : CallSpec}
    (hSigEq : spec.sig = (CallSig.sret nArgs sn flavor).withSp) (hStack : sn ≤ stackNeed)
    (hFn : ctx ⊢ FnSpecAt onExit entry spec)
    (hSig : callConvToCallSig? cc stackNeed flavor = some (CallSig.sret nArgs stackNeed flavor) := by rfl)
    (hA : nArgs ≤ 8 := by omega) :
    ctx ⊢ FnSpecAt onExit entry
      (V4CallSpec.toCallSpecAtSp (CallSig.sret nArgs stackNeed flavor) callerSp
        (V4CallSpec.ofCallSpecSretFirstWithSp ccId nArgs callerSp spec)) := by
  have hAbi := abiCallOk_of_fnSpecAt hFn; rw [hSigEq] at hAbi
  refine fnSpecAt_toCallSpecAtSp_of_abiCallOk hSig
    (by dsimp only [CallSpec.toAbiSpec]; rw [hSigEq]; exact hStack) hAbi
    (fun rb hSp => by
      dsimp only [V4CallSpec.ofCallSpecSretFirstWithSp, mkV4SretFirstSpec, mkV4GprSpec, CallSpec.toAbiSpec]
      rw [hSigEq, CallSig.withSp_readArgs, hSp, sretFirst_match_args hSig hA rb]
      simp only [CallSig.readArgs, CallSig.sret, List.map_cons, RegLoc.read,
        readRegLoc_gprs_eq nArgs hA rb, List.cons_append]
      exact Entails.rfl)
    (fun rb rb' hSp _ => by
      dsimp only [V4CallSpec.ofCallSpecSretFirstWithSp, mkV4SretFirstSpec, mkV4GprSpec, CallSpec.toAbiSpec]
      rw [hSigEq, CallSig.withSp_readArgs, CallSig.withSp_readRets, hSp,
        sretFirst_match_args hSig hA rb, sretFirst_match_rets hSig hA rb']
      simp only [CallSig.readArgs, CallSig.readRets, CallSig.sret, List.map_cons, List.map_nil,
        RegLoc.read, readRegLoc_gprs_eq nArgs hA rb, List.cons_append]
      exact Entails.rfl)

/-- External-call soundness obligation at call-site stack pointer `callerSp`, generalizing
    `Arm64ExtSound` so callees may read outgoing stack arguments at `[callerSp .. callerSp + K)`. -/
@[expose] def Arm64ExtSoundAtSp (onExit : ProcessOutcome → Prop) (ctx : SepProp)
    (ext : Arm64EnvCtx) (stackOf : SymId → Nat) (callerSp : BitVec 64)
    (flavor : AbiFlavor := .sysv) : Prop :=
  ∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : CallSig) (sp : V4CallSpec SepProp),
    ext.calls s cId sp → ext.callConvs.lookup cId = some c →
    callConvToCallSig? c (stackOf s) flavor = some sig →
    ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpecAtSp sig callerSp sp)

omit [SepPersistent ctx] in
theorem arm64ExtSoundAtSp_empty (symAddr : SymId → BitVec 64)
    (callConvs : CallConvTable Arm64Loc) (stackOf : SymId → Nat) (callerSp : BitVec 64) :
    Arm64ExtSoundAtSp onExit ctx (Arm64EnvCtx.empty symAddr callConvs) stackOf callerSp flavor :=
  fun _ _ _ _ _ h => False.elim h

omit [SepPersistent ctx] in
theorem arm64ExtSoundAtSp_of_extSound {ext : Arm64EnvCtx} {stackOf : SymId → Nat}
    {callerSp : BitVec 64} (h : Arm64ExtSound onExit ctx ext stackOf flavor) :
    Arm64ExtSoundAtSp onExit ctx ext stackOf callerSp flavor :=
  fun s cId c sig sp hCall hLk hSig =>
    Entails.trans (h s cId c sig sp hCall hLk hSig) FnSpecAt.toCallSpecAtSp_of_toCallSpec

omit [SepPersistent ctx] in
theorem arm64ExtSoundAtSp_withCall {ext : Arm64EnvCtx} {stackOf : SymId → Nat}
    {callerSp : BitVec 64} {sym : SymId} {ccId : CallConvId}
    {cc : CallConv Arm64Loc} {sig : CallSig} {spec : V4CallSpec SepProp}
    (hPrev : Arm64ExtSoundAtSp onExit ctx ext stackOf callerSp flavor)
    (hCc : ext.callConvs.lookup ccId = some cc)
    (hSig : callConvToCallSig? cc (stackOf sym) flavor = some sig)
    (hFn : ctx ⊢ FnSpecAt onExit (ext.symAddr sym) (V4CallSpec.toCallSpecAtSp sig callerSp spec)) :
    Arm64ExtSoundAtSp onExit ctx (ext.withCall sym ccId spec) stackOf callerSp flavor := by
  intro s cId c sig' sp hCall hLk hSig'
  rcases hCall with ⟨rfl, rfl, rfl⟩ | hOld
  · change ext.callConvs.lookup cId = some c at hLk
    rw [hCc] at hLk; cases hLk
    rw [hSig] at hSig'; cases hSig'
    exact hFn
  · exact hPrev s cId c sig' sp hOld hLk hSig'

omit [SepPersistent ctx] in
theorem arm64ExtSoundAtSp_withCall_regular {ext : Arm64EnvCtx} {stackOf : SymId → Nat}
    {callerSp : BitVec 64} {sym : SymId} {ccId : CallConvId}
    {cc : CallConv Arm64Loc} {sig : CallSig} {spec : V4CallSpec SepProp}
    (hPrev : Arm64ExtSoundAtSp onExit ctx ext stackOf callerSp flavor)
    (hCc : ext.callConvs.lookup ccId = some cc)
    (hSig : callConvToCallSig? cc (stackOf sym) flavor = some sig)
    (hFn : ctx ⊢ FnSpecAt onExit (ext.symAddr sym) (V4CallSpec.toCallSpec sig spec)) :
    Arm64ExtSoundAtSp onExit ctx (ext.withCall sym ccId spec) stackOf callerSp flavor :=
  arm64ExtSoundAtSp_withCall hPrev hCc hSig
    (Entails.trans hFn FnSpecAt.toCallSpecAtSp_of_toCallSpec)

omit [SepPersistent ctx] in
theorem arm64ExtSoundAtSp_withCall_withSp {ext : Arm64EnvCtx} {stackOf : SymId → Nat}
    {callerSp : BitVec 64} {sym : SymId} {ccId : CallConvId}
    {cc : CallConv Arm64Loc} {sig : CallSig} {callSpec : CallSpec}
    (hPrev : Arm64ExtSoundAtSp onExit ctx ext stackOf callerSp flavor)
    (hCc : ext.callConvs.lookup ccId = some cc)
    (hSig : callConvToCallSig? cc (stackOf sym) flavor = some sig)
    (hCallSig : callSpec.sig = sig.withSp)
    (hFn : ctx ⊢ FnSpecAt onExit (ext.symAddr sym) callSpec) :
    Arm64ExtSoundAtSp onExit ctx
      (ext.withCall sym ccId (V4CallSpec.ofCallSpecWithSp ccId callerSp callSpec))
      stackOf callerSp flavor :=
  arm64ExtSoundAtSp_withCall hPrev hCc hSig
    (Entails.trans hFn (FnSpecAt.toCallSpecAtSp_of_withSp hCallSig))

theorem arm64ExtSoundAtSp_withCall_exactWithSp {ext : Arm64EnvCtx} {stackOf : SymId → Nat}
    {callerSp : BitVec 64} {sym : SymId} {ccId : CallConvId}
    {nArgs nRets sn : Nat} {spec : CallSpec}
    (hPrev : Arm64ExtSoundAtSp onExit ctx ext stackOf callerSp flavor)
    (hCc : ext.callConvs.lookup ccId = some (aapcs64CallConv nArgs nRets 0 0 false))
    (hSigEq : spec.sig = (CallSig.c nArgs nRets sn flavor).withSp)
    (hStack : sn ≤ stackOf sym)
    (hFn : ctx ⊢ FnSpecAt onExit (ext.symAddr sym) spec)
    (hA : nArgs ≤ 8 := by omega) (hR : nRets ≤ 8 := by omega) :
    Arm64ExtSoundAtSp onExit ctx
      (ext.withCall sym ccId (V4CallSpec.ofCallSpecExactWithSp ccId nArgs nRets callerSp spec))
      stackOf callerSp flavor :=
  arm64ExtSoundAtSp_withCall hPrev hCc
    (callConvToCallSig?_aapcs64C nArgs nRets (stackOf sym) flavor hA hR)
    (fnSpecAt_toCallSpecAtSp_ofCallSpecExactWithSp hSigEq hStack hFn hA hR)

theorem arm64ExtSoundAtSp_withCall_sretWithSp {ext : Arm64EnvCtx} {stackOf : SymId → Nat}
    {callerSp : BitVec 64} {sym : SymId} {ccId : CallConvId}
    {nArgs sn : Nat} {spec : CallSpec}
    (hPrev : Arm64ExtSoundAtSp onExit ctx ext stackOf callerSp flavor)
    (hCc : ext.callConvs.lookup ccId = some (aapcs64Sret nArgs))
    (hSigEq : spec.sig = (CallSig.sret nArgs sn flavor).withSp)
    (hStack : sn ≤ stackOf sym)
    (hFn : ctx ⊢ FnSpecAt onExit (ext.symAddr sym) spec)
    (hA : nArgs ≤ 8 := by omega) :
    Arm64ExtSoundAtSp onExit ctx
      (ext.withCall sym ccId (V4CallSpec.ofCallSpecSretWithSp ccId nArgs callerSp spec))
      stackOf callerSp flavor :=
  arm64ExtSoundAtSp_withCall hPrev hCc
    (callConvToCallSig?_aapcs64Sret nArgs (stackOf sym) flavor hA)
    (fnSpecAt_toCallSpecAtSp_ofCallSpecSretWithSp hSigEq hStack hFn hA)

theorem arm64ExtSoundAtSp_withCall_sretFirstWithSp {ext : Arm64EnvCtx} {stackOf : SymId → Nat}
    {callerSp : BitVec 64} {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc}
    {nArgs sn : Nat} {spec : CallSpec}
    (hPrev : Arm64ExtSoundAtSp onExit ctx ext stackOf callerSp flavor)
    (hCc : ext.callConvs.lookup ccId = some cc)
    (hSigEq : spec.sig = (CallSig.sret nArgs sn flavor).withSp)
    (hStack : sn ≤ stackOf sym)
    (hFn : ctx ⊢ FnSpecAt onExit (ext.symAddr sym) spec)
    (hSig : callConvToCallSig? cc (stackOf sym) flavor = some (CallSig.sret nArgs (stackOf sym) flavor) := by rfl)
    (hA : nArgs ≤ 8 := by omega) :
    Arm64ExtSoundAtSp onExit ctx
      (ext.withCall sym ccId (V4CallSpec.ofCallSpecSretFirstWithSp ccId nArgs callerSp spec))
      stackOf callerSp flavor :=
  arm64ExtSoundAtSp_withCall hPrev hCc hSig
    (fnSpecAt_toCallSpecAtSp_ofCallSpecSretFirstWithSp hSigEq hStack hFn hSig hA)

/-- Machine call WP fixed at call-site stack pointer `callerSp`, absorbing `|==>` and
    `ptsToUninit` materialization so V5 `progArch` (`prog_steps` / `prog_ext_call!` / `v5_vcgen`)
    links cleanly against `Arm64ExtSoundAtSp`. -/
@[expose] def machCallWpAtSp (onExit : ProcessOutcome → Prop) (ctx : SepProp) (ext : Arm64EnvCtx)
    (stackOf : SymId → Nat) (callerSp : BitVec 64) (flavor : AbiFlavor) : CallHandler SepProp :=
  fun sym ccId args k =>
    ∃ₛ P_pre : SepProp,
      ⌜∀ (cc : CallConv Arm64Loc) (sig : CallSig),
        ext.callConvs.lookup ccId = some cc → callConvToCallSig? cc (stackOf sym) flavor = some sig →
        ∀ (rb : MachineRegs) (cap : Nat),
          rb.sp = callerSp → rb.sp.toNat % 16 = 0 → stackOf sym ≤ cap →
          readCallConvArgs cc rb = args →
          Reaches onExit (ext.symAddr sym) (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ P_pre)
            (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗
              regsOwn rb' ∗ StackBelow rb.sp cap ∗ k (readCallConvRets cc rb'))⌝ ∗
      P_pre

@[expose] def machEnvCtxAtSp (onExit : ProcessOutcome → Prop) (ctx : SepProp) (ext : Arm64EnvCtx)
    (stackOf : SymId → Nat) (callerSp : BitVec 64) (flavor : AbiFlavor) : Arm64EnvCtx where
  symAddr := ext.symAddr
  calls sym ccId spec :=
    ∀ args, spec.pre args ⊢ machCallWpAtSp onExit ctx ext stackOf callerSp flavor sym ccId args (spec.post args)
  callsInd := ext.callsInd
  callConvs := ext.callConvs

omit [SepPersistent ctx] in
private theorem machCallWpAtSp_intro {ext : Arm64EnvCtx} {stackOf : SymId → Nat}
    {callerSp : BitVec 64} {sym : SymId} {ccId : CallConvId} {args : List Val}
    {k : List Val → SepProp} (P_pre : SepProp)
    (h : ∀ (cc : CallConv Arm64Loc) (sig : CallSig), ext.callConvs.lookup ccId = some cc →
      callConvToCallSig? cc (stackOf sym) flavor = some sig → ∀ (rb : MachineRegs) (cap : Nat),
      rb.sp = callerSp → rb.sp.toNat % 16 = 0 → stackOf sym ≤ cap → readCallConvArgs cc rb = args →
      Reaches onExit (ext.symAddr sym) (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ P_pre)
        (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp cap ∗ k (readCallConvRets cc rb'))) :
    P_pre ⊢ machCallWpAtSp onExit ctx ext stackOf callerSp flavor sym ccId args k := by
  unfold machCallWpAtSp
  refine Entails.trans ?_ (sepExists_intro _ P_pre)
  exact pure_sepConj_intro_left h (Entails.refl P_pre)

omit [SepPersistent ctx] in
private theorem reaches_of_machCallWpAtSp {ext : Arm64EnvCtx} {stackOf : SymId → Nat}
    {callerSp : BitVec 64} {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc}
    {sig : CallSig} {k : List Val → SepProp} {rb : MachineRegs} {cap : Nat}
    (hLookup : ext.callConvs.lookup ccId = some cc)
    (hSig : callConvToCallSig? cc (stackOf sym) flavor = some sig)
    (hSpEq : rb.sp = callerSp) (hsp : rb.sp.toNat % 16 = 0) (hcap : stackOf sym ≤ cap) :
    Reaches onExit (ext.symAddr sym)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        machCallWpAtSp onExit ctx ext stackOf callerSp flavor sym ccId (readCallConvArgs cc rb) k)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp cap ∗ k (readCallConvRets cc rb')) := by
  unfold machCallWpAtSp
  have hPull : ∀ (Φ : SepProp → Prop),
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ∃ₛ P_pre : SepProp, ⌜Φ P_pre⌝ ∗ P_pre) ⊢
      (∃ₛ P_pre : SepProp, ⌜Φ P_pre⌝ ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ P_pre)) := fun Φ => by
    rw [← sepConj_assoc, ← sepConj_assoc, sepConj_comm _ (sepExists _), sepExists_sepConj_left]
    refine sepExists_elim fun P_pre => Entails.trans ?_ (sepExists_intro _ P_pre); sep_perm
  exact Reaches.mono_pre (hPull _) (Reaches.exists_left fun _ =>
    Reaches.pure_left fun hR => hR cc sig hLookup hSig rb cap hSpEq hsp hcap rfl)

omit [SepPersistent ctx] in
private theorem machCallWpAtSp_bupd {ext : Arm64EnvCtx} {stackOf : SymId → Nat}
    {callerSp : BitVec 64} (sym : SymId) (ccId : CallConvId) (args : List Val)
    (k : List Val → SepProp) :
    |==> machCallWpAtSp onExit ctx ext stackOf callerSp flavor sym ccId args k ⊢
      machCallWpAtSp onExit ctx ext stackOf callerSp flavor sym ccId args k :=
  machCallWpAtSp_intro _ fun cc sig hLookup hSig rb cap hSpEq hsp hcap hArgs => by
    have hPush : (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          |==> machCallWpAtSp onExit ctx ext stackOf callerSp flavor sym ccId args k) ⊢
        |==> (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          machCallWpAtSp onExit ctx ext stackOf callerSp flavor sym ccId args k) :=
      Entails.trans (sepConj_mono_right _ (Entails.trans (sepConj_mono_right _ (AtomSep.bupd_frame_l _ _))
        (AtomSep.bupd_frame_l _ _))) (AtomSep.bupd_frame_l _ _)
    refine Reaches.bupd_left hPush ?_; rw [← hArgs]
    exact reaches_of_machCallWpAtSp hLookup hSig hSpEq hsp hcap

omit [SepPersistent ctx] in
private theorem machCallWpAtSp_elim_uninit {ext : Arm64EnvCtx} {stackOf : SymId → Nat}
    {callerSp : BitVec 64} (sym : SymId) (ccId : CallConvId) (args : List Val)
    (k : List Val → SepProp) (addr : BitVec 64) (len : Nat) (R : SepProp)
    (h : ∀ bs : List (BitVec 8), bs.length = len →
      (ptsTo addr .full bs ∗ R) ⊢ machCallWpAtSp onExit ctx ext stackOf callerSp flavor sym ccId args k) :
    (ptsToUninit addr len ∗ R) ⊢ machCallWpAtSp onExit ctx ext stackOf callerSp flavor sym ccId args k :=
  machCallWpAtSp_intro (ptsToUninit addr len ∗ R) fun cc sig hLookup hSig rb cap hSpEq hsp hcap hArgs => by
    refine Reaches.mono_pre (by sep_perm : (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (ptsToUninit addr len ∗ R)) ⊢
        (ptsToUninit addr len ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ R))) ?_
    refine Reaches.materialize_uninit addr len fun bs hbs => ?_
    refine Reaches.mono_pre (by sep_perm : (ptsTo addr .full bs ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ R)) ⊢
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (ptsTo addr .full bs ∗ R))) ?_
    refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (h bs hbs)))) ?_
    rw [← hArgs]; exact reaches_of_machCallWpAtSp hLookup hSig hSpEq hsp hcap

private theorem abiValToValExact_valToAbiVal_readLoc {l : Arm64Loc} {rl : RegLoc} (rb : MachineRegs)
    (h : arm64LocToRegLoc? l = some rl) :
    abiValToValExact (valToAbiVal (Arm64Loc.readMachineRegs rb l)) = Arm64Loc.readMachineRegs rb l := by
  cases l <;> simp [arm64LocToRegLoc?] at h <;> rfl

private theorem map_abiValToValExact_valToAbiVal_of_mapM (rb : MachineRegs) :
    ∀ {locs : List Arm64Loc} {rls : List RegLoc},
      locs.mapM arm64LocToRegLoc? = some rls →
      (locs.map (Arm64Loc.readMachineRegs rb)).map (fun v => abiValToValExact (valToAbiVal v)) =
        locs.map (Arm64Loc.readMachineRegs rb)
  | [], _, _ => rfl
  | l :: ls, rls, h => by
      simp only [List.mapM_cons, bind, Option.bind] at h
      cases h1 : arm64LocToRegLoc? l with
      | none => rw [h1] at h; cases h
      | some rl =>
          rw [h1] at h
          cases h2 : ls.mapM arm64LocToRegLoc? with
          | none => rw [h2] at h; cases h
          | some rls' =>
              simp only [List.map_cons, abiValToValExact_valToAbiVal_readLoc rb h1,
                map_abiValToValExact_valToAbiVal_of_mapM rb h2]

private theorem callConv_readArgs_exact {cc : CallConv Arm64Loc} {sn : Nat} {sig : CallSig}
    (hSig : callConvToCallSig? cc sn flavor = some sig) (rb : MachineRegs) :
    (sig.readArgs rb).map abiValToValExact = readCallConvArgs cc rb := by
  have hA : ∃ rls, cc.argLocs.mapM arm64LocToRegLoc? = some rls := by
    unfold callConvToCallSig? at hSig
    cases h1 : cc.argLocs.mapM arm64LocToRegLoc? <;>
      cases h2 : cc.retLocs.mapM arm64LocToRegLoc? <;>
      simp [h1, h2, callConvToCallSigAux] at hSig
    exact ⟨_, rfl⟩
  rcases hA with ⟨rls, hA⟩
  rw [← readCallConvArgs_map_valToAbiVal_eq hSig rb, List.map_map]
  exact map_abiValToValExact_valToAbiVal_of_mapM rb hA

private theorem callConv_readRets_exact {cc : CallConv Arm64Loc} {sn : Nat} {sig : CallSig}
    (hSig : callConvToCallSig? cc sn flavor = some sig) (rb' : MachineRegs) :
    (sig.readRets rb').map abiValToValExact = readCallConvRets cc rb' := by
  have hR : ∃ rls, cc.retLocs.mapM arm64LocToRegLoc? = some rls := by
    unfold callConvToCallSig? at hSig
    cases h1 : cc.argLocs.mapM arm64LocToRegLoc? <;>
      cases h2 : cc.retLocs.mapM arm64LocToRegLoc? <;>
      simp [h1, h2, callConvToCallSigAux] at hSig
    exact ⟨_, rfl⟩
  rcases hR with ⟨rls, hR⟩
  rw [← readCallConvRets_map_valToAbiVal_eq hSig rb', List.map_map]
  exact map_abiValToValExact_valToAbiVal_of_mapM rb' hR

/-- Discharge `FnSpecAt ... (V4CallSpec.toCallSpecAtSp sig callerSp spec)` for every call in
    `machEnvCtxAtSp`. Plugs directly into `arm64AtomBridge_abiLowerSoundTerm{NoTpidr,Tpidr}WithSp`. -/
theorem machEnvCtxAtSp_fnSpecAt {ext : Arm64EnvCtx} {stackOf : SymId → Nat}
    {callerSp : BitVec 64} {sym : SymId} {ccId : CallConvId}
    {cc : CallConv Arm64Loc} {sig : CallSig} {spec : V4CallSpec SepProp}
    (hLookup : ext.callConvs.lookup ccId = some cc)
    (hSig : callConvToCallSig? cc (stackOf sym) flavor = some sig)
    (hCall : (machEnvCtxAtSp onExit ctx ext stackOf callerSp flavor).calls sym ccId spec) :
    ctx ⊢ FnSpecAt onExit (ext.symAddr sym) (V4CallSpec.toCallSpecAtSp sig callerSp spec) := by
  have hFlav := callConvToCallSig?_flavor hSig
  have hNeed : sig.stackNeed = stackOf sym := by
    unfold callConvToCallSig? at hSig
    cases hA : cc.argLocs.mapM arm64LocToRegLoc? <;>
      cases hR : cc.retLocs.mapM arm64LocToRegLoc? <;>
      simp [hA, hR, callConvToCallSigAux] at hSig
    rw [← hSig]
  apply fnSpecAt_of_abiCallOk
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  dsimp only [CallSpec.toAbiSpec, V4CallSpec.toCallSpecAtSp,
    CallSig.withSp_stackNeed, CallSig.withSp_flavor, CallSig.withSp_readRets] at hcap ⊢
  simp only [CallSig.withSp_readArgs_take, CallSig.withSp_readArgs_a64_sp]
  rw [callConv_readArgs_exact hSig rb, hFlav]
  refine Reaches.mono_pre
    (P' := ⌜rb.sp = callerSp⌝ ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
      spec.pre (readCallConvArgs cc rb)))
    (by sep_perm) ?_
  refine Reaches.pure_left fun hSpEq => ?_
  have hCapSym : stackOf sym ≤ cap := by rw [← hNeed]; exact hcap
  have hReach := reaches_of_machCallWpAtSp (onExit := onExit) (ctx := ctx) (ext := ext)
    (stackOf := stackOf) (callerSp := callerSp) (flavor := flavor)
    hLookup hSig hSpEq hsp hCapSym (k := spec.post (readCallConvArgs cc rb))
  refine Reaches.conseq
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hCall _))))
    (fun pc' => sepConj_mono_right _ (sepExists_mono fun rb' =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (by
        rw [callConv_readRets_exact hSig rb']; exact Entails.rfl)))))
    hReach

private theorem ext_step_to_machCallWpAtSp {ext : Arm64EnvCtx} {stackOf : SymId → Nat}
    {callerSp : BitVec 64} {sym : SymId} {ccId : CallConvId}
    {args : List Val} {k : List Val → SepProp} {spec : V4CallSpec SepProp}
    (hExtFn : ∀ (cc : CallConv Arm64Loc) (sig : CallSig),
      ext.callConvs.lookup ccId = some cc → callConvToCallSig? cc (stackOf sym) flavor = some sig →
      ctx ⊢ FnSpecAt onExit (ext.symAddr sym) (V4CallSpec.toCallSpecAtSp sig callerSp spec)) :
    (spec.pre args ∗ ∀ₛ rets, spec.post args rets -∗ k rets) ⊢
      machCallWpAtSp onExit ctx ext stackOf callerSp flavor sym ccId args k :=
  machCallWpAtSp_intro _ fun cc sig hLookup hSig rb cap hSpEq hsp hcap hArgs => by
    have hAbi := abiCallOk_of_fnSpecAt (hExtFn cc sig hLookup hSig)
    have hFlav := callConvToCallSig?_flavor hSig
    have hNeed : sig.stackNeed = stackOf sym := by
      unfold callConvToCallSig? at hSig
      cases hA : cc.argLocs.mapM arm64LocToRegLoc? <;>
        cases hR : cc.retLocs.mapM arm64LocToRegLoc? <;>
        simp [hA, hR, callConvToCallSigAux] at hSig
      rw [← hSig]
    rw [AbiCallOk.def_iff] at hAbi
    have hReach := hAbi rb cap hsp (by
      dsimp only [CallSpec.toAbiSpec, V4CallSpec.toCallSpecAtSp, CallSig.withSp_stackNeed]
      omega)
    dsimp only [CallSpec.toAbiSpec, V4CallSpec.toCallSpecAtSp,
      CallSig.withSp_flavor, CallSig.withSp_readRets] at hReach
    simp only [CallSig.withSp_readArgs_take, CallSig.withSp_readArgs_a64_sp] at hReach
    rw [callConv_readArgs_exact hSig rb, hArgs, hFlav] at hReach
    refine Reaches.conseq
      (Entails.trans (by sep_perm)
        (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (pure_sepConj_intro_left hSpEq Entails.rfl))))))
      (fun pc' => ?_)
      (Reaches.frame (R := ∀ₛ rets, spec.post args rets -∗ k rets) hReach)
    rw [sepConj_comm _ (sepForall _), ← sepConj_assoc, sepConj_comm (sepForall _) (pure _), sepConj_assoc]
    refine sepConj_mono_right _ ?_; rw [sepConj_comm (sepForall _), sepExists_sepConj_left]
    refine sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb')
    rw [callConv_readRets_exact hSig rb']
    have hMp : (spec.post args (readCallConvRets cc rb') ∗ (∀ₛ rets, spec.post args rets -∗ k rets)) ⊢
        k (readCallConvRets cc rb') :=
      Entails.trans (sepConj_mono_right _ (sepForall_elim _ (readCallConvRets cc rb'))) (sepImp_mp_symm _ _)
    exact Entails.trans (by sep_perm) (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hMp)))

/-- Soundness of `wpProgCall` over `MidProg.empty` against `machCallWpAtSp` at `callerSp`. -/
theorem wpProgCall_empty_entails_machCallWpAtSp {ext : Arm64EnvCtx} {tp : BitVec 64}
    {stackOf : SymId → Nat} {callerSp : BitVec 64}
    (hExt : Arm64ExtSoundAtSp onExit ctx ext stackOf callerSp flavor) :
    CallHandlerLe arm64V4Arch.logic
      (wpProgCall arm64V4Arch .erased MidProg.empty ext { tlsBase := tp } (fun o _ => onExit o))
      (machCallWpAtSp onExit ctx ext stackOf callerSp flavor) := by
  refine wpProgCall_ind arm64V4Arch .erased MidProg.empty ext { tlsBase := tp }
    (fun o _ => onExit o) (machCallWpAtSp onExit ctx ext stackOf callerSp flavor) ?_
  intro sym ccId args k
  unfold wpProgCallStep
  refine uninitBupd_elim arm64V4Arch.logic ?_ (machCallWpAtSp_bupd sym ccId args k)
    (machCallWpAtSp_elim_uninit sym ccId args k)
  simp only [MidProg.lookup_empty]
  refine sepExists_elim fun spec => ?_
  refine pure_sepConj_elim_left fun hCall => ?_
  exact ext_step_to_machCallWpAtSp (fun cc sig hLk hSig => hExt sym ccId cc sig spec hCall hLk hSig)

/-- Lower a V5 Tier-0 `wpFnTerm (progArch arm64V4Arch .erased MidProg.empty ext ...)` proof into
    raw `wpFnTerm arm64V4Arch .erased (machEnvCtxAtSp ...)` so `prog_enter` / `prog_steps` /
    `prog_ext_call!` / `prog_reclaim` / `v5_vcgen` plug directly into `Arm64AtomBridge`
    outgoing-stack-arg certificates. -/
theorem wpFnTerm_progEmpty_to_machEnvCtxAtSp {ext : Arm64EnvCtx} {tp : BitVec 64}
    {stackOf : SymId → Nat} {callerSp : BitVec 64} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp} {args : List Val}
    (hExt : Arm64ExtSoundAtSp onExit ctx ext stackOf callerSp flavor) :
    wpFnTerm (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := tp } (fun o _ => onExit o))
        .erased ext { tlsBase := tp } fn ab post tailPost (fun o _ => onExit o) args ⊢
      wpFnTerm arm64V4Arch .erased (machEnvCtxAtSp onExit ctx ext stackOf callerSp flavor)
        { tlsBase := tp } fn ab post tailPost (fun o _ => onExit o) args :=
  Entails.trans
    (wpFnTerm_of_call_imp arm64V4Arch .erased (wpProgCall_empty_entails_machCallWpAtSp hExt)
      ext { tlsBase := tp } fn ab (fun o _ => onExit o)
      (fun _ => Entails.refl _) (fun _ => Entails.refl _) args)
    (wpFnTerm_midArch_to_env arm64V4Arch .erased
      (machCallWpAtSp onExit ctx ext stackOf callerSp flavor) ext
      (machEnvCtxAtSp onExit ctx ext stackOf callerSp flavor) { tlsBase := tp } fn ab
      post tailPost (fun o _ => onExit o) rfl (fun _ _ _ hSpec => hSpec) (fun _ _ _ hInd => hInd) args)

/-- Export `AbiCallOk` from a V5 `NoTpidr` caller whose external environment `extFn ab` binds
    outgoing-stack-arg callees at `callerSpOf ab` (e.g. `frameChunksCallerSp hints.frameSize hints.chunks ab`),
    allowing the caller body to be proved with full V5 Tier-0 tactics (`prog_enter`, `prog_steps`,
    `prog_ext_call!`, `prog_reclaim`, `v5_vcgen`). -/
theorem abiCallOk_of_wpFnTerm_noTpidrWithSp
    {extFn : (AllocaId → BitVec 64) → Arm64EnvCtx}
    {stackOf : SymId → Nat} {callerSpOf : (AllocaId → BitVec 64) → BitVec 64}
    {cc : CallConv Arm64Loc} {entryStack : Nat} {abPred : (AllocaId → BitVec 64) → Prop}
    {fn : V4Fn} {spec : V4CallSpec SepProp}
    (hExt : ∀ ab, abPred ab → Arm64ExtSoundAtSp onExit ctx (extFn ab) stackOf (callerSpOf ab) flavor)
    (hLower : Arm64AbiLowerSoundTermNoTpidrWithTailAlloca onExit entry ctx
      (fun ab => machEnvCtxAtSp onExit ctx (extFn ab) stackOf (callerSpOf ab) flavor)
      cc entryStack flavor abPred fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      abPred ab →
      (spec.pre args ∗ midAllocaRes arm64V4Arch.logic fn.allocas ab) ⊢
        wpFnTerm (progArch arm64V4Arch .erased MidProg.empty (extFn ab) { tlsBase := 0#64 } (fun o _ => onExit o))
          .erased (extFn ab) { tlsBase := 0#64 } fn ab
          (fun rets => |==> (midAllocaRes arm64V4Arch.logic fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> spec.post args rets)
          (fun o _ => onExit o) args) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc entryStack spec) flavor :=
  abiCallOk_of_abiLowerSoundTermNoTpidrWithTailAlloca hLower fun args ab hAb => by
    rw [← midAllocaRes_arm64_eq]
    exact Entails.trans (hWp args ab hAb)
      (wpFnTerm_progEmpty_to_machEnvCtxAtSp (hExt ab hAb))

/-- Export persistent `FnSpecAt` from a V5 `NoTpidr` caller with outgoing-stack-arg callees. -/
theorem fnSpecAt_of_wpFnTerm_noTpidrWithSp
    {extFn : (AllocaId → BitVec 64) → Arm64EnvCtx}
    {stackOf : SymId → Nat} {callerSpOf : (AllocaId → BitVec 64) → BitVec 64}
    {cc : CallConv Arm64Loc} {entryStack : Nat} {sig : CallSig}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn} {spec : V4CallSpec SepProp}
    (hSig : callConvToCallSig? cc entryStack flavor = some sig)
    (hExt : ∀ ab, abPred ab → Arm64ExtSoundAtSp onExit ctx (extFn ab) stackOf (callerSpOf ab) flavor)
    (hLower : Arm64AbiLowerSoundTermNoTpidrWithTailAlloca onExit entry ctx
      (fun ab => machEnvCtxAtSp onExit ctx (extFn ab) stackOf (callerSpOf ab) flavor)
      cc entryStack flavor abPred fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      abPred ab →
      (spec.pre args ∗ midAllocaRes arm64V4Arch.logic fn.allocas ab) ⊢
        wpFnTerm (progArch arm64V4Arch .erased MidProg.empty (extFn ab) { tlsBase := 0#64 } (fun o _ => onExit o))
          .erased (extFn ab) { tlsBase := 0#64 } fn ab
          (fun rets => |==> (midAllocaRes arm64V4Arch.logic fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> spec.post args rets)
          (fun o _ => onExit o) args) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig spec) :=
  fnSpecAt_of_toAbiSpec hSig (abiCallOk_of_wpFnTerm_noTpidrWithSp hExt hLower hWp)

/-- Export `AbiCallOk` from a V5 `Tpidr` caller with outgoing-stack-arg callees. -/
theorem abiCallOk_of_wpFnTerm_tpidrWithSp
    {extFn : (AllocaId → BitVec 64) → Arm64EnvCtx}
    {stackOf : SymId → Nat} {callerSpOf : (AllocaId → BitVec 64) → BitVec 64}
    {cc : CallConv Arm64Loc} {entryStack : Nat} {abPred : (AllocaId → BitVec 64) → Prop}
    {fn : V4Fn} {spec : V4CallSpec SepProp}
    [∀ args, SepNoTpidr (spec.pre args)] [∀ args rets, SepNoTpidr (spec.post args rets)]
    (hExt : ∀ ab, abPred ab → Arm64ExtSoundAtSp onExit ctx (extFn ab) stackOf (callerSpOf ab) flavor)
    (hLower : Arm64AbiLowerSoundTermTpidrWithEnv onExit entry ctx
      (fun ab => machEnvCtxAtSp onExit ctx (extFn ab) stackOf (callerSpOf ab) flavor)
      cc entryStack flavor abPred fn)
    (hWp : ∀ (tp : BitVec 64) (args : List Val) (ab : AllocaId → BitVec 64),
      abPred ab →
      (spec.pre args ∗ midAllocaRes arm64V4Arch.logic fn.allocas ab) ⊢
        wpFnTerm (progArch arm64V4Arch .erased MidProg.empty (extFn ab) { tlsBase := tp } (fun o _ => onExit o))
          .erased (extFn ab) { tlsBase := tp } fn ab
          (fun rets => |==> (midAllocaRes arm64V4Arch.logic fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> spec.post args rets)
          (fun o _ => onExit o) args) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc entryStack spec) flavor :=
  abiCallOk_of_abiLowerSoundTermTpidrWithEnv hLower fun tp args ab hAb => by
    rw [← midAllocaRes_arm64_eq]
    exact Entails.trans (hWp tp args ab hAb)
      (wpFnTerm_progEmpty_to_machEnvCtxAtSp (hExt ab hAb))

/-- Export persistent `FnSpecAt` from a V5 `Tpidr` caller with outgoing-stack-arg callees. -/
theorem fnSpecAt_of_wpFnTerm_tpidrWithSp
    {extFn : (AllocaId → BitVec 64) → Arm64EnvCtx}
    {stackOf : SymId → Nat} {callerSpOf : (AllocaId → BitVec 64) → BitVec 64}
    {cc : CallConv Arm64Loc} {entryStack : Nat} {sig : CallSig}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn} {spec : V4CallSpec SepProp}
    [∀ args, SepNoTpidr (spec.pre args)] [∀ args rets, SepNoTpidr (spec.post args rets)]
    (hSig : callConvToCallSig? cc entryStack flavor = some sig)
    (hExt : ∀ ab, abPred ab → Arm64ExtSoundAtSp onExit ctx (extFn ab) stackOf (callerSpOf ab) flavor)
    (hLower : Arm64AbiLowerSoundTermTpidrWithEnv onExit entry ctx
      (fun ab => machEnvCtxAtSp onExit ctx (extFn ab) stackOf (callerSpOf ab) flavor)
      cc entryStack flavor abPred fn)
    (hWp : ∀ (tp : BitVec 64) (args : List Val) (ab : AllocaId → BitVec 64),
      abPred ab →
      (spec.pre args ∗ midAllocaRes arm64V4Arch.logic fn.allocas ab) ⊢
        wpFnTerm (progArch arm64V4Arch .erased MidProg.empty (extFn ab) { tlsBase := tp } (fun o _ => onExit o))
          .erased (extFn ab) { tlsBase := tp } fn ab
          (fun rets => |==> (midAllocaRes arm64V4Arch.logic fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> spec.post args rets)
          (fun o _ => onExit o) args) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig spec) :=
  fnSpecAt_of_toAbiSpec hSig (abiCallOk_of_wpFnTerm_tpidrWithSp hExt hLower hWp)

/-- Export `AbiCallOk` (with `V4CallSpec.toAbiSpecWithSp`, exposing entry `rb.sp` in `pre` and
    `post`) from a V5 `NoTpidr` function that reads incoming caller stack arguments at
    `[rb.sp + off .. rb.sp + off + N)` and/or makes outgoing stack-argument calls at `callerSpOf ab`,
    using `arm64AtomBridge_abiLowerSoundTermNoTpidrAtSp` (`FrameChunksAbLayoutAt rb.sp ...`). -/
theorem abiCallOk_of_wpFnTerm_noTpidrAtSp
    {extFn : (AllocaId → BitVec 64) → Arm64EnvCtx}
    {stackOf : SymId → Nat} {callerSpOf : (AllocaId → BitVec 64) → BitVec 64}
    {cc : CallConv Arm64Loc} {entryStack : Nat}
    {abPred : BitVec 64 → (AllocaId → BitVec 64) → Prop}
    {fn : V4Fn} {spec : BitVec 64 → V4CallSpec SepProp}
    (hExt : ∀ sp0 ab, abPred sp0 ab →
      Arm64ExtSoundAtSp onExit ctx (extFn ab) stackOf (callerSpOf ab) flavor)
    (hLower : Arm64AbiLowerSoundTermNoTpidrWithTailAllocaAtSp onExit entry ctx
      (fun ab => machEnvCtxAtSp onExit ctx (extFn ab) stackOf (callerSpOf ab) flavor)
      cc entryStack flavor abPred fn)
    (hWp : ∀ (sp0 : BitVec 64) (args : List Val) (ab : AllocaId → BitVec 64),
      abPred sp0 ab →
      ((spec sp0).pre args ∗ midAllocaRes arm64V4Arch.logic fn.allocas ab) ⊢
        wpFnTerm (progArch arm64V4Arch .erased MidProg.empty (extFn ab) { tlsBase := 0#64 } (fun o _ => onExit o))
          .erased (extFn ab) { tlsBase := 0#64 } fn ab
          (fun rets => |==> (midAllocaRes arm64V4Arch.logic fn.allocas ab ∗ (spec sp0).post args rets))
          (fun rets => |==> (spec sp0).post args rets)
          (fun o _ => onExit o) args) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpecWithSp cc entryStack spec) flavor :=
  abiCallOk_of_abiLowerSoundTermNoTpidrWithTailAllocaAtSp hLower fun sp0 args ab hAb => by
    rw [← midAllocaRes_arm64_eq]
    exact Entails.trans (hWp sp0 args ab hAb)
      (wpFnTerm_progEmpty_to_machEnvCtxAtSp (hExt sp0 ab hAb))

/-- Export persistent `FnSpecAt` with signature `sig.withSp` from a V5 `NoTpidr` function reading
    incoming caller stack arguments at `[rb.sp + off .. rb.sp + off + N)` (and/or making outgoing
    stack-argument calls). -/
theorem fnSpecAt_of_wpFnTerm_noTpidrAtSp
    {extFn : (AllocaId → BitVec 64) → Arm64EnvCtx}
    {stackOf : SymId → Nat} {callerSpOf : (AllocaId → BitVec 64) → BitVec 64}
    {cc : CallConv Arm64Loc} {entryStack : Nat} {sig : CallSig}
    {abPred : BitVec 64 → (AllocaId → BitVec 64) → Prop}
    {fn : V4Fn} {spec : BitVec 64 → V4CallSpec SepProp}
    (hSig : callConvToCallSig? cc entryStack flavor = some sig)
    (hExt : ∀ sp0 ab, abPred sp0 ab →
      Arm64ExtSoundAtSp onExit ctx (extFn ab) stackOf (callerSpOf ab) flavor)
    (hLower : Arm64AbiLowerSoundTermNoTpidrWithTailAllocaAtSp onExit entry ctx
      (fun ab => machEnvCtxAtSp onExit ctx (extFn ab) stackOf (callerSpOf ab) flavor)
      cc entryStack flavor abPred fn)
    (hWp : ∀ (sp0 : BitVec 64) (args : List Val) (ab : AllocaId → BitVec 64),
      abPred sp0 ab →
      ((spec sp0).pre args ∗ midAllocaRes arm64V4Arch.logic fn.allocas ab) ⊢
        wpFnTerm (progArch arm64V4Arch .erased MidProg.empty (extFn ab) { tlsBase := 0#64 } (fun o _ => onExit o))
          .erased (extFn ab) { tlsBase := 0#64 } fn ab
          (fun rets => |==> (midAllocaRes arm64V4Arch.logic fn.allocas ab ∗ (spec sp0).post args rets))
          (fun rets => |==> (spec sp0).post args rets)
          (fun o _ => onExit o) args) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpecWithSp sig spec) :=
  fnSpecAt_of_toAbiSpecWithSp hSig (abiCallOk_of_wpFnTerm_noTpidrAtSp hExt hLower hWp)

/-- Export `AbiCallOk` (with `V4CallSpec.toAbiSpecWithSp`, exposing entry `rb.sp` in `pre` and
    `post`) from a V5 `Tpidr` function reading incoming caller stack arguments and/or making
    outgoing stack-argument calls. -/
theorem abiCallOk_of_wpFnTerm_tpidrAtSp
    {extFn : (AllocaId → BitVec 64) → Arm64EnvCtx}
    {stackOf : SymId → Nat} {callerSpOf : (AllocaId → BitVec 64) → BitVec 64}
    {cc : CallConv Arm64Loc} {entryStack : Nat}
    {abPred : BitVec 64 → (AllocaId → BitVec 64) → Prop}
    {fn : V4Fn} {spec : BitVec 64 → V4CallSpec SepProp}
    [∀ sp0 args, SepNoTpidr ((spec sp0).pre args)]
    [∀ sp0 args rets, SepNoTpidr ((spec sp0).post args rets)]
    (hExt : ∀ sp0 ab, abPred sp0 ab →
      Arm64ExtSoundAtSp onExit ctx (extFn ab) stackOf (callerSpOf ab) flavor)
    (hLower : Arm64AbiLowerSoundTermTpidrWithTailAllocaAtSp onExit entry ctx
      (fun ab => machEnvCtxAtSp onExit ctx (extFn ab) stackOf (callerSpOf ab) flavor)
      cc entryStack flavor abPred fn)
    (hWp : ∀ (tp sp0 : BitVec 64) (args : List Val) (ab : AllocaId → BitVec 64),
      abPred sp0 ab →
      ((spec sp0).pre args ∗ midAllocaRes arm64V4Arch.logic fn.allocas ab) ⊢
        wpFnTerm (progArch arm64V4Arch .erased MidProg.empty (extFn ab) { tlsBase := tp } (fun o _ => onExit o))
          .erased (extFn ab) { tlsBase := tp } fn ab
          (fun rets => |==> (midAllocaRes arm64V4Arch.logic fn.allocas ab ∗ (spec sp0).post args rets))
          (fun rets => |==> (spec sp0).post args rets)
          (fun o _ => onExit o) args) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpecWithSp cc entryStack spec) flavor :=
  abiCallOk_of_abiLowerSoundTermTpidrWithTailAllocaAtSp hLower fun tp sp0 args ab hAb => by
    rw [← midAllocaRes_arm64_eq]
    exact Entails.trans (hWp tp sp0 args ab hAb)
      (wpFnTerm_progEmpty_to_machEnvCtxAtSp (hExt sp0 ab hAb))

/-- Export persistent `FnSpecAt` with signature `sig.withSp` from a V5 `Tpidr` function reading
    incoming caller stack arguments at `[rb.sp + off .. rb.sp + off + N)` (and/or making outgoing
    stack-argument calls). -/
theorem fnSpecAt_of_wpFnTerm_tpidrAtSp
    {extFn : (AllocaId → BitVec 64) → Arm64EnvCtx}
    {stackOf : SymId → Nat} {callerSpOf : (AllocaId → BitVec 64) → BitVec 64}
    {cc : CallConv Arm64Loc} {entryStack : Nat} {sig : CallSig}
    {abPred : BitVec 64 → (AllocaId → BitVec 64) → Prop}
    {fn : V4Fn} {spec : BitVec 64 → V4CallSpec SepProp}
    [∀ sp0 args, SepNoTpidr ((spec sp0).pre args)]
    [∀ sp0 args rets, SepNoTpidr ((spec sp0).post args rets)]
    (hSig : callConvToCallSig? cc entryStack flavor = some sig)
    (hExt : ∀ sp0 ab, abPred sp0 ab →
      Arm64ExtSoundAtSp onExit ctx (extFn ab) stackOf (callerSpOf ab) flavor)
    (hLower : Arm64AbiLowerSoundTermTpidrWithTailAllocaAtSp onExit entry ctx
      (fun ab => machEnvCtxAtSp onExit ctx (extFn ab) stackOf (callerSpOf ab) flavor)
      cc entryStack flavor abPred fn)
    (hWp : ∀ (tp sp0 : BitVec 64) (args : List Val) (ab : AllocaId → BitVec 64),
      abPred sp0 ab →
      ((spec sp0).pre args ∗ midAllocaRes arm64V4Arch.logic fn.allocas ab) ⊢
        wpFnTerm (progArch arm64V4Arch .erased MidProg.empty (extFn ab) { tlsBase := tp } (fun o _ => onExit o))
          .erased (extFn ab) { tlsBase := tp } fn ab
          (fun rets => |==> (midAllocaRes arm64V4Arch.logic fn.allocas ab ∗ (spec sp0).post args rets))
          (fun rets => |==> (spec sp0).post args rets)
          (fun o _ => onExit o) args) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpecWithSp sig spec) :=
  fnSpecAt_of_toAbiSpecWithSp hSig (abiCallOk_of_wpFnTerm_tpidrAtSp hExt hLower hWp)

end OutgoingStackArgsBridges

end ProofLib.Arm64.V5
