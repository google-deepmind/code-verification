/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4
public import ProofLib.Core.V4
public import ProofLib.Arm64.Effects
public import ProofLib.Arm64.ABI.V2.Contract
public import Arm64.Trusted.Process

import ProofLib.Core.V4.Tactics
import ProofLib.Arm64.IPM
import ProofLib.Arm64.Sep.Tactics

/-!
# AArch64 ProofLib V4 Constant-Time & Effects Bridge (`ProofLib.Arm64.V4.Arm64CtBridge`)

- **Layer / Role**: AArch64 ProofLib V4 constant-time and effect-trace bridge (`prooflib-arm64`,
  `Role::Proof`, `0 TCB`).
- **Contents**:
  1. Traced effect-channel, `ditOwn .discarded true`, `memCredits`, and `PublicLayout` bridges
     for `arm64LeakToEffects?` and CPS `arm64V4Arch.emitLeakTraced`.
  2. Traced `V4CallSpec` decorators (`withArm64Ct`, `withArm64CtMemBound`, `withArm64CtMemExact`,
     `ofCtCallSummaryAt`), traced lowering soundness (`Arm64FnLowerSoundEff` with `FnRefines`
     composition), and `FnSpecEffAt` / `CtFnSpecAt` lifts.
  3. Compositional constant-time + memory-access witnesses (`Arm64CtWitness`) and sequential
     two-call noninterference (`arm64Ct_compose_two_calls`) discharged via `v4_ct_call`.
  4. Whole-binary adequacy bridges to `Arm64.Process.ElfRunsTo` (`memAccessBytes` upper and exact
     bounds) under `ctModeCtx`.
-/

open ProofLib.V4
open AtomSep (Entails)

namespace ProofLib.Arm64.V4

public section

/-! ## 1. Traced Effect-Channel, `ditOwn .discarded true`, & `memCredits` Bridges -/

/-- Every CT-trackable V4 `LeakEvent` projects via `arm64LeakToEffects?` to a clean effect list
    preserved verbatim by `AsmCore.ctTrace?`. -/
theorem arm64LeakToEffects?_clean {ev : LeakEvent} {effs : List _root_.Arm64.Effect}
    (h : arm64LeakToEffects? ev = some effs) :
    AsmCore.ctTrace? effs = some effs := by
  cases ev <;> simp [arm64LeakToEffects?] at h <;> subst h <;>
    simp [AsmCore.ctTrace?, AsmCore.ctEffect?]

/-- Memory-access byte count of `arm64LeakToEffects? ev` equals `arm64LeakMemBytes ev`. -/
theorem arm64LeakToEffects?_memAccessBytes {ev : LeakEvent} {effs : List _root_.Arm64.Effect}
    (h : arm64LeakToEffects? ev = some effs) :
    AsmCore.memAccessBytes effs = arm64LeakMemBytes ev := by
  cases ev <;> simp [arm64LeakToEffects?] at h <;> subst h <;>
    (try rw [AtomSep.Effects.memAccessBytes_cons]) <;>
    simp [arm64LeakMemBytes]

/-- Any zero-memory-byte CT-preserving `LeakEvent` is discharged solely by persistent
    `ditOwn .discarded true`. -/
theorem arm64EmitLeak_traced_of_ditOwn (ev : LeakEvent)
    (hCt : ev.preservesCT) (hZero : arm64LeakMemBytes ev = 0) :
    AtomSep.ditOwn .discarded true ⊢ arm64V4Arch.emitLeak .traced ev := by
  cases ev with
  | blockEntry _ | branch _ _ | switchArm _ _ | divOp _ _ _ _ | indTarget _
  | rawInputs _ _ | syscallObs _ _ =>
    exact AtomSep.Entails.refl _
  | memRead _ w =>
    cases w <;> simp [arm64LeakMemBytes, MemW.bytes] at hZero
  | memWrite _ w =>
    cases w <;> simp [arm64LeakMemBytes, MemW.bytes] at hZero
  | rawVarTime _ =>
    simp [LeakEvent.preservesCT, LeakEvent.isVarTime] at hCt

/-- Any CT-preserving `LeakEvent` is discharged by `memCredits (arm64LeakMemBytes ev)` paired
    with persistent `ditOwn .discarded true`. -/
theorem arm64EmitLeak_traced_of_memCredits_ditOwn (ev : LeakEvent) (hCt : ev.preservesCT) :
    (AtomSep.memCredits (arm64LeakMemBytes ev) ∗ AtomSep.ditOwn .discarded true) ⊢
      arm64V4Arch.emitLeak .traced ev := by
  cases ev with
  | memRead _ _ | memWrite _ _ =>
    exact AtomSep.Entails.refl _
  | rawVarTime _ =>
    simp [LeakEvent.preservesCT, LeakEvent.isVarTime] at hCt
  | blockEntry _ | branch _ _ | switchArm _ _ | divOp _ _ _ _ | indTarget _
  | rawInputs _ _ | syscallObs _ _ =>
    simp only [arm64LeakMemBytes, AtomSep.memCredits_zero]
    exact AtomSep.sepConj_elim_right _ _

/-- Split `w.bytes` memory credits and a persistent `ditOwn .discarded true` copy for a traced
    memory read while preserving the remaining `rest` credits and `ditOwn .discarded true`. -/
theorem arm64EmitLeak_traced_mem_split (addr : BitVec 64) (w : MemW) (rest : Nat) :
    (AtomSep.memCredits (w.bytes + rest) ∗ AtomSep.ditOwn .discarded true) ⊢
      (arm64V4Arch.emitLeak .traced (.memRead addr w) ∗
        AtomSep.memCredits rest ∗ AtomSep.ditOwn .discarded true) := by
  rw [arm64V4Arch_emitLeak_traced_memRead, AtomSep.memCredits_add]
  have hdup : AtomSep.ditOwn .discarded true ⊢
      (AtomSep.ditOwn .discarded true ∗ AtomSep.ditOwn .discarded true) := by
    rw [← AtomSep.pers_dup (AtomSep.ditOwn .discarded true)]
    exact AtomSep.Entails.refl _
  exact AtomSep.Entails.trans
    (AtomSep.sepConj_mono (AtomSep.Entails.refl _) hdup)
    (by sep_perm)

/-- Split `w.bytes` memory credits and a persistent `ditOwn .discarded true` copy for a traced
    memory write while preserving the remaining `rest` credits and `ditOwn .discarded true`. -/
theorem arm64EmitLeak_traced_memWrite_split (addr : BitVec 64) (w : MemW) (rest : Nat) :
    (AtomSep.memCredits (w.bytes + rest) ∗ AtomSep.ditOwn .discarded true) ⊢
      (arm64V4Arch.emitLeak .traced (.memWrite addr w) ∗
        AtomSep.memCredits rest ∗ AtomSep.ditOwn .discarded true) := by
  rw [arm64V4Arch_emitLeak_traced_memWrite]
  exact arm64EmitLeak_traced_mem_split addr w rest

/-- General credit split for any CT-preserving `LeakEvent`: splits `arm64LeakMemBytes ev` credits
    and a persistent `ditOwn .discarded true` copy while retaining `memCredits rest` and
    `ditOwn .discarded true`. -/
theorem arm64EmitLeak_traced_credits_split (ev : LeakEvent) (rest : Nat) (hCt : ev.preservesCT) :
    (AtomSep.memCredits (arm64LeakMemBytes ev + rest) ∗ AtomSep.ditOwn .discarded true) ⊢
      (arm64V4Arch.emitLeak .traced ev ∗
        AtomSep.memCredits rest ∗ AtomSep.ditOwn .discarded true) := by
  rw [AtomSep.memCredits_add]
  have hdup : AtomSep.ditOwn .discarded true ⊢
      (AtomSep.ditOwn .discarded true ∗ AtomSep.ditOwn .discarded true) := by
    rw [← AtomSep.pers_dup (AtomSep.ditOwn .discarded true)]
    exact AtomSep.Entails.refl _
  exact AtomSep.Entails.trans
    (AtomSep.sepConj_mono (AtomSep.Entails.refl _) hdup)
    (AtomSep.Entails.trans (by sep_perm)
      (AtomSep.sepConj_mono (arm64EmitLeak_traced_of_memCredits_ditOwn ev hCt)
        (AtomSep.Entails.refl _)))

/-- Under `ctUnboundedCtx` and persistent `ditOwn .discarded true`, every CT-preserving
    `arm64V4Arch.emitLeak .traced ev` is directly satisfiable. -/
theorem arm64EmitLeak_traced_unbounded_of_ctUnboundedCtx (ev : LeakEvent) (hCt : ev.preservesCT) :
    (AtomSep.Effects.ctUnboundedCtx ∗ AtomSep.ditOwn .discarded true) ⊢
      arm64V4Arch.emitLeak .traced ev := by
  have hMint : AtomSep.Effects.ctUnboundedCtx ⊢ AtomSep.memCredits (arm64LeakMemBytes ev) := by
    unfold AtomSep.Effects.ctUnboundedCtx
    exact AtomSep.Entails.trans
      (AtomSep.sepConj_elim_right _ _)
      (AtomSep.Entails.trans (AtomSep.sepConj_elim_right _ _)
        (AtomSep.memCreditsUnbounded_mint (arm64LeakMemBytes ev)))
  exact AtomSep.Entails.trans
    (AtomSep.sepConj_mono hMint (AtomSep.Entails.refl _))
    (arm64EmitLeak_traced_of_memCredits_ditOwn ev hCt)

/-- Frame-preserving minting of `arm64V4Arch.emitLeak .traced ev` from persistent
    `ctUnboundedCtx ∗ ditOwn .discarded true`. -/
theorem arm64EmitLeak_traced_unbounded_mint (ev : LeakEvent) (hCt : ev.preservesCT) :
    (AtomSep.Effects.ctUnboundedCtx ∗ AtomSep.ditOwn .discarded true) ⊢
      ((AtomSep.Effects.ctUnboundedCtx ∗ AtomSep.ditOwn .discarded true) ∗
        arm64V4Arch.emitLeak .traced ev) := by
  have hdup : (AtomSep.Effects.ctUnboundedCtx ∗ AtomSep.ditOwn .discarded true) ⊢
      ((AtomSep.Effects.ctUnboundedCtx ∗ AtomSep.ditOwn .discarded true) ∗
        (AtomSep.Effects.ctUnboundedCtx ∗ AtomSep.ditOwn .discarded true)) := by
    rw [← AtomSep.pers_dup (AtomSep.Effects.ctUnboundedCtx ∗ AtomSep.ditOwn .discarded true)]
    exact AtomSep.Entails.refl _
  exact AtomSep.Entails.trans hdup
    (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
      (arm64EmitLeak_traced_unbounded_of_ctUnboundedCtx ev hCt))

/-- Under a shared `Shallow.PublicLayout`, resolved memory accesses to the same slice `s`
    produce identical `arm64LeakToEffects?` projections and equivalent singleton CT traces. -/
theorem arm64LeakToEffects?_mem_public_eq {os₁ os₂ : Shallow.Origins}
    {addr₁ addr₂ : BitVec 64} {w : MemW} {s : Shallow.Slice}
    (hlay : Shallow.PublicLayout os₁ os₂)
    (h₁ : Shallow.Resolves os₁ addr₁ w.bytes s)
    (h₂ : Shallow.Resolves os₂ addr₂ w.bytes s) :
    (arm64LeakToEffects? (.memRead addr₁ w) = arm64LeakToEffects? (.memRead addr₂ w) ∧
      AsmCore.ctTraceEquiv
        ([_root_.Arm64.Effect.memRead addr₁ w.bytes] : List _root_.Arm64.Effect)
        [_root_.Arm64.Effect.memRead addr₂ w.bytes]) ∧
    (arm64LeakToEffects? (.memWrite addr₁ w) = arm64LeakToEffects? (.memWrite addr₂ w) ∧
      AsmCore.ctTraceEquiv
        ([_root_.Arm64.Effect.memWrite addr₁ w.bytes] : List _root_.Arm64.Effect)
        [_root_.Arm64.Effect.memWrite addr₂ w.bytes]) := by
  have haddr : addr₁ = addr₂ := Shallow.resolves_public_addr_of_layout hlay h₁ h₂
  have hR := Shallow.ct_memRead_effect_eq (DivW := AsmCore.RegWidth) hlay h₁ h₂
  have hW := Shallow.ct_memWrite_effect_eq (DivW := AsmCore.RegWidth) hlay h₁ h₂
  exact ⟨⟨by rw [haddr], hR.2⟩, ⟨by rw [haddr], hW.2⟩⟩

/-- Under a shared `Shallow.PublicLayout`, traced CPS `arm64V4Arch.emitLeakTraced` transformers
    for resolved memory reads and writes to the same slice `s` are equal across runs. -/
theorem arm64EmitLeakTraced_mem_public_eq {os₁ os₂ : Shallow.Origins}
    {addr₁ addr₂ : BitVec 64} {w : MemW} {s : Shallow.Slice}
    (hlay : Shallow.PublicLayout os₁ os₂)
    (h₁ : Shallow.Resolves os₁ addr₁ w.bytes s)
    (h₂ : Shallow.Resolves os₂ addr₂ w.bytes s) (k : AtomSep.SepProp) :
    arm64V4Arch.emitLeakTraced (.memRead addr₁ w) k =
      arm64V4Arch.emitLeakTraced (.memRead addr₂ w) k ∧
    arm64V4Arch.emitLeakTraced (.memWrite addr₁ w) k =
      arm64V4Arch.emitLeakTraced (.memWrite addr₂ w) k := by
  have haddr : addr₁ = addr₂ := Shallow.resolves_public_addr_of_layout hlay h₁ h₂
  rw [haddr]; exact ⟨rfl, rfl⟩

/-- Traced-mode `wpOps` load step over a resolved `Shallow.MemState` origin: deducts `w.bytes`
    memory credits, appends `[.memRead a w.bytes]` to `ctTraceOwn ct`, and pushes
    `Val.decodeLE w (st.readSlice s)`. -/
theorem arm64_wpOps_load_traced_origin {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List _root_.Arm64.Effect → Prop}
    {st : Shallow.MemState} {w : MemW} {addr : VarId} {a : BitVec 64}
    {s : Shallow.Slice} {o : Shallow.Origin} {rest : Nat} {ct : List _root_.Arm64.Effect}
    {ops : List Op} {env : List Val} {F : AtomSep.SepProp} {k : List Val → AtomSep.SepProp}
    (ho : st.origins[s.origin]? = some (some o))
    (hres : Shallow.Resolves st.origins a w.bytes s)
    (haddr : (envGet env addr).as64 = a) (hws : st.WellSized)
    (hlen : (st.readSlice s).length = w.bytes)
    (hk : (Shallow.interp (L := AtomSep.IPM.instIpmLogicAtomSep) st ∗
        AtomSep.memCredits rest ∗ AtomSep.ctTraceOwn (ct ++ [.memRead a w.bytes]) ∗
        AtomSep.ditOwn .discarded true ∗ F) ⊢
      wpOps arm64V4Arch .traced envCtx cfg ab onExit ops
        (Val.decodeLE w (st.readSlice s) :: env) k) :
    (Shallow.interp (L := AtomSep.IPM.instIpmLogicAtomSep) st ∗
      AtomSep.memCredits (w.bytes + rest) ∗ AtomSep.ctTraceOwn ct ∗
      AtomSep.ditOwn .discarded true ∗ F) ⊢
      wpOps arm64V4Arch .traced envCtx cfg ab onExit (.load w addr :: ops) env k := by
  dsimp only [wpOps]; simp only [wpOp, haddr]
  dsimp only [arm64V4Arch, AtomSep.IPM.instIpmLogicAtomSep]
  refine AtomSep.Entails.trans (by sep_perm :
      (Shallow.interp (L := AtomSep.IPM.instIpmLogicAtomSep) st ∗
        AtomSep.memCredits (w.bytes + rest) ∗ AtomSep.ctTraceOwn ct ∗
        AtomSep.ditOwn .discarded true ∗ F) ⊢
      (AtomSep.ditOwn .discarded true ∗
        AtomSep.memCredits (arm64LeakMemBytes (.memRead a w) + rest) ∗
        AtomSep.ctTraceOwn ct ∗
        (Shallow.interp (L := AtomSep.IPM.instIpmLogicAtomSep) st ∗ F))) ?_
  refine arm64EmitLeakTraced_intro_credits (ev := .memRead a w) (effs := [.memRead a w.bytes]) rfl ?_
  let P := AtomSep.ptsTo a o.kind.dq (st.readSlice s)
  have hFoc := Shallow.interp_focus_read (L := AtomSep.IPM.instIpmLogicAtomSep) ho hres hws
  refine AtomSep.Entails.trans
    (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
      (AtomSep.sepConj_mono_left F hFoc)))) ?_
  refine AtomSep.Entails.trans (by sep_perm :
      (AtomSep.ditOwn .discarded true ∗ AtomSep.memCredits rest ∗
        AtomSep.ctTraceOwn (ct ++ [.memRead a w.bytes]) ∗
        ((P ∗ (P -∗ Shallow.interp (L := AtomSep.IPM.instIpmLogicAtomSep) st)) ∗ F)) ⊢
      (P ∗ ((P -∗ Shallow.interp (L := AtomSep.IPM.instIpmLogicAtomSep) st) ∗
        AtomSep.memCredits rest ∗ AtomSep.ctTraceOwn (ct ++ [.memRead a w.bytes]) ∗
        AtomSep.ditOwn .discarded true ∗ F))) ?_
  refine AtomSep.Entails.trans ?_ (AtomSep.sepOr_intro_left _ _)
  refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ o.kind.dq)
  refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ (st.readSlice s))
  refine AtomSep.pure_sepConj_intro_left hlen (AtomSep.sepConj_mono AtomSep.Entails.rfl (AtomSep.sepImp_intro ?_))
  exact AtomSep.Entails.trans (by sep_perm :
      (((P -∗ Shallow.interp (L := AtomSep.IPM.instIpmLogicAtomSep) st) ∗
        AtomSep.memCredits rest ∗ AtomSep.ctTraceOwn (ct ++ [.memRead a w.bytes]) ∗
        AtomSep.ditOwn .discarded true ∗ F) ∗ P) ⊢
      ((P -∗ Shallow.interp (L := AtomSep.IPM.instIpmLogicAtomSep) st) ∗ P) ∗
        AtomSep.memCredits rest ∗ AtomSep.ctTraceOwn (ct ++ [.memRead a w.bytes]) ∗
        AtomSep.ditOwn .discarded true ∗ F)
    (AtomSep.Entails.trans (AtomSep.sepConj_mono (AtomSep.sepImp_mp _ _) AtomSep.Entails.rfl) hk)

/-- Traced-mode `wpOps` store step over a resolved writable `Shallow.MemState` origin: deducts
    `w.bytes` memory credits, appends `[.memWrite a w.bytes]` to `ctTraceOwn ct`, and updates `st`. -/
theorem arm64_wpOps_store_traced_origin {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List _root_.Arm64.Effect → Prop}
    {st : Shallow.MemState} {w : MemW} {addr val : VarId} {a : BitVec 64}
    {s : Shallow.Slice} {rest : Nat} {ct : List _root_.Arm64.Effect}
    {ops : List Op} {env : List Val} {F : AtomSep.SepProp} {k : List Val → AtomSep.SepProp}
    (hw : Shallow.Writable st.origins s)
    (hres : Shallow.Resolves st.origins a w.bytes s)
    (haddr : (envGet env addr).as64 = a) (hws : st.WellSized)
    (hlen : (st.readSlice s).length = w.bytes)
    (hk : (Shallow.interp (L := AtomSep.IPM.instIpmLogicAtomSep)
          (st.writeSlice s (Val.encodeLE w (envGet env val))) ∗
        AtomSep.memCredits rest ∗ AtomSep.ctTraceOwn (ct ++ [.memWrite a w.bytes]) ∗
        AtomSep.ditOwn .discarded true ∗ F) ⊢
      wpOps arm64V4Arch .traced envCtx cfg ab onExit ops env k) :
    (Shallow.interp (L := AtomSep.IPM.instIpmLogicAtomSep) st ∗
      AtomSep.memCredits (w.bytes + rest) ∗ AtomSep.ctTraceOwn ct ∗
      AtomSep.ditOwn .discarded true ∗ F) ⊢
      wpOps arm64V4Arch .traced envCtx cfg ab onExit (.store w addr val :: ops) env k := by
  dsimp only [wpOps]; simp only [wpOp, haddr]
  dsimp only [arm64V4Arch, AtomSep.IPM.instIpmLogicAtomSep]
  refine AtomSep.Entails.trans (by sep_perm :
      (Shallow.interp (L := AtomSep.IPM.instIpmLogicAtomSep) st ∗
        AtomSep.memCredits (w.bytes + rest) ∗ AtomSep.ctTraceOwn ct ∗
        AtomSep.ditOwn .discarded true ∗ F) ⊢
      (AtomSep.ditOwn .discarded true ∗
        AtomSep.memCredits (arm64LeakMemBytes (.memWrite a w) + rest) ∗
        AtomSep.ctTraceOwn ct ∗
        (Shallow.interp (L := AtomSep.IPM.instIpmLogicAtomSep) st ∗ F))) ?_
  refine arm64EmitLeakTraced_intro_credits (ev := .memWrite a w) (effs := [.memWrite a w.bytes]) rfl ?_
  let W := ∀ₛ nb : Shallow.Bytes, ⌜nb.length = w.bytes⌝ -∗
    AtomSep.ptsTo a .full nb -∗ Shallow.interp (L := AtomSep.IPM.instIpmLogicAtomSep) (st.writeSlice s nb)
  have hFoc := Shallow.interp_focus_write (L := AtomSep.IPM.instIpmLogicAtomSep) hw hres hws
  refine AtomSep.Entails.trans
    (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
      (AtomSep.sepConj_mono_left F hFoc)))) ?_
  refine AtomSep.Entails.trans (by sep_perm :
      (AtomSep.ditOwn .discarded true ∗ AtomSep.memCredits rest ∗
        AtomSep.ctTraceOwn (ct ++ [.memWrite a w.bytes]) ∗
        ((AtomSep.ptsTo a .full (st.readSlice s) ∗ W) ∗ F)) ⊢
      (AtomSep.ptsTo a .full (st.readSlice s) ∗
        (W ∗ AtomSep.memCredits rest ∗ AtomSep.ctTraceOwn (ct ++ [.memWrite a w.bytes]) ∗
          AtomSep.ditOwn .discarded true ∗ F))) ?_
  have hWr : AtomSep.ptsTo a .full (st.readSlice s) ⊢
      wpWritable AtomSep.IPM.instIpmLogicAtomSep a w.bytes := by
    simp only [wpWritable]
    refine AtomSep.Entails.trans ?_ (AtomSep.sepOr_intro_right _ _)
    refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ (st.readSlice s))
    exact AtomSep.pure_sepConj_intro_left hlen AtomSep.Entails.rfl
  refine AtomSep.Entails.trans ?_ (AtomSep.bupd_intro _)
  refine AtomSep.sepConj_mono hWr (AtomSep.sepImp_intro ?_)
  let newBs := Val.encodeLE w (envGet env val)
  have hEncLen : newBs.length = w.bytes := by
    cases w <;> simp [newBs, Val.encodeLE, MemW.bytes, Val.asInt, Val.as128]
  have hInst : W ⊢ (AtomSep.ptsTo a .full newBs -∗
      Shallow.interp (L := AtomSep.IPM.instIpmLogicAtomSep) (st.writeSlice s newBs)) :=
    AtomSep.Entails.trans (AtomSep.sepForall_elim _ newBs)
      (AtomSep.Entails.trans (AtomSep.pure_sepConj_intro_left hEncLen AtomSep.Entails.rfl)
        (AtomSep.sepImp_mp_symm _ _))
  exact AtomSep.Entails.trans (by sep_perm :
      ((W ∗ AtomSep.memCredits rest ∗ AtomSep.ctTraceOwn (ct ++ [.memWrite a w.bytes]) ∗
        AtomSep.ditOwn .discarded true ∗ F) ∗ AtomSep.ptsTo a .full newBs) ⊢
      (W ∗ AtomSep.ptsTo a .full newBs) ∗
        AtomSep.memCredits rest ∗ AtomSep.ctTraceOwn (ct ++ [.memWrite a w.bytes]) ∗
        AtomSep.ditOwn .discarded true ∗ F)
    (AtomSep.Entails.trans (AtomSep.sepConj_mono
      (AtomSep.Entails.trans (AtomSep.sepConj_mono hInst AtomSep.Entails.rfl) (AtomSep.sepImp_mp _ _))
      AtomSep.Entails.rfl) hk)

/-- Under a shared `Shallow.PublicLayout`, traced `arm64V4Arch.emitLeak` obligations for
    resolved memory reads and writes to the same slice `s` are equal across runs. -/
theorem arm64EmitLeak_mem_public_eq {os₁ os₂ : Shallow.Origins}
    {addr₁ addr₂ : BitVec 64} {w : MemW} {s : Shallow.Slice}
    (hlay : Shallow.PublicLayout os₁ os₂)
    (h₁ : Shallow.Resolves os₁ addr₁ w.bytes s)
    (h₂ : Shallow.Resolves os₂ addr₂ w.bytes s) :
    arm64V4Arch.emitLeak .traced (.memRead addr₁ w) =
      arm64V4Arch.emitLeak .traced (.memRead addr₂ w) ∧
    arm64V4Arch.emitLeak .traced (.memWrite addr₁ w) =
      arm64V4Arch.emitLeak .traced (.memWrite addr₂ w) := by
  exact ⟨(Shallow.emitLeak_memRead_public_eq (A := arm64V4Arch) hlay h₁ h₂).1,
         (Shallow.emitLeak_memWrite_public_eq (A := arm64V4Arch) hlay h₁ h₂).1⟩


/-! ## 2. Traced Call-Spec Decorators & `CtCallSummary` → `V4CallSpec` / `FnSpecEffAt` / `CtFnSpecAt` Bridges -/

/-- Resolve the concrete address extent of one shallow `Slice` inside `os` (zero-base fallback
    for tombstoned/out-of-bounds indices). -/
@[expose] def ctSliceExtent (os : Shallow.Origins) (s : Shallow.Slice) : Shallow.Extent :=
  let base :=
    ((os[s.origin]?.bind id).map fun o => o.ext.base + BitVec.ofNat 64 s.off).getD 0#64
  { base := base, len := s.len }

/-- Map a list of shallow slices to their resolved extents in `os`. -/
@[expose] def ctSliceExtents (os : Shallow.Origins) (σ : List Shallow.Slice) :
    List Shallow.Extent :=
  σ.map (ctSliceExtent os)

/-- Convert an ABI V2 register value (`AbiVal`) to a V4 runtime value (`Val`). -/
@[expose] def ctAbiValToV4Val : AtomSep.ABI.V2.AbiVal → Val
  | .gpr v => .int .w64 v
  | .simd v => .v128 v

/-- Convert a V4 runtime value (`Val`) to an ABI V2 register value (`AbiVal`). -/
@[expose] def ctV4ValToAbiVal : Val → AtomSep.ABI.V2.AbiVal
  | .int _ v => .gpr (v.zeroExtend 64)
  | .v128 v => .simd v
  | .bool b => .gpr (if b then 1#64 else 0#64)

/-- Round-trip identity `ctV4ValToAbiVal ∘ ctAbiValToV4Val = id`. -/
@[simp] theorem ctV4ValToAbiVal_ctAbiValToV4Val (v : AtomSep.ABI.V2.AbiVal) :
    ctV4ValToAbiVal (ctAbiValToV4Val v) = v := by
  cases v <;> simp [ctAbiValToV4Val, ctV4ValToAbiVal]

/-- Decorate a `V4CallSpec` with AArch64 constant-time trace advancement (`ctTraceOwn ct0 ∗
    ditOwn .discarded true` in precondition; `ctTraceOwn (ct0 ++ ctDelta) ∗ ditOwn .discarded true`
    in postcondition). -/
@[expose] def V4CallSpec.withArm64Ct (spec : V4CallSpec AtomSep.SepProp)
    (ct0 ctDelta : List _root_.Arm64.Effect) : V4CallSpec AtomSep.SepProp where
  cc := spec.cc
  pre := fun args =>
    spec.pre args ∗ AtomSep.ctTraceOwn ct0 ∗ AtomSep.ditOwn .discarded true
  post := fun args rets =>
    spec.post args rets ∗ AtomSep.ctTraceOwn (ct0 ++ ctDelta) ∗ AtomSep.ditOwn .discarded true

/-- Decorate a `V4CallSpec` with constant-time trace advancement and a finite upper memory-access
    credit bound `cost` (`memCredits cost` in precondition; spent receipt dropped). -/
@[expose] def V4CallSpec.withArm64CtMemBound (spec : V4CallSpec AtomSep.SepProp)
    (ct0 ctDelta : List _root_.Arm64.Effect) (cost : Nat) : V4CallSpec AtomSep.SepProp :=
  V4CallSpec.withArm64Ct
    { cc := spec.cc
      pre := fun args => spec.pre args ∗ AtomSep.memCredits cost
      post := spec.post }
    ct0 ctDelta

/-- Decorate a `V4CallSpec` with constant-time trace advancement and an exact memory-access count
    `cost` (`memCredits cost` in precondition; `memSpent cost` receipt in postcondition). -/
@[expose] def V4CallSpec.withArm64CtMemExact (spec : V4CallSpec AtomSep.SepProp)
    (ct0 ctDelta : List _root_.Arm64.Effect) (cost : Nat) : V4CallSpec AtomSep.SepProp :=
  V4CallSpec.withArm64Ct
    { cc := spec.cc
      pre := fun args => spec.pre args ∗ AtomSep.memCredits cost
      post := fun args rets => spec.post args rets ∗ AtomSep.memSpent cost }
    ct0 ctDelta

/-- Select either upper-bound (`false`) or exact (`true`) memory-access tracking alongside CT
    trace advancement. -/
@[expose] def V4CallSpec.withArm64CtMemMode (spec : V4CallSpec AtomSep.SepProp)
    (ct0 ctDelta : List _root_.Arm64.Effect) (cost : Nat) : Bool → V4CallSpec AtomSep.SepProp
  | false => V4CallSpec.withArm64CtMemBound spec ct0 ctDelta cost
  | true  => V4CallSpec.withArm64CtMemExact spec ct0 ctDelta cost

/-- Lift a `Shallow.CtCallSummary` at a concrete call site `(pub, sec, st, σ, ct0)` into a traced
    `V4CallSpec AtomSep.SepProp` threading `Shallow.interp st → Shallow.interp (st.applyCall ...)`,
    `ctTraceOwn ct0 → ctTraceOwn (ct0 ++ S.ctDelta pub)`, `ditOwn .discarded true`, and
    `memCredits memCost` (with optional `memSpent memCost` when `exactMem = true`). -/
@[expose] def V4CallSpec.ofCtCallSummaryAt {Pub Sec : Type} (ccId : CallConvId)
    (S : Shallow.CtCallSummary Pub Sec AsmCore.RegWidth) (pub : Pub) (sec : Sec)
    (st : Shallow.MemState) (σ : List Shallow.Slice) (ct0 : List _root_.Arm64.Effect)
    (memCost : Nat := 0) (exactMem : Bool := false) : V4CallSpec AtomSep.SepProp :=
  let sum := S.summary pub sec
  let exts := ctSliceExtents st.origins σ
  let ins := σ.map st.readSlice
  V4CallSpec.withArm64CtMemMode
    { cc := ccId
      pre := fun args =>
        ⌜Shallow.InstOk st sum σ ∧ st.WellSized ∧ sum.pre args exts ins⌝ ∗
        Shallow.interp (L := AtomSep.IPM.instIpmLogicAtomSep) st
      post := fun args rets =>
        ∃ₛ outs : List Shallow.Bytes, ∃ₛ fresh : List (Shallow.Origin × Shallow.Bytes),
          ⌜sum.post args exts ins rets outs fresh⌝ ∗
          Shallow.interp (L := AtomSep.IPM.instIpmLogicAtomSep)
            (st.applyCall sum.params σ outs sum.consumed fresh) }
    ct0 (S.ctDelta pub) memCost exactMem

/-- Lift a `V4CallSpec AtomSep.SepProp` to an ABI V2 `CallSpec` under `sig`. -/
@[expose] def arm64CtV4ToCallSpec (sig : AtomSep.ABI.V2.CallSig)
    (vspec : V4CallSpec AtomSep.SepProp) : AtomSep.ABI.V2.CallSpec where
  sig := sig
  pre := fun args => vspec.pre (args.map ctAbiValToV4Val)
  post := fun args rets =>
    vspec.post (args.map ctAbiValToV4Val) (rets.map ctAbiValToV4Val)

/-- Parameterized ABI V2 `CallSpec` induced by a `Shallow.CtCallSummary`, suitable for
    `AtomSep.Effects.CtFnSpecAt`. Places `CallSpec.withCt` outermost and records clean
    `AsmCore.ctTrace?` existence in the inner postcondition. -/
@[expose] def arm64CtCallSpecOfSummary {Pub Sec : Type}
    (sig : AtomSep.ABI.V2.CallSig) (ccId : CallConvId)
    (S : Shallow.CtCallSummary Pub Sec AsmCore.RegWidth)
    (stOf : Pub → Sec → Shallow.MemState)
    (σOf : Pub → List Shallow.Slice)
    (memCost : Pub → Nat := fun _ => 0)
    (exactMem : Bool := false)
    (pub : Pub) (sec : Sec) (ct0 ctDelta : List _root_.Arm64.Effect) :
    AtomSep.ABI.V2.CallSpec :=
  let sum := S.summary pub sec
  let st := stOf pub sec
  let σ := σOf pub
  let exts := ctSliceExtents st.origins σ
  let ins := σ.map st.readSlice
  arm64CtV4ToCallSpec sig
    (V4CallSpec.withArm64CtMemMode
      { cc := ccId
        pre := fun args =>
          ⌜Shallow.InstOk st sum σ ∧ st.WellSized ∧ sum.pre args exts ins⌝ ∗
          Shallow.interp (L := AtomSep.IPM.instIpmLogicAtomSep) st
        post := fun args rets =>
          ⌜∃ t, AsmCore.ctTrace? ctDelta = some t⌝ ∗
          ∃ₛ outs : List Shallow.Bytes, ∃ₛ fresh : List (Shallow.Origin × Shallow.Bytes),
            ⌜sum.post args exts ins rets outs fresh⌝ ∗
            Shallow.interp (L := AtomSep.IPM.instIpmLogicAtomSep)
              (st.applyCall sum.params σ outs sum.consumed fresh) }
      ct0 ctDelta (memCost pub) exactMem)

/-- Traced lowering-soundness contract for a V4 function `fn` lowered to AArch64 machine code at
    `entry` under ABI signature `sig`, persistent context `ctx`, and pure trace-lowering map
    `lowerCt : List _root_.Arm64.Effect → List _root_.Arm64.Effect`:
    for any initial CT trace `ct0`, any traced `wpFn` proof starting from `ctx ∗ P ∗ ctTraceOwn ct0`
    that produces IR leakage delta `irDelta` (`ctTraceOwn (ct0 ++ irDelta) ∗ post rets irDelta`)
    lowers to real AArch64 execution `AtomSep.ReachesEff` returning to `rb.x30` with callee-saved
    registers and stack frame preserved and concrete machine CT trace advanced to
    `ctTraceOwn (ct0 ++ lowerCt irDelta)`. -/
@[expose] def Arm64FnLowerSoundEff (ctx : AtomSep.SepProp) (envCtx : Arm64EnvCtx)
    (cfg : Arm64CallCfg) (entry : BitVec 64) (sig : AtomSep.ABI.V2.CallSig)
    (lowerCt : List _root_.Arm64.Effect → List _root_.Arm64.Effect) (fn : V4Fn) : Prop :=
  ∀ (onExit : AsmCore.Process.ProcessOutcome → List _root_.Arm64.Effect → Prop)
    (rb : AtomSep.MachineRegs) (cap : Nat) (ct0 : List _root_.Arm64.Effect)
    (P : AtomSep.SepProp)
    (post tailPost : List Val → List _root_.Arm64.Effect → AtomSep.SepProp),
    rb.sp.toNat % 16 = 0 →
    sig.stackNeed ≤ cap →
    (∀ ab : AllocaId → BitVec 64,
      (ctx ∗ P ∗ AtomSep.ctTraceOwn ct0) ⊢
        wpFn arm64V4Arch .traced envCtx cfg fn ab
          (fun rets => ∃ₛ irDelta : List _root_.Arm64.Effect,
            AtomSep.ctTraceOwn (ct0 ++ irDelta) ∗ post rets irDelta)
          (fun rets => ∃ₛ irDelta : List _root_.Arm64.Effect,
            AtomSep.ctTraceOwn (ct0 ++ irDelta) ∗ tailPost rets irDelta)
          onExit
          ((sig.readArgs rb).map ctAbiValToV4Val)) →
    AtomSep.ReachesEff onExit entry
      (ctx ∗ AtomSep.regsOwn rb ∗ AtomSep.StackBelow rb.sp cap ∗ P ∗ AtomSep.ctTraceOwn ct0)
      (fun pc' =>
        ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb' : AtomSep.MachineRegs,
          ⌜AtomSep.CalleeSavedPreservedFor sig.flavor rb rb'⌝ ∗
          AtomSep.regsOwn rb' ∗ AtomSep.StackBelow rb.sp cap ∗
          ∃ₛ irDelta : List _root_.Arm64.Effect,
            AtomSep.ctTraceOwn (ct0 ++ lowerCt irDelta) ∗
            (post ((sig.readRets rb').map ctAbiValToV4Val) irDelta ∨ₛ
              tailPost ((sig.readRets rb').map ctAbiValToV4Val) irDelta))

/-- Compose a traced `FnRefines arm64V4Arch .traced` pass with `Arm64FnLowerSoundEff` on the
    lowered function `fnLo` to obtain traced lowering soundness for `fnHi`. -/
theorem Arm64FnLowerSoundEff.of_refines {ctx : AtomSep.SepProp}
    {hPers : AtomSep.IPM.instIpmLogicAtomSep.Persistent ctx}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {entry : BitVec 64}
    {sig : AtomSep.ABI.V2.CallSig}
    {lowerCt : List _root_.Arm64.Effect → List _root_.Arm64.Effect} {fnHi fnLo : V4Fn}
    (hRef : FnRefines arm64V4Arch .traced ctx hPers fnHi fnLo)
    (hLo : Arm64FnLowerSoundEff ctx envCtx cfg entry sig lowerCt fnLo) :
    Arm64FnLowerSoundEff ctx envCtx cfg entry sig lowerCt fnHi := by
  intro onExit rb cap ct0 P post tailPost hsp hcap hWpHi
  apply hLo onExit rb cap ct0 P post tailPost hsp hcap
  intro ab
  have hPers' : ctx ⊢ □ ctx := hPers.persistent
  have hBoxDup : (□ ctx) ⊢ ((□ ctx) ∗ ctx) := by
    have hEq : (□ ctx) ⊢ ((□ ctx) ∗ (□ ctx)) := by
      rw [← AtomSep.pers_dup_box ctx]
      exact AtomSep.Entails.refl _
    exact AtomSep.Entails.trans hEq
      (AtomSep.sepConj_mono (AtomSep.Entails.refl _) (AtomSep.pers_elim ctx))
  have hDup : ctx ⊢ (□ ctx ∗ ctx) := AtomSep.Entails.trans hPers' hBoxDup
  exact AtomSep.Entails.trans
    (AtomSep.sepConj_mono hDup (AtomSep.Entails.refl (P ∗ AtomSep.ctTraceOwn ct0)))
    (AtomSep.Entails.trans (by sep_perm)
      (AtomSep.Entails.trans
        (AtomSep.sepConj_mono (AtomSep.Entails.refl (□ ctx)) (hWpHi ab))
        (hRef envCtx cfg ab
          (fun rets => ∃ₛ irDelta, AtomSep.ctTraceOwn (ct0 ++ irDelta) ∗ post rets irDelta)
          (fun rets => ∃ₛ irDelta, AtomSep.ctTraceOwn (ct0 ++ irDelta) ∗ tailPost rets irDelta)
          onExit ((sig.readArgs rb).map ctAbiValToV4Val))))

/-- Strengthen the persistent context assumed by `Arm64FnLowerSoundEff` (`ctx2 ⊢ ctx1`). -/
theorem Arm64FnLowerSoundEff.weaken_ctx {ctx1 ctx2 : AtomSep.SepProp}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {entry : BitVec 64}
    {sig : AtomSep.ABI.V2.CallSig}
    {lowerCt : List _root_.Arm64.Effect → List _root_.Arm64.Effect} {fn : V4Fn}
    [AtomSep.SepPersistent ctx2]
    (hCtx : ctx2 ⊢ ctx1)
    (hLo : Arm64FnLowerSoundEff ctx1 envCtx cfg entry sig lowerCt fn) :
    Arm64FnLowerSoundEff ctx2 envCtx cfg entry sig lowerCt fn := by
  intro onExit rb cap ct0 P post tailPost hsp hcap hWp
  have hReach := hLo onExit rb cap ct0 (ctx2 ∗ P) post tailPost hsp hcap (fun ab =>
    AtomSep.Entails.trans
      (by sep_perm :
        (ctx1 ∗ (ctx2 ∗ P) ∗ AtomSep.ctTraceOwn ct0) ⊢
          (ctx1 ∗ (ctx2 ∗ P ∗ AtomSep.ctTraceOwn ct0)))
      (AtomSep.Entails.trans
        (AtomSep.sepConj_elim_right ctx1 (ctx2 ∗ P ∗ AtomSep.ctTraceOwn ct0))
        (hWp ab)))
  have hDup : ctx2 ⊢ (ctx1 ∗ ctx2) := by
    have hEq : ctx2 ⊢ (ctx2 ∗ ctx2) := by
      rw [← AtomSep.pers_dup ctx2]
      exact AtomSep.Entails.refl _
    exact AtomSep.Entails.trans hEq
      (AtomSep.sepConj_mono hCtx (AtomSep.Entails.refl ctx2))
  exact AtomSep.ReachesEff.conseq
    (AtomSep.Entails.trans
      (AtomSep.sepConj_mono hDup (AtomSep.Entails.refl _))
      (by sep_perm))
    hReach
    (fun _ => AtomSep.Entails.refl _)

/-- Lift a traced `wpFn` proof (advancing `ctTraceOwn ct0 → ctTraceOwn (ct0 ++ irDelta)`) together
    with `Arm64FnLowerSoundEff ... lowerCt fn` to a persistent `AtomSep.Effects.FnSpecEffAt`
    for `CallSpec.withCt spec ct0 (lowerCt irDelta)`. -/
theorem fnSpecEffAt_of_wpFn_traced
    {onExit : AsmCore.Process.ProcessOutcome → List _root_.Arm64.Effect → Prop}
    {ctx : AtomSep.SepProp} [AtomSep.SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {entry : BitVec 64}
    {lowerCt : List _root_.Arm64.Effect → List _root_.Arm64.Effect}
    {fn : V4Fn} {spec : AtomSep.ABI.V2.CallSpec}
    {ct0 irDelta : List _root_.Arm64.Effect}
    (hLower : Arm64FnLowerSoundEff ctx envCtx cfg entry spec.sig lowerCt fn)
    (hWp : ∀ (args : List AtomSep.ABI.V2.AbiVal) (ab : AllocaId → BitVec 64),
      args.length = spec.sig.argLocs.length →
      (ctx ∗ spec.pre args ∗ AtomSep.ctTraceOwn ct0 ∗ AtomSep.ditOwn .discarded true) ⊢
        wpFn arm64V4Arch .traced envCtx cfg fn ab
          (fun rets => spec.post args (rets.map ctV4ValToAbiVal) ∗
            AtomSep.ctTraceOwn (ct0 ++ irDelta) ∗ AtomSep.ditOwn .discarded true)
          (fun rets => spec.post args (rets.map ctV4ValToAbiVal) ∗
            AtomSep.ctTraceOwn (ct0 ++ irDelta) ∗ AtomSep.ditOwn .discarded true)
          onExit
          (args.map ctAbiValToV4Val)) :
    ctx ⊢ AtomSep.Effects.FnSpecEffAt onExit entry
      (AtomSep.Effects.CallSpec.withCt spec ct0 (lowerCt irDelta)) := by
  apply AtomSep.Effects.fnSpecEffAt_intro
  intro rb cap hsp hcap
  let retPost : List Val → List _root_.Arm64.Effect → AtomSep.SepProp :=
    fun rets d =>
      ⌜d = irDelta⌝ ∗ spec.post (spec.sig.readArgs rb) (rets.map ctV4ValToAbiVal) ∗
        AtomSep.ditOwn .discarded true
  have hWp' : ∀ ab : AllocaId → BitVec 64,
      (ctx ∗ (spec.pre (spec.sig.readArgs rb) ∗ AtomSep.ditOwn .discarded true) ∗
        AtomSep.ctTraceOwn ct0) ⊢
        wpFn arm64V4Arch .traced envCtx cfg fn ab
          (fun rets => ∃ₛ d : List _root_.Arm64.Effect,
            AtomSep.ctTraceOwn (ct0 ++ d) ∗ retPost rets d)
          (fun rets => ∃ₛ d : List _root_.Arm64.Effect,
            AtomSep.ctTraceOwn (ct0 ++ d) ∗ retPost rets d)
          onExit
          ((spec.sig.readArgs rb).map ctAbiValToV4Val) := by
    intro ab
    refine AtomSep.Entails.trans
      (by sep_perm :
        (ctx ∗ (spec.pre (spec.sig.readArgs rb) ∗ AtomSep.ditOwn .discarded true) ∗
          AtomSep.ctTraceOwn ct0) ⊢
        (ctx ∗ spec.pre (spec.sig.readArgs rb) ∗ AtomSep.ctTraceOwn ct0 ∗
          AtomSep.ditOwn .discarded true)) ?_
    refine AtomSep.Entails.trans (hWp (spec.sig.readArgs rb) ab (by simp)) ?_
    have hMono : ∀ rets : List Val,
        (spec.post (spec.sig.readArgs rb) (rets.map ctV4ValToAbiVal) ∗
          AtomSep.ctTraceOwn (ct0 ++ irDelta) ∗ AtomSep.ditOwn .discarded true) ⊢
        (∃ₛ d : List _root_.Arm64.Effect,
          AtomSep.ctTraceOwn (ct0 ++ d) ∗ retPost rets d) := by
      intro rets
      refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ irDelta)
      refine AtomSep.Entails.trans (by sep_perm :
          (spec.post (spec.sig.readArgs rb) (rets.map ctV4ValToAbiVal) ∗
            AtomSep.ctTraceOwn (ct0 ++ irDelta) ∗ AtomSep.ditOwn .discarded true) ⊢
          (AtomSep.ctTraceOwn (ct0 ++ irDelta) ∗
            (spec.post (spec.sig.readArgs rb) (rets.map ctV4ValToAbiVal) ∗
              AtomSep.ditOwn .discarded true))) ?_
      exact AtomSep.sepConj_mono_right _
        (AtomSep.pure_sepConj_intro_left rfl (AtomSep.Entails.refl _))
    exact wpFn_mono arm64V4Arch .traced envCtx cfg fn ab hMono hMono (fun _ _ h => h) _
  have hReach := hLower onExit rb cap ct0
    (spec.pre (spec.sig.readArgs rb) ∗ AtomSep.ditOwn .discarded true)
    retPost retPost hsp hcap hWp'
  have hMapId : ∀ rb' : AtomSep.MachineRegs,
      ((spec.sig.readRets rb').map ctAbiValToV4Val).map ctV4ValToAbiVal =
        spec.sig.readRets rb' := fun rb' => by
    simp [List.map_map, Function.comp_def]
  exact AtomSep.ReachesEff.conseq
    (by
      dsimp only [AtomSep.Effects.CallSpec.withCt]
      sep_perm)
    hReach
    (fun pc' => by
      dsimp only [AtomSep.Effects.CallSpec.withCt]
      apply AtomSep.sepConj_mono (AtomSep.Entails.refl _)
      apply AtomSep.sepExists_elim
      intro rb'
      refine AtomSep.Entails.trans ?_
        (AtomSep.sepExists_intro (fun rb' : AtomSep.MachineRegs =>
          ⌜AtomSep.CalleeSavedPreservedFor spec.sig.flavor rb rb'⌝ ∗
          AtomSep.regsOwn rb' ∗ AtomSep.StackBelow rb.sp cap ∗
          spec.post (spec.sig.readArgs rb) (spec.sig.readRets rb') ∗
          AtomSep.ctTraceOwn (ct0 ++ lowerCt irDelta) ∗
          AtomSep.ditOwn .discarded true) rb')
      refine AtomSep.sepConj_mono_right _
        (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ ?_))
      apply AtomSep.sepExists_elim
      intro d
      have hOrElim :
          (retPost ((spec.sig.readRets rb').map ctAbiValToV4Val) d ∨ₛ
            retPost ((spec.sig.readRets rb').map ctAbiValToV4Val) d) ⊢
          (⌜d = irDelta⌝ ∗ spec.post (spec.sig.readArgs rb) (spec.sig.readRets rb') ∗
            AtomSep.ditOwn .discarded true) := by
        dsimp only [retPost]
        rw [hMapId rb']
        exact AtomSep.sepOr_elim (AtomSep.Entails.refl _) (AtomSep.Entails.refl _)
      refine AtomSep.Entails.trans (AtomSep.sepConj_mono_right _ hOrElim) ?_
      rw [AtomSep.sepConj_comm (AtomSep.ctTraceOwn (ct0 ++ lowerCt d)), AtomSep.sepConj_assoc]
      apply AtomSep.pure_sepConj_elim_left
      intro hd; subst hd
      sep_perm)

/-- Lift an existential family of traced `wpFn` proofs (`∀ pub, ∃ irDelta, ∀ sec ct0, ...`)
    directly to `AtomSep.Effects.CtFnSpecAt` for `CallSpec.withCt (base pub sec) ct0 machDelta`
    with machine trace delta `machDelta = lowerCt irDelta`. -/
theorem ctFnSpecAt_of_wpFn_traced {Pub Sec : Type}
    {onExit : AsmCore.Process.ProcessOutcome → List _root_.Arm64.Effect → Prop}
    {ctx : AtomSep.SepProp} [AtomSep.SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {entry : BitVec 64}
    {sig : AtomSep.ABI.V2.CallSig}
    {lowerCt : List _root_.Arm64.Effect → List _root_.Arm64.Effect} {fn : V4Fn}
    {base : Pub → Sec → AtomSep.ABI.V2.CallSpec}
    (hSig : ∀ pub sec, (base pub sec).sig = sig)
    (hLower : Arm64FnLowerSoundEff ctx envCtx cfg entry sig lowerCt fn)
    (hWp : ∀ pub : Pub, ∃ irDelta : List _root_.Arm64.Effect,
      ∀ (sec : Sec) (ct0 : List _root_.Arm64.Effect)
        (args : List AtomSep.ABI.V2.AbiVal) (ab : AllocaId → BitVec 64),
        args.length = sig.argLocs.length →
        (ctx ∗ (base pub sec).pre args ∗ AtomSep.ctTraceOwn ct0 ∗ AtomSep.ditOwn .discarded true) ⊢
          wpFn arm64V4Arch .traced envCtx cfg fn ab
            (fun rets => (base pub sec).post args (rets.map ctV4ValToAbiVal) ∗
              AtomSep.ctTraceOwn (ct0 ++ irDelta) ∗ AtomSep.ditOwn .discarded true)
            (fun rets => (base pub sec).post args (rets.map ctV4ValToAbiVal) ∗
              AtomSep.ctTraceOwn (ct0 ++ irDelta) ∗ AtomSep.ditOwn .discarded true)
            onExit
            (args.map ctAbiValToV4Val)) :
    ctx ⊢ AtomSep.Effects.CtFnSpecAt onExit entry
      (fun pub sec ct0 machDelta =>
        AtomSep.Effects.CallSpec.withCt (base pub sec) ct0 machDelta) := by
  apply AtomSep.Effects.ctFnSpecAt_intro
  intro pub
  obtain ⟨irDelta, hPub⟩ := hWp pub
  refine ⟨lowerCt irDelta, fun sec ct0 => ?_⟩
  have hSigEq := hSig pub sec
  exact fnSpecEffAt_of_wpFn_traced (lowerCt := lowerCt) (irDelta := irDelta)
    (hSigEq ▸ hLower)
    (fun args ab hlen => hPub sec ct0 args ab (by simpa [hSigEq] using hlen))

/-- Lift a `Shallow.CtCallSummary` + traced `wpFn` witness directly to
    `AtomSep.Effects.CtFnSpecAt`, preserving the `∀ pub, ∃ machDelta, ∀ sec ct0` quantifier order,
    mapping IR delta `S.ctDelta pub` to machine delta `lowerCt (S.ctDelta pub)`, and attaching
    clean `AsmCore.ctTrace?` existence from `hCleanLower`. -/
theorem ctFnSpecAt_of_ctCallSummary {Pub Sec : Type}
    {onExit : AsmCore.Process.ProcessOutcome → List _root_.Arm64.Effect → Prop}
    {ctx : AtomSep.SepProp} [AtomSep.SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {entry : BitVec 64}
    {sig : AtomSep.ABI.V2.CallSig} {ccId : CallConvId}
    {lowerCt : List _root_.Arm64.Effect → List _root_.Arm64.Effect} {fn : V4Fn}
    (S : Shallow.CtCallSummary Pub Sec AsmCore.RegWidth)
    (stOf : Pub → Sec → Shallow.MemState)
    (σOf : Pub → List Shallow.Slice)
    (memCost : Pub → Nat := fun _ => 0)
    (exactMem : Bool := false)
    (hLower : Arm64FnLowerSoundEff ctx envCtx cfg entry sig lowerCt fn)
    (hCleanLower : ∀ pub : Pub, ∃ t, AsmCore.ctTrace? (lowerCt (S.ctDelta pub)) = some t)
    (hWp : ∀ (pub : Pub) (sec : Sec) (ct0 : List _root_.Arm64.Effect)
      (args : List AtomSep.ABI.V2.AbiVal) (ab : AllocaId → BitVec 64),
      args.length = sig.argLocs.length →
      let vspec := V4CallSpec.ofCtCallSummaryAt ccId S pub sec (stOf pub sec) (σOf pub)
        ct0 (memCost pub) exactMem
      (ctx ∗ vspec.pre (args.map ctAbiValToV4Val)) ⊢
        wpFn arm64V4Arch .traced envCtx cfg fn ab
          (fun rets => vspec.post (args.map ctAbiValToV4Val)
            ((rets.map ctV4ValToAbiVal).map ctAbiValToV4Val))
          (fun rets => vspec.post (args.map ctAbiValToV4Val)
            ((rets.map ctV4ValToAbiVal).map ctAbiValToV4Val)) onExit
          (args.map ctAbiValToV4Val)) :
    ctx ⊢ AtomSep.Effects.CtFnSpecAt onExit entry
      (arm64CtCallSpecOfSummary sig ccId S stOf σOf memCost exactMem) := by
  apply AtomSep.Effects.ctFnSpecAt_intro
  intro pub
  refine ⟨lowerCt (S.ctDelta pub), fun sec ct0 => ?_⟩
  have hClean := hCleanLower pub
  let sum := S.summary pub sec
  let st := stOf pub sec
  let σ := σOf pub
  let exts := ctSliceExtents st.origins σ
  let ins := σ.map st.readSlice
  let baseSpec : AtomSep.ABI.V2.CallSpec :=
    { sig := sig
      pre := fun args =>
        (⌜Shallow.InstOk st sum σ ∧ st.WellSized ∧ sum.pre (args.map ctAbiValToV4Val) exts ins⌝ ∗
          Shallow.interp (L := AtomSep.IPM.instIpmLogicAtomSep) st) ∗
          AtomSep.memCredits (memCost pub)
      post := fun args rets =>
        if exactMem then
          (⌜∃ t, AsmCore.ctTrace? (lowerCt (S.ctDelta pub)) = some t⌝ ∗
            ∃ₛ outs : List Shallow.Bytes, ∃ₛ fresh : List (Shallow.Origin × Shallow.Bytes),
              ⌜sum.post (args.map ctAbiValToV4Val) exts ins (rets.map ctAbiValToV4Val) outs fresh⌝ ∗
              Shallow.interp (L := AtomSep.IPM.instIpmLogicAtomSep)
                (st.applyCall sum.params σ outs sum.consumed fresh)) ∗
            AtomSep.memSpent (memCost pub)
        else
          ⌜∃ t, AsmCore.ctTrace? (lowerCt (S.ctDelta pub)) = some t⌝ ∗
            ∃ₛ outs : List Shallow.Bytes, ∃ₛ fresh : List (Shallow.Origin × Shallow.Bytes),
              ⌜sum.post (args.map ctAbiValToV4Val) exts ins (rets.map ctAbiValToV4Val) outs fresh⌝ ∗
              Shallow.interp (L := AtomSep.IPM.instIpmLogicAtomSep)
                (st.applyCall sum.params σ outs sum.consumed fresh) }
  have hSpecEq :
      AtomSep.Effects.CallSpec.withCt baseSpec ct0 (lowerCt (S.ctDelta pub)) =
        arm64CtCallSpecOfSummary sig ccId S stOf σOf memCost exactMem pub sec ct0
          (lowerCt (S.ctDelta pub)) := by
    cases exactMem <;>
      rfl
  rw [← hSpecEq]
  refine fnSpecEffAt_of_wpFn_traced (lowerCt := lowerCt) (irDelta := S.ctDelta pub)
    (spec := baseSpec) hLower ?_
  intro args ab hlen
  have hBase := hWp pub sec ct0 args ab hlen
  cases exactMem with
  | false =>
    have hPreEq :
        (ctx ∗ baseSpec.pre args ∗ AtomSep.ctTraceOwn ct0 ∗ AtomSep.ditOwn .discarded true) =
        (ctx ∗ (V4CallSpec.ofCtCallSummaryAt ccId S pub sec st σ ct0 (memCost pub) false).pre
          (args.map ctAbiValToV4Val)) := by
      simp only [baseSpec, V4CallSpec.ofCtCallSummaryAt, V4CallSpec.withArm64CtMemMode,
        V4CallSpec.withArm64CtMemBound, V4CallSpec.withArm64Ct, sum, st, σ, exts, ins]
    rw [hPreEq]
    refine AtomSep.Entails.trans hBase
      (wpFn_mono arm64V4Arch .traced envCtx cfg fn ab ?_ ?_ (fun _ _ h => h) _)
    all_goals
      intro rets
      simp only [baseSpec, V4CallSpec.ofCtCallSummaryAt, V4CallSpec.withArm64CtMemMode,
        V4CallSpec.withArm64CtMemBound, V4CallSpec.withArm64Ct, sum, st, σ, exts, ins,
        Bool.false_eq_true, ↓reduceIte]
      exact AtomSep.sepConj_mono
        (AtomSep.pure_sepConj_intro_left hClean (AtomSep.Entails.refl _))
        (AtomSep.Entails.refl _)
  | true =>
    have hPreEq :
        (ctx ∗ baseSpec.pre args ∗ AtomSep.ctTraceOwn ct0 ∗ AtomSep.ditOwn .discarded true) =
        (ctx ∗ (V4CallSpec.ofCtCallSummaryAt ccId S pub sec st σ ct0 (memCost pub) true).pre
          (args.map ctAbiValToV4Val)) := by
      simp only [baseSpec, V4CallSpec.ofCtCallSummaryAt, V4CallSpec.withArm64CtMemMode,
        V4CallSpec.withArm64CtMemExact, V4CallSpec.withArm64Ct, sum, st, σ, exts, ins]
    rw [hPreEq]
    refine AtomSep.Entails.trans hBase
      (wpFn_mono arm64V4Arch .traced envCtx cfg fn ab ?_ ?_ (fun _ _ h => h) _)
    all_goals
      intro rets
      simp only [baseSpec, V4CallSpec.ofCtCallSummaryAt, V4CallSpec.withArm64CtMemMode,
        V4CallSpec.withArm64CtMemExact, V4CallSpec.withArm64Ct, sum, st, σ, exts, ins,
        ↓reduceIte]
      exact AtomSep.sepConj_mono
        (AtomSep.sepConj_mono
          (AtomSep.pure_sepConj_intro_left hClean (AtomSep.Entails.refl _))
          (AtomSep.Entails.refl _))
        (AtomSep.Entails.refl _)


/-! ## 3. Compositional End-to-End V4 Constant-Time Noninterference (with `v4_ct_call`) -/

private theorem memAccessBytes_flatMap {α : Type} (xs : List α)
    (f : α → List _root_.Arm64.Effect) :
    AsmCore.memAccessBytes (xs.flatMap f) =
      (xs.map (fun x => AsmCore.memAccessBytes (f x))).sum := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp [List.flatMap_cons, AtomSep.Effects.memAccessBytes_append, ih]

private theorem list_sum_map_le {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have hx := h x (by simp)
    have hrest := ih (fun y hy => h y (by simp [hy]))
    omega

/-- Compositional AArch64 constant-time and memory-access witness bundling a V4
    `Shallow.CtCallSummary` with a public-only memory-access byte budget `memCost` aligned with
    `AsmCore.memAccessBytes`. -/
structure Arm64CtWitness (Pub Sec : Type) where
  /-- Underlying V4 constant-time call summary over `RegWidth`. -/
  summary : Shallow.CtCallSummary Pub Sec AsmCore.RegWidth
  /-- Public-only memory-access byte budget for each public input `pub`. -/
  memCost : Pub → Nat
  /-- Projected CT trace delta stays within `memCost pub`. -/
  memCost_bound : ∀ pub, AsmCore.memAccessBytes (summary.ctDelta pub) ≤ memCost pub

/-- Lift any `Shallow.CtCallSummary` to an `Arm64CtWitness` with exact memory-access cost
    `memAccessBytes (S.ctDelta pub)`. -/
@[expose] def Arm64CtWitness.ofSummary {Pub Sec : Type}
    (S : Shallow.CtCallSummary Pub Sec AsmCore.RegWidth) : Arm64CtWitness Pub Sec where
  summary := S
  memCost := fun pub => AsmCore.memAccessBytes (S.ctDelta pub)
  memCost_bound := fun _ => Nat.le_refl _

/-- Zero-effect identity `Arm64CtWitness`. -/
@[expose] def Arm64CtWitness.empty {Pub Sec : Type} : Arm64CtWitness Pub Sec where
  summary := Shallow.CtCallSummary.empty AsmCore.RegWidth
  memCost := fun _ => 0
  memCost_bound := fun _ => by simp [Shallow.CtCallSummary.empty]

/-- Sequential composition of two `Arm64CtWitness`es, concatenating `ctDelta` and adding
    memory-access budgets. -/
@[expose] def Arm64CtWitness.seq {Pub Sec : Type}
    (w₁ w₂ : Arm64CtWitness Pub Sec) : Arm64CtWitness Pub Sec where
  summary := w₁.summary.seq w₂.summary
  memCost := fun pub => w₁.memCost pub + w₂.memCost pub
  memCost_bound := fun pub => by
    rw [Shallow.CtCallSummary.seq_ctDelta, AtomSep.Effects.memAccessBytes_append]
    exact Nat.add_le_add (w₁.memCost_bound pub) (w₂.memCost_bound pub)

/-- N-ary sequential composition of a list of `Arm64CtWitness`es. -/
@[expose] def Arm64CtWitness.seqList {Pub Sec : Type} :
    List (Arm64CtWitness Pub Sec) → Arm64CtWitness Pub Sec
  | [] => Arm64CtWitness.empty
  | w :: rest => w.seq (Arm64CtWitness.seqList rest)

/-- Public-condition branching between two `Arm64CtWitness`es. -/
@[expose] def Arm64CtWitness.cond {Pub Sec : Type}
    (c : Pub → Bool) (w₁ w₂ : Arm64CtWitness Pub Sec) : Arm64CtWitness Pub Sec where
  summary := Shallow.CtCallSummary.cond c w₁.summary w₂.summary
  memCost := fun pub => if c pub then w₁.memCost pub else w₂.memCost pub
  memCost_bound := fun pub => by
    by_cases hc : c pub = true
    · simp only [Shallow.CtCallSummary.cond, hc]
      exact w₁.memCost_bound pub
    · simp only [Shallow.CtCallSummary.cond, hc]
      exact w₂.memCost_bound pub

/-- Public-iteration-count loop of `Arm64CtWitness` steps over `List.range (iters pub)`. -/
@[expose] def Arm64CtWitness.loop {Pub Sec : Type}
    (iters : Pub → Nat) (step : Nat → Arm64CtWitness Pub Sec) : Arm64CtWitness Pub Sec where
  summary := Shallow.CtCallSummary.loop iters (fun i => (step i).summary)
  memCost := fun pub => ((List.range (iters pub)).map (fun i => (step i).memCost pub)).sum
  memCost_bound := fun pub => by
    simp only [Shallow.CtCallSummary.loop]
    rw [memAccessBytes_flatMap]
    exact list_sum_map_le _ _ _ (fun i _ => (step i).memCost_bound pub)

/-- Contravariantly reparameterize the public and secret input spaces of an `Arm64CtWitness`. -/
@[expose] def Arm64CtWitness.reparam {Pub Pub' Sec Sec' : Type}
    (fPub : Pub' → Pub) (fSec : Sec' → Sec) (w : Arm64CtWitness Pub Sec) :
    Arm64CtWitness Pub' Sec' where
  summary := w.summary.reparam fPub fSec
  memCost := fun pub' => w.memCost (fPub pub')
  memCost_bound := fun pub' => w.memCost_bound (fPub pub')

/-- Soundness of `Arm64CtWitness`: for every public input `pub`, there exists a single clean
    secret-independent trace delta bounded by `w.memCost pub`. -/
theorem Arm64CtWitness.sound {Pub Sec : Type} (w : Arm64CtWitness Pub Sec) :
    ∀ pub : Pub, ∃ ctDelta : List _root_.Arm64.Effect,
      AsmCore.ctTraceEquiv ctDelta ctDelta ∧
      AsmCore.memAccessBytes ctDelta ≤ w.memCost pub ∧
      ∀ sec : Sec, (w.summary.summary pub sec).ctDelta = some ctDelta := by
  intro pub
  refine ⟨w.summary.ctDelta pub, ?_, w.memCost_bound pub, w.summary.ctDelta_eq pub⟩
  exact Shallow.ctTraceEquiv_refl_of_clean (w.summary.ctDelta_clean pub)

/-- Constant-time noninterference for `Arm64CtWitness`, discharged directly by `v4_ct_call`. -/
theorem Arm64CtWitness.noninterference {Pub Sec : Type} (w : Arm64CtWitness Pub Sec)
    (pub : Pub) (sec₁ sec₂ : Sec) (tr₁ tr₂ : List _root_.Arm64.Effect)
    (h₁ : (w.summary.summary pub sec₁).ctDelta = some tr₁)
    (h₂ : (w.summary.summary pub sec₂).ctDelta = some tr₂) :
    AsmCore.ctTraceEquiv tr₁ tr₂ := by
  v4_ct_call w.summary

/-- Compositional end-to-end constant-time noninterference, `PublicLayout` preservation
    (`Shallow.CtCallStep`), and additive `memCredits` budgeting across two sequential V4 CT
    calls (`S₁`, `S₂`), discharging trace equivalence directly via `v4_ct_call`. -/
theorem arm64Ct_compose_two_calls {Pub₁ Sec₁ Pub₂ Sec₂ : Type}
    (S₁ : Shallow.CtCallSummary Pub₁ Sec₁ AsmCore.RegWidth)
    (S₂ : Shallow.CtCallSummary Pub₂ Sec₂ AsmCore.RegWidth)
    (pub₁ : Pub₁) (sec₁a sec₁b : Sec₁) (pub₂ : Pub₂) (sec₂a sec₂b : Sec₂)
    {st₁ st₂ : Shallow.MemState}
    (hlay : Shallow.PublicLayout st₁.origins st₂.origins)
    (hlen : st₁.origins.length = st₂.origins.length)
    (σ₁ : List Shallow.Slice)
    (hinst₁a : Shallow.InstOk st₁ (S₁.summary pub₁ sec₁a) σ₁)
    (hinst₁b : Shallow.InstOk st₂ (S₁.summary pub₁ sec₁b) σ₁)
    (outs₁a outs₁b : List Shallow.Bytes)
    (fresh₁a fresh₁b : List (Shallow.Origin × Shallow.Bytes))
    (hfresh₁ : fresh₁a.map (fun p => p.1.ext) = fresh₁b.map (fun p => p.1.ext))
    (σ₂ : List Shallow.Slice)
    (hinst₂a : Shallow.InstOk
      (st₁.applyCall (S₁.summary pub₁ sec₁a).params σ₁ outs₁a (S₁.summary pub₁ sec₁a).consumed fresh₁a)
      (S₂.summary pub₂ sec₂a) σ₂)
    (hinst₂b : Shallow.InstOk
      (st₂.applyCall (S₁.summary pub₁ sec₁b).params σ₁ outs₁b (S₁.summary pub₁ sec₁b).consumed fresh₁b)
      (S₂.summary pub₂ sec₂b) σ₂)
    (outs₂a outs₂b : List Shallow.Bytes)
    (fresh₂a fresh₂b : List (Shallow.Origin × Shallow.Bytes))
    (hfresh₂ : fresh₂a.map (fun p => p.1.ext) = fresh₂b.map (fun p => p.1.ext))
    {pref₁ pref₂ δ₁a δ₁b δ₂a δ₂b : List _root_.Arm64.Effect}
    (hpref : AsmCore.ctTraceEquiv pref₁ pref₂)
    (hδ₁a : (S₁.summary pub₁ sec₁a).ctDelta = some δ₁a)
    (hδ₁b : (S₁.summary pub₁ sec₁b).ctDelta = some δ₁b)
    (hδ₂a : (S₂.summary pub₂ sec₂a).ctDelta = some δ₂a)
    (hδ₂b : (S₂.summary pub₂ sec₂b).ctDelta = some δ₂b)
    (cost₁ cost₂ : Nat) :
    let st₁' := st₁.applyCall (S₁.summary pub₁ sec₁a).params σ₁ outs₁a
      (S₁.summary pub₁ sec₁a).consumed fresh₁a
    let st₂' := st₂.applyCall (S₁.summary pub₁ sec₁b).params σ₁ outs₁b
      (S₁.summary pub₁ sec₁b).consumed fresh₁b
    let st₁'' := st₁'.applyCall (S₂.summary pub₂ sec₂a).params σ₂ outs₂a
      (S₂.summary pub₂ sec₂a).consumed fresh₂a
    let st₂'' := st₂'.applyCall (S₂.summary pub₂ sec₂b).params σ₂ outs₂b
      (S₂.summary pub₂ sec₂b).consumed fresh₂b
    Shallow.CtCallStep st₁'' st₂'' (pref₁ ++ δ₁a) (pref₂ ++ δ₁b) δ₂a δ₂b ∧
    AsmCore.ctTraceEquiv (pref₁ ++ (δ₁a ++ δ₂a)) (pref₂ ++ (δ₁b ++ δ₂b)) ∧
    AtomSep.memCredits (cost₁ + cost₂) = (AtomSep.memCredits cost₁ ∗ AtomSep.memCredits cost₂) := by
  have hStep1 := Shallow.ct_call_site_step S₁ pub₁ sec₁a sec₁b hlay hlen σ₁ hinst₁a hinst₁b
    outs₁a outs₁b fresh₁a fresh₁b hfresh₁ hpref hδ₁a hδ₁b
  have hStep2 := Shallow.ct_call_site_step S₂ pub₂ sec₂a sec₂b hStep1.layout hStep1.originsLen σ₂
    hinst₂a hinst₂b outs₂a outs₂b fresh₂a fresh₂b hfresh₂ hStep1.traceEquiv hδ₂a hδ₂b
  have hTrace : AsmCore.ctTraceEquiv (pref₁ ++ (δ₁a ++ δ₂a)) (pref₂ ++ (δ₁b ++ δ₂b)) := by
    v4_ct_call [S₁, S₂]
  exact ⟨hStep2, hTrace, AtomSep.memCredits_add cost₁ cost₂⟩


/-! ## 4. Whole-Binary `ElfRunsTo` (`memAccessBytes`) Adequacy Bridges -/

private theorem loadState_cpu_transport {img : AsmCore.Process.ElfImage}
    {inputs : AsmCore.Process.ProcessInputs} {cpu : _root_.Arm64.CpuProfile}
    {s0 : _root_.Arm64.State}
    (hload : img.loadState inputs .baseline = .ok s0) :
    let s1 : _root_.Arm64.State :=
      { s0 with cpu := cpu, sve := _root_.Arm64.SveState.ofVlLen cpu.sveVl.toVlLen }
    img.loadState inputs cpu = .ok s1 ∧ AtomSep.fullStateWorld s1 = AtomSep.fullStateWorld s0 := by
  have hmap : img.loadState inputs cpu =
      (img.loadState inputs .baseline).map
        (fun s => { s with cpu := cpu, sve := _root_.Arm64.SveState.ofVlLen cpu.sveVl.toVlLen }) := by
    unfold AsmCore.Process.ElfImage.loadState
    dsimp only [bind, Except.bind, pure, Except.pure, Except.map]
    split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · cases _root_.Arm64.Process.buildInitialStack img inputs with
          | error _ => rfl
          | ok _ =>
            dsimp only
            repeat (first | rfl | split)
  refine ⟨by rw [hmap, hload]; rfl, ?_⟩
  simp only [AtomSep.fullStateWorld_eq, AtomSep.stateBaseWorld_eq]
  rfl

/-- Bridge a V4 traced whole-ELF execution proof under `ctModeCtx ∗ ctTraceOwn [] ∗
    ditOwn .full false ∗ memBoundCap (B inputs) ∗ memCredits (B inputs)` directly to
    `Arm64.Process.ElfRunsTo` with upper memory-access bound `memAccessBytes tr ≤ B inputs`. -/
theorem elfRunsTo_memBound_of_v4_traced
    {elfBytes : List (BitVec 8)} {valid : AsmCore.Process.ProcessInputs → Prop}
    {post : AsmCore.Process.ProcessInputs → AsmCore.Process.ProcessOutcome → Prop}
    {B : AsmCore.Process.ProcessInputs → Nat} {img : AsmCore.Process.ElfImage}
    {cpuPre : _root_.Arm64.CpuProfile → Prop}
    (hparse : AsmCore.Process.ElfImage.parse elfBytes = .ok img)
    (htop : ∀ inputs, valid inputs → inputs.init.stackTop.toNat ≤ _root_.Arm64.USER_VA_LIMIT)
    (hrlim : ∀ inputs, valid inputs → inputs.init.rlimits = {})
    (hload_ex : ∀ inputs, valid inputs →
      ∃ s0, img.loadState inputs = .ok s0)
    (hexec : ∀ inputs s0, valid inputs →
      img.loadState inputs = .ok s0 →
      (AtomSep.fullStateWorld s0 ∗
        (AtomSep.Effects.ctModeCtx ∗ AtomSep.ctTraceOwn [] ∗ AtomSep.ditOwn .full false ∗
          AtomSep.memBoundCap (B inputs) ∗ AtomSep.memCredits (B inputs))) ⊢
        AtomSep.ExecAtEff
          (fun out tr => post inputs out ∧ AsmCore.memAccessBytes tr ≤ B inputs)
          img.entry) :
    _root_.Arm64.Process.ElfRunsTo elfBytes valid post (fun _ _ => False) _root_.Arm64.Program.pureMem
      (fun inputs _ tr => AsmCore.memAccessBytes tr ≤ B inputs) (cpuPre := cpuPre) := by
  refine ⟨img, hparse, fun cpu _ inputs hv _ => ?_⟩
  obtain ⟨s0, hload⟩ := hload_ex inputs hv
  obtain ⟨hload1, hfw⟩ := loadState_cpu_transport (cpu := cpu) hload
  refine ⟨_, hload1,
    AtomSep.Effects.elf_adequacy_ct_memBound (B inputs) (htop inputs hv) (hrlim inputs hv) hload1 ?_⟩
  rw [hfw]
  exact hexec inputs s0 hv hload

/-- Bridge a V4 traced whole-ELF execution proof under `ctModeCtx ∗ ctTraceOwn [] ∗
    ditOwn .full false ∗ memBoundCap (B inputs) ∗ memCredits (B inputs)` directly to
    `Arm64.Process.ElfRunsTo` with exact memory-access count `memAccessBytes tr = B inputs`. -/
theorem elfRunsTo_memExact_of_v4_traced
    {elfBytes : List (BitVec 8)} {valid : AsmCore.Process.ProcessInputs → Prop}
    {post : AsmCore.Process.ProcessInputs → AsmCore.Process.ProcessOutcome → Prop}
    {B : AsmCore.Process.ProcessInputs → Nat} {img : AsmCore.Process.ElfImage}
    {cpuPre : _root_.Arm64.CpuProfile → Prop}
    (hparse : AsmCore.Process.ElfImage.parse elfBytes = .ok img)
    (htop : ∀ inputs, valid inputs → inputs.init.stackTop.toNat ≤ _root_.Arm64.USER_VA_LIMIT)
    (hrlim : ∀ inputs, valid inputs → inputs.init.rlimits = {})
    (hload_ex : ∀ inputs, valid inputs →
      ∃ s0, img.loadState inputs = .ok s0)
    (hexec : ∀ inputs s0, valid inputs →
      img.loadState inputs = .ok s0 →
      (AtomSep.fullStateWorld s0 ∗
        (AtomSep.Effects.ctModeCtx ∗ AtomSep.ctTraceOwn [] ∗ AtomSep.ditOwn .full false ∗
          AtomSep.memBoundCap (B inputs) ∗ AtomSep.memCredits (B inputs))) ⊢
        AtomSep.ExecAtEff
          (fun out tr => post inputs out ∧ AsmCore.memAccessBytes tr = B inputs)
          img.entry) :
    _root_.Arm64.Process.ElfRunsTo elfBytes valid post (fun _ _ => False) _root_.Arm64.Program.pureMem
      (fun inputs _ tr => AsmCore.memAccessBytes tr = B inputs) (cpuPre := cpuPre) := by
  refine ⟨img, hparse, fun cpu _ inputs hv _ => ?_⟩
  obtain ⟨s0, hload⟩ := hload_ex inputs hv
  obtain ⟨hload1, hfw⟩ := loadState_cpu_transport (cpu := cpu) hload
  refine ⟨_, hload1,
    AtomSep.Effects.elf_adequacy_ct_memBound (B inputs) (htop inputs hv) (hrlim inputs hv) hload1 ?_⟩
  rw [hfw]
  exact hexec inputs s0 hv hload

end

end ProofLib.Arm64.V4
